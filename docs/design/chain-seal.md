# The chain seal: one proof for the chain of epochs and its coin sets

Status: current · Updated: 2026-12-01 · Owner files: `lean/StarkedAir/Circuit/ChainSeal.lean`, `src/recursion/chain_seal.zig`, `src/recursion/seal_root.zig`, `src/bin/chainproof.zig` (`prove-seal`, `verify-seal`, `prove-seal-root`)

This document answers: what the seal circuit checks, what it outputs, what its verifier still does
natively, how it is proved and verified, and what its soundness statement is.

## Why

`verify-chain --set-proofs` (set-pass.md step 5) checks blocks 935,001–972,500 and their coin sets
with no set file, but as **six proofs and native glue**: the header chain root, the epoch join, four
set-pass roots, and in Zig the balance equations, the set-digest links, the count and height ranges.
That is fine for this binary and awkward for anyone else: a Starknet verifier or a Bitcoin Core fork
wants one proof whose public values say "from this start set, following these blocks, the coin set is
this", not our glue. D-048 and D-049 deferred the fold ("later"); the seal is that fold.

## The statement

One circuit, the Lean program `chainSeal ms gen` (`Circuit/ChainSeal.lean`; `ms` the epochs' child
counts, `gen` whether the first epoch starts from genesis), verifies in-circuit:

- **hook 0: the last join** (`EpochJoin.joinChild`), opened to `key ‖ start ‖ end ‖ a ‖ b ‖ acc`;
- **hooks `1 … S`: the set-pass roots** (`setChild`, as `SetTree.schild`), each opened to its 48
  summary limbs and key; `S = 2n` set children for `n` epochs (`2n − 1` from genesis): child
  `2i − g` is epoch `i`'s start set under epoch `i`'s challenge, `2i + 1 − g` its end set.

And checks, on values it opens itself (every opening is a Blake2s preimage of something a child
proof binds):

| Check | Gadget | Replaces (native, before) |
|---|---|---|
| `acc` opened epoch by epoch: each epoch root's output `key ‖ fin ‖ prev ‖ from ‖ to ‖ rest` recomputed, `acc₁ = H(out₀ ‖ out₁)`, `accᵢ = H(accᵢ₋₁ ‖ outᵢ)`, the last equal to the join's | `rootOpen`, `accChain` | `EJ.replay` (`verifyChain`'s `acc`) |
| each `rest` opened to `s` (4), `nin`, the challenge (12), each child's block-hash root (16 limbs) | `restOpen` (`EpochRoot.restOut`) | the head's public values |
| the join's `a`, `b`, `start`, `end` are epoch 0's `from`, the last's `to`, `prev₀` (zero words from genesis), `finₙ₋₁`; consecutive epochs link (`toᵢ + 1 = fromᵢ₊₁`, `finᵢ = prevᵢ₊₁`) | `checksOps` | `EJ.expected` |
| each set root's summary: its second digest is `Blake2s` of the outgoing state vector (331 limbs: the challenge's 112 from the epoch's `(γ, z, α)` with `α^0 … α^25` by coordinates, then `i`, 1, the last key, the highest height, the sum, the amount, the Blake2s and SHA-256 states); its first digest is that of the start vector `begin(count)` under the same challenge | `chal`, `stateOpen`, `outVec`, `inVec`, `pubsDigest`, `packEq` | `ST.verifyRoot` (`stateVec`, `outStateVec`) |
| the file's count from its 4 bytes (`c₃ < 64`) equals the final `i` | `count` | `ST.factsOf` |
| the Blake2s state finishes to the digest the epoch root bound: one compression from the chaining value, the pending bytes masked past `plen` (65-way one-hot), counter `64 nb + plen` as two u32 words, the last flag; the end set's to `fin`, the start set's to `prev` | `oneHot65`, `ltMask`, `mask`, `packBytes`, `counter`, `compressFinal` | `SS.finish` (Blake2s half), `passFacts` |
| the balance: `sᵢ + sum(startᵢ) = sum(endᵢ)` limb by limb (from genesis: `s₀ = sum(end₀)`) | `checksOps` | `verifyChainSetProofs` |
| the ranges: `ninᵢ + count(endᵢ) + count(startᵢ) < 2^30`; `maxHeight(startᵢ) < fromᵢ` | `lt30` | same |
| the key: `Blake2s` over every child's circuit hash and key | `blake2s` | `wk.key` |

**The output digest** is `Blake2s` of 63 words: `key ‖ a ‖ b ‖ start ‖ end ‖ acc ‖ count ‖ amount
(3 words) ‖ maxHeight ‖ Merkle root (8) ‖ shaEnd (8) ‖ shaStart (8)`, where `shaEnd`/`shaStart` are
the Blake2s digests of the end and start sets' SHA-256 states (82 limbs each; zero words for the
start of a chain from genesis). The verifier finishes those natively to Core's `hash_serialized`
(SHA-256 is not in the glue language: no gadget, and the Lean spec's `finish` is two more
compressions over public bytes). The Merkle root is the end set's (D-050), for membership proofs.

## What stays native

`verify-seal` (`chain_seal.verify`) still does, on public data:

1. the header chain root (`store.verifyChain`), as every verifier;
2. each epoch head opened as `verify-chain` does (`ER.openHead`): the children's identities from the
   pinned tree VKs into the root's key, the block-hash roots' inclusion paths against the chain's `T`;
   the joins replayed natively for the join's key and `acc` (`EJ.replay`);
3. the set keys from the pinned set VK and each pass's segment count (`ST.expected`);
4. the facts from the public final states: `SS.finish` for `hash_serialized`, the digests the join must
   open to, `shaDigest`;
5. Core's assumeUTXO anchor for the chain's start set;
6. the one proof against the pinned seal identity with the digest of 1–4 (`expected`, the same
   function the prover checks its circuit against).

So after the seal, the native part is hashing of public data plus one STARK verification; the
arithmetic of the statement (balance, links, finish, ranges) is in-circuit. The header root and the
`T` paths are the next fold (below).

## Files and commands

- `chainproof prove-seal <vk> <file.sbchain> <out-dir> [--unpinned] <epoch>...`: reads
  `<out>/chain-<to>.bin` (the last join and the heads), `<out>/joinvk.bin`, each epoch's tree VK and
  passes (`<dir>/pass-<to>`, `<dir>/pass-<from−1>`, each verified under its epoch's challenge first),
  builds the seal, checks it is satisfied with the native output, proves it at its natural size on the
  CPU, and writes `<out>/seal-<to>.bin` and `<out>/sealvk.bin`. The children's verifier
  configurations come from their proofs' requests (`sharedOf`): a child of another shape changes the
  seal's circuit, which the pinned seal VK rejects.
- `chainproof verify-seal <vk> <file.sbchain> <out-dir> [--min-work …] [--unpinned] <epoch>...`.
- `chainproof setup-seal-vk <out-dir> <chain-<to>.bin> <joinvk> <pass-dir> [--paths D <header-vk>]`
  (`--paths`: the SEAL-T VK, the header root's configuration from the header VK's node identity): the seal VK remade from
  public inputs (the heads' child counts, the join's and the set tree's configurations from their proofs'
  requests, each accepted only under its pinned VK), no proof made; says whether it is the pinned one.
  Mainnet: equals `vk/epoch/seal-935001-972500.vk` (8.9 s, 6.3 GB).
- **The seal file** (`SBSEAL01`): the heads (as the chain file), the set VK the passes were proved
  under (accepted only when pinned), per set child its segment count, count bytes, final state and
  Merkle root, the seal proof.
- **The seal VK** (`SBSEALVK`): the configuration, `ms`, `gen`, the trace log, the identity.
- Exported programs: `airs/chain_seal_1_2_3_genesis.json` (the test chain: epochs 0..3, 4..8, 9..15)
  and `airs/chain_seal_16_16.json` (mainnet 935,001–945,000 and 945,001–972,500). Another chain shape
  needs an export (`lake env lean --run Export.lean chain_seal <m,m,…> [genesis]`) and a `build.zig`
  entry.

## Measured

| Seal | Variables | Trace | Prove (CPU) | Peak RSS | File |
|---|---|---|---|---|---|
| test chain 0..15 (3 epochs, 5 set children; M4 Pro, 2026-11-04) | 69,078,170 | 2^24 | 214 s | 14.4 GB | 583,149 bytes |
| test chain 0..15, SEAL-T `--paths 32` (RunPod cpu5m, 32 vCPU, 256 GB, Linux x86-64; 2026-11-09) | 81,815,337 | 2^25 | 47.1 s | 64.4 GB (sampled `ps` RSS) | 610,117 bytes |

The program for the test chain is 42,375 ops (24,000 Blake2s G gates: 300 blocks, mostly the two
331-limb state digests per set child); mainnet's is 37,228 ops.

## Soundness

All on standard axioms (`propext`, `Classical.choice`, `Quot.sound`), no `sorry`:

- **Per gadget** (`Circuit/ChainSealSound.lean`, 27 theorems): the children's digests and hooks, `rest`,
  `acc`, the constants, the challenge expansion, bytes and the count, packing, the one-hot and mask, the
  counter, `compressFinal_sound` (RFC 7693 `F`), the program's key and output digest, and the checks.
- **A set child as a pass** (`Circuit/ChainSealSet.lean`): the seal's registers read as the segment
  system's public inputs, `pbOf` (the start vector) and `pfOf` (the final vector). `setOpen_summ`: the
  child's 48 limbs are `summ2 pb pf R`; `setOpen_begin`: `pb` encodes `begin 1 count` (`EncIn`), the
  count from its 4 bytes below `2^30`; `setOpen_finish`: for any final state `pf` encodes, the in-circuit
  compression is Blake2s's `hashBlocks` of its Blake2s state; `setOpen_i`, `setOpen_cntW`,
  `setOpen_maxhW`, `setOpen_amtW`, `setOpen_shaDg`, `setOpen_mroot`: the end facts' words.
- **The set tree with a named collision** (`SetPass/PassChainW.lean`): `set_root_sound` concludes
  `… ∨ Collision`, which is vacuous (`RecCR.collision_true`: 9-word messages outnumber digests);
  `set_root_soundW` restates it as `RecCR` does the block trees: the segment tree is computed from the
  witnesses (`segOf`) and the conclusion is `… ∨ Collides (setPairs …)`.
- **The seal, composed: `seal_soundW`** (`Circuit/ChainSealCompose.lean`). Hypotheses: the chain's
  `TrustEW`, the set trees' `TrustW`, the seal's `TC` (a proof accepted under `sealH` with output `d`
  runs `chainSeal ms gen` with the witness `sealW d`), the verifier's own checks on its chain of epoch
  openings `c` (as `chain_verifyW` takes them), and `Acc sealH (H (sealMsg …))`, the message the
  verifier recomputes. Conclusion: `c` is valid; per epoch `EpochOk` (the table above, as statements
  about records: the passes fold from `begin 1 count` under the fractions of the epoch's challenge,
  `SE.sums = s + SB.sums`, the finishes are `fin` and `prev`, the ranges); `EndOk` (the end facts in `W`
  are the last end set's); or two of `sealPairs` collide.

What the theorem does not cover: the header root and `T` (native, SEAL-T); `hash_serialized` (the
verifier finishes the SHA-256 state whose digest `EndOk` names); that the pinned seal VK is
`chainSeal ms gen` (remade by `setup-seal-vk`, not proven); that Zig's `expected` is Lean's `sealMsg` (tested).

## The header chain in-circuit (SEAL-T, D-052)

Status 2026-11-06: program, prover, verifier and gadget soundness built. The circuit is satisfied with
the native view's output (`prove-seal --check`: no proof, build and check only) on the test chain
(81,815,337 variables, 6.3 GB peak) and on mainnet 935,001–972,500 (69,531,575 variables, 5.1 GB; the
D-051 seal has 56,430,762). **Proved on mainnet 2026-11-06** on the Mac (M4 Pro): 935,001–972,500 with
`--paths 32`, 69,531,575 variables, trace 2^24, 130.6 s to prove (141 s wall), 14.3 GB peak RSS, 631,231
bytes, the same coin-set facts as the D-051 seal. `verify-seal` accepts it in 0.2 s with every VK pinned
(`vk/epoch/sealt-935001-972500.vk`, sha256 `11b274a112525942…`), with no native header-chain verification
(only `store.rootExpect`: the plan and the root's key). `setup-seal-vk … --paths 32 <header-vk>` remakes
that VK from public inputs byte for byte. Rejected tampers (checksum recomputed): a bit flipped at body
offsets 200 and 5,000 (`WrongDigest`), 300,000 and 600,000 (`CircuitProofRejected`); the D-051 VK with the
SEAL-T file and the reverse (`WrongSealKind`). The test chain's SEAL-T proof (2026-11-09, on a RunPod CPU
pod: 81,815,337 variables, trace 2^25, 47.1 s, 64.4 GB sampled RSS; a 64 GB pod was killed at 62 GB)
verifies (`--unpinned`; with pinned VKs only it is rejected, `VkNotPinned`), and three resealed tampers
are rejected as for the D-051 seal (a proof byte `CircuitProofRejected`, the end amount and the end
Merkle root `WrongDigest`). The binary was cross-compiled on the Mac (`zig build install
-Dtarget=x86_64-linux-gnu.2.35 -Dcpu=x86_64_v3 -Doptimize=ReleaseFast --prefix <dir>`). The D-051 seal
above is unchanged and still pinned.

`chainSealT ms gen D` (`Circuit/ChainSealT.lean`) is `chainSeal ms gen` plus:

| Part | Gadget | Replaces (native, before) |
|---|---|---|
| the header chain root proof as one more child (hook `S + 1`), its 124 public inputs opened | `hdrChild` | `store.verifyChain` (`node.verifyRoot`) |
| the genesis input state: 50 equalities on those public inputs | `genesisOps` (`HeaderTree.genesisChecks`) | `genesisChecksOk` |
| `T` from public inputs 108–123 | `packN` | `node.treeWords` |
| per epoch child: its block-hash root (16 limbs of `rest`'s preimage) reaches `T` by an MMR path of `D` steps (guessed siblings and side bits, a guessed length masking the steps) | `pathOps`, `pathStep` | `ER.openHead`'s `HT.verifyInclusion` |
| the genesis block hash reaches `T` the same way | `pathOps` | `HT.verifyLeftmost` |
| the tip, its height and the chainwork (5 words) in the output; per path its side bits (2 words) and length | `packN`, `bitsWord`, `m2u` | the native summary's `work`, `tip` |

The verifier rebuilds the message with each path's sides and length from the position and the header
count (`chain_seal.pathPubs`: `HT.inclusionSides`, `HT.leftmostDepth`, arithmetic only); that binds the
paths to the positions. Its remaining native work: the header chain's plan and the root's key
(`store.rootExpect`), the epoch children's positions and keys, the sets' facts, the minimum-work check on
the seal's chainwork, `hash_serialized`, the anchor, one STARK verification.

`D = 32` covers every chain below 2^31 headers (D-052). Exported: `airs/chain_seal_t32_16_16.json`
(276,024 ops, 107,200 Blake2s G gates) and `airs/chain_seal_t32_1_2_3_genesis.json` (94,289 ops).
Commands: `prove-seal … --paths 32 …`; `verify-seal` reads the kind from the seal VK (`SBSEALVT`) and the
file (`SBSEAL02`, carrying the header facts).

Soundness (`Circuit/ChainSealTSound.lean`, standard axioms): `pathStep_sound` (a step is the MMR spec's
`Step.up` when active), `pathOps_sound` (a path of length `L ≤ D` computes `Spec.Mmr.pathRoot` over its
first `L` steps), `bitsWord_sound`, `packN_sound`, `hdrChild_digest`, `genesisOps_sound`; for the program
`sealT_genesis`, `sealT_T`, `sealT_gpath`, `sealT_cpath` (genesis's hash and every child's root reach `T`),
`sealT_key`, `sealT_digest`.

Composed (SEAL-T-LEAN, 2026-11-07, standard axioms): `sealT_soundW` (`Circuit/ChainSealTCompose.lean`).
A seal proof accepted under the pinned identity with the digest the verifier recomputes (`sealMsgT`: the
key over the join's, the set trees' and the header tree's identities, the D-051 fields, the tip, the
height `nH − 1`, the chainwork, every path's sides and length from the positions) gives everything
`seal_soundW` gives, plus a valid header chain of `nH` headers from genesis whose tip and chainwork words
are the message's, whose block 0 is Bitcoin's genesis block, and in which every epoch child's
block-hash root (the words of its limbs in `rest`'s preimage) is `BlockTree.rootFrom` of the chain's
block hashes at its position; or a named Blake2s collision (`sealPairsT`) or node-hash collision
(`tPairs`). Pieces: `Spec/MmrSub.lean` (`mmr_subC`: an aligned block of `2^k` leaves is a node of the
canonical MMR and a path to it pins its root; `mmr_sides_eq`: the sides depend on the leaf count only),
`Circuit/ChainSealTPaths.lean` (`sealT_headerC`), and `seal_core` (`ChainSealCompose.lean`: the D-051
proof's body, shared by `seal_soundW` and `sealT_soundW`). Hypotheses beyond D-051's: the header tree's
`TrustWH` (`htree_soundWS`: `TrustW` whose leaf guarantee names the leaf's log size, which `leaf_valid_S`
proves as `leaf_valid_T` does), the seal circuit trust `TC` for `chainSealT`, and `PathNative` (the
verifier's native checks: aligned child positions within the chain, dropped sides `false`, paths of at
most `D` steps, `nH ≤ 2^31`; and the header plan: the root key is `planTree logs`'s, `logs` aligned).
The header tree's MMR shape was a trusted hypothesis (`MmrT`) until 2026-11-09; it is now proven
(`Circuit/HeaderShape.lean`): the recursion carries its shape (`PubValidS`), and over an aligned plan the
recursion's tree is the canonical MMR (`planTree_fill`, via `Spec.Mmr.fold_eq_mmr`).

## The root proof for the Cairo verifier (SEAL-ROOT, D-063)

Status 2026-12-01: built, proved on mainnet, accepted by upstream's Cairo verifier, root VK pinned. GitHub
issue #2.

**Why.** The seal is proved on the internal recursion profile (`Blake2sM31MerkleChannel`, serialized
for an in-circuit verifier). Upstream's Cairo circuit verifier (`stwo_circuit_verifier`,
`stwo_cairo_verifier/crates/circuit_verifier` of `starkware-libs/proving` at `5a7c5ed`, the revision
stwo-zig ports) reads only the **root format**, the one upstream's trees end with. This step is needed
before the seal can be verified in Cairo (backlog STARKNET-PATH).

**What.** One more circuit, `seal_root.zig`: stwo-zig's multiverifier over **one** child, the seal
proof. It verifies the seal in-circuit and outputs `blake2s(seal circuit_hash ‖ seal output digest)`. It is padded
to the component sizes upstream's Cairo verifier hardcodes (`multiverifier_consts.cairo`
`COMPONENT_LOG_SIZES`: eq 20, qm31_ops 23, triple_xor 20, m31_to_u32 21, blake_g_gate 23). It is proved on
the root profile (`Blake2sMerkleChannel`: plain Blake2s Fiat-Shamir and Merkle), and the proof is
converted to the verifier's felt252 stream (stwo-zig `cairo_verifier_proof.prepare`). Upstream's verifier
is used **unmodified**.

**FRI configuration.** At `5a7c5ed`, the Cairo verifier pins `circuit_fri_config()`: 70 queries,
blowup 1, 26 PoW bits, fold step 4, last layer 0 (96 bits; from
`circuit_registry_definitions/production/circuit_fri_config.json`). This is also the seal's own
configuration (`BT.circuitFri`). Issue #2 named blowup 3, 24 queries and 24 PoW bits
(`cairo_verifier_root_fri_params`). No such parameters exist at `5a7c5ed`, and its verifier rejects
any other configuration (`assert!(fri_config == circuit_fri_config())`), so the root uses the pinned one.

**One child, not two.** Upstream's single-leaf root folds its leaf with itself (`reduce_root_single`,
output over both copies). One child gives the output issue #2 asks for, and a smaller circuit. The
multiverifier takes any number of children. The Cairo verifier fixes only the output count (8), not the
number of children.

**What the Cairo verifier checks and returns.** It pins the FRI configuration, the component sizes and
the preprocessed column layout (which follows from the sizes). It does **not** pin a circuit: it
recomputes the circuit hash from the proof's preprocessed root and returns
`blake2s(circuit_hash ‖ output words)`. So a consumer checks the output against pinned identities:

```
cairo_output = blake2s(root circuit_hash ‖ blake2s(seal circuit_hash ‖ D))
```

Here `D` is the seal's output digest, which `verify-seal` recomputes from public data (`sealMsgT`, as
before). The root VK (`SBSROOTV`, `vk/epoch/sealroot-935001-972500.vk`, sha256 `1fac46353830c5b1…`) holds
the seal identity it wraps (the SEAL-T VK's preprocessed root and circuit hash), the root's identity
(preprocessed root, circuit hash `6d9f1653eab20bf0…`), its component log sizes and trace log, and the FRI
configuration. The root's identity depends on the seal's verifier configuration (its preprocessed column
sizes and PCS configuration), not on the seal's identity: the multiverifier guesses the child's
preprocessed root. So the root VK names the seal identity, and the output binds it. `setup-seal-root`
remakes the root VK from the pinned seal VK and the seal proof's configuration, with no proof. It
equals the pinned one byte for byte.

**What stays native for SEAL-T** (issue #2's open question). After SEAL-T, `verify-seal` still does
these natively, all of them hashing or arithmetic on public data:
- the header chain's plan and root key (`store.rootExpect`);
- the epoch children's positions and keys from the pinned tree VKs;
- the joins replayed for the join's key and `acc` (`EJ.replay`);
- the set keys from the pinned set VK and each pass's segment count;
- the sets' facts: `SS.finish` to Core's `hash_serialized`, and the digests the join opens to;
- each path's sides and length from the positions and the header count (`pathPubs`);
- the minimum-work check on the chainwork;
- Core's assumeUTXO anchor;
- the digest `D` itself.

A verifier that sees only the root proof gets `D`'s binding, not these checks. It must redo them from
public data (a Cairo port of `expectedT` and `sealMsgT`, including the SHA-256 finish), or trust whoever
ran `verify-seal`. Folding them into a circuit is open (STARKNET-PATH).

**Files and commands.**
- `chainproof prove-seal-root <sealvk> <seal-<to>.bin> <out-dir> [--unpinned]` accepts the seal proof only
  under its pinned VK (identity, PCS configuration, native verification). It checks the root circuit
  is satisfied, that its output equals the native `blake2s(seal hash ‖ D)` and that its identity equals
  setup's, then proves it. It writes:
  - `root.proof`: the felt stream, the `--arguments-file`;
  - `root_outputs.json`: the root's output digest, upstream's file;
  - `root.json`: the FRI configuration, the component and preprocessed column log sizes, the trace log,
    both identities, `D`, the root output and the expected Cairo output, as u32 words and hex;
  - `rootvk.bin`.
- `chainproof setup-seal-root …`: the root VK only.
- `verify-seal` prints `D` and, for each pinned root VK that names the seal's VK, the Cairo output it
  expects.
- `scripts/verify_seal_root.sh <root.proof> <stwo_cairo_verifier dir> <verify-seal args…>`: runs
  `verify-seal` and `scarb execute` of the unmodified upstream verifier, and accepts only when the
  outputs are equal. The upstream workspace is cloned at `5a7c5ed` under the gitignored
  `data/upstream/proving`. Scarb 2.22.0 builds it; upstream's `.tool-versions` says 2.18.0.

**Measured** (M4 Pro, 24 GB; 2026-12-01):

| Seal | Root: variables | Trace | Prove | Peak memory | `root.proof` | Cairo verifier |
|---|---|---|---|---|---|---|
| mainnet 935,001–972,500, SEAL-T (2^24) | 45,070,148 | 2^23 | 30.6 s | 20.7 GB footprint, 12.4 GB RSS | 1,523,003 bytes (95,917 felts) | accepted, 5,356,684 steps, 1.3 s |
| rehearsal 0–3,999 from genesis, `--unpinned` | 45,070,148 | 2^23 | 57.6 s | 20.7 GB footprint | 1,518,099 bytes | accepted, 5,342,690 steps |

Setup (no proof) fits for the test chain's seals too (2^24, and the old SEAL-T one at 2^25). Tampers:
one felt changed in the output limbs, mid-proof or in the last FRI layer, and each run fails an `ASSERT_EQ`
in the Cairo verifier. A seal that no pinned root VK names (the D-051 seal) is rejected by the script.

**Trust.** See [verification.md](../reference/verification.md) "The seal root". This adds no Lean
theorem: the root is a multiverifier node, and its trust (that a proof accepted under the root's
circuit hash runs the multiverifier over a seal proof of the named identity with output `D`) is stated,
not proven, like the seal's `TC`.

## The fold as first planned (2026-11-04)

The seal still trusts the verifier to check each epoch child's block-hash root against the header
chain's `T` (paths in the heads). Folding it: the header chain root as one more child (its 124
public inputs opened, the genesis checks as 50 constant equalities, `T` and the height read from
them), and per epoch child an MMR inclusion of its root at its aligned position: ~60 conditional
Blake2s compressions per child with sides computed from the bits of the position and the leaf count
(`HTree.sides`), about 2^20 more G gates. The canonical decomposition of `[from, to]` into aligned
subtrees must then be computed in-circuit too (the roots' children are not bound to positions by
`rest`). Planned as SEAL-T.
