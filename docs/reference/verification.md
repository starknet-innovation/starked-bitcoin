# What is proven, what is trusted

Status: current · Updated: 2026-11-04

This is the project's assurance ledger. **Update it in the same commit as
any change to a theorem, an AIR or the trust base.** A claim about what the
system guarantees that doesn't appear here is not a claim the project makes.

> Formal statements are summarized informally here. The Lean theorem is
> authoritative. Have security-relevant claims reviewed before relying on
> them externally.

## Proven in Lean (standard axioms only)

**Headline:** `HeaderChain.header_chain_sound` (`Gadgets/TopSound.lean`). A
satisfying trace proves `SegmentValid` (`Spec/Chain.lean`), the whole
segment's validity under Core's mainnet header rules, from decoded public
inputs to decoded public outputs. The rows below are the per-rule theorems it
is built from.

| Property | Theorem | AIR version |
|---|---|---|
| SHA-256 compression = FIPS 180-4 | `Sha256.compress_sound_air` | sha256_compress v1 |
| Blake2s compression = RFC 7693 `F` (message limbs 16-bit) | `Blake2s.compress_sound_air` | blake2s_compress v1 |
| Header hash = SHA256d(header) | `HeaderChain.chain_sound` | header_chain v1+ |
| prev-hash linkage; first prev-hash and tip hash = public inputs | `chain_sound` | v1+ |
| Proof of work (Core `CheckProofOfWork`, mainnet; target ≤ powLimit) | `chain_sound_v2`, `header_pow` | v2+ |
| Height counter, nBits constant inside a period, period-start time | `state_sound` | v3a+ |
| Difficulty retarget at positive multiples of 2016 (Core `GetNextWorkRequired`, mainnet, including the powLimit cap) | `retarget_sound` | v3b |
| Exact chainwork: per-header `q = GetBlockProof(nBits)`; `W_j = W_{j−1} + q_j`; last `W` public | `work_q`, `work_step`, `work_out` | v5 |
| Minimum block version (Core "bad-version", BIP34/66/65 heights) | `version_sound` | v6 |
| Median time past: ≥ 6 of the 11 window times are below the header's time; the window shifts along the chain and is public at segment ends; equals Core's `GetMedianTimePast` rule given the window form | `mtp_count`, `mtp_window`, `mtp_out`, `mtp_core` (with `mtpOk_iff_count`, `sentinel_sound`) | v4 |
| Aggregation at the public-input level: every header-chain trace yields proven public inputs; a node over two proven children passing `PubLink` yields proven combined inputs; proven inputs with genesis input state give a valid chain from genesis to the decoded tip | `leaf_valid`, `pub_compose`, `chain_from_genesis` (`Gadgets/Aggregate.lean`) | v6, node circuit (D-025) |
| Header tree: a (headers, tree) system with `2^L` rows balancing with the entry `node(L−8, 0, x)` has `x` = limbs of the perfect Blake2s tree root over the segment's block hashes | `tree_root_limbs`, `tree_root_sound` (`Gadgets/HeaderTreeSound.lean`) | header_chain_v7 + blake2s_tree |
| Aggregation with the tree: as above, plus a binary tree over the same headers' block hashes, in height order, whose root's limbs are public inputs 108–123 | `leaf_valid_T`, `pub_compose_T` (given `NodeOut`), `chain_from_genesis_T` (`Gadgets/AggregateTree.lean`) | v7 system, node circuit with `treeNode` |
| Glue circuits: the in-circuit Blake2s gadget computes Blake2s; the node program enforces `PubLink` and `NodeOut` and computes the digests and key; with valid children the node's inputs are valid | `blake2s_sound`, `pubsDigest_sound`, `link_sound`, `treeNode_sound`, `node_sound`, `node_compose`, `node_digest`, `node_key`, `node_child_digests`, `leaf_digest` (`Circuit/*.lean`) | node_glue, leaf_glue |
| Block bytes and fields (M3a.1–2): the byte table holds the block (`r < LEN`, bytes < 256); a satisfied, balanced (bytes, fields) system's block bytes parse (Core's deserializer, all bytes consumed) | `bytes_rows`, `read_byte` (`Block/Bytes.lean`); `toksBlock_parse` (`Spec/BlockTokens.lean`); `fields_sound` (`Block/FieldsSound.lean`) | block_bytes, block_fields |
| Lookups: balance ⇒ every used tuple is in the table (fewer than `P` uses); LogUp formula ⇒ the fractions sum to the claimed sum; toy byte range check | `used_in_table` (`Lookup.lean`), `logup_sum` (`LogUp.lean`), `user_bytes` (`Testing/ByteLookup.lean`) | IR v2 |
| The chain seal's gadgets (`Circuit/ChainSealSound.lean`): a set root child's digest is `pubsDigest(key, limbs)` and its hook outputs its circuit hash; an epoch root's opening digests to Blake2s of `key ‖ fin ‖ prev? ‖ from ‖ to ‖ rest`; `rest` is Blake2s of the opened sum, count, challenge and block-hash roots; each `acc` is Blake2s of the previous one and the next output; the 112 challenge limbs are `γ`, `z` and the coordinates of `α^0 … α^25`; bytes and the count from its bytes (`< 2^30`); limbs and bytes packed into u32 wires; the pending-length one-hot and byte mask; the final Blake2s counter as two words; **one Blake2s compression from a chaining value with the last flag computes RFC 7693 `F`**; the program's parts, key and output digest; the checks: the join's opening is the epochs', consecutive epochs link, a chain from genesis starts from zero words, per epoch the end set finishes to `fin` and the start set to `prev`, the balance limb by limb, the counts and start height in range | `setChild_digest`, `setChild_hook`, `rootOpen_out`, `rootOpen_zeros`, `restOpen_sound`, `accChain_sound`, `consts_sound`, `chal_sound`, `byteOps_sound`, `count_sound`, `packW_sound`, `packEq_sound`, `packBytes_sound`, `oneHot65_sound`, `ltMask_sound`, `mask_sound`, `counter_sound`, `compressFinal_sound`, `seal_parts`, `seal_key`, `seal_digest`, `checks_join`, `checks_links`, `checks_genesis`, `checks_epoch` | chain_seal (2026-11-04) |
| **The chain seal, composed (SEAL-LEAN, 2026-11-05):** a seal proof accepted under the pinned seal identity with the digest the verifier recomputes (`sealMsg`: the key over the join's and the set trees' identities, the range, the start and end set digests, `acc`, the end facts `W`) gives, under the chain's `TrustEW`, the set trees' `TrustW` and the seal's own circuit trust: the verifier's chain of epoch openings is valid (`Chain.Valid`, as `chain_verifyW`); per epoch, `rest` is Blake2s of a preimage `x` (sum, input count, challenge, block-hash roots) and, under the fractions of that challenge (`fracOf x`), the end set's pass and the start set's (when the epoch has one) are proven passes from `begin 1 count` (`PassOk`: records fold to the final state, the segment tree has the pinned shape, its leaves are the segments' Merkle roots); the end set's Blake2s finish is the epoch's `fin`, the start set's its `prev`; `SE.sums = s + SB.sums` (`= s` from genesis); `input count + counts < 2^30`; the start set's highest coin is below the epoch's first block; `W` is the last end set's count, amount, highest height, Merkle root and SHA-256 state digest, and the first start set's digest (zero words from genesis). **Or two of the listed message pairs collide** (`sealPairs`: a concrete Blake2s collision, `RecCR`'s style). The set opening read as the pass's public inputs (`pbOf`, `pfOf`): the 48 limbs are `summ2 pb pf R`, `pb` encodes `begin 1 count`, the in-circuit compression is `hashBlocks` of the final Blake2s state. The set tree with a named collision: `set_root_sound` concludes `… ∨ Collision`, which is vacuous (`RecCR.collision_true`); `set_root_soundW` names the pairs | `seal_soundW` (`Circuit/ChainSealCompose.lean`); `setOpen_summ`, `setOpen_begin`, `setOpen_finish`, `setOpen_i`, `setOpen_cntW`, `setOpen_maxhW`, `setOpen_amtW`, `setOpen_shaDg`, `setOpen_mroot`, `inVec_words`, `outVec_words` (`Circuit/ChainSealSet.lean`); `stree_soundW`, `pass_chainW`, `set_root_soundW` (`SetPass/PassChainW.lean`) | chain_seal (2026-11-05) |
| The SEAL-T gadgets (`Circuit/ChainSealTSound.lean`, 2026-11-06; D-052): an MMR path step with boolean side and active bits is `Spec.Mmr.Step.up` when active; a path of `D ≤ 60` steps and length `L ≤ D` computes `Spec.Mmr.pathRoot` of its leaf over its first `L` steps; side bits packed into words; the header root child's digest is `Blake2s(key ‖ public inputs)`; the genesis checks hold on its public inputs; in `chainSealT`, `T` is its limbs 108–123 and the genesis hash and every epoch child's block-hash root reach `T`; the key and the output digest. Not composed into `seal_soundW` yet (SEAL-T-LEAN) | `pathStep_sound`, `pathSteps_sound`, `foldSteps_prefix`, `pathOps_sound`, `bitsWord_sound`, `packN_sound`, `hdrChild_digest`, `genesisOps_sound`, `sealT_parts`, `sealT_genesis`, `sealT_T`, `sealT_ends`, `sealT_gpath`, `sealT_cpath`, `sealT_key`, `sealT_digest` | chain_seal_t32 (mainnet proved 2026-11-06) |
| **SEAL-T, composed (SEAL-T-LEAN, 2026-11-07):** a SEAL-T seal proof accepted under the pinned identity with the digest the verifier recomputes (`sealMsgT`) gives `seal_soundW`'s conclusion and a valid header chain of `nH` headers from genesis (`SegmentValid` from the genesis input state) whose tip and chainwork words are the message's, whose block 0 hashes to Bitcoin's genesis hash, and in which each epoch child's block-hash root (its limbs in `rest`'s preimage `x`) is the perfect tree's root over the chain's block hashes at the child's position; or a named Blake2s collision (`sealPairsT`) or node-hash collision (`tPairs`). An aligned block of `2^k` leaves is a node of the canonical MMR, and a path from it pins its root (`mmr_subC`); the MMR's sides depend on the leaf count only (`mmr_sides_eq`). Hypotheses beyond SEAL-LEAN's: the header tree's `TrustWH` (leaf guarantee with the leaf's log size, `leaf_valid_S`); `TC` for `chainSealT`; `PathNative` (verifier-native position checks and the header plan: root key = `planTree logs`'s, `logs` aligned). The header tree's MMR shape (`MmrT`, trusted until 2026-11-09) is proven: `htree_soundWS`, `planTree_fill`, `PubValidS.toM` (`Circuit/HeaderShape.lean`) | `sealT_soundW` (`Circuit/ChainSealTCompose.lean`); `planTree_fill`, `htree_soundWS`, `leaf_valid_S`, `chain_from_genesis_M` (`Circuit/HeaderShape.lean`); `sealT_headerC`, `pathOk_steps`, `tState_eq`, `rootFrom_bal` (`Circuit/ChainSealTPaths.lean`); `seal_core` (`Circuit/ChainSealCompose.lean`); `sub_inclusionC`, `mmr_sub`, `mmr_subC`, `mmr_sides_eq` (`Spec/MmrSub.lean`) | chain_seal_t32 (2026-11-07) |

## Coverage audit against Bitcoin Core (2026-10-07)

Bitcoin Core `master`, fetched 2026-10-07:
- `CheckBlockHeader` (`validation.cpp`) checks `CheckProofOfWork` →
  covered (`powOk`; `DeriveTarget` rejects negative, zero, overflow and
  `> powLimit`).
- `ContextualCheckBlockHeader` checks, in order:
  - `bad-diffbits` (`GetNextWorkRequired`, `pow.cpp`): mainnet has
    `fPowAllowMinDifficultyBlocks = false` and `enforce_BIP94 = false` →
    covered (continuity plus `nextWork`);
  - `time-too-old` (MTP) → covered;
  - `time-timewarp-attack` (BIP94) → testnet4/regtest only, not mainnet;
  - `time-too-new` → out of scope (wall-clock time);
  - `bad-version` → covered (v6).
- `AcceptBlockHeader` adds only `duplicate-invalid`, `prev-blk-not-found`
  and `bad-prevblk` (chain structure, covered by linkage plus validity of
  every earlier header in the chain), and `too-little-chainwork` (anti-DoS,
  not validity).
- `GetBlockProof` / `GetBitsProof` (`chain.cpp`): `(~T / (T+1)) + 1`, or 0 for
  a negative, overflowing or zero target → matches `blockProof`.

Result: `SegmentValid` covers every mainnet header-validity rule except
`time-too-new`.

## Block rules against `ConnectBlock`: what is not enforced (2026-11-19)

The header audit above lists what is covered. This table lists Core's block-connection checks
(`validation.cpp` `ConnectBlock`, `consensus/tx_verify.cpp`) with the ones the block proof does **not**
enforce marked. Keep it current: a rule missing here was claimed as proven in public once (log,
session 39).

| Core check (reject reason) | Block proof |
|---|---|
| `CheckBlock`, `ContextualCheckBlock` (Merkle root and mutation, sizes, `CheckTransaction`, finality, BIP34, witness commitment, weight) | enforced (`Spec/Block.lean`, `block_sound`) |
| Legacy sigops × 4 ≤ 80,000 (`bad-blk-sigops`, `CheckBlock`) | enforced |
| **Full sigop cost** with P2SH and witness sigops (`bad-blk-sigops`, `ConnectBlock`) | **enforced by the AIRs on branch `connect-rules` and proven** (`Block.block_sigop_cost`; per epoch `Block.epoch_systems_coreS`: every block's cost, on the scripts of the coins it spends, is at most 80,000); tested against the Core-fuzzed reference; not in the published proofs. Hypotheses and limits (the flags are on at every height; initial coins are serialized outputs): [connect-rules.md](../design/connect-rules.md), step 3 |
| BIP68 sequence locks, height-based (`bad-txns-nonfinal`, `SequenceLocks`) | enforced by the AIRs since CONNECT-RULES step 2 (`Block.in_lock`, `epoch_systems_coreL`); **not** by the proofs of 935,001–972,500, made with the earlier AIRs. In Lean the CSV bit is a hypothesis of `epoch_systems_coreL` (below) |
| **BIP68 sequence locks, time-based** | **enforced by the AIRs on branch `connect-rules` and proven** (D-058, resolution R5). Every coin carries the median time past of the block before its creating block (4 bytes after its `serTxOut`, inside the coin tuple's fingerprint, in the undo record and in the set file). A block checks each enforced time lock against its undo record's time (`Block.in_time_lock`); the epoch's coin balance makes that time the creating block's (`Block.epoch_systems_coreS`: `c.mtp = B′.mtp`). Not in the published proofs; with these AIRs only single blocks have been proved (three real time-locked blocks, 2026-11-23). Limits: an initial set's coins have the times their set file gives (Core's `hash_serialized` does not cover them), so a proof starting from a snapshot takes them as input; a coin created at heights 0–10 has time 0 (a block's previous median time past is proven from height 11, D-060); the composed result is `sealT_soundCore` (REC-CORE). [connect-rules.md](../design/connect-rules.md) "Step 4", D-059 |
| Inputs exist and are unspent (`bad-txns-inputs-missingorspent`) | enforced over an epoch ([utxo.md](../design/utxo.md) rules 1, 2) |
| Coinbase maturity (`bad-txns-premature-spend-of-coinbase`) | enforced (rule 3) |
| Inputs ≥ outputs, accumulated fees in range (`bad-txns-in-belowout`, `bad-txns-accumulated-fee-outofrange`) | enforced (rule 4) |
| Input values in range (`bad-txns-inputvalues-outofrange`) | enforced: a transaction's claimed inputs sum to at most `MAX_MONEY` (`tx_claims_ok`, `Spec.Coins.connectTx`), and each is a created output's value, in `[0, MAX_MONEY]` (`created_real`). Read in the code 2026-11-19 |
| Coinbase ≤ subsidy + fees (`bad-cb-amount`) | enforced (rule 4) |
| BIP30 (`bad-txns-BIP30`) | the two historical overwrites are modelled (rule 6); heights from 935,001 are past BIP34 |
| **Scripts and signatures** (`CheckInputScripts`) | **not enforced** (Core skips them too under assumevalid) |

**The CSV bit in Lean.** `epoch_systems_coreL` and the finality rule (`final_ok`) take `pub 5 =
[419,328 ≤ height]` as a hypothesis. The block leaf circuit pins it from the height (`ctx_sound`), but
the leaf's guarantee carried by the recursion (`LeafOut`, `BlockAt`) does not name it, so the composed
statement does not discharge it. Not a gap in the circuits; a gap in what Lean composes.
**Closed 2026-11-23** on branch `connect-rules` (`Circuit/RecCtx.lean`): `RecCR.forest_epochCW` delivers
every block hypothesis of `epoch_systems_coreS`, the CSV bit included, when the leaves guarantee
`LeafAt BlockPubOkC` (the block system and the height-derived context). That is the leaf statement to
trust from then on; `ctxOk_of_ctx` proves the context part from the leaf's context program.

Also outside the proof: everything before the starting coin set (Core's snapshot after 935,000), except
the headers, which are proven from genesis.

### Seal-to-epoch composition

`Circuit.ChainSeal.seal_soundCore` and `sealT_soundCore` (`Circuit/RecCore.lean`) use
`EpochChain.root_connectRulesFor` (`Circuit/RecCtx.lean`) to tie the epoch rule witnesses and the
set pass to the same opened range, input count, partial sum and challenge. The SEAL-T theorem
also concludes `MtpFromHeaders` of the same block public inputs. The proof uses
`treeK_soundCountW` for the pinned child sizes and `child_mtp_onChain` to open the corresponding
authenticated header subtree. The theorem names collisions for the compared messages, paths and
child roots. Its additional hypotheses are `CorePathLayout` (the native paths give the start
heights and sizes of the pinned child trees), SHA256d second-preimage resistance for the proven
header chain, and the block theorem's height bound. The existing `EpochCoreRules` coin and
challenge hypotheses still govern the UTXO transition. These are statements for the context-aware
circuits on `connect-rules`; the published mainnet seal predates them.

## Not yet constrained (header chain)

- Wall-clock time: `time ≤ now + 2h` is out of scope by design.
- Version-bit signalling (BIP9) does not affect header validity. (The
  minimum-version rule does, and is enforced; see the table above.)
- Testnet and regtest rules: the specs are mainnet only.

**Aggregation soundness (spec level):** `segment_compose` (`Spec/Compose.lean`).
Two valid segments, the second starting where the first ends (`Link`), form
one valid segment. By induction, any number of linked segments from genesis
form a valid chain.

**Independent check:** Z3 witness-uniqueness on four gadget windows (MTP flag,
height decomposition, retarget clamp, PoW one-hot). See the
[Z3 report](../reports/2026-10-07-z3-uniqueness.md).

## Trusted, not proven

| Assumption | Mitigation |
|---|---|
| Stwo protocol soundness (circle FRI, Fiat–Shamir, Blake2s channel) | Upstream; out of scope. **Stated as a named hypothesis since 2026-10-11** (`StarkSound`, `Circuit/EndToEnd.lean`, row form: an OODS composition identity for the circuit's terms gives columns on which every term vanishes at every row); everything between it and `leaf_valid_T` is proven (`plain_leaf_valid`). |
| stwo-zig implements Stwo correctly | Upstream tests. We pin the preprocessed root ourselves (stwo-zig#225). |
| The Zig interpreter matches Lean `Expr.eval` | Differential test against `probe_oracle` (`src/air/interp.zig`). Since 2026-10-10 every exported AIR also re-serializes byte-identically after parsing, so the digest the verifiers mix is SHA-256 of Lean's exact text (`ir.zig` test). |
| The JSON exporter is a faithful printer | **Mostly proven (2026-10-07):** the node array it prints is `Air.toDag`, and `dag_correct` (`Dag.lean`) proves that it evaluates, in any commutative ring, to each constraint (`Expr.evalR`; `eval_eq_evalR` links this to `Expr.eval`). What remains trusted is the 7-case `nodeJson` string printer and the Zig JSON parser. Drift check in [status.md](../project/status.md). |
| Committed `airs/*.json` equals the current Lean definitions | Drift check (regenerate and `cmp`) |
| The specs in `Spec/*.lean` match Bitcoin Core | `#guard`s on real mainnet values, and Zig tests on mainnet headers. Not proven against Core's C++. **Differentially fuzzed against Core's own code (2026-10-10, `tools/specfuzz`, Core c067aa71):** `SetCompact` (validity and value), `GetCompact`, `CalculateNextWorkRequired` (mainnet domain: previous target ≤ powLimit), `GetBlockProof`, `CheckProofOfWorkImpl` (incl. hashes at target ± 2), `GetMedianTimePast`: 600,000 cases, 0 mismatches. Outside the mainnet domain the retarget diverges only where Core's 256-bit arithmetic wraps (checked case by case); the chain never reaches it, since the previous nBits passed `powOk`. Mainnet constants checked against `chainparams.cpp`. **Block spec too (2026-10-10, `core_block_cases.cpp`):** `CScript::GetSigOpCount(false)`, `ComputeMerkleRoot` with the mutation flag, `CheckTransaction` on Core-serialized transactions (every reason except vin-empty and oversize occurs) and txid/wtxid: 100,000 cases, 0 mismatches (with 150,000 more header cases). **Connect rules (2026-11-19, `core_connect_cases.cpp`):** `GetSigOpCount(true)`, `GetTransactionSigOpCost` through a `CCoinsViewCache` (legacy, P2SH and witness parts, with and without the script flags), `CalculateSequenceLocks` and `EvaluateSequenceLocks` over a `CBlockIndex` chain: 60,000 cases, 0 mismatches; the fuzzer itself is mutation-tested (`mutate_connect.sh`). Not fuzzed against Core: the version rule, `CheckBlock`/`ContextualCheckBlock` as wholes (they need `ChainstateManager`/`validation.cpp`). |
| Lean kernel, Mathlib, toolchain | Pinned versions |
| LogUp soundness: fractions summing to zero for random `(z, α)` ⇒ the relations balance (Schwartz–Zippel over QM31) | **Proven (2026-10-10, `LogUpSZ.lean`):** outside a set of at most `(N²·L + 2N)·|K|` challenge pairs (`N` distinct tuples, length `< L`), denominators are nonzero and a zero sum gives `BalancedExt` (`logup_sz`, `balancedExt_of_poly`), for relations of one arity and ids below `P`. With `N ≤ 2^26`, `L ≤ 32` over QM31 (`|K| ≈ 2^124`) that is below `2^-66` per proof. Still trusted: that the committed batch fractions are the entries' fractions (Stwo's encoding; tested) and that Fiat–Shamir gives `(α, z)` as if uniform (random-oracle model). The arity and id side conditions are discharged by `decide` for the header-tree, block-fields and block-hash systems (`LogUpSZSystems.lean`); public entries must have their relation's arity (one entry, checked by the verifier's construction). |
| Our LogUp code (`component.zig`, `system.zig`, the plain verifier's LogUp) implements the formula of `logup_sum` | Tested: honest system proofs verify natively and in-circuit; out-of-range values, forged sums and tampered samples are rejected. **In-circuit side proven (2026-10-11):** the plain verifier's LogUp terms are `logup_sum`'s batch constraints at the OODS point (`partTerms_eq`, `row_batch`, `comp_frac_sum` in `Circuit/EndToEnd.lean`). The prover side (`component.zig`, `system.zig`) is not proven; a wrong prover only produces proofs that fail to verify. |
| **(M2)** Our plain in-circuit verifier path (`src/recursion/plain_verifier.zig`, D-024) correctly verifies our proofs | New code with no Rust parity oracle. Built from stwo-zig's audited-by-parity pieces; tested to accept honest proofs. **REC-FUZZ (2026-10-10, `src/recursion/fuzz.zig`):** every guessed proof value (roots, OODS samples, claimed sums, decommitted values, auth paths, FRI commitments, coefficients and witnesses, PoW nonce; M31 wrappers also out of range) and every statement input is mutated one at a time on a header-chain and a LogUp-system proof, and each mutation must be rejected by the circuit: exhaustively, 95,992 + 2,009 mutations, all rejected; plus 4,012 on a production-shape header-tree segment through the leaf circuit. **VL-ORACLE (2026-10-12, `zig build oracle`):** the native verifier as oracle on native-proof mutations — every one of the 46,068 sites of a production-shape header-tree segment proof (42,836 mutations checked by both verifiers, through the leaf circuit, 3,232 Merkle/FRI witnesses natively) and all 280 of a LogUp system proof: 0 disagreements. Still to do: review. **End to end (2026-10-11, VL-E2E):** `plain_sound` / `plain_leaf_valid` (`Circuit/EndToEnd.lean`, standard axioms): the Lean-generated composition and balance programs holding ⇒ under `StarkSound` and `SZGood` ⇒ `sys.SatisfiedExt` ⇒ `PubValidT`. Since VL-POW and VL-OODS (2026-10-11) the proof-of-work check (`powCheck_sound`) and the shifted OODS points (`shift_sound`) are Lean-generated too. Still trusted for it: the Zig wiring facts listed in [verifier-formalization.md](../design/verifier-formalization.md#done-2026-10-11-the-end-to-end-theorem-vl-e2e) and the `sv.*` code (VL-FRI). |
| **(M2, planned)** The recursive verifier circuit: stwo-zig's port of StarkWare's circuit recursion (PR #204) correctly implements Stwo verification in-circuit | Not formally verified anywhere, as of 2026-10-07; stwo-zig's Lean work is RISC-V-only. Byte-parity tests against StarkWare's Rust; audit; independent native check of the final root. The composition (`REC-COMPOSE`) and our in-circuit statement (`REC-STMT-EQ`) are to be proven in Lean. |
| **(M2, mostly proven 2026-10-08)** The node and leaf glue (`PubLink`, `combine`, the tree root, digests, key) | **Proven** from the gate semantics: `node_sound`, `node_compose`, `node_*digest*`, `node_key`, `leaf_digest` ([glue-circuits.md](../design/glue-circuits.md)). Still trusted: gate semantics (`Op.holds` = what the circuit AIR enforces), constant finalization, the replay (`glue.zig`, parity-tested against the previous builders), word- vs byte-level Blake2s (`#guard`s at 64/128/528 bytes), and the verifier hooks. |
| **(HC-HASHTREE)** The fold shape: the prover (`store.Prover`, `HT.pushPeak`/`bagPeaks`) and the verifier's expected key (`store.verifyChain`, `expectedRoot`) fold the segment plan the same way, and the plan is aligned (`HT.validPlan`), so the tree is the canonical MMR | Shared code; tested (aligned segment folds equal `mmrRoot` for several cuts and after extension). Lean's `PubValidT` leaves the shape existential. **Proven in Lean (2026-10-10, `Spec/Mmr.lean`):** for the canonical MMR, a verified path at height `h` gives `leaves[h]` unless Blake2s collides (`mmr_inclusion`); Zig's `inclusionSides` matches Lean's on all `n ≤ 64`; and folding an aligned plan with the push-and-merge stack gives `mmr` (`fold_eq_mmr`). Still trusted: that the Zig fold and key computation are this model, and that the key binds the shape (Blake2s). SEAL-T-LEAN (2026-11-07) stated this as the hypothesis `MmrT` of `sealT_soundW`. **Discharged 2026-11-09** (`Circuit/HeaderShape.lean`): the key's binding is now a named collision (`htree_soundWS` carries the shape, `PubValidS`), and the aligned plan's tree is the canonical MMR (`planTree_fill`). Left native: that `node.expectedRoot`/`HT.mmrFold` compute `planTree logs`'s key over the checked plan (`PathNative.plan`, `PathNative.align`). |
| **Root verifier obligation:** the root proof's preprocessed root is the node circuit's and its request (PCS config, preprocessed columns) is the pinned one; its output digest equals `Blake2s(K ‖ P)` with `K` recomputed from the tree shape and the known leaf/node circuit hashes, and `P`'s input state is genesis (prev-hash 0, height 0, sentinel window, work 0) | Checked by the outer verifier (`node.verifyRoot`, `store.verifyChain`). **Since 2026-10-10:** the request is pinned (`ConfigNotPinned` otherwise; review finding 2); the genesis-state checks are the Lean-exported `airs/genesis_checks.json`, proven to give `chain_from_genesis_T`'s hypotheses (`chain_from_genesis_checked`); leaf 0 of `T` must be Bitcoin's genesis hash (leftmost path). The verifier must still compare the chainwork with a trusted minimum. |
| **Epoch-layer VKs (2026-10-26):** the tree, epoch-root and join VKs name the honest circuits | The epoch verifiers (`verify-chain`, `verify-epoch-wide`, `-root`, `-tree`) accept only the VKs pinned in `vk/epoch/` and built into the binary (`readPinnedVk`; `--unpinned` for tests, said in the output). Before, they read the VKs from the prover's directory, so a prover could name a circuit that checks nothing (D-047). Each pinned VK is remade byte for byte from public inputs (the epoch's forest, one block proof per size key, the circuit programs in the binary) by `chainproof setup-vks`; the Lean theorems take these identities as hypotheses (`TrustK`, `TrustEW`). Still trusted: that `setup-vks`'s identity computation is the verifier's (shared code). **Set-pass VK (2026-11-02):** `verify-set`, `verify-member` and `verify-chain --set-proofs` accept only `vk/epoch/set-l22.vk` (max component log 22, leaf trace log 23), the VK `prove-set` wrote byte for byte for the three real passes (sets after 935,000, 945,000 and 972,500; sha256 `84402820f87d0683…`). Not yet remade from public inputs (backlog SET-VK-SETUP), so what is pinned is the circuits those runs used, not an independent recomputation. The block VK (`blockvk.bin`) is still read from the prover's directory (backlog BLOCK-VK). |
| **The chain seal (2026-11-04):** `verify-seal` accepts only `vk/epoch/seal-935001-972500.vk`, the identity `prove-seal` computed over the pinned join's and set tree's shapes (sha256 `d7340b8a7f0dd954…`); the set VK carried in the seal file must be the pinned one. Trusted: that the seal's identity over these children is the honest circuit: `setup-seal-vk` remakes it from the program and the pinned children's configurations alone and it equals the pinned VK (2026-11-06; the same `setupVk` code as `prove-seal`, as `setup-vks` for the other layers), stated in `seal_soundW` as the hypothesis `TC` (a proof accepted under `sealH` with output `d` runs `chainSeal ms gen` with the witness `sealW d` and its hook gates); the children's trust records (`TrustEW`, `TrustW`); that `chain_seal.expected` (Zig) computes Lean's `sealMsg` (tested by every `verify-seal`, not proven). The composition is proven (SEAL-LEAN, `seal_soundW`, 2026-11-05). What stays native in `verify-seal`: the header chain root, the block-hash paths against `T`, the keys from the pinned identities, `hash_serialized` from the public final states, the assumeUTXO anchor ([chain-seal.md](../design/chain-seal.md)). **SEAL-T (2026-11-06, D-052 accepted 2026-11-09):** `vk/epoch/sealt-935001-972500.vk` (sha256 `11b274a112525942…`) is also pinned, remade byte for byte by `setup-seal-vk --paths 32` from the pinned children and the header VK's node identity; under it the header root, the genesis checks and the block-hash paths are in-circuit, and `verify-seal` keeps natively only the header chain's plan and root key (`store.rootExpect`), the positions, `hash_serialized`, the anchor and the minimum-work comparison on the seal's chainwork. Its composition is proven (SEAL-T-LEAN, `sealT_soundW`, 2026-11-07), with the hypothesis `PathNative` (the positions' native checks and the header plan; `MmrT` discharged 2026-11-09); that `chain_seal.expectedT` (Zig) computes Lean's `sealMsgT` is tested by every `verify-seal`, not proven. |
| **The seal root (SEAL-ROOT, D-063, 2026-12-01):** upstream's Cairo circuit verifier (`proving@5a7c5ed`, unmodified) accepts `data/sealroot972/root.proof` and returns `blake2s(root circuit_hash ‖ blake2s(seal circuit_hash ‖ D))`, which equals what `verify-seal` derives from public data under the pinned `vk/epoch/sealroot-935001-972500.vk` (sha256 `1fac46353830c5b1…`; `scripts/verify_seal_root.sh`). Trusted, not proven: (1) a proof the Cairo verifier accepts with circuit hash `H_r` is a run of the circuit `H_r` names: upstream's verifier and STARK soundness at its 96-bit configuration, as for every other layer; (2) `H_r` names the one-child multiverifier over the seal's verifier configuration: `setup-seal-root` remakes the root VK byte for byte from the pinned seal VK and the seal proof's configuration (the same `seal_root.setup` code as `prove-seal-root`); (3) that multiverifier outputs `blake2s(child circuit hash ‖ child output)` only for a child proof that verifies: stwo-zig's port of upstream's `circuit_multiverifier`, the code under every fold here. With (1)–(3) and the seal's own trust (`sealT_soundW`), an accepted root over output `D` gives the SEAL-T statement for `D`. The native checks of `verify-seal` (chain-seal.md § "What stays native for SEAL-T") are not in the root: a consumer that sees only the Cairo output must redo them or trust them. No Lean theorem covers the root step |

## Known completeness gaps

These are deliberate: valid blocks that cannot be proven, not invalid blocks
that can.

- nBits with `nSize < 3` (targets < 2²⁴) cannot be laid out by the PoW
  gadget. No real block can meet such a target.
- A retarget whose previous exponent is outside 3..29 is rejected by the
  witness (`UnsupportedTargetEncoding`). This doesn't occur on mainnet.
- A header whose target is below 2^128 (exponent `s < 16`) cannot be proven
  (D-021). Mainnet targets have `s ≥ 20`; `s < 16` needs about 2^128 hashes.
- At heights below 11, a header with time 0 cannot be proven: the zero
  sentinels are not below 0. Core would reject it anyway, because the
  genesis time is above 0.

## Cross-gadget dependencies

These are soundness couplings. Re-check them whenever either side changes.

- `mtp_window` takes `T_1` from the row-220 copy of the predecessor's time
  (`copy_facts`), which the retarget also uses. Changing that copy affects both.
- `retarget_sound` relies on the PoW row: it uses `header_pow_ex` for
  `s ≤ 26` and `s = 26 → mant < 2^16`. Without those, the division branch
  could claim a target above powLimit.
