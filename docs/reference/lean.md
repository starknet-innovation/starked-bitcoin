# Lean code reference

Status: current · Updated: 2026-10-07 · Owner files: `lean/**`

The Lean project `lean/` (package `StarkedAir`) holds:

- the IR and its semantics;
- the specifications (FIPS 180-4 SHA-256 and Bitcoin Core consensus rules);
- every AIR definition;
- the soundness proofs, which state that a satisfying trace implies the spec.

Toolchain: Lean `v4.33.1` and Mathlib `v4.33.1` (`lean/lean-toolchain`,
`lean/lakefile.lean`). The lakefile sets `autoImplicit = false`.

## File map

Files are listed in dependency order; `lean/StarkedAir.lean` imports all of
them.

| File | Contents |
|---|---|
| `IR.lean` | `F = ZMod P`, `P = 2^31−1`, `P_prime` (Lucas–Lehmer, no `native_decide`); `Expr`, `PreCol`, `Air`, `wrap`, `Expr.eval`, `Air.Satisfied` |
| `Dag.lean` | `Expr.evalR` (evaluation in any commutative ring), `eval_eq_evalR`, `Node`, `runDag`, `emitN`/`emitAll`/`Air.toDag` (the exported DAG), **`dag_correct`** |
| `Export.lean` | `Air.toJson`: prints `Air.toDag` as canonical JSON. The driver is `lean/Export.lean`. |
| `Bits.lean` | `ofBits`, bit/limb lemmas shared by the gadgets |
| `Testing/Probe.lean` | Generates the `probe_oracle` used to differential-test the Zig interpreter |
| `Spec/Sha256.lean` | FIPS 180-4 SHA-256 over `BitVec 32`, checked against the "abc" vector |
| `Spec/Bitcoin.lean` | `sha256d`, `prevHash`, `hashNat`, `nBitsOf`, `timeOf`, `compactTarget` (SetCompact), `powOk` (CheckProofOfWork, mainnet), `compactValue`, `getCompact`, `nextWork` (GetNextWorkRequired, mainnet), `medianTimePast`, `mtpOk` (GetMedianTimePast rule), `blockProof` (GetBlockProof) and `blockProof_eq`, with `#guard`s on genesis and on heights 2016, 32256 and 101982 |
| `Spec/MtpMath.lean` | `sorted_lt_iff`, `mtpOk_iff_count`: the median rule in counting form (D-018) |
| `Spec/RetargetMath.lean` | Pure arithmetic about `getCompact`/`nextWork`: `getCompact_of`, `getCompact_powLimit`, `quot_shift`, `nextWork_eq`, `nextWork_noncap`, `nextWork_cap` |
| `Gadgets/Add32Chain.lean` | Spike gadget and its `sound` theorem |
| `Gadgets/Sha256.lean` | SHA-256 compression AIR (layout: [airs/sha256.md](../airs/sha256.md)) |
| `Gadgets/Sha256Sound.lean` | `ShaSat`, `compress_sound`, `compress_sound_air` |
| `Gadgets/HeaderChain.lean` | Header-chain AIR: SHA256d layout, `powCs` (row 216), chain-state constraints (rows 218–219), 40 preprocessed columns |
| `Gadgets/Retarget.lean` | Retarget constraints (rows 220–228) |
| `Gadgets/Mtp.lean` | Median-time-past constraints (rows 229–240) |
| `Gadgets/Work.lean` | Chainwork constraints (rows 241–253) |
| `Gadgets/HeaderChainSound.lean` | `ChainSat`, `headerWord`, `hashAt`, `pubWord`, `chain_sound` (v1) |
| `Gadgets/PowSound.lean` | `compactTarget_of`, `header_pow_ex`, `header_pow`, `chain_sound_v2` (v2) |
| `Gadgets/StateSound.lean` | `heightAt`, `pstAt`, `state_row`, `state_sound` (v3a) |
| `Gadgets/RetargetSound.lean` | Copies (`copy_facts`), evaluation helpers, `rt_core`, `rt_span`, `rt_p0`, `rt_dhead` |
| `Gadgets/RetargetDiv.lean` | `rt_divq`, `rt_rem`, `rt_cap`, `retarget_sound` (v3b) |
| `Spec/Compose.lean` | `catHs`, `Link`, `pstOf_cat`, `prevTimes_cat`, **`segment_compose`**: two valid segments joined by `Link` form one valid segment (aggregation soundness at the spec level) |
| `Spec/ConnectRules.lean` | CONNECT-RULES spec: `opsD`, `pushOnly`, `lastPush`, `sigOpsAccurate` (`GetSigOpCount(true)`), `isP2SH`, `witnessProgram`, `p2shSigOps`, `countWitnessSigOps`, `txSigOpCost` (`GetTransactionSigOpCost`), `SigOpCostOK`; `LockCtx`, `inputLockOk`, `seqLocksOk` (BIP68, per input), `seqLockPair` (Core's formulation) and **`seqLockPair_eval`** (the two agree). Fuzzed against Core (`tools/specfuzz/core_connect_cases.cpp`); not yet enforced by an AIR Step 2: `timeLockOk`, `inputLock_split`, `seqLocksOk_split` (Core's `SequenceLocks` = `Coins.heightLockOk`, which the block AIR enforces, and the time half) |
| `Spec/Coins.lean` (BIP68 part) | `heightLockOk`, `spendInsL`, `connectTxL`, `connectTxsL` (Core's connect with the height-based relative locks), `ClaimsLockOK`, `connectL_of_run`, `connectTxsL_connectTxs` |
| `Block/FieldsLock.lean` | BIP68 in the fields component: `v2_head`, `v2_const` (the version bit), `seq_bits` (bits 22 and 31, the 16-bit lock), `lkh_of` (an enforced height lock sets `LKH`), `row_in_tx`. System level: `Block.in_lock`, `tx_locks_ok`, `block_factsL` (`Block/CoinClaims.lean`), `epoch_coreL`, `epoch_systems_coreL` (`Block/CoinEpochCore.lean`) |
| `Spec/Chain.lean` | `SegIn`, `SegOut`, `pstOf`, `prevTimes`, `SegmentValid`: the whole-segment statement over Bitcoin objects |
| `Gadgets/TopSound.lean` | `pubWindow`, `decodeIn`, `decodeOut`, `out_time`, `pst_eq`, `win_eq`, `work_eq`, **`header_chain_sound`** |
| `Gadgets/Version.lean` | Minimum-version constraints (rows 254–255) and the final `constraints` / `air` (`header_chain_v6`) |
| `Gadgets/VersionSound.lean` | `ver_flag`, `version_sound` (v6) |
| `Gadgets/WorkSound.lean` | `carry_chain`, `shift_sum`, `cauchy` (generic column arithmetic), `workQ`, `workAt`, `pubWork`, `work_q`, `work_step`, `work_out` (v5) |
| `Gadgets/MtpSound.lean` | `winAt`, `mtp_window`, `mtp_cmp`, `mtp_count`, `mtp_out`, `mtp_core` (v4) |
| `Circuit/RecCore.lean` | `seal_soundCore`, `sealT_soundCore`: the epoch connect rules from the seal, with header-derived MTP in SEAL-T |

## Main theorems

Every theorem below depends only on `propext`, `Classical.choice` and
`Quot.sound`. Check with `#print axioms` (see
[status.md](../project/status.md)).

| Theorem | Statement, informally | Doc |
|---|---|---|
| **`HeaderChain.header_chain_sound`** | A satisfying trace proves `SegmentValid`: the segment obeys Core's mainnet header rules, from decoded public inputs to outputs | [airs/header-chain.md](../airs/header-chain.md) |
| `Sha256.compress_sound_air` | Every 72-row block of a satisfying trace computes FIPS 180-4 `compress` | [airs/sha256.md](../airs/sha256.md) |
| `HeaderChain.chain_sound` | Every header hashes (SHA256d) to its claimed hash; consecutive headers link; endpoints match the public inputs | [airs/header-chain.md](../airs/header-chain.md) |
| `HeaderChain.chain_sound_v2` | The above, plus `powOk hash nBits` for every header | same |
| `HeaderChain.state_sound` | Height increments from the public start; nBits is constant inside a period; the period-start time is tracked; output public inputs are correct | same |
| `HeaderChain.retarget_sound` | At heights that are positive multiples of 2016: `nBits = nextWork(prev nBits, prev time, period start)` | same |
| `HeaderChain.work_q` / `work_step` / `work_out` | Each header's work is Core's `GetBlockProof`; chainwork accumulates from the public input to the public output | same |
| `HeaderChain.mtp_count` / `mtp_core` | At least 6 of 11 window times are below the header's time; with a sentinel-padded real window, this is Core's median-time-past rule | same |

> There is no single top-level theorem combining these yet. The roadmap
> tracks it as item `HC-TOP`.

## Proof architecture

Every gadget proof uses the same layers:

1. **Evaluation lemmas.** Rewrite `Expr.eval` of a constraint into field
   arithmetic over column values. Use the `rfl` lemmas
   `eval_mul'`/`eval_sub'`/`eval_add'` with `rw`, plus dedicated per-gadget
   lemmas such as `ev_window`, `ev_beByte` and `ev_bitsR`.
2. **Booleanity → `Bool`/`BitVec`.** Columns holding bits become `bit main c r`;
   words become `word main base r`.
3. **Lifting.** An equation in `F` whose sides are both < P becomes an
   equation in ℕ (`natCast_inj_of_lt` with `lt_P_of`).
4. **Arithmetic.** Combine the ℕ/ℤ equations with `omega`,
   `linear_combination` or small pure helper lemmas, then match the spec.

## Rules for writing proofs

These rules are mandatory. Each one cost real time when it was broken.

- **Build with `lake build <Module>`, not `lake env lean <file>`.** Only
  `lake build` applies `autoImplicit = false`.
- **No `sorry`, `native_decide` or `bv_decide` in committed code.** Run
  `#print axioms` on every new main theorem.
- **Never `simp [Expr.eval]` on a large constraint tree.** Rewrite with the
  `rfl` lemmas and dedicated evaluation lemmas instead.
- **Prove membership in big constraint lists with explicit paths**
  (`List.mem_append_left/right`, `List.mem_map`), not `simp`.
- **`omega` sees the whole local context,** including `(by omega : …)` inside
  a term. With dozens of ℕ facts it can blow up exponentially. Use
  `clear * - h₁ h₂; omega`, or move the fact into a top-level helper lemma
  (`digits4`, `digits2`, `divq_arith`, `rem_arith`, `cap_arith`).
- **`clear_value` before arithmetic.** Variables introduced with `set` over
  `(word …).toNat` stay let-bound, and definitional-equality checks will try
  to unfold and evaluate them. Clear their values first and keep the
  `with h` equations.
- **State bounds about the `set` name** (`have l : D0 ≤ 255 := …`), not about
  the original expression.
- **`rw [eval_cst]` rewrites only one instance;** use `simp only [eval_cst]`.
  Use the simprocs `Nat.reduceEqDiff`, `Nat.reduceLT` and `↓reduceIte` to
  reduce literal `if`s.
- **Normalize offset literals** (`-3` vs `-↑3`) with `wrapN` plus
  `simp only [Nat.cast_ofNat]` before rewriting.
- **Avoid name clashes:** Mathlib `round` vs `Spec.Sha256.round`.
- **Don't `unfold P` in a goal that mentions `ZMod.val`.** It also unfolds `P` inside `ZMod.val`'s
  implicit argument, so `omega` sees the goal's `x.val` and the hypotheses' `x.val` as different atoms
  and reports a bogus counterexample. Bound with `Fields.lt_P (h : m ≤ 2^30) : m < P` instead.
- **Implicit arguments decided by a later `?_`:** in `natCast_inj_of_lt (by omega) (by omega) ?_`, the
  `by omega` blocks run before `a`, `b` are known. Pass `(a := …) (b := …)` explicitly.
- **A `have` of a lemma whose statement starts with `∀ {r}`** instantiates the implicit at once. Pass the
  term inline where the expected type is known.
- **Large proofs** go in their own file, with
  `set_option maxHeartbeats N in` scoped to the theorem. If a build takes
  more than ~2 minutes, bisect it: copy truncated variants of the file into
  temporary modules and build them in parallel.

## Workflow

- Add or change an AIR: [guides/adding-an-air.md](../guides/adding-an-air.md).
- Build everything: `cd lean && lake build`. The first build downloads the
  Mathlib cache with `lake exe cache get`.
