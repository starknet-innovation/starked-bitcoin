# Progress log

Append-only, newest first. One entry per work session; a session that spans
midnight goes under its start date. Never edit a past entry: write a
correction in a new one.

Template (copy it to the top):

```
## YYYY-MM-DD — <one-line summary>
Who: <person or agent (model)>
Roadmap: <IDs touched and their new status>
Done:
- <outcome, with commit hash>
Evidence:
- <commands run and their result: tests, lake build, #print axioms, benchmarks>
Problems / lessons:
- <what went wrong, how it was resolved, what to do differently>
Next: <the exact next step; must match status.md>
```

---
## 2026-12-07 — Publication checkpoint for connect-rules
Who: Codex (agent), with owner approval to push
Roadmap: EPOCH-PREP and REC-CORE done. GENESIS-PLAN awaits the data route and budget.
Done:
- Reviewed the five commits in the branch's fast-forward range before publication.
Evidence:
- `git diff --check origin/connect-rules..HEAD` passed. Build, proof and verifier results are in the preceding entries.
Next: Choose R2 or a fresh Core sync, then measure `chainproof prepare-epoch` peak RSS and elapsed
time on a representative recent epoch. Use a short device-backed shard run to validate resume and
assembly before finalizing epoch boundaries and the budget.

## 2026-12-07 — Final verification checkpoint
Who: Codex (agent)
Roadmap: EPOCH-PREP and REC-CORE remain done.
Done:
- Committed reusable epoch preparation as `286f9a9` and REC-CORE as `6c53c2d`.
Evidence:
- `./scripts/check.sh` passed on the updated Zig code, with 159 tests passed and 2 skipped.
Next: After the data route is chosen, measure `chainproof prepare-epoch` peak RSS on a candidate
late epoch and use it to size the GENESIS-PLAN run.

## 2026-12-07 — REC-CORE connects the seal to the epoch rules and header times
Who: Codex (agent)
Roadmap: REC-CORE done (D-065). GENESIS-PLAN still awaits the data route and budget.
Done:
- `seal_soundCore` ties the epoch rule witnesses and the set passes to the same authenticated
  range, input count, partial sum and challenge. `sealT_soundCore` additionally derives the
  previous median times of those same block witnesses from the authenticated header chain.
- Proved the block count of a pinned wide-tree shape and used the epoch links to locate each child.
  The native path layout and SHA256d second-preimage assumptions are explicit in the theorem.
Evidence:
- `lake build` completed successfully (8,941 jobs). The two seal theorems and their checked helper
  theorems use only `propext`, `Classical.choice` and `Quot.sound`.
- The six affected wide-node, epoch-root and rehearsal seal exports passed `scripts/check_air_drift.sh`.
- The existing native mainnet seal and Cairo root verified through `scripts/verify_seal_root.sh`.
  The documentation checker reported its broken links in the gitignored Bitcoin Core checkout.
Problems / lessons:
- The published seal predates the context-aware leaf guarantee. The genesis run will produce
  artifacts for the newer rules. The initial-set time limit and the 0–10 convention still apply.
Next: After the data route is chosen, measure `chainproof prepare-epoch` peak RSS on a candidate
late epoch and use it to size the GENESIS-PLAN run.

## 2026-12-07 — Reusable epoch preparation
Who: Codex (agent)
Roadmap: EPOCH-PREP done; REC-CORE next.
Done:
- Added `chainproof prepare-epoch` and `--prepared` for the CPU and CUDA epoch provers (D-064).
Evidence:
- Baseline Zig suite: 159 passed, 2 skipped. The baseline AIR drift check passed (98 outputs).
- Release build with the CUDA stub runner. Blocks 0–3 proved with two disjoint workers on CPU
  (`cuda-epoch --mock`), including a resume. All proof files and the final set matched the legacy
  run byte for byte. `verify-epoch` accepted the collected proofs.
- Prepared block 4 using the epoch's previous set, proved it with the CPU CLI, and verified the epoch.
- Workers rejected a corrupt preparation checksum, a mismatched block commitment, and a resumed proof
  with a different FRI configuration.
Problems / lessons:
- Device execution and the peak-RSS measurement on a late epoch remain for the full-run preparation.
Next: REC-CORE, starting from `rootK_epochW` and `epoch_hyps_of_rngC`.

## 2026-12-07 — Project review and contribution proposal
Who: Codex (agent)
Roadmap: GENESIS-PLAN, REC-CORE and DRIFT-CI reviewed; statuses unchanged.
Done:
- Reviewed the published proof, the genesis rehearsal and the remaining verifier and consensus obligations. Proposed measuring the epoch preparation's memory use, then sharing one preparation across resumable proving shards.
Evidence:
- `./scripts/check.sh --fast`: passed with access to Zig's compiler and cache. `lake build`: completed successfully (8,940 jobs, linter warnings). `rg` found no `sorry`, `native_decide` or `bv_decide` in `lean/StarkedAir`.
- `scripts/verify_seal_root.sh` with the documented mainnet inputs: native verification reported 164,539,066 coins after block 972,500. The upstream Cairo verifier accepted in 5,356,684 steps and its output matched the expected digest.
Problems / lessons:
- `Epoch.load` streams per-block files through a scratch arena already. The repeat work across shards is the full preparation, including maintaining and writing the final coin set. Measure its memory and time before using the older planning estimate.
- The review ran targeted checks. The full Zig suite, AIR drift and the complete axiom check were outside the verification performed.
Next: For GENESIS-PLAN readiness, measure peak RSS in `src/block/epoch_run.zig`'s `load` and determine how `src/gpu/cuda/epoch.zig` can reuse one preparation across shards, as proposed in status.md.

## 2026-12-01 — SEAL-ROOT: the seal as a root proof that upstream's Cairo verifier accepts (session 50)
Who: Claude (agent, Opus 5.5); owner: "go for it. Implement the whole thing, start to finish" (GitHub issue #2)
Roadmap: SEAL-ROOT → done (D-063 accepted: owner, "Comment on #2, close it and push"); STARKNET-PATH: waits for a Starknet verifier for stwo (owner)
Done:
- `src/recursion/seal_root.zig`: the root circuit (stwo-zig's multiverifier over one child, the seal),
  padded to upstream's Cairo verifier sizes, proved on the root profile, converted to the felt252
  stream; the root VK (`SBSROOTV`); the native digests (`rootOut`, `cairoOutput`); `root.json`.
- `chainproof prove-seal-root`, `setup-seal-root`; `verify-seal` prints the seal's output digest and the
  Cairo output expected under each pinned root VK naming its seal. `scripts/verify_seal_root.sh`.
- Mainnet root proved and its VK pinned (`vk/epoch/sealroot-935001-972500.vk`, build.zig, the
  pinned list); docs: chain-seal.md § SEAL-ROOT (with the answer to the issue's open question),
  verification.md, decisions D-063, roadmap, status.
Evidence:
- `prove-seal-root` on `data/seal972/outT` (M4 Pro): 45,070,148 variables, trace 2^23, 30.6 s, 20.7 GB
  peak footprint, 1,523,003-byte `root.proof`.
- `scarb --profile proving execute -p stwo_circuit_verifier --features qm31_opcode` (upstream at
  5a7c5ed, unmodified, Scarb 2.22.0): accepted, 5,356,684 steps; output 3219793023 1966129826
  2527761517 1132058045 2781552869 3986056734 650892656 3010439884, equal to `verify-seal`'s expected
  value; `scripts/verify_seal_root.sh` prints "SEAL ROOT ACCEPTED". Upstream's own golden root also accepted (baseline).
- Tampers (one felt: an output limb, mid-proof, last FRI layer): each fails an `ASSERT_EQ` in the Cairo
  verifier. The D-051 seal through the script: "no pinned root VK names this seal's VK".
- The genesis rehearsal's seal (0–3,999, `--unpinned`): root 57.6 s, accepted (5,342,690 steps), output
  as expected. Setup fits for the test chain's seals (2^24 and the old 2^25 SEAL-T).
- `setup-seal-root` remakes the pinned root VK byte for byte. `zig build test -Dtest-filter=seal`: 5/5.
  Full suite `zig build test -Doptimize=ReleaseFast`: 159/161 passed, 2 skipped. `lake build`: completed (no Lean change).
Problems / lessons:
- Issue #2's FRI parameters (blowup 3, 24 queries, 24 PoW bits, "cairo_verifier_root_fri_params") do not
  exist at `5a7c5ed`; its verifier asserts the production configuration (70/1/26, fold 4). Read the
  pinned revision before taking a spec's parameters (D-063).
- The local `~/Workshop/provably_fast/proving` clone is a fork without 5a7c5ed; upstream was cloned
  fresh into `data/upstream/proving`.
- `starter.py init` (the owner's hygiene toolkit) was approved by the owner but blocked by the agent's
  permission classifier; not run.
Next: A–D as before (status.md). STARKNET-PATH waits for the Starknet verifier for stwo.

## 2026-11-25/27 — Rehearsal: blocks 0–3999 from genesis sealed on GPUs, new AIRs (session 49c)
Who: Claude (agent; Fable 5.2, then Opus 5.5); owner: "1. Push 2. Yes" (push; the rehearsal), then "yes" (restart)
Roadmap: GENESIS-PLAN prerequisite 1 (rehearsal) done
Done:
- `connect-rules` pushed to e5e5a5b. Local commits: e26b4f9 (PreRoots per profile), 1f52d43 (tree
  prover's GPU list from the build; prove_set.sh links the archive once), e0e3599 and this session's
  last commit (epoch roots 6, 7, 7-prev; chain_seal and chain_seal_t32 for [6,7] genesis; drift ok).
- Local: the 16-block test chain end to end on the new AIRs (roots, join, set passes, seal; tampers
  rejected).
- GPU: two epochs 0..1999, 2000..3999 from genesis: block proofs, trees, verify-epoch-wide, three set
  passes, prove-chain, verify-chain (set files and set proofs), prove-seal, verify-seal: all VERIFIED;
  the seal verified again on the Mac. Timings in genesis-run.md.
Evidence:
- "SEALED blocks 0..3999: … 588753 bytes; … 3836 coins, 19995000000000 sat"; "VERIFIED blocks 0..3999 as
  one sealed proof"; hash_serialized fd469d52315ca2182f9d0595f35fefab5f3aab73f22aa35decbcdf5179fb81ba.
- Pods: A40 bz1iacv4mbbwcp, A100 ixizfvhbig7stn (old account, billed $22.10 by RunPod; stopped by
  RunPod at zero balance, still on that account), A100 9d38lblt9h3gsj (new account, $3.98 by balance);
  all others deleted.
Problems / lessons:
- The A100 on the old account idled about 7 h after its script ended: my ssh wait loops died (exit 255)
  and I did not check; the prepaid balance ran out and RunPod stopped it. Watchers must alert on lost
  connections and match an exact end marker (one matched "SEGMENTS DONE").
- My own script errors cost reruns: a set build without the A40's architecture; a DATA override that
  hid headers.bin from the forest assembly; a cut that removed the tree() function.
- A 5.6 GB scp to a pod reported success with 2.5 GB written.
Next: the owner's go on the plan's remaining prerequisites (epoch loading, data route, multi-GPU
driving, the export-after-trees step); a revised cost with these timings.

## 2026-11-25 — GPU-UTIL: the sample on an L40S, a 4090 and an H100; a thread-safety fix (session 49b)
Who: Claude (agent, Fable 5.2); owner: "Run the measurement and push"
Roadmap: GPU-UTIL → measured; a cheaper card class confirmed for block proofs
Done:
- `connect-rules` pushed to ed86401.
- The 590-block sample with the stage output on three RunPod pods (L40S community $0.79/h, RTX 4090
  secure $0.89/h, H100 SXM secure $4.39/h; all deleted, `list-pods` empty; about $4.6, estimate).
- Fix: `cuda-epoch`'s catalog used the run's arena from the worker threads; now `std.heap.smp_allocator`.
- `scripts/pod/util_run.sh` (the measurement); results and revised levers in gpu-util.md.
Evidence (logs in `data/store/gpu/2026-11-25-gpu-util/`, local):
- Wall with 8 workers: H100 474.2 s (590 proofs), L40S 512.7 s (587), 4090 224.4 s (408).
- sha256 of the 587 proofs made on both the H100 and the L40S: all equal.
- Before the fix, `--jobs 8`: 0 of 5 runs passed (random plan errors); after: 3 of 3 short runs and
  all four full runs.
- Chain-weighted: H100 267 h; L40S 287 h for 99.2 % of blocks.
Problems / lessons:
- The race did not show under `--jobs 3` on 20 vCPUs (session 48) except in the forced `--tiered`
  run; it showed at once on hosts with more cores. A shared structure that allocates needs a
  thread-safe allocator even when it is `*const`.
- I deleted the 4090 pod before deciding to compare proof hashes: its proofs are not hash-checked.
Next: the owner's decision on the rehearsal, now on L40S-class cards; re-time the trees and a set
pass there.

## 2026-11-25 — GPU-UTIL: where the proving cost goes, and the levers (session 49)
Who: Claude (agent, Fable 5.2), with the owner
Roadmap: GPU-UTIL → exploration written
Done:
- Read the Delving thread (t/3070, reply of 2026-11-24): advice to iterate on small steps before a
  run from genesis; a split with cheap-hash commitments between the layers.
- `scripts/cell_split.py`: shares of the proven cells over the chain. SHA-256 of block bytes 72.3 %,
  the Blake2s undo commitment 19.6 %, parsing and checks 7.2 %, coins 0.9 %; padding 41 %.
- `docs/design/gpu-util.md`: findings from the logs and the levers (a cheaper GPU class; split sizes
  19.3 % fewer cells; several blocks per proof 388,833 proofs instead of 972,503; pipeline fixes).
- `cuda-epoch` prints, per (L, profile), the device's stage clock, launches, syncs, H2D bytes, and the
  time the proving thread waited for witnesses.
Evidence:
- `python3 scripts/cell_split.py` (972,503 blocks weighted, 1.170e15 cells).
- `zig build cuda-epoch -Dcuda=true -Doptimize=ReleaseFast -- … --heights <3 blocks> --mock`: 3 proofs,
  the sizes of session 48's device proofs (772825, 780570, 781525 B). The new device lines do not
  print under `--mock`: untested until a GPU run.
- RunPod prices read live on 2026-11-25 (table in gpu-util.md).
Problems / lessons:
- `zig build cuda-check` does not compile `src/gpu/cuda/epoch.zig`; build `cuda-epoch` to check it.
Next: with the owner's go, the 590-block sample on a 24 GB and a 48 GB card and on an H100, with the
stage output (about $5).


## 2026-11-24 · session 48 · GENESIS-PLAN: a sample of every era timed on an H100; the costed plan

Who: Claude (agent, Fable 5.2); owner: "Go ahead on all 3" (D-062; the push; the GPU run and the costed plan)
Roadmap: GENESIS-PLAN written, awaits the owner; D-062 accepted; TIERS-GEN done
Done:
- D-062 marked accepted; `connect-rules` pushed to ea93af2.
- [genesis-run.md](../design/genesis-run.md): the plan and cost of the run from genesis.
- A sample of 591 blocks over every era (60 per 100,000 heights, 37 apart; blocks, undo and `.ctx` from the node with `scripts/fetch_undo.py`; `data/gen-sample/`, local), proved on an H100.
- RunPod H100 SXM 80 GB (secure cloud, $4.39/h; no community stock), pod `tjfeoe0p51cllh`, created 18:42 UTC, deleted about 19:42 UTC (`list-pods` empty): about an hour, about $4.4 (estimate, not from billing). Commit ea93af2 as a tarball.
Evidence (logs in `data/store/gpu/2026-11-24-genesis-sample/`, local):
- `cuda-epoch … --heights` (automatic profile, production strength): "590 block proofs (658.6 MB) … 458.6 s, 0.777 s/block", mean GPU utilization 84 %, host peak 15.1 GB. Per class, mean seconds per block: L 12 tight 0.112; L 16–19 early 0.131, 0.148, 0.173, 0.232; L 20 early 0.354; L 21 early 0.587; L 22 early 1.080 (144 blocks), tight 0.980, tiered 1.718; L 23 early 1.955, tight 1.890 (93 blocks), tiered 3.283.
- One block deferred: 931,776 needs uniform at 2^22 (`InsufficientDeviceMemory` on 80 GB).
- `epoch.sh sample-check`: "BYTE-IDENTICAL: 188 sample proofs (L <= 19) = device" (CPU against device; tight, early and tiered among them). The first device run of `early`.
- Fit over the 590 rows: seconds per block = 0.082 + 0.738 per 10^9 cells (rms residual 0.29 s). Over every measured block: 262 H100-hours with the four profiles, 377 with `tiered` only.
Problems / lessons:
- `cuda-epoch --tiered` (forced) on the same sample stopped at its first block, 50,000: "plan: component 12 (block_fpwalk) not admitted: CudaCatalogBodyMismatch", "component 13 (block_urec) not admitted: ParameterOutOfBounds". The automatic run proved two `tiered` blocks at L 12, so it is a size combination the forced path reaches. Not investigated (pod time); listed in genesis-run.md. So there is no measured A/B against `tiered` on this sample: the 377 hours come from the fit.
- Since D-060 every block from height 11 has a 4,096-row ancestry, so no block is below L 12 and `sizesAuto`'s "uniform below 2^12" branch only serves blocks 0–10.
- `fetch_undo.py --ctx` takes about 6 s per recent block (it looks up each spent coin's creating block): I stopped it at 591 of 660 heights. For the run itself the data must come from a replay.
- The Mac slept again while I waited for the pod (12 minutes of billed idle). Start `caffeinate` before creating a pod, not after.
Next: the owner's decisions in genesis-run.md (rehearsal, data route, budget).

---

## 2026-11-24 · session 47 · TIERS-GEN: needs of the whole chain, the `early` profile (D-062)

Who: Claude (agent, Fable 5.2); owner: "Yes, rent the CPU machine on runpod. D060: Ok. DO61: ok"
Roadmap: TIERS-GEN done except a GPU timing of `early` and the owner's confirmation of D-062; D-060 and D-061 accepted
Done:
- D-060 and D-061 marked accepted.
- **No pod was rented.** The node measures needs without a coin set: `scripts/survey_driver.py` (session 39's) takes each block and its prevouts from Core (`getblock` 3) and feeds `survey`. Run with `STARKED_SURVEY_NEEDS=1` on heights 492,993–935,000, 1 in 10 (44,201 blocks, 58 minutes, 0 errors); the pass over every height continues on the node (`/data/replay/needsrun/drv.sh`, about 9 hours, low priority).
- `scripts/tier_eras.py`: proven cells per era under each set of profiles, and a profile fitted to each era by coordinate search.
- Profile `early` (D-062): `tight` with msg at L and walk at L−2; `sizesAuto` tries tight, early, tiered, uniform; forest key bits `11`, `Vk.leaf_early`; `--early`; arena table (2^23: 39.4 GiB).
Evidence:
- Cells, `tiered`-or-uniform against tight + early + tiered (every block to 492,992 and from 935,001; the sample × 10 between):

  | heights | tiered only | fewer with `tight` | fewer with `tight` and `early` | blocks taking tight / early / tiered |
  |---|---|---|---|---|
  | 0–99,999 | 3.92e11 | 15.8 % | 24.0 % | 84 / 14 / 1 % |
  | 100,000–199,999 | 8.25e12 | 0.1 % | 31.1 % | 6 / 91 / 3 % |
  | 200,000–299,999 | 3.86e13 | 0.0 % | 31.2 % | 1 / 97 / 2 % |
  | 300,000–399,999 | 1.02e14 | 0.0 % | 30.2 % | 3 / 93 / 4 % |
  | 400,000–499,999 | 1.90e14 | 0.0 % | 31.0 % | 1 / 96 / 3 % |
  | 500,000–599,999 | 2.23e14 | 0.1 % | 30.0 % | 1 / 92 / 7 % |
  | 600,000–699,999 | 2.54e14 | 0.1 % | 27.5 % | 1 / 82 / 18 % |
  | 700,000–799,999 | 2.74e14 | 14.0 % | 29.3 % | 25 / 48 / 27 % |
  | 800,000–899,999 | 3.72e14 | 34.4 % | 36.6 % | 77 / 9 / 14 % |
  | 900,000–972,500 | 2.69e14 | 37.9 % | 38.6 % | 87 / 4 / 9 % |
  | **all** | **1.731e15** | **15.5 %** | **32.4 %** | |

  A fifth profile (walk L−3, msg L−1) would reach 34.2 %.
- Device time, from the H100 timings of block 970,347 (0.83–0.97 s per 10^9 cells): about 400–470 GPU-hours of device proving for the chain under `tiered` alone, about 270–320 with the two profiles. Not in these figures: the per-block fixed cost (972,500 blocks; a tiny block takes about 0.6 s of device time), the witness and host time, the trees, joins, set passes and seal.
- `zig build test -Doptimize=ReleaseFast --summary all`: "11/11 steps succeeded; 157/159 tests passed; 2 skipped", exit 0; `zig build cuda-test -Dcuda=true` and `cuda-check`: exit 0. No AIR or Lean file changed in this session.
Problems / lessons:
- I had asked the owner for a 64 GB machine (and the answer was yes) before remembering that the survey driver gets a block's spent coins from Core. A replay was never needed for needs. Lesson: before asking for money, look for the tool that already exists (`scripts/`, the node's `~/snap`).
- The replay's `--needs` (session 46) stays: it gave blocks 0–492,992, and is the way when no node with undo data is at hand.
Next: owner's confirmation of D-062; a cost estimate and an epoch plan for the run from genesis; see status.md.

---

## 2026-11-24 · session 46b · `tight` timed on an H100; device parity after D-060

Who: Claude (agent, Fable 5.2); owner: "2 and 3: Yes" (push of a2e1454; the GPU run)
Roadmap: TIERS-2 done except the whole-chain offsets (TIERS-GEN); CONNECT-RULES unchanged (no re-prove)
Done:
- a2e1454 pushed to `origin/connect-rules`.
- RunPod H100 SXM 80 GB (secure cloud, $4.39/h; the community cloud had no stock), pod `9i5f1wwtvpc0hv`, created 15:07 UTC, deleted about 15:52 UTC (`list-pods` empty): about 45 minutes, about $3.3 (estimate, not from billing). Commit a2e1454 shipped as a tarball.
Evidence (logs in `data/store/gpu/2026-11-24-tight-timing/`, local); every device proof BYTE-IDENTICAL to the CPU proof made on the pod, `verifyExt: accepted`, AOT misses 0:
- Block 0, test strength, uniform: the device proof is the new golden `1a40ae84…b018`.
- Block 170, production: `tiered` (L 12) and `tight` (L 15).
- Block 970,347 (2^23), production: `tiered` device proof 3.46 s, CPU proof 350 s, witness 16.5 s, device peak 55.48 GiB (nvidia-smi 57.6 GB), host RSS 58.6 GB; `tight` device proof 2.40 s, CPU proof 238 s, witness 11.8 s, device peak 34.94 GiB (36.6 GB), host RSS 33.8 GB. So 31 % less device time and 32 % less CPU time for this block; the planned arena was exact.
- Block 400,000 (below the CSV height, ancestry now on), production, `tiered`: device proof 1.84 s, 27.75 GiB.
Problems / lessons:
- `--size tight` on block 400,000 fell back to `uniform` (a 107.8 GiB arena, which no 80 GB card holds; exit 1 after the CPU proof). The block does not fit `tight`, as the needs of old blocks predicted, and a forced `tight` or `tiered` falls back to `uniform`, not to the next profile. `auto` (what an epoch run uses) tries tight, then tiered, then uniform. Left as is; worth making the forced fallback the same.
- Not run: an epoch with `auto` on the device; the set pass (unchanged since session 45b).
Next: TIERS-GEN (the needs of 492,993–935,000 on a machine with more memory, then profiles per era); see status.md.

---

## 2026-11-23 · session 46 · What a run from genesis needs: a real time lock proved, ANC-PRE-CSV, the recursion's guarantee, the `tight` profile

Who: Claude (agent, Fable 5.2); owner: "I'm ok with 1 and 2" (D-059 confirmed; push of b95fe45), "I'll eventually want to go the full hog and prove from genesis, so build whatever is needed for that", "do 1. Do 2, 3 and 4 as well"
Roadmap: CONNECT-RULES in progress (no re-prove); ANC-PRE-CSV done (D-060, to confirm); TIERS-2 built (D-061; GPU timing open); TIERS-GEN in progress; REC-CORE added (backlog)
Done:
- b95fe45 pushed to `origin/connect-rules` (owner's go).
- **A real time lock.** Blocks 947,544, 968,708 and 937,433 (from the node; found with `rules.csv`) proved at production strength on the Mac and verified (`chainproof prove-block`; 3.4 s, 3.3 s, 15.3 s). New test on block 947,544 in `negative.zig` (`testdata/{blocks,undo,anc,mtps}/947544.*`): accepted; accepted with the coin's time 1,140 s later (exactly met); rejected 1 s past that.
- **ANC-PRE-CSV (D-060).** `Block/Anc.lean`: the activation is `∏_{j<11} (H − j)` over the public height; column 125 holds its inverse; the limbs are 0 unless `act · inv = 1`. `AncSound.anc_sound`, `block_mtp`, `BlockPubOk'.mtp`, `BlockPubOk.mtp` restated (`height < 11` / `11 ≤ height`). Zig: `checks.ANC_HEIGHT`, `Ctx.ancOn`, `anc.generate(height)`, `coin.coinTime` (0 below 11 only), `proof_file.ancestors`; ancestors for the pre-CSV samples (`testdata/anc/{91722,91812,91842,91880,400000}.bin`); `airs/block_anc.json` and `gpu/cuda_aot` regenerated; goldens re-pinned (`golden_vk_0_170 = 2ed05f01…c3c4`). `Compat.lean`: three statements restated, 2,229 pins.
- **The recursion's guarantee.** `Circuit/RecCtx.lean` (additive): `CtxOk`, `ctxOk_of_ctx`, `BlockPubOkC`, `MtpOk`, `epoch_hyps_of_rngC`, `RecCR.forest_epochCW`: a verified forest whose leaves guarantee `LeafAt BlockPubOkC` gives every block hypothesis of `epoch_systems_coreS` and each block's `MtpOk`.
- **TIERS-2 (D-061).** `survey` needs of 935,001–972,500 with this branch (node, 0 errors); `scripts/tier_search.py` now reads column counts from `airs/`; profile `tight` (`system.Profile`, `TIGHT_OFF`, `sizesAuto`), forest size key (bit 6) and `Vk.leaf_tight`, `--tight` in `prove-epoch` and `cuda-epoch`, runner size `tight`; arena tables in `survey.zig` recomputed with a `tight` row.
- `replay --needs <csv>`: per-block component needs during a replay. Started on the node from genesis to 780,000 (`/data/replay/needs_run.sh`, `needsrun/needs-full.csv`).
Evidence:
- `lake build`: exit 0, 8,940 jobs. `#print axioms` of `Anc.anc_sound`, `block_mtp`, `epoch_hyps_of_rngC`, `RecCR.forest_epochCW`, `ctxOk_of_ctx`, `epoch_systems_coreS`: propext, Classical.choice, Quot.sound.
- Time-lock test: "block 947544: a real time lock met with 1140 s to spare; proved and verified; rejected at 1141 s later". Core (`getblockheader`, `mediantime`): 947,543 → 1777700078; 943,326 → 1775106682; 937,432 → 1771521254; 933,115 → 1768928998 (difference 2,592,256 = 512 × 5,063).
- `tier_search.py data/survey/needs-r5.csv`: "single new profile (then tiered): … 8.913e+13 39.1% below current"; "one {'old': 2587, 0: 34913}".
- `STARKED_ARENA_TABLE=1 zig build cuda-test -Dcuda=true -Dtest-filter="chain survey"`: 2^23 `tiered` 55.48 GiB, `tight` 34.94 GiB; 2^24 `tight` 69.87 GiB. `zig build cuda-test -Dcuda=true` and `cuda-check`: exit 0.
- `zig build test -Doptimize=ReleaseFast --summary all`: "11/11 steps succeeded; 157/159 tests passed; 2 skipped", exit 0 (after every change above).
- `scripts/check_air_drift.sh`: 93 of 93 ok, exit 0 (run with no `lake build` running).
- Whole-chain needs, heights 0–492,992 (`data/survey/needs-0-492992.csv`, local; 0 errors): under `sizesAuto`, `tight` is taken by 84 % of blocks below 100,000 and by 1–6 % of blocks from 100,000 to 492,992, where it saves 0.0 % of the cells. Its offsets, fitted on 2026 blocks, do not fit blocks before segwit.
Problems / lessons:
- **My first activation for ANC-PRE-CSV was wrong and Lean did not see it.** I forced the limbs to 0 below height 11 with `∏_{j≠k} (H − j)` terms; they are nonzero above height 10 as well, so every valid block from height 11 was rejected (27 Zig tests failed: "anc row 0 violates constraint 204"). The soundness proof built, because soundness says nothing about honest traces being accepted. Lesson: run the witness tests before believing an AIR change, whatever Lean says; there is no completeness proof here.
- The Mac slept during a test run (`pmset -g log`: "Maintenance Sleep" every 15 minutes), which made a 36-minute suite take two hours. `caffeinate -ims -t 14400 &` before long local runs.
- The first needs run on the node was killed by the OOM killer at block 150,000: `--capacity 200000000` (copied from `replay_run.sh`) sizes the coin table for 200 M coins and a rehash touches all of it (14 GB). Run without it; the node's 16 GB then limits the replay to about height 780,000.
- The second needs run (without `--capacity`) was killed at block 492,993 too (12.8 GB resident with a 2 GB coin heap: most likely the per-block arena keeping its largest size, and the coin table). bitcoind was not affected. A whole-chain needs run needs a machine with more memory, or `replay` checkpoints and an arena that is freed.
- A Python `str.replace` chain silently skipped one edit because an earlier replacement had changed its target. Assert every replacement.
Next: TIERS-GEN: needs for 492,993 to the tip on a machine with more memory, then a profile search per era (the first 493,000 blocks say `tight` is for recent blocks only); the GPU timing of `tight` against `tiered` (owner's go); see status.md.

---

## 2026-11-23 · session 45b · CONNECT-RULES step 5: device parity of the R5 AIRs on an H100

Who: Claude (agent, Fable 5.2); owner: "For GPU time you can do the first part. Don't reprove the whole thing yet."
Roadmap: CONNECT-RULES in progress (step 5: device parity done; TIERS-2 and the re-prove not started)
Done:
- RunPod H100 SXM 80 GB (secure cloud, $4.39/h listed, sm_90, host CUDA 13.2, image `runpod/pytorch:1.0.2-cu1281-torch280-ubuntu2404`), commit a6531b8 shipped as a tarball. Pod deleted after the run (`list-pods` empty).
Evidence (logs in `data/store/gpu/2026-11-23-r5-parity/`, local):
- `cuda-prove`, device proof BYTE-IDENTICAL to the CPU proof made on the pod and `verifyExt: accepted`, AOT misses 0: block 0 (test and production, uniform and tiered; the test-uniform proof is the golden `299aeae0…794a`), block 170 (test uniform, production tiered), block 400000 tiered production (27.75 GiB device), block 970347 tiered production, 2^23 (55.48 GiB device, device proof 2.9 s; CPU proof 357 s).
- `cuda-set` on the set after block 1000 (new format, 167 segments, production strength, test logs): all proved and verified on the device; 56 segments (every third) byte-identical to their CPU proofs.
Problems / lessons:
- `cuda-set --test-strength` fails at segment 7 of the set after block 1000 and segment 2 of the set after block 170 with `terminal decode failed: InvalidDecommitHeader`. **Not from this work:** `main` (c83ddb1) built on the same pod fails the same way on the old-format set. Production strength is not affected. Not investigated (backlog: CUDA-SET-TEST-DECODE).
- Community capacity for H100 and A100 vanished between the capacity read and the create; the secure cloud worked.
- 2^23 tiered now peaks at 55.5 GiB on the device (51.2 before steps 2–4).
- Not done: timings in a tighter profile (TIERS-2 is not built), a block with a real time lock, the node's data.
Next: TIERS-2 on the new needs, then the owner's choice between a re-prove of 935,001–972,500 and a run from genesis (after ANC-PRE-CSV).

## 2026-11-23 · session 45 · CONNECT-RULES step 4 under R5: the coin carries its time (built, tested, proven)

Who: Claude (agent, Fable 5.2); owner: "Let's do R5"
Roadmap: CONNECT-RULES in progress (steps 1–4 built and proven; step 5 needs a GPU); ANC-PRE-CSV and SET-TIME added (backlog)
Done:
- Design as built: [connect-rules.md](../design/connect-rules.md) "Step 4"; D-058 decided (R5), D-059 records the form and its limits.
- Lean: `Coin` (191 columns, 108 lookups: `TB`, `EX`, `extQ`; the claim sum of 2026-11-20 removed), `URec` (the four time bytes in the record tuple), `SetPass.TMsg` (`RLEN + 4`), `SetPass.Rec` (`len ≥ 12`), `Spec.CoinEpoch` (`coinBytes`, `serOf`, `Claim.mtp`, `BlockC.mtp`), `Spec.SetFile` (`txOutSer` without the time). Proofs: `coin_out_tuple`, `coin_in_tuple`, `in_time_lock`, `block_factsS`, `epoch_systems_coreS` (the time lock, and `c.mtp = B′.mtp` for the creating block), `SetPass.sha_side`. `Compat.lean`: five statements restated, 14 pins re-pinned, 9 added.
- Zig: `coin.zig` (`coinTime`, `coinBytes`, `extend`, every record's time), `epoch.zig`/`set_file.zig`/`set_pass.zig`/`set_seg.zig`/`replay.zig` (the set file's records carry the time; Core's hash skips it), `snapshot.zig`, `set_tree.recordOutput` (returns the time), goldens re-pinned, `gpu/cuda_aot` regenerated (4 constraint, 4 LogUp sources).
Evidence:
- `lake build`: exit 0 (8,939 jobs). `#print axioms` of `epoch_systems_coreS`, `in_time_lock`, `coin_out_tuple`: `propext`, `Classical.choice`, `Quot.sound`.
- `scripts/check_air_drift.sh`: 93 of 93 `ok`, exit 0.
- `Spec/SetFile.lean` test vector: the file digest changes, Core's `hash_serialized` (`552bf925…8463`) does not, checked against Python `hashlib` independently.
- `zig build cuda-test -Dcuda=true -Doptimize=ReleaseFast`: exit 0; `zig build cuda-check -Dcuda=true`: exit 0.
- `zig build test -Doptimize=ReleaseFast --summary all`: 11 of 11 steps, 154 of 156 tests passed, 2 skipped, exit 0.
Problems / lessons:
- I recommended R5 without telling the owner what it does not cover for a snapshot start (the initial coins' times are not under `hash_serialized`). Found while building; recorded as a limit (D-059, SET-TIME) and told to the owner. Lesson: before a choice between designs, list what each leaves unproven for the proof actually published.
- A block's public previous median time past is 0 below the CSV height (D-043), so a coin's time is 0 there: ANC-PRE-CSV.
- The local test sets `data/epoch/set-170.bin` and `set-1000.bin` (gitignored) are in the old format on other machines: convert them (append 4 zero bytes per record, `len + 4`; all their coins are below the CSV height) or regenerate them. The old files here are kept as `*.bin.v1`.
- Not run: any block with a real time lock; the node's data; a GPU.
Next: step 5 on a GPU (owner's go), then TIERS-2 and the re-prove; see status.md.

## 2026-11-20 · session 44 · CONNECT-RULES step 4 (block side built and proven; resolving the claims is an open decision) and step 5's local part (walker device kernel)

Who: Claude (agent, Fable 5.2); owner: "do step 4 and 5"
Roadmap: CONNECT-RULES in progress (step 4: block side done, the resolution blocked on D-058; step 5: kernels done on the host, GPU parity and the re-prove not run)
Done:
- Step 4, AIRs (Lean, exported): `block_urec` reads a 4-byte claimed median time past after each record's `serTxOut` (43 columns, 28 lookups); `block_coin` (`Coin.timeC`, 193 columns, 104 lookups) checks `MTP(h−1) ≥ claim + 512·lock` on every enforced time lock and adds the claim's fraction to the public sum (second running sum, tuple tagged in slot 19). Public inputs and recursion circuits unchanged.
- Step 4, witness (Zig): undo stream v2 (`coin.undoStream(…, mtps, …)`, `system.Opts.mtps`), `coin.zig` time columns, `error.TimeLockNotMet`, `Built.claims_sum`/`nclaims`, `SITES` 28/104.
- Step 4, Lean: the whole tree repaired for the new AIRs; new `Block/TimeLock.lean` (`in_time_lock`, `urec_mt_bytes`, `coin_mtp_lt`, `claim_sum_eq`, `phi2Q_eq`), `Coin.time_row`/`time_bits`, `coin_urec_mtp`, `Fields.lkt_of`, `Spec.Coins.timeLockOk`, `RunSum` section `Rows3`; `coin_block_sum`/`block_event_sum` now `events + claimSum`; the epoch statements net of `claimSum`.
- `Compat.lean`: 8 pins re-pinned; **4 statements changed** (`URec.rows_sound`, `epoch_blocks`, `epoch_systems_core`, `epoch_systems_wf`), recorded in the file and in D-058.
- Step 4, claims: `system.timeClaims` (the honest claim per record from the header file), used by `epoch_run.zig` (commitment and witness) and `chainproof prove-block`; tested on a synthetic chain.
- Finding: the resolver of the accepted design is unsound unless its claim list is fixed before the challenge. Options R2 / R5 / D written up in connect-rules.md "Step 4"; D-058 asks the owner (agent's recommendation: R5, the coin carries its time).
- Step 5 (local part): `walk.Rec` is 8 words (the step 3 state for the device), the `walk` kernel writes 71 columns, `Built.siga`; `gpu/cuda_aot` regenerated for the changed block AIRs (set-pass kernels unchanged); `witness_test.zig`'s large-sample lookup fixed (it only ever accepted the first sample).
Evidence:
- `lake build`: exit 0 (scratch `lake5.log`); `#print axioms` of `in_time_lock`, `claim_sum_eq`, `phi2Q_eq`: `propext`, `Classical.choice`, `Quot.sound`.
- `scripts/check_air_drift.sh`: 93 of 93 `ok`, exit 0.
- `zig build test -Doptimize=ReleaseFast`: `--summary all`: 11/11 steps, 154/156 tests passed, 2 skipped, exit 0, after re-pinning three goldens that pin the block AIRs (`golden_small`, `golden_vk_0_170` = `6a150899…8b82`, the block 170 commitment `ab90e2fa…3c4f`, recomputed independently with Python's `hashlib.blake2s`; `pub 8` 86 → 90). The 17 new time-lock cases are in "block negative: BIP68 time-based relative locks against the claimed MTP".
- `zig build cuda-test -Dcuda=true -Doptimize=ReleaseFast`: exit 0; with `STARKED_WITNESS_LARGE=970347 … -Dtest-filter="the AOT generators"`: kernels = CPU for `block_walk` (71) on a 2^23 block. `zig build cuda-check -Dcuda=true`: exit 0.
Problems / lessons:
- Two fractions per row do not fit `RunSum`'s single-fraction lemmas: a second running sum (`FC2`, `ACC2`) with its own lemmas (`Rows3`) was simpler than generalising.
- `simp` with `Coin.lookups` (104 entries) times out in `whnf`; `rfl` lemmas per lookup (`lk0…lk6`, `lg0…lg6`) and `lookups_len` avoid it.
- Running `check_air_drift.sh` while `lake build` rewrites oleans reports false drift. Run them in sequence.
- I designed the block side before checking the resolver's soundness. The check (who fixes the resolver's rows before the challenge?) should have come first: under R5 the claim's fraction built today is replaced.
- Not done: the resolver or R5; a run over real blocks with time locks; GPU parity of the new AIRs; TIERS-2 on the new needs; the re-prove (owner's go, GPU spend).
Next: the owner decides D-058 (R2, R5 or D). Then build that; then TIERS-2, GPU parity, the re-prove.

---

## 2026-11-20 · session 43 · CONNECT-RULES step 3: the full sigop cost proven in Lean (block and epoch statements)

Who: Claude (agent, Fable 5.2); owner: "I'm ok but I want the lean proof asap" (D-057 confirmed)
Roadmap: CONNECT-RULES in progress (step 3 of 5 done: built, tested, proven; steps 4 and 5 open)
Done:
- Spec: `Spec/SigWalk.lean` (the walker automaton with a decoration is a fold over `opsD`: accurate count, `IsPushOnly`, last push) and `Spec/SigClass.lean` (`CountWitnessSigOps` as two flags; classes read from a `serTxOut`); `decSer_script` in `Spec/CoinDecode.lean`.
- Walker: `Block/WalkAcc.lean` (`seg_gen`, `total_acc`, `total_acc_nat`, `span_out`).
- Records and coins: `Block/CoinClass.lean` (`claim_class`).
- Fields: `Block/FieldsWits.lean` (`wq_sum`, `wcnt_tx`, `in_tx`), `Block/FieldsSig.lean` (`in_cost`).
- System: `Block/SigCost.lean` (`aspan_sum`, `wreq_sum`, `cost_rows`, `in_rows`, `gin_sum`, `block_sigop_cost`).
- Epoch: `Block/SigEpoch.lean` (`block_factsS`, `epoch_coreS`, `epoch_systems_coreS`), additive (D-056).
- Docs: connect-rules.md (statement, hypotheses, limits), verification.md, roadmap, D-057 confirmed.
Evidence:
- `lake build`: 8938 jobs, no error; no `sorry`/`native_decide` in the eight new files (grep).
- `#print axioms` of `block_sigop_cost`, `block_factsS`, `epoch_systems_coreS`, `Walk.total_acc`, `Walk.span_out`, `claim_class`, `Fields.in_cost`: `propext`, `Classical.choice`, `Quot.sound` only.
- No AIR changed: `airs/*.json` untouched; `Compat.lean` untouched.
Problems / lessons:
- `tauto` on membership in a long `++` of constraint lists timed out when it had to pass a singleton list; give the `Or.inl (Or.inr _)` path by hand.
- Two inputs of one transaction can carry identical tokens, so the input index must come from the row order: `k ↦ ioRows[pre t + k]` is strictly increasing into the transaction's input rows (`strict_mono_id`, `in_rows`).
- The epoch theorems were generated from the lock-aware ones by text substitution, then compiled; cheaper than restating by hand.
Next: step 4 (time-based BIP68); see status.md.

## 2026-11-20 · session 42 · CONNECT-RULES step 3: the full sigop cost enforced by the AIRs and tested; its Lean soundness open

Who: Claude (agent, Fable 5.2); owner: "Create a new branch", "That works." (D-056), "Before the sigop cost, make a change on the stwo zig references"
Roadmap: CONNECT-RULES in progress (step 3 of 5 built and tested; Lean soundness of the P2SH and witness parts open)
Done:
- Survey of the walker's extra rows over blocks 935,001–972,500 (`STARKED_SURVEY_SIGOPS=1`): +10.8 % in all, every block still fits at L.
- AIRs (Lean, exported): `block_walk` (accurate spans, `PO`/`RS`/`RL`, `SUMA`), `block_urec` (spent class), `block_coin` (class pass-through), `block_fields` (`sigC`, six lookups), `block_ctx` (80,000 bound with a parity bit), `block_tablesb` (new: the block system's opcode table; the set pass keeps `block_tables`).
- Zig witness: `src/block/sigcost.zig` (new), `walk.zig`, `checks.zig`, `coin.zig`, `ctx.zig`, `system.zig` (`SITES`, goldens), `block_forest.zig` (VK golden), `testdata/stwzeva/pubfree.bin` regenerated.
- Lean repaired: every earlier theorem holds. New: `Walk.pv_le`, `row_cost`, `sums_nat`, `Fields.rdf_bool`, `arq_val`, `wq_val`, `w20_nat`, `URec.zsum_bool`, `pc_bool`, `Block.sigops_nat`; `sigops_ok` derived from the new check. Sixteen `Compat.lean` pins re-pinned (D-056).
- D-057 (agent, to confirm): block-only table copy; AIR before its soundness; `strict` always on.
Evidence:
- `zig build test -Doptimize=ReleaseFast --summary all`: 148/154 passed, 2 skipped, 4 failed (two goldens, the committed code-generation bundle and the kernels built from it); after updating the goldens and `STWZEVA_WRITE_BUNDLE=1`, the 15 tests under the filters `golden`, `stwzeva`, `sigop cost`, `SizeOk matches`, `STWZEVA-composed` pass. The full suite was not rerun after that.
- Real blocks 400,000; 481,824; 709,632; 970,347: constraints hold, lookups balance. Counts equal the native reference on 11 samples.
- `lake build`: 8930 jobs. `#print axioms` of `sigops_nat`, `sigops_ok`, `Walk.sums_nat`, `Walk.total`, `walk_rem`: propext, Classical.choice, Quot.sound.
- `scripts/check_air_drift.sh` on the seven changed or new AIRs: ok (fields re-exported once more after the check found it stale).
- `chainproof verify-seal … data/seal972/outT …` with this branch's binary: VERIFIED.
Problems / lessons:
- `block_tables` is shared with the set pass: caught when reading `set_seg.zig`, before any set VK changed.
- `Export.lean` imports the whole tree, so no export while a proof is broken; a minimal export script (scratchpad) bridged it. The tests ran for a while against a fields JSON two constraints behind the Lean source; the drift check caught it.
- `first | exact ⟨…, by ring⟩` does not backtrack on a failing `ring`; give the witness per case.
- A `pgrep -f "zig build test"` wait loop matches itself; wait on the PID.
- The 80,000 bound needs 17 bits and the ctx range value has 16: solved with a parity bit instead of moving the row schedule.
Next: the Lean soundness of step 3 (status.md, item A).

## 2026-11-20 · stwo-zig moved to starknet-innovation/stwo-zig: references updated

Who: Claude (agent, Fable 5.2); owner: "the repo changed place: It is now hosted here https://github.com/starknet-innovation/stwo-zig make sure this is recorded everywhere needed"
Roadmap: none
Done:
- `.gitmodules`, `README.md`, `web/index.html` ("in Zig" link), `docs/project/roadmap.md` (STWO-225, VL-FRI), `docs/reference/zig.md`, `docs/design/overview.md` now name `starknet-innovation/stwo-zig`. The pin is unchanged (`d34b26903`).
- Not edited, by rule: past log entries and dated reports (`docs/reports/2026-10-*`) keep the old `teddyjfpender/stwo-zig` links; GitHub redirects them.
Evidence:
- `git fetch https://github.com/starknet-innovation/stwo-zig.git d34b26903710e2f0451a0369f302f87d63d8f1dc` in the submodule: rc 0.
- `curl -sI` on the new repo's `/pull/299`, `/pull/241`, `/issues/225`: HTTP 200; on the old repo URL: 301 to the new one.
- `git submodule sync third_party/stwo-zig`: the local origin is the new URL.
Problems / lessons:
- Existing clones (node, pods) keep the old URL until `git submodule sync`; the redirect covers them meanwhile.
- On branch `connect-rules` only: the owner confirmed D-056 and keeping step 2 on that branch, and said the Delving follow-up is posted.
Next: unchanged (see status.md).
## 2026-11-19 · session 41 · CONNECT-RULES step 2: height-based BIP68 enforced by the AIRs and proven; on branch `connect-rules`

Who: Claude (agent, Fable 5.2); owner: "Push the two commits. go ahead with step 2"
Roadmap: CONNECT-RULES in progress (step 1 of 5) → in progress (steps 1 and 2 of 5)
Done:
- `main` pushed to b319bfb (sessions 39 and 40's two commits).
- Branch `connect-rules` (local, not pushed): this session's commit.
- AIRs (Lean, exported to `airs/block_fields.json`, `airs/block_coin.json`): `Fields.lockC` (version bit, sequence bits 22 and 31, `LKH`/`LKT`), the input relation widened to `(tx, start, lock, LKH, LKT)`, `Coin.lockC` (`height − coin height − lock` as three bytes when `LKH`). `block_fields` 190 → 203 columns, 36 → 40 lookups; `block_coin` 164 → 170, 94 → 97; 216 → 223 lookup sites per row.
- Witness: `src/block/checks.zig`, `src/block/coin.zig` (`RelativeLockNotMet`; `CoinInput.force` for tests). `SITES` in `src/block/system.zig` follows Lean's `hashRows`.
- Lean, beside the existing statements (D-056): `Spec.Coins.heightLockOk`, `connectTxL`, `connectTxsL`, `ClaimsLockOK`, `connectL_of_run`, `connectTxsL_connectTxs`; `Spec.ConnectRules.seqLocksOk_split`; `Block/FieldsLock.lean` (new); `Block.in_lock`, `tx_locks_ok`, `block_factsL`; `epoch_core_run`, `epoch_coreL`, `epoch_blocksL`, `epoch_systems_coreL`.
- `Compat.lean`: six pins re-pinned for the changed AIRs, with what changed (D-056, to confirm by the owner).
- Golden hashes updated (`golden_small`, `golden_vk_0_170`); the m3a5 values kept beside them.
- Audit: `bad-txns-inputvalues-outofrange` is enforced (`verification.md`).
Evidence:
- `zig build test -Doptimize=ReleaseFast -Dtest-filter="BIP68"`: 3/3 pass. Synthetic blocks at height 500,000 with coins from 499,999: locks 0 and 1 accepted; 2, 65,535 and 2 with the unused bits set rejected by `block_coin` constraint 114; bit 31, version 0 and 1, a time lock, the coinbase, and height 1,000 accepted; versions 256 and 0xffffffff rejected. A cleared lock bit on the coin row: lookups unbalanced. The bit cleared on both sides with the range uses withdrawn: lookups balance, `block_fields` rejects.
- Real blocks with their undo data (first full run, before the golden update): 481,824 (no lock), 709,632 (20 enforced height locks, 2 nonzero) and 970,347 (104, 15 nonzero; 1 time lock, not enforced): "constraints hold, lookups balance".
- Full suite, first run: 144 of 149 passed, 2 skipped, 3 failed: the two golden hashes (expected: the AIRs changed) and `SITES` (36 for `block_fields`, found 40: a real mismatch with Lean, fixed).
- Full suite after the fixes: `zig build test -Doptimize=ReleaseFast --summary all`: "147/149 tests passed; 2 skipped" (36 min).
- `lake build`: "Build completed successfully (8930 jobs)"; `grep -rnE "\bsorry\b|native_decide|bv_decide" lean/StarkedAir`: no match.
- `#print axioms` of `in_lock`, `tx_locks_ok`, `block_factsL`, `epoch_coreL`, `epoch_systems_coreL`, `epoch_systems_core`, `block_facts`, `connectL_of_run`, `Fields.lkh_of`, `Fields.row_in_tx`: propext, Classical.choice, Quot.sound (`connectTxsL_connectTxs`, `seqLocksOk_split`, `txT_version`: propext, Quot.sound).
- `scripts/check_air_drift.sh`: 92 of 92 "ok".
- `chainproof verify-seal … data/seal972/outT …` with the binary built on the branch: "VERIFIED blocks 935001..972500 as one sealed proof" (the seal is checked against its pinned VK; block VKs are not remade).
Problems / lessons:
- The first Lean version changed `connectTx` and `ClaimsOK` in place. That made `epoch_systems_core` need the CSV bit, which `forest_epoch` does not provide, and broke the `Compat.lean` gate's rule. Redone additively (D-056).
- The CSV bit is a hypothesis of `epoch_systems_coreL`: the recursion's `LeafOut`/`BlockAt` carry the BIP30 flag but not that bit, though the leaf circuit pins it (`ctx_sound`). Written in `verification.md` and `connect-rules.md`.
- `zig build test` without `-Doptimize=ReleaseFast` ran 40 minutes without finishing; killed. Use the command of `status.md`.
- `simp` rewrites `2 ^ 22` to a literal before trying hypotheses stated with `2 ^ 22`; pass `-Nat.reducePow`.
- The block VKs change with this step, so the work is on a branch: `main` keeps the AIRs of the published proofs.
Next: CONNECT-RULES step 3 (sigop cost), starting with the survey of the rows `block_walk` gains ([status.md](status.md)).

## 2026-11-19 · session 40 · CONNECT-RULES step 1: both rules specified, fuzzed against Core, checked on 37,500 blocks; TIERS-2 simulated; SNAP-HASH proposal

Who: Claude (agent, Fable 5.2); owner: "1. I accept. 2. Yes let's try." (D-054, D-055)
Roadmap: CONNECT-RULES designed → in progress (step 1 of 5 done); SNAP-HASH not started → proposal drafted; TIERS-2 backlog → decided (D-055), simulated
Done:
- D-054 (owner): time-based BIP68 claims are committed, the block commitment changes. D-055 (owner): try a tighter size profile.
- `lean/StarkedAir/Spec/ConnectRules.lean`: `txSigOpCost`/`SigOpCostOK` and `seqLocksOk`/`SeqLocksOK`, executable; `seqLockPair_eval` proves Core's maximum-then-compare equals the per-input rule.
- `tools/specfuzz/core_connect_cases.cpp`, `core_stubs.cpp`, `mutate_connect.sh`; `run.sh` and `SpecCases.lean` answer three new case kinds.
- `src/block/connect_rules.zig` (native reference) and `survey` mode `STARKED_SURVEY_RULES=1`; `scripts/check_time_locks.py`.
- `scripts/tier_search.py` and report result 4: one tighter profile proves 40 % fewer cells.
- [design/snapshot-hash.md](../design/snapshot-hash.md): the SNAP-HASH proposal. `verification.md`: Core's block-connection checks with the unenforced ones marked.
Evidence:
- `sh tools/specfuzz/run.sh data/core-src/src 2026 20000` (Core c067aa71): `sigacc`, `sigcost`, `seqlock` 20,000 cases each, 0 mismatches (as the eleven earlier kinds; `nextany` informational).
- `tools/specfuzz/mutate_connect.sh 5 5000`: 16 wrong specs (lock off by one, wrong time base, 511 s unit, wrong bits and masks, version 1, P2SH and witness variants, flags), each caught by the fuzzer alone: 27 to 1,610 mismatching cases of 5,000; the unmutated spec 0.
- `STARKED_CONNECT_CASES=…/connect-2026.tsv zig build test -Dtest-filter="Core does"`: exit 0 on the 60,000 cases; exit 1 with one answer altered.
- Node, `STARKED_SURVEY_RULES=1` over 935,001–972,500: 37,500 blocks, 0 errors; sigop cost at most 79,599 (block 961,121; its legacy part alone is 75,068); 5,120,340 height locks, 0 not met; 6,988 time locks, 0 not met against `getblockheader` `mediantime`, the tightest met with 0 s to spare (block 937,433).
- `lake build`: "Build completed successfully (8929 jobs)"; `#print axioms` of `seqLockPair_eval`: propext, Classical.choice, Quot.sound. `zig build`: passes.
Problems / lessons:
- The first mutation run showed the fuzzer blind to lock boundaries (off by one, 511 s unit) and later to lock values above 2^15: random chains almost never land on a boundary. The generator now builds chains with a fixed time step and puts half the inputs at their boundary. A fuzzer with 0 mismatches says little until wrong specs are shown to fail it.
- A failed `lake build` leaves the old `.olean`, so a mutation caught by a `#guard` looked like "0 mismatches". The script now removes the examples and reports a failed build.
- **A public statement was wrong, from my draft** (Delving t/3070, post 6): "Blake2s is cheap to prove, SHA-256 much more costly". In these AIRs SHA-256 takes 72 × 188 = 13,536 cells per 64-byte block and Blake2s 88 × 406 = 35,728. Blake2s is used because it is native in the recursion circuits (D-007, D-030). Corrected in the follow-up draft (`~/Workshop/prove-any-chain/delving-3070-reply3.md`); the owner decides whether to post it.
- Earlier figure corrected: "1,816,618 height locks" (session 39) counted nonzero lock values only; with zero values there are 5,120,340.
Next: CONNECT-RULES step 2, height-based BIP68 in `block_coin` (AIR, witness, Lean soundness, negative tests); owner reviews and posts the Delving follow-up.

## 2026-11-19 · session 39 · Delving feedback: two unproven rules found; cost split measured; CONNECT-RULES designed

Who: Claude (agent, Opus 5.5 then Fable 5.2); owner: posted on Delving (t/3070) and replied; "skip, and push" (D-053); order "I'm ok with the order, I'm mostly interested in 1 to 3", "go ahead"
Roadmap: CONNECT-RULES backlog → Now (designed); COST-SPLIT done; SNAP-HASH added (Now); TIERS-2 added (backlog)
Done:
- D-053 (owner): NODE-BOOT step 2 skips background validation.
- Site: "Powered by Stwo, in Zig"; the status item names what is not checked (signatures, scripts, BIP68, full sigop cost) (7061c65, a3e06f5, 6beafc1).
- Found while answering ajtowns: BIP68 and the full sigop cost are not proven (`Spec/Block.lean:6` deferred them; M3b never took them). Said so on Delving and on the site.
- `survey`: `STARKED_SURVEY_NEEDS=1` (rows per component) and `STARKED_SURVEY_BIP68=1` (lock counts).
- [reports/2026-11-19-block-cost-split.md](../reports/2026-11-19-block-cost-split.md), [design/connect-rules.md](../design/connect-rules.md).
Evidence:
- Node, all 37,500 blocks, 0 errors in both runs: SHA-256 of block bytes 82.7 % of exact cells (55.3 % as proven), commitment 13.5 % (24.3 %), coin set 1.4 % (4.1 %); proven cells 2.6× exact.
- BIP68 in 279,962,123 inputs: 1,816,618 height locks; 6,988 time locks in 4,510 blocks.
Problems / lessons:
- A public claim ("every rule except signatures and scripts") was wrong because a Lean file's header deferred two rules to a milestone that did not list them. `verification.md` should list what is NOT enforced, rule by rule against `ConnectBlock`, not only what is.
- The owner's drafts and the Delving replies are in `~/Workshop/prove-any-chain/delving-3070-reply*.md` (outside the repo).
Next: owner on the two points of connect-rules.md § Needs the owner; then CONNECT-RULES step 1 (Lean spec, fuzz against Core, native check over the 37,500 blocks); SNAP-HASH write-up.

## 2026-11-12 · session 38b · NODE-BOOT step 1: verify-snapshot

Who: Claude (agent, Opus 5.5); owner: "yes" (start verify-snapshot), chose the rollback dump on the node
Roadmap: NODE-BOOT todo → in progress (step 1 done)
Done:
- `src/block/snapshot.zig`: Core's snapshot format v2, read coin by coin, decompressed and checked as Core's loader does (secp256k1 point decompression for types 4/5 via `std.crypto.ecc.Secp256k1`). `chainproof verify-snapshot` and `set-to-snapshot` (02385cc).
- `docs/guides/node-boot.md`.
Evidence:
- `zig build test -Dtest-filter=snapshot` → 5/5 passed.
- Test chain, D-051 and SEAL-T seals: VERIFIED. Tampers rejected: base 14 → `BaseMismatch`; set-8 as 15 → count, amount and height MISMATCH; script byte → `hash_serialized` MISMATCH; header 500 → `HeadersNotLinked`.
- Node: `dumptxoutset /data/bitcoin/utxo-972500.dat rollback=972500` (16:38–16:59 UTC, node back at 975,572) → 164,539,066 coins, `txoutset_hash 9f92d143…` (Core's own number, equal to the proven one).
- Node: `verify-snapshot` on that file → "VERIFIED: … is the proven coin set after block 972500 (00000000000000000001f945…)". 71.6 s, 496 MB RSS.
Problems / lessons:
- `verify-seal`'s argument parsing is duplicated in `verify-snapshot`; fine for now.
- The snapshot file is kept at `/data/bitcoin/utxo-972500.dat` (9.4 GB, mode 600, owner bitcoin) for the Core patch step. Delete it when that step is done.
Next: owner decision on the Core patch (background validation kept or skipped); TIP-ITER cost estimate.

## 2026-11-12 · session 38 · WEB-MEMBER deployed

- Pages: enabled by the owner (source "GitHub Actions"). Re-running the old failed deploy failed again ("No artifacts named github-pages": the build artifact had expired); a fresh `gh workflow run pages --ref main` deployed.
- R2 bucket `starked-bitcoin` (owner), public at `pub-94aee70efd7b44649d45a2c33f0ab6b1.r2.dev`; CORS limited to `https://starknet-innovation.github.io`.
- Upload from the node with rclone 1.60 (apt), bucket-scoped key in `~/.r2.env` (written by the owner, deleted after). A bucket-scoped key needs `no_check_bucket` (else 403 on bucket creation). 14.2 GB in about 2.5 min (after a full MD5 pass).
- Evidence: `curl <public>/set-972500.bin | sha256sum` on the node → `2b878bfd96084e4e…` (equal to the node's file); the index's sha256 `e27b8b97…` equal on both. Preflight from the Pages origin → 204 with `Access-Control-Allow-Headers: range`; `Range: bytes=0-15` → 206 `Content-Range: bytes 0-15/533084`; another origin → 403.
- Live: `node web/test/browser.mjs https://starknet-innovation.github.io/starked-bitcoin/ --ops <5 outpoints>` → seal "Verified in 0.5 s", then "5 proof(s) verified: 3 unspent, 2 absent".

---

## 2026-11-10 (session 37) — WEB-MEMBER without a server: coins looked up by byte range, Pages workflow
Who: Claude (agent, Opus 5.5), owner: "go ahead with option 2" (object storage plus GitHub Pages, no proof server)
Roadmap: WEB-MEMBER still in progress (code done on `web-member`; bucket and Pages setup are the owner's)
Done:
- `set_tree.SegIndex` v2 (`SBSEGIX2`: `HALF`, ends as u64, roots, last keys; `find`, `range`) and `memberInSegment` (a proof from one segment's bytes). `passSegments` now also returns last keys.
- `chainproof set-index`; `serve-member` uses the same `loadSegIndex`.
- wasm: `load_index` (roots must fold to the seal root), `locate`, `verify_segment` (built proof → `verifyMember`).
- Page: lookups by HTTP `Range` (`config.json`: `set`, `index`), and the server mode kept (`member`).
- `web/proofs/` (the seal and compact chain files, `SHA256SUMS`); `.github/workflows/pages.yml`; `web/test/serve.mjs` (Range + CORS); `web/README.md` rewritten (hosting, bucket setup).
Evidence:
- Node `set-index` on `set-972500.bin`: "7014 segments, HALF 16384, root f74e9573… = the pass's root (276.1s)", 8,390,772 KB max RSS, 533,084 bytes.
- `verify.mjs --range` (sparse local copy holding segments 0, 3000, 3001, 5027, 6177, 7013 from the node):
  - bridge coins `0f4e48…:0` and `3c5556…:1`: present (1.20243798 and 1.57088346 BTC);
  - `fff…f:7`: absent;
  - segment 3000's last key: present; the key above it: absent;
  - about 10 ms each; `000…0:0`: `NotBracketed`.
- Tampers: index root flipped gives `IndexRootMismatch`; the last key of segment 5026 flipped or a byte of segment 5027 flipped gives `NotInRoot`.
- `browser.mjs --ops` (headless Chrome): "Verified in 0.5 s", "5 proof(s) verified: 3 unspent, 2 absent".
- `serve-member` with the v2 index on the test chain: 3 proofs, `verify-member` "VERIFIED 3 proofs".
Problems / lessons:
- Set-file offsets exceed 4 GB: the index's ends are u64 (wasm32's `usize` is 32 bits).
- zsh doesn't word-split `$VAR`: an unquoted command in a variable ran nothing; use a function or an array.
- Pushed main 98e8a71..e91b289 (owner: "yes"). The Pages workflow needed two fixes:
  - `mlugg/setup-zig` is not on the org's allowed-actions list, so Zig now comes from ziglang.org with a SHA-256 check;
  - on x86_64, LLVM crashes building stwo-zig's host code generator (its `composition_aot_build.zig` imports a wasm-target `stwo_core` into a host module), so the build runs on `ubuntu-24.04-arm`. `macos-14` is not supported in the org.
- Run 3: build ✓ (2m32s, the seal verified by the built wasm); deploy ✗ "Ensure GitHub Pages has been enabled".
Next: owner: create the bucket, upload the set file and index from the node, set CORS and the `SET_URL`/`INDEX_URL` variables, enable Pages; merge `web-member`; then external review. Otherwise TIP-ITER.

## 2026-11-09 (session 36) — WEB-MEMBER built: the seal verified in the browser, coins checked against it
Who: Claude (agent, Opus 5.5), owner: "push, then ship 2"
Roadmap: WEB-MEMBER in progress (built and tested locally on branch `web-member`; node server and public host open)
Done:
- Pushed main 944c05a..98e8a71.
- `src/bin/webverify.zig` + `zig build web -Dtarget=wasm32-wasi`: the SEAL-T verifier as `webverify.wasm` (3.1 MB), with every pinned VK embedded. Exports `verify_seal` and `verify_member`; members are checked against the verified seal's root and last key. `build.zig` skips the prover's C kernels for wasm.
- `chainproof serve-member <set.bin> <work-dir> <port>`: an HTTP server answering `.sbmember` files, with a cached segment index (`set_tree.SegIndex`, `proveMemberIx`) checked against the pass root at start.
- `web/`: page, worker, `build.sh`, `test/verify.mjs` (Node) and `test/browser.mjs` (headless Chrome over CDP), `README.md` (build, test, deploy).
Evidence:
- `node web/test/verify.mjs …`: ok, 164,539,066 coins, 2,010,133,549,560,777 sat, root `f74e9573…`, 468 ms. The tip hash `0000000000000000000107ead0…4663` equals the node's `getblockhash 972501`.
- Tampers with the checksum recomputed: offsets 200 and 5000 give `WrongDigest`; 300000 and 600000 give `CircuitProofRejected`. A raw flip gives `ChecksumMismatch`; the D-051 seal gives `WrongSealKind`. These match the native results of session 32.
- `bridge-972500.sbmember` in wasm: 66 coins, 13,689,057,287 sat, 5 ms.
- `browser.mjs`: "Verified in 0.4 s", "66 proof(s) verified: 66 unspent, 0 absent".
- `serve-member` on `data/test-chain/e15`: 3 outpoints (present, below the first key, above the last), 1,275 bytes; `verify-member … --unpinned`: "VERIFIED 3 proofs: 1 unspent coins, 5000000000 sat". A bad outpoint gives 400.
Problems / lessons:
- wasm32-freestanding failed: the library links C kernels that need libc. wasm32-wasi in reactor mode (`_initialize`) with a stubbed WASI works. An export named `free` clashes with libc's.
- The first tip-hash display was byte-swapped per word; it is now checked against Core.
- Starting `serve-member` on the node was blocked by the auto-mode permission check: this is a long-running service on the owner's machine and needs the owner's go.
- The Chrome extension was not connected; headless Chrome driven over the DevTools protocol from Node worked (`--dump-dom` does not wait for the worker).
Next: the owner decides how to run `serve-member` on the node (private tunnel or a public reverse proxy) and where to host the static site; then external review before the public launch. Otherwise TIP-ITER.

## 2026-11-09 (session 35) — Roadmap for the usable proof; test-chain SEAL-T proved; `MmrT` discharged
Who: Claude (agent, Opus 5.5), owner: "Add 1 and 3 to the roadmap, in that order, and 2 in a backlog. Also add another item at the top of the roadmap: iterating from the tip. Then do the two optional iteams"
Roadmap: new "Now" section TIP-ITER, WEB-MEMBER, NODE-BOOT (todo); backlog STARKNET-PATH; SEAL-T's optional items done
Done:
- Roadmap (55b76f7): TIP-ITER, WEB-MEMBER, NODE-BOOT in that order at the top; STARKNET-PATH in the backlog.
- The test chain's SEAL-T seal (`prove-seal … data/test-chain/outT --unpinned --paths 32 …`) on a RunPod CPU pod, binary cross-compiled on the Mac; seal copied to `data/test-chain/outT/` (gitignored), with `pod-run.log`.
- `Circuit/HeaderShape.lean`: `fill`, `PubValidS`, `leaf_valid_S`, `pub_compose_S`, `node_composeS`, `TrustWH`, `htree_soundWS`, `planTree` (Lean mirror of `HT.mmrFold`), `planTree_fill`, `cnt_planTree`, `PubValidM`, `PubValidS.toM`, `chain_from_genesis_M`. `sealT_headerC` takes `PubValidM`; `sealT_soundW` drops `MmrT`/`HS`, takes `TrustWH`, and `PathNative` gains `plan`, `logs0`, `align` (`HCtx.logs`).
Evidence:
- Pod 1 (cpu5g, 16 vCPU, 64 GB): `prove-seal` killed ("Killed") at 61,899,568 KB sampled RSS. Pod 2 (cpu5m, 32 vCPU, 256 GB, $2.08/h): "seal proved: 81815337 variables, trace 2^25 (47.1s)", wall 60 s, peak sampled RSS 64,417,088 KB; `seal-15.bin` 610,117 bytes (sha256 `1ef97f58eeb33f9d…`), `sealvk.bin` 153 bytes.
- `verify-seal --unpinned`: "header chain plan checked: headers 0..970733; its root proof, genesis and block-hash paths verified in the seal", "VERIFIED blocks 0..15 as one sealed proof: the coin set after block 15 is 15 coins", 75,000,000,000 sat, `hash_serialized d6ab257d…`; pinned only: `VkNotPinned`. Tampers (resealed): proof byte `CircuitProofRejected`, amount `WrongDigest`, Merkle root `WrongDigest`; honest file VERIFIED again. Re-verified on the Mac (0.1 s). Both pods deleted; `list-pods` empty. Cost not read from billing (estimate under $0.50).
- `(cd lean && lake build)`: "Build completed successfully (8928 jobs)"; `#print axioms` of `sealT_soundW`, `sealT_headerC`, `planTree_fill`, `PubValidS.toM`, `htree_soundWS`, `leaf_valid_S`: `propext, Classical.choice, Quot.sound`; no `sorry`/`native_decide`/`bv_decide` in `HeaderShape.lean`.
Problems / lessons:
- The test chain's SEAL-T is a 2^25 trace (mainnet's is 2^24) and needed ~64 GB resident on Linux; the "~17 GB" estimate from the Mac was wrong. Size CPU pods for 2^25 at ≥ 128 GB.
- `/usr/bin/time` is absent on the RunPod pytorch image (its absence silently hid `prove-seal`'s output in the first run script); sample `ps -o rss=` instead.
- In zsh, an unquoted `$O` holding several ssh options is one word; use an array.
- `.leaf`/`.node` resolved to `StarkedAir.Tree` in the `HeaderTree` namespace; write `Circuit.BlockRec.Tree` in full.
Next: TIP-ITER design and compute estimate (status.md).

## 2026-11-09 (session 34) — D-052 accepted
Who: Claude (agent, Opus 5.5), owner: "cool, then validate it"
Roadmap: SEAL-T done (D-052 accepted)
Done:
- Pushed f42d5d5, ec0cfc6 (SEAL-T-LEAN). D-052 marked accepted in `decisions.md`; status, roadmap, verification ledger updated.
Evidence:
- `git status -sb`: `main...origin/main` after the push.
Next: optional: the test chain's SEAL-T proof (a pod); discharge `MmrT` in Lean.

## 2026-11-07 (session 33) — SEAL-T-LEAN: the SEAL-T seal's soundness composed in Lean
Who: Claude (agent, Opus 5.5), owner: "Go ahead with SEAL-T-LEAN"
Roadmap: SEAL-T-LEAN done (SEAL-T still awaits the owner's review of D-052)
Done:
- `Spec/MmrSub.lean` (f42d5d5): `sub_inclusionC` (a path to an inner node), `mmr_sub`/`mmr_subC` (an aligned block of `2^k` leaves is a node of the canonical MMR, the perfect tree over it), `mmr_sides_eq` (sides depend on the leaf count only).
- `Circuit/ChainSealTPaths.lean` (f42d5d5): `sealT_headerC` (paths + header chain: genesis leaf, every child's root = `rootFrom` of the chain's block hashes at its position, or a named node-hash collision), `pathOk_steps`, `tState_eq`, `rootFrom_bal`, concrete path registers (`cReg`, `cLeaf`, `sealT_gpathC`, `sealT_cpathC`, `cLeaf_holds`).
- `Circuit/ChainSealCompose.lean`: `seal_core` (the D-051 proof's body, from the shared parts, the key identities, the range words and the message after them); `seal_soundW` now a wrapper over it (statement unchanged); `seal_core` also states `x i (17 + k)` is the `rest` preimage's register.
- `Circuit/ChainSealTCompose.lean`: `sealT_soundW`.
Evidence:
- `(cd lean && lake build)`: "Build completed successfully (8927 jobs)"; `#print axioms` of `mmr_subC`, `sealT_headerC`, `seal_core`, `seal_soundW`, `sealT_soundW`: `propext, Classical.choice, Quot.sound`; `grep -rnE "\bsorry\b|native_decide|bv_decide" lean/StarkedAir`: no matches.
- Zig: the verifier's height word is `n_headers − 1` (`chain_seal.zig`: `HeaderCountMismatch` unless `height + 1 = n_headers`), as `sealMsgT` states.
Problems / lessons:
- `rfl` on `partsT` projections works only in the left-associated form `partsT` builds; `simp only [List.append_assoc]` before `rfl` breaks it (state the flat form, then a regrouped corollary).
- `tauto` on membership in `chainSealT`'s ops timed out; `List.mem_append_left` 12× (`mem_chainSealT_hc`) is instant.
- Named collisions must be over concrete pairs: the paths' registers are fixed via `chainOuts`' last `next` (`chainOuts_getElem_last`), not existentials.
Next: owner review of D-052; optional: the test chain's SEAL-T proof (~17 GB).

## 2026-11-06 (session 32) — SEAL-T proved on mainnet, verified, VK pinned
Who: Claude (agent, Opus 5.5), owner: "go on, and work on this machine", then "memory is free, have at it"
Roadmap: SEAL-T proved on mainnet (SEAL-T-LEAN open); D-052 still proposed
Done:
- Mainnet SEAL-T seal 935,001–972,500 (`prove-seal … data/seal972/outT --paths 32 …`), verified, its VK pinned as `vk/epoch/sealt-935001-972500.vk` (`build.zig`, `chainproof.zig` `pinned_vks.seal`).
- `chainproof setup-seal-vk … [--paths D <header-vk>]`: the SEAL-T VK from public inputs (header root's configuration via `CS.sharedOfId(vk.node)`).
Evidence:
- `prove-seal`: "seal proved: 69531575 variables, trace 2^24 (130.6s)"; `/usr/bin/time -l`: 141.48 s real, 14,268,547,072 bytes max RSS; `seal-972500.bin` 631,231 bytes; same coin-set facts as D-051 (164,539,066 coins, 2,010,133,549,560,777 sat, root `f74e9573…`).
- `verify-seal` (pinned): "seal VK …: pinned (vk/epoch/sealt-935001-972500.vk)", "header chain plan checked: headers 0..972501; its root proof, genesis and block-hash paths verified in the seal", "seal verified … (0.2s)", tip height 972501, chainwork `0x1519b7ed4870c6c731710df1c`.
- `setup-seal-vk <tmp> data/seal972/outT/chain-972500.bin vk/epoch/join-935001-972500.vk data/seal972/passes/s972500 --paths 32 data/store/mainnet-q70-p26-l20.vk`: "seal VK remade: trace 2^24 (2.4s); it equals the pinned one" (2.9 s, 10.0 GB RSS).
- Tampers (copy in `data/seal972/outTamper`, sha256 checksum recomputed): bit flips at body offsets 200, 5000 → `WrongDigest`; 300000, 600000 → `CircuitProofRejected`; without recomputing the checksum → `ChecksumMismatch`; D-051 VK + SEAL-T file and the reverse → `WrongSealKind`; D-051 seal with its pinned VK still `VERIFIED`.
Problems / lessons:
- The proof needs ~14.3 GB resident; it ran once ~15.7 GB was free (an earlier attempt at ~11 GB free was stopped by the watchdog at <1 GB).
Next: SEAL-T-LEAN (compose `ChainSealTSound` into `seal_soundW` with the header tree's trust and `Spec.Mmr.mmr_inclusionC`); owner review of D-052.

## 2026-11-06 (session 31) — SEAL-VK-SETUP, BLOCK-VK closed, SEAL-T built and its gadgets proven (not yet proved on a chain)
Who: Claude (agent, Opus 5.5), owner: "push and go for it, don't stop until you're done or you need me"; mid-session "low memory on the machine", then "do the SEAL-T Lean gadget proofs"
Roadmap: SEAL-VK-SETUP done; BLOCK-VK closed; SEAL-T in progress (D-052 proposed)
Done:
- Pushed da95ec7 (SEAL-LEAN).
- `chainproof setup-seal-vk` (cdf3d40): the seal VK from public inputs (the heads' child counts, the join's and set tree's configurations from their proofs' requests accepted only under the pinned VKs, the program); mainnet: equals `vk/epoch/seal-935001-972500.vk` byte for byte.
- BLOCK-VK closed (0af91dc): `verify-block` reads no block VK; no mainnet `blockvk.bin` exists (the node has none); the wide trees' leaf identities are in the pinned tree VKs.
- SEAL-T (D-052): `Circuit/ChainSealT.lean` (`chainSealT ms gen D`: the header chain root child, the genesis checks, `T`, MMR paths of `D` steps for genesis and every epoch child, the tip, height, chainwork and paths' sides in the output), exported `airs/chain_seal_t32_{16_16,1_2_3_genesis}.json`; Zig: `chain_seal.zig` (T variant of the layout, `expectedT`, `pathPubs`, `buildCircuit`, `prove`, `verify`, VK `SBSEALVT`, file `SBSEAL02`), `ER.openHead`/`EJ.replay` with an optional `T`, `store.rootExpect`, `chainproof prove-seal`/`verify-seal --paths D`; `Circuit/ChainSealTSound.lean` (path steps, paths as `Spec.Mmr.pathRoot`, packing, the header child, genesis checks, the program's parts, `T`, every path ending at `T`, key, output digest).
Evidence:
- `setup-seal-vk /tmp/… data/seal972/out/chain-972500.bin vk/epoch/join-935001-972500.vk data/seal972/passes/s972500`: "seal VK remade: trace 2^24 (3.7s); it equals the pinned one" (8.9 s, 6.3 GB); an unpinned join VK: `VkNotPinned`.
- `(cd lean && lake build)`: "Build completed successfully (8924 jobs)"; `#print axioms` of the SEAL-T theorems: `propext, Classical.choice, Quot.sound`; no `sorry`. `LAKE=~/.elan/bin/lake scripts/check_air_drift.sh chain_seal_t32_16_16 chain_seal_t32_1_2_3_genesis chain_seal_16_16 chain_seal_1_2_3_genesis`: all ok. `zig build -Doptimize=ReleaseFast`: builds.
- Test-chain `prove-seal … --paths 32`: the chain replayed and the five set children verified, then the process stopped (`time: command terminated abnormally`, 413 s, 7.1 GB RSS) while the owner's Mac was short of memory; not rerun.
Problems / lessons:
- `scripts/check_air_drift.sh` needs `LAKE=~/.elan/bin/lake` in shells without lake on `PATH` (it reports DRIFT for every file otherwise).
- `seal` is a Lean keyword (a structure field cannot be named so).
Next: prove SEAL-T on the test chain on a machine with free memory, then mainnet; pin; SEAL-T-LEAN.

## 2026-11-05 (session 30) — SEAL-LEAN: the seal's soundness as one Lean statement
Who: Claude (agent, Opus 5.5), owner: "do SEAL-LEAN next, don't stop" (and D-051 accepted and pushed, d8b53cd)
Roadmap: SEAL-LEAN done
Done:
- `lean/StarkedAir/SetPass/PassChainW.lean`: `stree_soundW`, `pass_chainW`, `set_root_soundW`: the set tree and pass statements with the collision named (`segOf`, `spairs`, `linkPairs`, `setPairs`), from `SatC`. Found: `set_root_sound`'s `∨ Collision` is vacuous (`RecCR.collision_true`), so composing with it would have said nothing.
- `lean/StarkedAir/Circuit/ChainSealCompose.lean` builds on the new `Circuit/ChainSealSet.lean`. The set-side file reads a set child as a pass: `pbOf`/`pfOf`, `inVec_words`/`outVec_words`, `setOpen_summ` (the 48 limbs are `summ2 pb pf R`), `setOpen_begin` (`EncIn` of `begin 1 count`), `setOpen_finish` (the in-circuit compression is `hashBlocks` of the final Blake2s state), and the end facts' words.
- `seal_soundW` is in `Circuit/ChainSealCompose.lean`. It needs the chain's `TrustEW`, the set trees' `TrustW`, the seal's circuit trust and the verifier's `sealMsg`. It concludes `c.Valid` and, per epoch, `EpochOk`: `rest`'s preimage, the end and start passes under the epoch challenge's fractions, the finishes equal to `fin`/`prev`, `SE.sums = s + SB.sums`, and the ranges. It also concludes `EndOk`, so `W` holds the last end set's facts. The alternative is `Collides (sealPairs …)`.
- Docs: chain-seal.md § Soundness, verification.md (a proven row and the trusted row updated), roadmap, set-pass.md, set-membership.md, status.md.
Evidence:
- `(cd lean && lake build)`: "Build completed successfully (8922 jobs)". `#print axioms` gives `propext, Classical.choice, Quot.sound` for `seal_soundW`, `set_root_soundW`, `setOpen_finish` and `setOpen_begin`. `grep -rnE "\bsorry\b|native_decide|bv_decide" lean/StarkedAir` finds no matches. The docs checker reports 0 errors outside data/.
Problems / lessons:
- `set P := parts ms gen` does not fold terms produced later by lemmas. Pass explicit P-form arguments (`checks_epoch (opens := P.opens.map (·.res)) …`) or use `rw [← hP]`.
- The composed theorem needs `set_option maxHeartbeats 4000000`. Using `rfl` on `summ2` terms unfolds Blake2s and exhausts recursion, so rewrite to syntactic equality first.
Next: SEAL-T (the header root and `T` paths in-circuit); owner: push `main`.

## 2026-11-04 (session 29) — The chain seal: one proof over the chain of epochs and its coin sets, mainnet sealed on a laptop
Who: Claude (agent, Fable 5.1), owner: "do everything that needs to be done to complete our goal, don't stop" (the goal: status.md's next step, fold the balance and the header root into the join)
Roadmap: SEAL done (D-051 proposed); SEAL-LEAN, SEAL-T, SEAL-VK-SETUP opened
Done:
- `lean/StarkedAir/Circuit/ChainSeal.lean`: the seal program `chainSeal ms gen` (the last join at hook 0, the set-pass roots at hooks 1…S; `acc` and every `rest` opened; each set root's summary opened to its pass's start and final state vectors under the epoch's challenge, with `α^0…α^25` by coordinates; the count from its bytes; the Blake2s finish of each pass to the digest the epoch root bound (`compressFinal`, a new gadget: one compression from a chaining value with the last flag, the pending bytes masked past `plen`, the counter as two words); the balance limb by limb; the counts and heights by `lt30`; the key over every child; a 63-word output message with the end set's count, amount, height, Merkle root and the SHA-256 state digests). Exported as `airs/chain_seal_16_16.json` (mainnet) and `airs/chain_seal_1_2_3_genesis.json` (the test chain); `scripts/check_air_drift.sh` maps them.
- `src/recursion/chain_seal.zig`: the circuit from the program (external values in the Lean layout), the native view `expected` (every check, the same values), `prove` (CPU, natural size), the seal VK and file (the heads, the set VK, each set child's public part, the proof), `verify`; `EJ.replay` factored out of `verifyChain`; a child's verifier configuration from its proof's request (`sharedOf`). `chainproof prove-seal` / `verify-seal`; the seal VK pinned (`vk/epoch/seal-935001-972500.vk`, `pinned_vks.seal`).
- `lean/StarkedAir/Circuit/ChainSealSound.lean`: 27 theorems, standard axioms: the children's digests and hooks, `rest`, `acc`, the constants, the challenge expansion, bytes and the count, packing, the one-hot and mask, the counter, `compressFinal_sound` (= RFC 7693 `F`), the program's parts, key and output digest, and the checks (`checks_join`, `checks_links`, `checks_genesis`, `checks_epoch`).
- Docs: [chain-seal.md](../design/chain-seal.md) (new), D-051, README map row, set-pass.md step 7, ir.md, verification.md (a proven row and a trusted row), roadmap; `scripts/test_chain_seal.sh` (new); `scripts/test_chain_set_pass.sh` fixed for the twelve-component set system (its nine logs predated D-050; the tree component needs `treeLog(6)` = 13).
Evidence:
- Test chain (Mac, `scripts/test_chain_seal.sh`'s commands): the five passes re-proved at logs 11,8,6,6,11,10,12,11,12,10,12,13 (23–35 s each); `prove-seal … --unpinned e3:3 e8:8:4:… e15:15:9:…`: "seal proved: 69078170 variables, trace 2^24 (213.8s)", 14.4 GB peak RSS, `seal-15.bin` 583,149 bytes; `verify-seal`: "VERIFIED blocks 0..15 as one sealed proof: the coin set after block 15 is 15 coins", 75,000,000,000 sat, `hash_serialized d6ab257d…` (the set-file path's). Three resealed tampers rejected: a proof byte (`CircuitProofRejected`), the end set's Merkle root (`WrongDigest`), the end set's amount in its public final state (`WrongDigest`); the honest file verifies again.
- Mainnet (Mac, inputs fetched from the node: `join972b/out/{chain-972500.bin,joinvk.bin}`, both tree VKs, the four `pass.bin`/`setvk.bin`, the compact header chain): `prove-seal data/store/mainnet-q70-p26-l20.vk data/store/mainnet-to-972502.compact.sbchain data/seal972/out e945:945000:935001:… e972:972500:945001:…`: four set children verified under their epochs' challenges (164,241,311; 165,215,167; 165,215,167; 164,539,066 coins); "seal proved: 56430762 variables, trace 2^24 (170.3s)", 10.0 GB peak RSS (M4 Pro, 24 GB); `seal-972500.bin` 631,181 bytes; "SEALED blocks 935001..972500 … 164539066 coins, 2010133549560777 sat, Merkle root f74e9573…".
- `verify-seal` on the Mac with no `--unpinned`: join, seal, set and both tree VKs "pinned"; "seal verified: ONE proof for blocks 935001..972500 (2 epochs) and their coin sets, every check in-circuit (0.2s)"; "start set after block 935000: Core's assumeUTXO hash_serialized"; VERIFIED, 164,539,066 coins, 2,010,133,549,560,777 sat, highest coin at 972,500, `hash_serialized 9f92d143…` (Core's). On the node (`chainproof-seal`, aarch64 cross-build; `setgpu/verifyseal972.log`): the same, 1.4 s.
- `zig build test -Doptimize=ReleaseFast --summary all`: "139/140 tests passed; 1 skipped" (the new seal-programs test included). `(cd lean && lake build)`: "Build completed successfully (8919 jobs)". `#print axioms` of the 27 new theorems: `propext, Classical.choice, Quot.sound` (`setChild_hook`: `propext`). No `sorry`. `scripts/check_air_drift.sh chain_seal_1_2_3_genesis chain_seal_16_16`: both "ok", and the Lean-side refactors (`NS := SetTree.NS`, the challenge result as one map) left the JSON byte-identical.
Problems / lessons:
- The test chain's set passes were stale (pre-D-050 summary of 32 limbs): `verify-chain --set-proofs` on them now fails with `NonCanonicalPublicInput`. Re-proving needs twelve logs; the script is fixed.
- The set tree's production FRI is fold 1 (`BF.circuitFri`) where the epoch layers' is fold 4 (`BT.circuitFri`): a seal verifier must compare each VK with its own layer's constant.
- No SHA-256 gadget exists in the glue language, so `hash_serialized` stays a native finish over the public final state; the seal commits to the Blake2s digest of the SHA-256 state instead.
- The node is back at 16 GB / 4 vCPU; the seal proved on the Mac (10 GB) and the node only verifies.
Next: SEAL-LEAN (compose with `chain_verifyW` and `set_root_sound`); SEAL-T (the header root and the `T` paths in-circuit); owner: review D-051 and the pinned seal VK, push `main`.

---

## 2026-11-02/03 (session 28) — The fourth set pass on an H200: chain, sets and bridge coins verified together, no set file
Who: Claude (agent, Fable 5.1), owner: "Ok go ahead and run the 945 pass on an H200"; "make sure to connect to the pod from the distant box" (owner travelling)
Roadmap: SET-PASS done (4 of 4 real passes); SET-MEMBER bound to the chain proof
Done:
- The set after 945,000 proved under epoch 2's challenge (`ch-972500`) on H200 pod `de23srai6gbh7o` (secure, EUR-IS-4, $5.29/h, 12 vCPU, 251 GB): 7,040 segments at the halved logs, then the set tree; pass files on the node in `/data/replay/setgpu/passes/s945000c2/`; `tree972/pass-945000` relinked to it.
- The run was driven from the node (`/data/replay/setgpu/node945.sh`, pod side `run945.sh`): inputs pushed, build, byte check, pass, follow, fetch, verify, pod deletion at the end or at a 22 h deadline. The pod built from the node's d81848a tarball plus `main-15e6705.patch.gz` (set-tree leaf fix, `--keep-going`, VK pin, scripts).
Evidence:
- Segment 0 device vs CPU: byte-identical (`== SET CHECK OK`, 20:22–20:37 UTC). Segments: 7,040 proved, 15 CPU-checked byte-identical, 33,556 s (4.77 s/segment wall, 3.67 s device). Tree: 14,079 proofs in 9,506 s (GPU 6,923 s). Pod `verifyPass`: VERIFIED, 165,215,167 coins, 2,001,539,802,990,101 sat, `hash_serialized 5b2b0df7…` (the rehearsal's value), digest `fd9f3d57…`.
- Node, pinned VK: `chainproof-setvk-pin verify-set passes/s945000c2 tree972:972500:945001:out935/set-945000.bin`: "set VK …: pinned (vk/epoch/set-l22.vk)", VERIFIED (`setgpu/verifyset945c2.log`).
- Node: `verify-chain mainnet-q70-p26-l20.vk tip/mainnet-to-972502.sbchain join972b/out --set-proofs --members setgpu/passes/bridge-972500.sbmember --witness-script <3-of-5> join972b/e945:945000:935001:… tree972:972500:945001:…` with every VK pinned and **no `--unpinned`**: chain proof verified (headers 0..972501, 9.0 s); ONE proof for blocks 935,001..972,500; start set = Core's assumeUTXO `hash_serialized`; epoch 935,001..945,000 balanced (165,215,167 coins, 68,633,620 inputs spent); epoch 945,001..972,500 balanced (164,539,066 coins, 211,328,503 inputs spent); "VERIFIED blocks 935001..972500 as one chain proof, sets by set-pass proofs"; total 2,010,133,549,560,777 sat; "VERIFIED 66 proofs: 66 unspent coins, 13689057287 sat under the witness script" (`setgpu/final945c2.log`). rc=0.
- RunPod: pod deleted by the node (HTTP 204, 08:47 UTC), `list-pods` empty; billing for the pod $74.17 ($73.89 GPU, $0.27 disk; 17:58 UTC 11-02 to 08:47 UTC 11-03).
Problems / lessons:
- Data entering the pod through its exposed SSH port is capped near 1 MB/s whatever the source or stream count; the pod's own outbound downloads run at ~93 MB/s. Letting the pod pull from the node needs a credential on the pod (a key on the node, or agent forwarding), which this agent's permission classifier refuses; the node's firewall allows no other port. The 14.3 GB set therefore went in by `rsync --compress-choice=zstd` (1.6×), ~1.9 h; the build overlapped. For the next run the owner should decide a pull path (e.g. a deploy key for the pod on the node, removed afterwards), which would cut ~2 h ≈ $10 per pass.
- The H200 SXM was out of stock on 12.8/12.9 hosts; a CUDA 13.2 host ran the cu12.8 image and nvcc fine.
- `pkill -f <pattern>` over ssh kills the ssh command itself when the pattern appears in it: use `[x]` bracket patterns.
- Session-numbering note: the two "session 25/26, branch gpu-set" entries of 2026-10-28 are the GPU sub-agent's; the main line's sessions are 25 (10-29), 26 (10-30), 27 (11-02), 28 (this).
Next: push `main` (owner, D-016); fold the balance check and the header root into the join (one proof for everything); BLOCK-VK; SET-VK-SETUP; profile `verify-chain`; decide the data path for future set passes.

---

## 2026-11-02 (session 27) — Hygiene: `gpu-set` merged into main, worktrees and merged branches removed, set VK pinned, docs refreshed
Who: Claude (agent, Fable 5.1), owner: "Do the hygiene pass now."
Roadmap: SET-PASS (3 of 4 passes; VK pinned), SET-MEMBER done, BLOCK-REC done, UTXO done at epoch scale, PROOF-STORE done; backlog BLOCK-VK and SET-VK-SETUP added
Done:
- `main` fast-forwarded to `rec/epoch-root` (21f7c1c) and `gpu-set` merged (27fc228): the CUDA set-pass prover is on the main line. The code merged cleanly; log.md keeps both branches' entries in date order (the two "session 25/26, branch gpu-set" entries of 2026-10-28 sit between sessions 24 and 25 of the main line).
- Worktrees `starked-bitcoin-{gpu,gpuwide,gpuwit,node,ram,survey,gpuset}` removed (all merged; `-ram` only had a deleted `data/sample10.csv.gz` and untracked data); 24 fully merged local branches deleted. Left: `main`, `rec/epoch-root` and `gpu-set` (both merged, kept until the push), `backup/pre-author-rewrite`.
- Set-pass VK pinned: `vk/epoch/set-l22.vk` is the `setvk.bin` the three real passes wrote on the node (sha256 `84402820…`, identical for s935000, s945000 and s972500; max component log 22, leaf trace log 23); `pinned_vks.set` in `src/bin/chainproof.zig`, the embed list in `build.zig`; docs in set-pass.md, gpu-cuda.md and verification.md.
- README status table, roadmap rows (PROOF-STORE, UTXO, BLOCK-REC, new SET-PASS and SET-MEMBER, backlog BLOCK-VK and SET-VK-SETUP) and status.md rewritten; session 26 (2026-10-30) logged below from git, the node's logs and session notes.
Evidence:
- `zig build test -Doptimize=ReleaseFast -Dtest-filter=…` on 27fc228 + the VK pin: `membership` 3/3, `"set segments"` 5/5, `"set tree"` 6/6, all exit 0.
- `git worktree list`: only `~/Workshop/starked-bitcoin` (main). `git status --short` before the docs commit: only the files named above.
- `lake build`: Build completed successfully (8,917 jobs). No `sorry`/`native_decide`/`bv_decide`. `#print axioms` on the 15 theorems of status.md's list: propext, Classical.choice, Quot.sound. `scripts/check_air_drift.sh` (new): all 88 `airs/*.json` ok (AIRs and circuit programs), exit 0.
- `zig build -Doptimize=ReleaseFast` (Mac, 62 s) and `-Dtarget=aarch64-linux-gnu -Dcpu=neoverse_v1` (66 s) with the pin. On the node, `chainproof-setvk-pin verify-set setgpu/passes/s972500 tree972:972500:945001:out935/set-945000.bin` without `--unpinned`: "set VK …/setvk.bin: pinned (vk/epoch/set-l22.vk)", VERIFIED, 164,539,066 coins, `hash_serialized 9f92d143…`.
- `python3 ~/.claude/skills/document/scripts/check_docs.py .`: 0 errors outside `data/core-src` (Core's own broken links in the gitignored checkout; 30 of them), the six formerly unreachable docs now in the README map.
Problems / lessons:
- `git worktree remove` refuses a worktree that contains the stwo-zig submodule unless `--force`, even when clean.
- Background shells in this agent harness don't have elan on PATH: call `~/.elan/bin/lake`.
- The set VK can't yet be remade from public inputs (backlog SET-VK-SETUP): what is pinned is what the runs produced, checked identical across the three passes.
Next: the missing pass (the set after 945,000 under epoch 2's challenge `ch-972500`, ≈ $55 on an H200, owner's go), then the node's `/data/replay/setgpu/final972.sh`; push `main` (owner's go, D-016).

## 2026-10-30 (session 26) — Set pass after 972,500 proved; the final check stopped at epoch 2 (`WrongDigest`): the 945,000 set needs its second challenge
Who: Claude (agent, Opus 5.5), with the owner (chose to stop rather than re-run; ≈ $55 declined for now). Written on 2026-11-02 from git, the node's `/data/replay/setgpu/final972.{sh,out}` and session notes: no log entry was written that day.
Roadmap: SET-PASS 3 of 4 passes done; SET-MEMBER verified on a real pass
Done:
- 21f7c1c: `verify-chain --set-proofs --members [--witness-script]`: the coins checked against the chain-proven final set in one command, no set file on the verifier's side.
- fc4d32c (`gpu-set`): `cuda-set --keep-going`; the component is named when plan admission fails.
- Pod A (H200, `/root/run972.sh`): the pass after 972,500 (7,014 segment files, device witness) proved under epoch 2's challenge `ch-972500`; on the node `verify-set`: VERIFIED, 164,539,066 coins, 2,010,133,549,560,777 sat, highest coin height 972,500, digest `77a0de28…`, `hash_serialized 9f92d143…` (Core's).
- The 66 strkBTC-bridge outpoints (`setgpu/bridge972.ops`) proved into `setgpu/passes/bridge-972500.sbmember` (72,417 bytes); under the 3-of-5 P2WSH `00208e4e98…9754b`, 13,689,057,287 sat unspent in the set after 972,500, verified against that pass alone.
- Pod A deleted; `list-pods` empty; the set-pass pods of 2026-10-28..30 billed $118.06 in all.
Evidence:
- `final972.out` on the node: chain proof verified (headers 0..972501, 9.3 s); join and tree VKs pinned; epoch 935,001..945,000 balanced from the set-pass proofs (165,215,167 coins after 945,000; 68,633,620 inputs spent); then `error: WrongDigest` at epoch 945,001..972,500.
Problems / lessons:
- The set after 945,000 closes epoch 1 and opens epoch 2, so D-048 asks for its fraction sum under both challenges: four passes. The two H200 pods of 2026-10-29 proved s935000 and s945000 under epoch 1's challenge only, and `final972.sh` then pointed epoch 2's `pass-945000` at that pass; a pass digest commits to its challenge, hence `WrongDigest`. The agent that scheduled the pods missed the two-challenge rule it had itself recorded in D-048. What stands: all three passes verified on their own, epoch 1 balanced, the 66 coins against the 972,500 pass. What is missing: epoch 2's balance, hence the chain-level check and the binding of the 66 coins to the chain proof.
- Until the missing pass is proved, change no AIR and nothing in the challenge derivation, or the three existing passes go stale too.
Next: prove s945000 under `ch-972500` (≈ $55 on an H200; owner's go), then rerun `final972.sh`.

---

## 2026-10-29 (session 25) — Membership: several UTXOs per file, `--witness-script`
Who: Claude (agent, Opus 5.5), owner: "build the witness check script yes. Don't bother with the scan. But do make it possible for a verifier to check various UTXOs at the same time"
Roadmap: membership (D-050) CLI extended; no AIR or Lean change
Done:
- `set-member` takes several outpoints into one file (`set_tree.proveMembers`, `encodeMembers`, segment roots
  once); `verify-member` takes several files, verifies the pass once, totals the unspent coins, rejects an
  outpoint twice; `--witness-script <hex>`: each coin must pay to the script's P2WSH, multisig decoded.
  New argument order: `set-member <set.bin> <work-dir> <out> <txid>:<vout>...`.
- On `gpu-set` (eb1d3d3, pushed): set-tree leaves 32 s -> 0.8 s (preprocessed root once per pass).
Evidence:
- `zig build test -Dtest-filter=membership`: 3/3 (P2WSH of the strkBTC 3-of-5 equals its on-chain
  scriptPubKey; multisig decode; several proofs round-trip and verify on set-1000).
Problems / lessons:
- A completeness claim ("the multisig holds exactly X") needs more than membership proofs; documented.
- `verify-chain --set-proofs --members <files> [--witness-script]`: coins checked against the chain-proven
  final set in the same command (no set file on the verifier's side). `set-member` maps the set file
  (7e4f141; on the node 4 outpoints in 4.6 min, 8.7 GB).
Next: run the CLI on the rehearsal pass and on the set after 972,500 once its pass is proved.

## 2026-10-28 (session 26, branch gpu-set) — Set pass device witness: hash gadgets and tree 0 on the GPU
Who: Claude (agent, Opus 5.5), owner-approved items A and C of the H200 profile (ingress 7.8–9.1 s of 12.7 s)
Roadmap: coin-set pass (D-048) step 6: device witness built and host-checked; not yet run on a GPU
Done:
- `witness.zig`: generic `b2_gadget` and `sha_gadget` kernels, `SetInputs`, `Plan.initSet` (with the block's
  `sha_words` and `pre`); `prover.Input.set_witness`, `Prepared.initSource`, `hostTraceTreesFor` per column;
  `set_seg.buildAtOpts(.skip_gadgets)` and `Built.gadgets`; `cuda-set` uses it (`--host-witness` for A/B);
  `prove_set.sh stages`; gpu-cuda.md § Set pass (device witness, H2D table, runbook step 1b).
- C as tree 0 generated on the device (`pre`), not kept resident: no cross-transaction slot in the runtime.
Evidence:
- `zig build cuda-test -Dcuda=true -Doptimize=ReleaseFast`: 20/21 (1 optional skipped), including the new
  gadget-kernels = host witness (set-170 segments 0, 12, 24; set-1000; mutations; `STARKED_SET_WITNESS_LARGE`
  at 2^17–2^19 also run) and the whole `.trace_generation` = CPU storage order; block witness tests unchanged.
- `cuda-archive-plan` (107 sources), `cuda-check`, `zig build test` on "set tree"/"set segments" (9/9),
  `scripts/test_cuda_set_mock.sh` (byte-identical to prove-set). Planned H2D per halved segment 1.76 GiB (was 21.5).
- `cuda-set --host-only`, quartered set-1000 segment: witness 0.30 s vs 9.9 s with `--host-witness`.
Next: on a pod, `prove_set.sh check` then `prove_set.sh stages` (byte identity, H2D and stage times), then the passes.

## 2026-10-28 (session 25, branch gpu-set) — GPU set pass prepared: kernels, cuda-set, cuda-set-tree, runbook
Who: Claude (agent, Opus 5.5), delegated by the session working on set-pass step 6
Roadmap: coin-set pass (D-048) step 6: GPU code built and host-checked; no GPU run yet
Done:
- `gpu/cuda_aot/` holds the set system's kernels too (`catalog.Product`; shared AIRs once), regenerated
  for the current `set_mt`/`set_lw`; `cuda-set` (segments, resident prover, host witness), `cuda-set-tree`
  (tree, circuit prover; GPU part shared with `cuda-epoch-tree` in `circuit_gpu.zig`), `chainproof
  set-challenge`, `set_seg.advance`, `set_tree.outState`/`tasks`/per-proof files,
  `scripts/pod/prove_set.sh`, `scripts/test_cuda_set_mock.sh`; runbook in gpu-cuda.md § Set pass.
Evidence:
- `zig build cuda-test -Dcuda=true -Doptimize=ReleaseFast` (catalog drift and host C++ parity for both
  systems, set plans/transcript = CPU proof, set LogUp kernels = interactionTrace, arenas),
  `cuda-archive-plan`, `zig build test` on "set tree"/"set segments", `scripts/test_cuda_set_mock.sh`
  (mock files byte-identical to `chainproof prove-set`, verify-set OK, resume).
Problems / lessons:
- Production set logs need a ~152 GiB arena: halved or quartered logs for H100/H200.
- The host witness (single-threaded) will bound the pass, not the device: device generators next.
- On this Mac, after the rebase, something outside the build deleted each new ReleaseFast `cuda-set`
  binary within seconds (zig-out and the cache; ReleaseSafe builds stayed); the mock test ran with
  ReleaseSafe drivers. Not seen before the rebase; cause unknown.
Next: on a pod, `prove_set.sh check` (byte identity of one segment), then a timed `--first 300`, then the passes.

## 2026-10-27 (session 24) — Membership (D-050): Merkle root over the set, proven in Lean
Who: Claude (agent, Opus 5.5), owner: "go ahead. You can also proceed with the GPU run"; "keep going"
Roadmap: coin-set pass membership (D-050) done in Lean and Zig; GPU set prover prepared (branch `gpu-set`)
Done:
- 9c39156: the segment system grows to twelve components (`set_lw`, `set_lc`, `set_mt`); the set tree folds
  segment roots; membership proofs and CLI (`set-member`, `verify-member`); link layer for twelve components.
- 7ae5497: `set_mt` soundness (`node_ok`, `root_ok`); `set_mt` now range-checks `1 ≤ HALF ≤ 2^24` (found in
  the proof: `HALF` was only bound through `2·HALF − cnt`, which can wrap mod `P`).
- This commit: `set_lw` (`LWSound`), the leaf link (`LeafLink`: walker words are the leaf message's,
  compressions chain per record, the last block yields `Blake2s-256(key(r − 1) ‖ encRec(r))`), `set_seg_root`
  (a segment's public root is `segRoot HALF last seg`), and `set_root_sound` with the root: the pass root is
  the fold, in the verifier's shape, of the segments' Merkle roots (`passRoots`). `EncIn` now requires zero
  last-key bytes without a last record.
- Branch `gpu-set` (6ce1c9d, by a sub-agent, not pushed, not run on a GPU): AOT kernels for the set AIRs,
  `cuda-set`, `cuda-set-tree`, runbook. Built against 9c39156, so its kernels need regenerating for 7ae5497.
Evidence:
- `lake build`: Build completed successfully; no `sorry`/`native_decide`/`bv_decide`; `#print axioms` of
  `set_seg_sound`, `set_seg_root`, `set_root_sound`: propext, Classical.choice, Quot.sound; JSON drift: none.
- `zig build test -Dtest-filter="set segments"` and `"set tree"`: 4/4 each (membership test on set-1000).
Problems / lessons:
- The GPU agent found the production set logs need ~152 GiB of device memory: a GPU run needs halved logs
  (H100 NVL / H200) or smaller; the single-threaded host witness will set the pace.
Next: rebase `gpu-set` on main, regenerate its kernels, then a timed GPU run (price stated first).

---

## 2026-10-27 (session 23) — Coin-set pass step 3 done: the segment system's soundness
Who: Claude (agent, Opus 5.5), owner: "Go for it. Don't stop working until you need something from me."
Roadmap: coin-set pass (D-048) step 3 done; step 4 (the set tree) next
Done:
- f7caac7: soundness fix found in review. The compression components yielded their end token at row 0
  of the last block's period; the trace's last period can be cut short (2^L is not a multiple of 88 or
  72) and a cut period has no output rows, so the outgoing chaining value was free. The tokens are now on
  the period's last row (set_b2c P_FIN 3, set_shac row 71). JSON regenerated; segment tests pass.
- d3a8b5a, 0b6f809 and this commit: `SetPass.set_seg_sound` (lean/StarkedAir/SetPass/Sound.lean) and its
  parts: the system link (Link, LinkUse: uses −1/0, `link`, byte/range/pending reads), Facts (fingerprints,
  stream reads, compression words, end tokens), RecSound, B2wSound/B2cSound/B2Spec,
  TMsgSound/ShaCSound/ShaSpec, Fold. The component files were written by three parallel sub-agents
  (no pods); the link and composition by the main agent.
Evidence:
- `#print axioms StarkedAir.SetPass.set_seg_sound`: propext, Classical.choice, Quot.sound.
- `lake build` (full) passes; the AIR JSON drift check passes for all 32 AIRs (set_b2c and set_shac
  were regenerated in f7caac7; the existing block AIRs are byte-identical).
- `zig build test -Dtest-filter="set segments"` passes after f7caac7.
Problems / lessons:
- `unfold P; omega` splits `ZMod.val` atoms; use `Rec.P_big` (`2^30 < P`) with omega instead.
- The SHA-256 block count is carried as a field element: the verifier must check the final length is
  below 64·P bytes. The tree must check `EncIn`'s ranges on the first segment (the begin state meets them).
- Steps 4–5 (same session, after the owner's "keep going until you have finished all steps"): the set
  tree (aee0401 and this commit): Lean `Circuit/SetTree.lean` (leaf output, binary node; summaries are
  digests of the incoming/outgoing state vectors with the challenge inside), `SetTreeSound.lean`
  (`leafOut_sound`, `stree_sound`), `SetPass/PassIdx`/`PassSound`/`PassRoot`/`PassChain.lean`
  (`set_root_sound`: a root gives a record list folding the pass from the start state to the final
  state); Zig `set_tree.zig` (segment files, leaf/node circuits, tree, VK, pass files, `verifyPass`),
  `set_seg.buildAt`/`cut` (fixed logs per pass); `chainproof prove-set`, `verify-set`,
  `verify-chain --set-proofs` (Core anchor for 935,000 built in). The push of the six earlier commits
  was blocked by the permission classifier: the owner pushes.
Evidence (steps 4–5):
- `zig build test -Dtest-filter="set tree"`: 2/2 pass (three set-170 segments proved, folded, root
  verified; tampers rejected; ~7 min on the Mac at test strength).
- `scripts/test_chain_set_pass.sh`: five passes proved (~30–65 s each), `verify-chain --set-proofs` VERIFIED
  with the set-file path's facts (15 coins, `d6ab257d…`); a pass under another epoch's challenge
  rejected (`WrongDigest`); a five-segment pass of set-15 also verifies (265 s).
- `#print axioms` on `set_root_sound`, `pass_chain`, `stree_sound`, `leafOut_sound`: standard three.
- 2e744a1: `chainproof set-cut`; on the node the three real sets cut into 2,326 / 2,339 / 2,329 segments
  (9,333 for the four passes).
Next: step 6, the real sets on GPU: CUDA kernels for the six new AIRs and drivers for segments and the
set tree, then four passes (~$65–80 *est.*): needs the owner's approval of the pod spend.

## 2026-10-27 (session 22) — Coin-set pass step 3: the segment circuit (AIRs, witness, tests)
Who: Claude (agent, Opus 5.5), with the owner (push of 949cbe3 approved; "go ahead with the segment circuit"; the node's RunPod key kept)
Roadmap: coin-set pass (D-048) step 3, circuit half; the soundness proofs are next
Done:
- 949cbe3 pushed with approval.
- The segment system designed in docs/design/set-pass.md (§ The segment system): nine components, three reused unchanged (`block_bytes`, `block_tables`, `block_fpwalk`), six new in `lean/StarkedAir/SetPass/` (`set_pend`, `set_rec`, `set_b2w`, `set_b2c`, `set_tmsg`, `set_shac`), 550 public inputs. The pass's start (the count bytes) and end (the hash finalizations, `i = n`) are left to the verifier: both are pure functions of public values.
- One challenge per pass: the set after block 945,000 gets two passes (~+$15–20 *est.*), so `block_fpwalk` and the accumulator are reused with their proofs.
- `src/block/set_seg.zig`: the witnesses, `begin`/`finish`, the native state after a segment.
Evidence:
- `zig build test -Dtest-filter="set segments"`: every segment of the sets after blocks 170 (3 records each) and 1000 (40 each) satisfies every constraint and balances; the first segment of each proves and verifies; the chained states give `set_pass.run`'s digest, `hash_serialized`, count, amount, highest height and sum. Tampering any of 21 public values (each carried part, in and out) is rejected.
- Lean: `lake build` passes (the components' degree `#guard`s); the existing AIRs' JSON is unchanged.
Problems / lessons:
- Limits the circuit adds over the reader: `height < 2^24`, `len < 2^24` (a record must fit a segment), the amount below `2^96`, segments over 64 bytes. Real sets are far inside them; a file outside cannot be proved (completeness only).
Next: the Lean soundness theorem `set_seg_sound` (per component, then the system), then step 4 (the set tree).

---

## 2026-10-26 (session 21) — Epoch VKs pinned; verify-only header file; coin-set pass steps 1–2
Who: Claude (agent, Opus 5.5), with the owner (pin the circuits; shrink the header proof, option 1; the coin-set pass, D-048 "Ok on all 3"; pushes approved one by one)
Roadmap: BLOCK-REC epoch VKs pinned (D-047); PROOF-STORE compact file (D-049); coin-set pass designed and accepted (D-048), native model and Lean spec done
Done:
- b9d6504 pushed (session 20's work), then ec354e7 and 287b9a3 pushed on the owner's approval.
- ec354e7: tree, root and join VKs pinned in `vk/epoch/` and embedded in `chainproof`; the epoch verifiers accept only them (`--unpinned` for tests); `setup-vks` remakes them from public inputs (D-047).
- 287b9a3: the coin-set pass proposal (docs/design/set-pass.md) and its native model (`src/block/set_pass.zig`, `chainproof set-pass-model`).
- This commit: `.sbchain` root kind `compact` (the root proof without the peaks; `chainproof compact`; extension refuses it) (D-049); Lean `Spec/SetFile.lean` (the set file's parse, facts, the streamed pass, `pass_sound`, `pass_segments`, `encSet_inj`); D-048 recorded; the step-3 component survey in set-pass.md.
Evidence:
- `verify-chain` on the node with pinned VKs only: VERIFIED blocks 935,001–972,500, `hash_serialized 9f92d143…`. The stale tip root from 2026-10-23 (`tree972/epochroot-972500.bin`, made before 43bc5f9) is now rejected (`VkNotPinned`); the epoch stays proved by the chain proof, whose roots use the current circuit.
- `setup-vks` on the real forests (Mac, 80 s, 14.8 GB): every remade tree and join VK equals the pinned one; the remade root VK equals `root-16-prev.vk` (written while pinning).
- `chainproof compact` on `mainnet-to-972502.sbchain`: 13,768,372 → 986,168 bytes; `verify` 2.02 s → 0.13 s (Mac); the same tip, chainwork and `T` on the Mac and the node. `verify-chain` on the node with the compact file: VERIFIED, the same coin set; the header check 0.8 s.
- `set-pass-model` on the node's set after block 972,500 (7,154 segments): Core's `hash_serialized` and the epoch root's digest `77a0de28…`, 15 min, 3.8 MB.
- Lean: `lake build` passes; `#print axioms` on `pass_sound`, `pass_segments`, `encSet_inj`, `encSet_of_parseSet`, `parseSet_encSet`: standard only; `#guard`s against Python `hashlib` and `set-pass-model` on a two-coin file (a mutated guard fails the build).
- `zig build test -Doptimize=ReleaseFast`: 129/130 passed, 1 skipped (2,047 s).
Problems / lessons:
- Correction to session 20: `verify-chain`'s time is the set files, not the heads. Its "chain of epochs verified (2,009 s)" span reads each 14 GB set twice before the join proof is checked (`ER.loadInit`, `SF.scan`), and the balance after it reads them again; the whole run took 53 min on the node, the proofs a few seconds. The set pass removes those reads.
- The first pinned root VK was a stale file (pre-43bc5f9); `setup-vks` caught it. Remake a VK before pinning it.
- A test that borrows one decoded chain's peaks into another must not free them twice (segfault in the first run).
Next: coin-set pass step 3, the segment system (modified Blake2s and SHA-256 with carried state, the record parser, two-challenge fractions), small sets on the Mac.

---

## 2026-10-22 (session 20) — Epoch 945,001–972,500 proved to the tip; one proof per epoch; the two mainnet epochs joined into one proof
Who: Claude (agent, Opus 5.5), with the owner (scope: prove the tip epoch from the node overnight, build the epoch root and the epoch join, run the real join; no push)
Roadmap: BLOCK-REC epoch root built (one proof per epoch); epoch join built (one proof per chain of epochs); 935,001–972,500 proved as ONE proof and verified on the node
Done:
- bd7b0fd..1146363: the epoch root (Lean `epochRoot M prevV`, Zig program over M node-shaped roots, seed and challenge in-circuit, two-level output digest); `prove-epoch-root` / `verify-epoch-root`, `--set-digests` (a pod without the set files).
- 2145d55..b7eeb97: Lean soundness of the epoch root (`low31_sound`, `logOf_sound`, `links_sound`, `sums_sound`, `root_seed`, `root_challenge`, `root_sound`, `root_digest`, `root_children`, `rootK_epoch`).
- 43bc5f9..01e6a90: the epoch join (Lean `EpochJoin.lean`: base_prev, base_genesis, step); chain shapes (root shape R from both root variants at the largest child count, join shape J a fixpoint), chain VK `joinvk.bin`, chain file (every epoch's head and the last join's proof), `prove-chain` / `verify-chain`.
- efdaef9: `prove-chain` reads size keys from the forest and one block proof per key; `scripts/pod/node_join.sh` (a join on a pod, CPU build, cost cap).
- 5b9bd13, 83cda05, 0c23832: Lean `join_sound`, `EpochChainSound` (chain_sound, chain_cover, chain_verify) and the witness-style, non-vacuous `EpochChainW` (`chain_verifyW`).
- 5b46f78: `airs/epoch_root_16.json` (the no-prev 16-child root, needed by the root shape).
- 96a3763: `chainproof rebind-forest` (a forest's paths in a longer chain's header tree, each subtree's block-hash root checked against the new chain proof's root; no proof redone); `prove-chain` reuses a root file only when its head is this run's byte for byte.
Evidence:
- Tip epoch 945,001–972,500 (27,500 blocks) from the node: block proofs on an H100 (3 deferred blocks on an H200), final set equal to the pod's; tree and epoch root on an H100. `verify-epoch-wide` and `verify-epoch-root` on the node: VERIFIED, 164,539,066 coins, `hash_serialized 9f92d143…` (Core's).
- Mac: a 3-epoch chain (blocks 0..15) proved and verified as one proof, roots and joins at 2^22, ~4 s per join, ~527 KB; the prefix chain-8 verifies alone; rejected: a wrong prev set (`SetsDoNotLink`), a short proof for a long range (`WrongEpochs`), out-of-order epochs (`RootNotSetUp`), resealed tampers of nin/sum (`WrongDigest`), a hash root (`HashesNotTheChain`), a proof byte (`CircuitProofRejected`). A minimal dir (forest, tree VK, one proof per size key, set digests) gives the same VK. After 96a3763: blocks 4..15 as one chain proof, both roots reused.
- `zig build test -Doptimize=ReleaseFast`: 127/128 passed, 1 skipped (2,081 s).
- The real join (H100 pod, CPU, 224 cores): shapes R = 2^25, J = 2^22 (237 s); both roots proved at R (97 s, 99 s); the join 9.4 s; chain file 575,868 bytes; 7.5 min, 69.6 GB peak. `verify-chain` on the node: "VERIFIED blocks 935001..972500 as one chain proof: the coin set after block 972500 is 164539066 coins, hash_serialized 9f92d143…", both epochs balanced (the 945,000 set 165,215,167 coins).
- `#print axioms` on the new Lean theorems: standard axioms only.
- RunPod billing: 2026-10-22 $57.10 (block run $54.05), 2026-10-23 $29.12 (block run tail $9.39, H200 $5.86, tree and root $13.04, first join try $0.83), 2026-10-26 $1.82 (two join tries).
Problems / lessons:
- First join try: `EpochRootNotExported`. The root shape folds both variants at the largest child count; only the 16-child prev variant was exported. The Mac test used 3 children, where both exist. A test with the production child count would have caught it.
- Second try: `HashesNotTheChain`. The rehearsal epoch's forest held paths in the header tree of the chain file it was proved against. An epoch proved under an older chain file needs `rebind-forest` before a join under a newer one.
- The tip's own epoch root was not reused (it was proved at its natural shape, not the chain's R); re-proving it took 99 s.
- My watcher for the first try never ran ssh (zsh does not word-split `$N`); the failure sat unseen for three days. Watchers are now bash scripts.
- `verify-chain` on the node (16 GB, aarch64) took 33 min, most of it opening the heads and the joins' native replay; worth profiling.
- A Zig result-location alias (`x = .{ .f = g(&x) }`) gave `SetsDoNotLink`; compute into a const first.
Next: push `rec/epoch-root` (owner's approval); profile `verify-chain`; the coin-set pass (the set fingerprint and hash_serialized in-circuit).

---

## 2026-10-21 (session 19) — Rehearsal epoch verified flat, then aggregated on the GPU: 10,000 block proofs as 16 recursion trees
Who: Claude (agent, Opus 5.5), with the owner (scope: run the rest of the rehearsal from the node, verify it, build the GPU aggregation tree, push)
Roadmap: rehearsal 935,001–945,000 proved and verified (flat and through recursion); BLOCK-REC wide nodes and per-level shapes built, on the GPU
Done:
- d798305: `scripts/pod/node_run.sh` (an epoch run driven from the node: transfer, follow, final-set check, pod deletion, cost cap; `FOLLOW_ONLY` re-attaches after a node restart). The last 5,518 block proofs on an H100 from the node; final set equal to `replay`'s.
- e5fa2c5: `verify-epoch` caches each block shape's preprocessed root (`PF.PreRoots`); before, every 2^23 proof cost ~15 s and ~10 GB to verify.
- `rec/per-level` (bad788e..071e206): `src/recursion/block_tree.zig` (wide-node forest: leaves padded only to the leaf level, 8-wide nodes with the remainder arity at a subtree's top, node circuits per arity and child kind at one node size; tree VK, forest file, outer verifier, resumable `<dir>/tree`); `chainproof prove-epoch-wide` / `verify-epoch-wide`; `cuda-epoch-tree` (resident CUDA circuit prover, one runtime on its owner thread, host workers, cached preprocessed roots); leaves reuse the block proof's root per shape; pod scripts `prove_tree.sh`, `node_tree.sh`; Lean `TreeK.node a v` (node hash per arity and variant, `TrustK`/`TrustKW`).
Evidence:
- Flat: `verify-epoch --jobs 4` on the node (16 GB, temporary swap): 10,000 block proofs, 165,215,167 coins, `hash_serialized 5b2b0df7…`, 21 min, 14.4 GB.
- Mac, epoch 0..3 production: forest verified (same set as `verify-epoch`); a dropped coin (`ChallengeMismatch`), a size key (`LeafSizeNotSetUp`), a summary limb (`WrongDigest`) and a swapped root (`WrongCircuit`) rejected; a resumed run and `cuda-epoch-tree --cpu-prover` byte-identical.
- Shapes (`--shapes-only`, one block per class of the rehearsal): leaves 2^22, every node variant ≤ 2^24.
- H100 SXM (EU-NL-1): 11,432 circuit proofs in 67 min (10,000 leaves at 0.23 s of GPU each, 1,432 nodes), CPU cross-checks byte-identical, peak device 47.9 GB, host 58 GB; forest 9.1 MB. `verify-epoch-wide` on the node: 16 trees, the same 165,215,167 coins and `5b2b0df7…`, 0.5 GB peak (15 min, the two set scans). Pod billing $5.48 (+ $1.61 for two failed starts).
- `lake build` (8,873 jobs); `forestK_epochV`, `treeK_soundP`, `forestK_epochVW`: standard axioms.
Problems / lessons:
- `tar --exclude='.*'` excludes `.` itself: the first pod got no proofs (the node deleted it after a minute). Send files by name.
- stwo-zig's CUDA runtime belongs to the thread that opened it: device proves from worker threads fail (`InvalidState`). Workers queue jobs to that thread.
- The follower saw the forest's assembly (cuda-epoch-tree gone, no END yet) as a crash and relaunched once; `PROC` is now a pattern covering the assembly.
- The large-block tests need ReleaseFast: a Debug `zig build test` ran 8 h.
- The node was resized to 16 GB mid-run (it restarted); the driver re-attached with `FOLLOW_ONLY`.
Next: the root circuit over an epoch's trees (one proof per epoch, seed and challenge in-circuit), then the segmented final-set pass; more host workers (the GPU was ~60 % busy).

---

## 2026-10-19 (session 18) — First rehearsal (935,001–945,000): bounded host memory, split GPU runs, parallel verify-epoch
Who: Claude (agent, Opus 5.5), with the owner (scope: the rehearsal, the H200 for the 6 large blocks, ship the fixes)
Roadmap: rehearsal partly proved (4,476 + 6 of 10,000 blocks); epoch tooling hardened
Done:
- d8524de, 41cdeef: epochs in bounded host memory (`set_file.zig`; `epoch_run.load` streams the sets and
  keeps per block only its hash and commitment; `verify-epoch` streams both sets).
- 9afd51e: `cuda-epoch --only / --skip / --resume`; a block the device cannot hold is deferred to
  `<dir>/deferred-<to>.txt`.
- `verify-epoch --jobs` (block proofs checked on threads); scripts/pod `prove_epoch.sh`, `follow.sh`,
  `xfer_epoch.sh`, and `env.sh` / `bootstrap.sh` fixes (container disk for inputs, cgroup CPUs, retried
  submodule fetch).
Evidence:
- Bounded memory: proofs and sets byte-identical to the previous binary on 0..170, 171..1000 and
  `cuda-epoch --mock` 0..170; on the node, 935,001..945,000 loaded with `set-945000.bin` equal to
  `replay`'s; on the pods ~27 GB host memory for the 10,000-block load (was 244 GB and out of memory).
- `--only`/`--skip`/`--resume` with `--mock`: a split 0..20 run equals the single run.
- H200: the 6 large blocks proved and verified (`verify-block`), peak device memory 99 GiB; the set
  equals `replay`'s (sha256 `881f50c5…`). H100: 4,476 proofs, a sample of 57 verified.
- `verify-epoch --jobs`: same output as sequential on 0..170 and 171..1000; tampered and dropped sets,
  a corrupted and a missing proof rejected; 37.3 s → 5.9 s on 171..1000. `zig build test
  -Doptimize=ReleaseFast`: exit 0.
- `follow.sh` against a stand-in pod: exits 0 at END, 4 without the process, 3 when unreachable.
Problems / lessons:
- RunPod removed the H100's container at 18:16 UTC (host-side; "container is unhealthy: dead"). The
  run's log, measurements and the proofs after the last half-hourly copy were lost. Outputs now go to
  the persistent volume, and `follow.sh` copies every 5 min and alerts within two missed checks.
- Two pods pulling the same 33 GB through the Mac at once halve each other's transfer.
- My node-side watcher waited for a log line `prove-epoch` never prints, so the node proved on its CPU
  for 74 min after the load; kill on the set file's appearance, not on the log.
Next: finish the epoch: a new H100 with `--skip` the 6 blocks and the 4,476 proofs (`--resume`,
~3.75 h, ~$17), then `verify-epoch --jobs` over all 10,000 on the Mac.

## 2026-10-15 (session 17) — Full-chain data: `replay`; its coin sets equal Core's UTXO set at all four assumeUTXO heights
Who: Claude (agent, Opus 5.5), with the owner (scope: the 10k-block rehearsal, data first; node resized to 64 GB)
Roadmap: full-chain data preparation built and run to 970,000; rehearsal data ready (960,001–970,000)
Done:
- 3435d0f: `fetch_undo.py --ctx` reads the creating block by the prevout's height, batched (382 s -> 29 s for
  block 969000; same bytes on ten blocks). Still ~21 s per recent block: about 1 GB of JSON.
- c0cc5df, 859fa9f: `replay` (src/block/replay.zig, src/bin/replay.zig) and scripts/stream_blocks.py. Raw
  blocks in, in order, each checked against its pinned header, Merkle root (mutation rule) and witness
  commitment; per block the undo stream and `.ctx`, and coin sets in `prove-epoch`'s format. The coin
  table is rehashed in place every capacity/4 removals.
- 5b08f4d, f59cb81, 732b1ff: scripts/replay_run.sh (on the node, `/data/replay`, `-Dcpu=neoverse_v1`).
- docs/design/block-data.md § Full-chain data.
- The stwo-zig pin d34b26903 is fetchable now (stwo-zig pushed it; a fetch by SHA from the submodule URL works).
Evidence:
- 0–1000: undo, ctx, blocks, set-170, set-1000 byte-identical to the node-fetched and `prove-epoch`
  files, also resumed from set-170. 0–250,000 over the tunnel: BIP30 undo streams equal testdata/undo.
- Whole chain on the node: `hash_serialized` equals `chainparams.cpp` at 840,000 (`a2a5521b…`, 176,948,713
  coins), 880,000 (`dbd19098…`), 910,000 (`4daf8a17…`), 935,000 (`e4b90ef9…`). Window 960,001–970,000 and
  set-960000 (166,295,599 coins) written; 969000–969008 equal the RPC-fetched files.
- `zig build test -Doptimize=ReleaseFast`: exit 0.
Problems / lessons:
- A generic aarch64 build lacks the SHA-256 instructions: 10x slower on the Graviton.
- `std.HashMap` tombstones under churn slowed the pass tenfold past 700k (fixed: periodic `rehash`).
- The checkpoints went to ~/replay on the node's 30 GB root disk and filled it (`WriteFailed`). Freed at
  once (recomputable checkpoints deleted); bitcoind, whose data is on /data, stayed in sync. Moved to /data.
- `pkill -f <pattern>` over ssh matched the ssh command line itself and killed the session: kill by PID.
Next: the 10k-block rehearsal (`cuda-epoch --from 960001 set-960000.bin`, ~7.2 GPU-h by the survey; the host
needs ~100 GB RAM for the epoch's raws and sets), then `chainproof verify-epoch` on it.

## 2026-10-15 (session 16) — Block prover: device witness phase 2 and batch proving; full chain's block proofs ≈ 325 H100-hours
Who: Claude (agent, Opus 5.5), with the owner (scope: "1 and 3", merge + push when verified, GPU budget $30)
Roadmap: GPU step 3 (CUDA): device witness phase 2 done; batch proving (`cuda-epoch`) done
Done:
- 0dc1416: `cuda-prove` compiles again with `-Dcuda=true` on main's stwo-zig pin (d34b26903 added
  `FriLayer.rows_per_leaf_log`; the pod run on 2026-10-14 built only `cuda-widenode`).
- 78bf486: device witness for `block_msg`, `block_walk`, `block_bytes` (`witness.zig`; `walk.plan` +
  `walk.columns`, `msg.descriptors`, `bytes.multiplicities`). M4 Pro at 2^23: host witness 1.55 -> 0.42 s,
  planned H2D 3.99 -> 0.85 GiB, peak footprint 4.5 -> 1.1 GB.
- 5c52c2d, f268d9d: `cuda-epoch` (src/gpu/cuda/epoch.zig), the GPU twin of `chainproof prove-epoch` over
  the shared `src/block/epoch_run.zig`; one `NativeRuntime` per process; `--mock`, `--verify`,
  `--heights` (standalone sample, testing challenge). `HT.Paths`: the header MMR folded once (window
  paths were a full fold per header, about 1 s per block, in both provers).
- 17a5565, 598a53f: one prepared device arena per size class (`witness.Inputs.fixed_capacity`,
  `openPreparedCachedRetained`); the cached plan uses a process allocator.
- docs/design/gpu-cuda.md § Phase 2, § Batch proving.
Evidence:
- `cuda-test` filter "cuda witness": kernels = CPU for the five components on blocks 0, 170, 91722,
  91812, 91842, 91880, 400000 (L 22), mutations caught, fixed-capacity layout, `.trace_generation` = CPU.
- `cuda-epoch --mock` 0..30 = `chainproof prove-epoch` (bytes); `chainproof verify-epoch` VERIFIED.
- Pod `jj6cafaqpb7q2b` (H100 SXM 80 GB, secure, $3.99/hr, 8 vCPUs): `run.sh` all byte-identical;
  400000 1.95 s, 970347 3.62 s, 774628 3.13 s to proof (were 5.3 / 11.0 / 9.2 s); epoch 0..100 device =
  CPU (101 proofs + coin set), 0.089 s/block; 37-block sample: all verified, 27 (L <= 19) = CPU;
  2^23 2.66 s/block, 2^22 1.41 s/block in one session. Pod deleted, `list-pods` empty.
- `zig build test -Doptimize=ReleaseFast`: exit 0 on the final tree; `zig build cuda-test -Dcuda=true`
  (all host-checkable CUDA tests): exit 0.
Problems / lessons:
- A retained CUDA session keeps freed arenas in the context's pool and the per-proof admission counts
  only driver-free memory: a 2^23 proof failed after a 2^22 one. Use the prepared execution cache.
- The cached plan outlived the per-block arena allocator (`ArenaSlotMissing` on the second block).
- zsh does not word-split `$var`: run multi-word loops under `bash -c`.
- main's stwo-zig pin d34b26903 is on no stwo-zig branch on GitHub: a fresh clone cannot check out the
  submodule; pods use `bundle.sh` tarballs until it is pushed there.
- stwo-zig replies (archived in docs/reports, 2026-10-15): `liftExtract` follow-up (merged as
  `lift-extract-2`: (W) proven for b2msg, fpwalk, urec; `mainOffs` = the verifier's offsets; the first
  `hashSysW_of_hard` kept verbatim, the four-component form is `hashSysW_of_hard4`); CUDA generic AIR
  (items 1–3 on the fork branch `feat/cuda-generic-air`, host-tested; they ask for our device runner
  against it, with our topology/masks/controller forks replaced by imports).
Next: overlap the host witness of block i+1 with the device proof of block i (GPU busy ~70 %); a pod run
of `cuda-prove` against stwo-zig `feat/cuda-generic-air`; then the per-level recursion shapes.

## 2026-10-14 (session 15) — CUDA remainder-fold fix verified on an H200; per-level shapes at 1.0 s of GPU per block
Who: Claude (agent, Opus 5.5), with the owner (pod funding)
Roadmap: BLOCK-REC wide nodes on GPU: per-level shapes validated (leaves 2^21, 8-child node 2^24)
Done:
- Device test of stwo-zig's remainder-fold fix (pod `30qsgjojbt7f7h`, H200 SXM, $5.29/hr, ~30 min):
  every run verified and byte-identical to the CPU circuit prover (`docs/design/block-rec.md` § Wide nodes):
  short last rounds of 1, 2, 3; fold 1; and `cuda-widenode C` (8 leaves at 2^21 + node at 2^24: 8.0 s GPU).
- Merged `gpu/remainder` (448d504). main (`9bda446`) has the `RecCR` restatements.
- stwo-zig's `liftExtract` patch applied on branch `lift-extract` (3e507d5) with their reply in
  `docs/reports/`; not yet built here (the owner builds it).
Evidence:
- Pod logs: runs `widenode-A-164_1_2_4_fold_4_last_0_cpu`, `widenode-A-164_1_fold_1_cpu`,
  `widenode-C-164_cpunode`, all `BYTE-IDENTICAL`, exit 0. Pod deleted.
Problems / lessons:
- H100 SXM and NVL capacity vanished between the capacity read and the create; the H200 create only
  succeeded without the CUDA-version and disk constraints.
Next: per-level shapes in `block_forest.zig` and the outer verifier; cache the static preprocessed hash.

## 2026-10-14 (session 14) — `Collision` is vacuous; per-instance restatements (RecCR); stwo-zig remainder-fold fix staged for a device test
Who: Claude (agent, Opus 5.5), with the owner
Roadmap: VL-NODE: tree/forest soundness restated with named collisions (RecCR); GPU per-level shapes await the device test
Done:
- `Collision` (BlockRec) and `Mmr.Collision` are provable by pigeonhole, so every `… ∨ Collision`
  conclusion was vacuous (flagged by the stwo-zig session, confirmed in Lean). New `Circuit/RecCR.lean`:
  `TrustW`/`TrustKW` (witness functions instead of `∃`, equivalent to `Trust` by choice), and the tree,
  forest, epoch, wide-tree and header theorems with `Collides ps` over explicit message pairs. `Spec/Mmr.lean`:
  `inclusion_soundC`, `mmr_inclusionC`. Old theorems and `Compat.lean` unchanged; module docs note the vacuity.
  `docs/design/verifier-formalization.md` § correction.
- stwo-zig's remainder-fold fix (`fix/cuda-fri-remainder-fold` aacbb85cb, cherry-picked onto our pin
  4afa09dbf as d34b26903 in the `starked-bitcoin-gpuwide` worktree, branch `gpu/remainder`): reviewed
  (per-layer leaf packing, as the CPU prover and native verifier decide). `cuda-widenode` gains `A --last`
  and `C` (per-level shapes: 8 leaves at their common natural size, the 8-child node at its own). Plan-only
  run: blocks 164.. at k = 1, 2, 4 give trace logs 21, 22, 23, so last rounds of 1, 2, 3.
Evidence:
- `lake build` (whole library incl. `Compat`) passes; `#print axioms` for `collision_true`, `tree_soundW`,
  `forest_epochW`, `forest_epochVW`, `forestK_epochVW`, `header_root_soundW`, `Trust.exists_w`:
  propext, Classical.choice, Quot.sound.
- Pod `q22wlc9916ekx8` (session 13): $2.37 billed.
Problems / lessons:
- A disjunction with an existential `Collision` is only meaningful if `Collision` is not a theorem;
  over unbounded messages it always is. Name the pairs instead.
- The device run is blocked: RunPod refused a new pod (account balance too low).
Next: fund RunPod, then on an H100: `widenode.sh run A 164 1 2 4 --fold 4 --last 0 --cpu`,
`run A 164 1 --cpu` (fold 1), `run C 164 --cpu-node`.

## 2026-10-14 (session 13, GPU wide node) — 8-child wide node proved on an H100, byte-identical to CPU; CUDA fold 1 fails
Who: Claude (agent, Opus 5.5), with the owner (pod)
Roadmap: BLOCK-REC wide nodes: GPU validated at 2^24 (fold 4); per-level shapes blocked on CUDA fold 1
Done:
- `cuda-widenode` (`src/gpu/cuda/widenode.zig`, branch `gpu/widenode`, not pushed):
  - A: a leaf or packed circuit at its natural size, any fold.
  - B: 8 GPU block leaves at the shared 2^24 shape, then the 8-child node over them on the GPU.
  - A device proof becomes a `leaf.CircuitProof` child: the verified-capture verifier proof, the
    request and the circuit hash.
- Pod scripts: `widenode.sh build|run`, `bundle.sh` (a source tarball for an unpushed branch, 160 MB),
  and `NO_BUILD=1 bootstrap.sh`.
Evidence:
- RunPod H100 SXM 80 GB, sm_90 ($3.99/hr, about 45 min). Logs were kept outside the repo.
- B, blocks 164–171 (mixed 2^11 uniform and 2^12 tiered):
  - 8 leaves at 4.6 s each and the node at 4.4 s on the GPU.
  - The node's digest equals `block_node_k.expected`'s.
  - All 9 proofs pass both native verifiers and are byte-identical to the CPU proofs (CPU about 40 s each).
  - 45.65 GiB device memory. Table in block-rec.md § Wide nodes.
- A, block 0, fold 1, 2^21: the GPU proof is rejected, `FRI verification failed: FirstLayerCommitmentInvalid`.
  At fold 4: 1.55 s (k = 1) and 1.42 s (k = 2), the same SHA-256 as the Mac CPU proofs.
- Mac: `zig build -Dcuda=true cuda-widenode` (stubs) and `--plan-only` for A and B work;
  `zig build test -Dtest-filter="wide node"` passes 3/3.
Problems / lessons:
- The CUDA circuit prover's fold 1 doesn't work (first FRI layer commitment), so per-level shapes on the
  GPU wait for stwo-zig.
- The circuit verifier also rejects any last layer other than 0 (seen on CPU), so remainder-fold proofs
  can't be children.
- Base: in the main checkout `main` is 3815dd5; 4ec348e is `pack-join`'s HEAD, which this branch is based on.
- `widenode.sh`: `ls -t` with no files lists the cwd; that cost one failed link on the pod (fixed, aa2d97c).
Next: report the fold-1 failure to stwo-zig; per-level shapes; forest over `TreeK`.

## 2026-10-14 (session 13, wide nodes) — Full survey in: sizes mix, so the width goes into the node; wide node in Lean and Zig
Who: Claude (agent, Opus 5.5), branch `pack-join`
Done:
- Pushed the packing spike to main (518032e). Brief for stwo-zig: `~/Workshop/stwo-zig/CUDA_FRI_REMAINDER_FOLD_BRIEF.md` (untracked).
- Collected the full survey (971,298 blocks) and wrote it into chain-survey.md:
  - 87 H200 blocks: 84 are 22 uniform, and **3 are 24 tiered** (367851, 367853, 836361);
  - 998 uniform fallbacks.
- **Packing k block proofs into one leaf doesn't work for mixed sizes.** The leaf circuit depends on the tuple of the blocks' (L, profile), and only 7,906 of 60,706 aligned 16-block groups are uniform. Packing only those gives 1.6 blocks per leaf.
- **Wide node** (`2^a` child circuit proofs per node):
  - Lean `Circuit/BlockNodeK.lean`: `blockNodeK`, `joinT_sound`, `nodeK_sound`, `treeK_sound`, `forestK_soundP`, `forestK_epochV`; standard axioms only.
  - JSON `airs/block_node_k{1..4}.json`.
  - Zig `recursion/block_node_k.zig`, plus `blockpack widenode|nodecost|shapes`.
Evidence:
- 2 children (blocks 0–1): output = native digest = the binary node's; proved and verified in 15.1 s (CPU).
- 4 children: blocks 0–3, and blocks 168–171 (mixed 2^11 uniform and 2^12 tiered leaves). Both satisfied, with the output equal to the native digest.
- Swapped children and a wrong child key are rejected.
- One in-circuit child verifier: 12.6 M vars at fold 1, 6.4 M at fold 4.
- Shape fixpoints: block-rec.md § Wide nodes. 8 children at fold 4 fit 2^24.
- `zig build test -Dtest-filter="wide node"` passes.
- Re-proved block proofs 0–171 into `data/epoch-pack` (220 s); the old `data/epoch` ones are stale.
Problems / lessons:
- My earlier "~61k leaves" assumed mixed-size packing. Check the size distribution before costing a leaf design.
- One shared shape pads every leaf to the node's 2^24 (8× a 2^21 leaf).
  - Per-level shapes fix this, but they need natural trace logs at fold 4, which only the CUDA prover's remainder-fold bug blocks.
  - Correction, same day: what I first logged as an in-circuit verifier panic at fold 4 was my own config (last layer 3); the in-circuit verifier asserts last layer 0. At last layer 0 with a remainder round, the CPU prover, the native verifier and the in-circuit verifier all work. A 2-child node at fold 4: 7.3 s, 521 KB, against 15.1 s and 981 KB at fold 1.
  - Alternatively, fold 1 on the CUDA circuit prover (untested).
Next: one GPU session (CUDA circuit fold 1 at 2^21; the 8-child node at 2^24, fold 4), then per-level shapes and the forest over `TreeK`.

## 2026-10-14 (session 13) — Survey merged; leaf packing on GPU: 16 blocks per circuit proof on an H200
Who: Claude (agent), with the owner
Done:
- Pushed m3a5 to main with the chain survey merged (f7da4ec). Owner: the ~50 undo-heavy blocks that need
  uniform 2²² go to an H200 (no third profile).
- Leaf-packing spike (b61e15f and after): `block_pack` (k block proofs in one circuit), `blockpack`,
  `cuda-pack` on stwo-zig's resident circuit prover, `scripts/pod/pack.sh`.
Evidence:
- H200 pod (~37 min, $5.29/hr): k = 1, 2, 4, 8, 16 byte-identical GPU vs CPU; k = 16 proved in 11.5 s
  (0.72 s per block), 101 GiB device. Table in block-rec.md § Leaf packing measured.
Problems / lessons:
- CUDA FRI with a last fold of 1 gives proofs that fail verification; pick the last-layer bound so
  every fold is 4 (stwo-zig only qualifies fold step 4).
- stwo-zig's circuit archive and ours both name a set `circuit_eval`: cuda-pack links stwo-zig's own.
Next: the packed leaf's join (summaries in-circuit, Lean statement), then a node over packed leaves on GPU.

## 2026-10-13 (session 13, device witness) — CUDA: block_sha, block_b2s and tree 0 generated on the device (host-checked; device run pending)
Who: Claude (agent, Opus 5.5), worktree branch `cuda/device-witness`
Roadmap: GPU step 3 (CUDA): device witness for the three largest column sets implemented and host-checked; the pod run decides it
Done:
- 043a068: `buildFull` keeps `Built.sha_plan` (compressions + final Meta) and `Built.undo`; `skip_device_columns` leaves `mains[sha]`, `mains[b2s]` empty.
- 14e9c6c: `src/gpu/cuda/witness.zig`: four fixed AOT witness kernels (`sha_words`, `sha_columns`, `b2s`, `pre`; tag `native_indexed_recurrence_trace_v1`) run first in `.trace_generation` and write the staging slots in natural order; ingress uploads only their inputs (`witness_inputs`, 5–10 MiB) and skips the generated columns; SHA word scratch slot (`.trace_generation`). Arena unchanged. `gpu/cuda_aot` regenerated (84 AOT sources).
- 0ef9c19: `cuda-prove` uses the device witness by default; `--host-witness` for A/B; lean host witness with `--skip-cpu`/`--cpu-proof` (not with `--host-logup`). `scripts/pod/run.sh`: `large-prod-tiered-hostwitness`, `xl-970347-hostwitness`. docs/design/gpu-cuda.md § Device witness.
Evidence:
- `cuda-test` (new `witness_test.zig`): the exact kernel sources as host C++ reproduce `block_sha` (144), `block_b2s` (312) and tree 0 bit for bit for blocks 0 (uniform, tiered), 170, 91812, 91722, 91842, 91880, and SHA + Blake2s for 400000 tiered at L 22; two input mutations are caught; the whole `.trace_generation` (generators + reorder + LogUp gather) over block 0's real plans (uniform, tiered) with a lean host witness equals the CPU storage-order trees 0–1 and LogUp sources. Drift, catalog parity, LogUp, reorder, arena tests pass.
- `cuda-check`, `cuda-parity`, `cuda-archive-plan` (84 sources) pass; `zig build test` filters "golden hashes", "block system", "block sha", "SHA-256 AIR", "Blake2s AIR", "block commitment" pass; full suite `zig build test -Doptimize=ReleaseFast` green (35.5 min, 11.4 GB peak RSS).
- `cuda-prove --skip-cpu --profile production --size tiered` (M4 Pro, stub link, stops at session open), device witness vs `--host-witness`: 400000 (2^22) witness 0.79 vs 1.27 s, planned H2D 2.00 vs 6.46 GiB, peak footprint 2.30 vs 7.16 GB; 970347 (2^23) 1.55 vs 2.94 s, 3.99 vs 12.92 GiB, 4.50 vs 14.21 GB.
Problems / lessons:
- None blocking. The kernels passed the host comparison the first time; the mutation check was added to make sure the comparison is live.
Next: pod run on this branch: `scripts/pod/run.sh` (block 0 ×4 against the CPU proof, 400000), `large-prod-tiered-hostwitness`, `xl-970347`, `xl-970347-hostwitness`, `xl-774628`; record the witness lap, ingress, `.trace_generation` time and host RSS.

## 2026-10-13 (session 13, natural upload) — CUDA: trees 0–1 uploaded in natural order, reordered on the device (host-checked; device run pending)
Who: Claude (agent, Opus 5.5), worktree branch `cuda/natural-upload`
Roadmap: GPU step 3 (CUDA): host trace trees lever done on the host side; the pod run decides it
Done:
- fc579dd: `ir.PreCol.fill` (memset/period runs instead of per-row `at`), `ir.fillParallel`, `system.preprocessedNatural`; `genPreprocessed` uses them (every caller benefits).
- bbc8599: `src/gpu/cuda/reorder.zig`: one generated AOT kernel (`gpu/cuda_aot/witness_starked_reorder_*.cu`, native-authenticated, tag `native_m31_permutation_trace_v3`) moves each cohort of trees 0–1 from staging to the coefficient buffer in storage order in `.trace_generation` (`pipeline.assembleTrace`); the LogUp gather now reads the reordered buffers; a host-LogUp tree 2 is a device copy. `prover.hostTraceTrees`: tree 1 borrows the witness columns, tree 0 is generated in natural order. docs/design/gpu-cuda.md § Natural upload.
Evidence:
- `cuda-test`: new `reorder_test.zig`: the kernel's exact source as host C++ equals `toStorage` (logs 0–16, mixed cohorts; log 0 caught a bug), and the whole `.trace_generation` over block 0's real plans (uniform 2 launches, tiered 18) reproduces all 1,435 CPU storage-order columns and the LogUp sources. Drift, LogUp, arena (unchanged: 26.4 / 52.8 GiB) pass.
- `cuda-check`, `cuda-parity`, `cuda-archive-plan` (80 AOT sources: 48 + 16 + 15 + 1) pass; `zig build test -Doptimize=ReleaseFast` green: filters "ir: PreCol", "golden hashes", "block system" (30 min), then the full suite (37 min, 13.5 GB peak RSS).
- `cuda-prove --large 400000 --profile production --size tiered --skip-cpu` (M4 Pro, stub link): "host trace trees" 3.66 s → 0.15 s; peak footprint 14.07 GB → 7.16 GB (the main tree's 5.4 GiB storage copy is gone). `--host-logup` still runs its host steps.
Problems / lessons:
- Ingress H2D is pageable `cudaMemcpyAsync` and stwo-zig has no pinned/host-register API; registering 13 GB would cost about what it saves. Not done.
Next: pod run on this branch: `scripts/pod/run.sh` (block 0 ×4, 400000), `large-prod-tiered-hostlogup`, `xl-970347`, `xl-774628`; record host laps, RSS and the `.trace_generation` device time.

## 2026-10-13 (session 13, night) — Device witness validated: 2^23 block proved in 9–11 s on one H100
Who: Claude (agent, Opus 5.5), with the owner
Roadmap: GPU step 3 (CUDA): device witness phase 1 (SHA, BLAKE2s, preprocessed) merged from `cuda/device-witness`
Done:
- H100 PCIe pod (16 vCPUs, ~14 min, ≈ $0.66): every step byte-identical and verified, incl. A/B with `--host-witness` and `--host-logup`. Time to proof: 400000 5.3 s (12.7 s with the host witness on the same pod), 970347 11.0 s (32.2 s), 774628 9.2 s. H2D at 2^23: 3.99 GiB (12.92); host RSS 14.2 GB (23.7).
Next: the remaining host witness (3–6 s: fields, msg, walk, coin, …), ingress variance; aggregation on GPU (stwo-zig circuit pipeline spike).

## 2026-10-13 (session 13, evening) — 2^23 block proved in ~21–23 s on one H100
Who: Claude (agent, Opus 5.5), with the owner
Roadmap: GPU step 3 (CUDA): host side sped up; natural-order upload (merged from `cuda/natural-upload`)
Done:
- Parallel witness and storage reorder (0852bfd); natural-order upload with a device reorder kernel (bbc8599, fc579dd, merge 358eacd); D-046 tiered by default from 2^12 (bd0219e).
- H100 NVL pod (16 vCPUs, ~10 min, ≈ $0.55): every step byte-identical and verified. Time to proof: 400000 11.8 s (was 30.4 s), 970347 22.7 s (was 60.5 s), 774628 20.8 s (was 53.2 s). Host RSS at 2^23: 23.6 GB (was 37 GB). Details in docs/design/gpu-cuda.md.
Next: witness on server cores (8–15 s; single-threaded remainder), then ingress (pageable H2D, 1.4–4.1 s).

## 2026-10-13 (session 13, later) — Device LogUp validated on an H100: 2^23 block proved in about a minute
Who: Claude (agent, Opus 5.5), with the owner
Roadmap: GPU step 3 (CUDA): device LogUp done (merged from `cuda/device-logup`)
Done:
- H100 NVL pod (RunPod, sm_90, 18 vCPUs, $3.19/hr, 14 min): with LogUp on the device, block 0 ×4 byte-identical; block 400000 tiered `cbcf7026…`; blocks 970347 `f6ff8ac9…` and 774628 `c015e4b3…` (tiered, L = 23) equal to the CPU proofs of the earlier H100 session. All verify. A/B with `--host-logup` also identical.
Evidence (time to proof, device LogUp vs host LogUp on the same pod):
- 400000 (2^22): 30.4 s vs 84.0 s; host RSS 18.7 GB vs 45.9 GB; h2d 6.46 vs 7.37 GiB.
- 970347 (2^23): 60.5 s (witness 21 s, plans and trace trees 35 s, device 4.0 s); 774628: 53.2 s. Host RSS 37 GB, device peak 52.8 GiB.
Problems / lessons:
- None on device: the generated LogUp kernels and stwo-zig's relation completion were right the first time, as the host check predicted.
Next: profile "plans, host trace trees, twiddles" (35 s at 2^23) and the witness (21 s); then the verifier self-check (18 s) is the largest remainder.

## 2026-10-13 — CUDA: device LogUp (host-checked; device run pending)
Who: Claude (agent, Opus 5.5), worktree branch `cuda/device-logup`
Roadmap: GPU step 3 (CUDA): device LogUp implemented and host-checked; the pod run decides it
Done:
- `src/gpu/cuda/logup.zig`: one generated fraction kernel per AIR with lookups (15, `gpu/cuda_aot/witness_starked_logup_*.cu`, stwo-zig's native-authenticated AOT identity), the plan (sources, tree-2 layout, completion geometry) and the device binding: sources gathered in `.trace_generation`; challenge expansion (18 α powers), fraction kernels, stwo-zig's `relation_completion` and the claim copy in `.trace_commit`. The denominator slab borrows tree 2's evaluation buffer.
- `pipeline.zig`/`prover.zig`/`memory.zig`: device LogUp is the default; `proveHostLogup` and `cuda-prove --host-logup` keep the first version for A/B; z and α powers are now always expanded on the device. `scripts/pod/run.sh`: `large-prod-tiered-hostlogup`, `EXTRA=...`.
- docs/design/gpu-cuda.md § Device LogUp.
Evidence:
- `zig build cuda-test -Dcuda=true -Doptimize=ReleaseFast`: all pass. New: the generated kernels (host C++) plus a completion model reproduce `system.interactionTrace` (444 columns, 15 claims, exact) for block 0 uniform/tiered; `STARKED_LOGUP_SAMPLES=1,2,3,4,5` (blocks 170–91880) and `STARKED_LOGUP_LARGE=400000` (L 22 tiered, 66 s, 6 GB RSS) also pass; an offset mutation fails. Arena: 2^22 tiered 26.4 GiB (25.6 host LogUp), 2^23 tiered 52.8 GiB.
- `zig build cuda-check -Dcuda=true`, `zig build cuda-archive-plan -Dcuda=true` (79 AOT sources: 48 + 16 + 15; stwo-zig's validator accepts the new entries), `zig build cuda-parity -Doptimize=ReleaseFast`, `zig build test -Doptimize=ReleaseFast`: pass (37 min, 8.3 GB peak RSS).
- `cuda-prove --small 0 --skip-cpu` (stub link): host steps run in both modes and stop at session open, as expected without a GPU.
Problems / lessons:
- stwo-zig's build admits AOT kernels only under its listed ABI tags; ours use `native_blake_exact_interaction_v1` (the paired-LogUp tag) with our own argument contract. Upstream ask: a generic external fraction-kernel schema.
- The commitments interpolate trees 0–1 in place, so the lookups' columns must be copied out before the draw (the `logup_sources` slot, +0.8 GiB at 2^22 tiered).
Next: pod run of `scripts/pod/run.sh` on this branch (block 0 four steps, block 400000 tiered), then the host-side witness and trace trees (12 s) as the next lever.

## 2026-10-13 (session 13) — CUDA prover on real GPUs: byte-identical from block 0 to 2^23
Who: Claude (agent, Opus 5.5), with the owner
Roadmap: GPU step 3 (CUDA): device runs done (L40S, H100 NVL); device LogUp started (branch `cuda/device-logup`)
Done:
- L40S (RunPod, sm_89, 34.5 min, $0.64 billed): block 0 ×4 profiles and block 400000 tiered (2^22) byte-identical to the CPU, verified. Three device fixes (287ebe2, 7691c82, 4e52bdb, c2fd88b); pushed to main as daa311e.
- H100 NVL (RunPod, sm_90, 94 GB, $3.19/hr, ~36 min): block 0 tiered and block 400000 again identical; **blocks 970347 and 774628 (tiered, L = 23) byte-identical to CPU proofs made on the pod, verified.** Details in docs/design/gpu-cuda.md § Pod runs. Proofs kept in `data/store/gpu/` (gitignored).
- Pod scripts: the tarball bootstrap creates the one-commit repos the build identity needs; `run.sh large <height> <size>`; the source bundle drops stwo-zig's report evidence and notes (2.5 GB → 326 MB, upload 32 s).
Evidence:
- `cuda-prove` logs: sha256 970347 `f6ff8ac953601dea…` (1,184,413 B), 774628 `c015e4b36600463a…` (1,185,434 B), 400000 `cbcf7026134f9a71…` on both GPUs.
Problems / lessons:
- At 2^23 the device proof is 5.5 s of an 11-minute run; on a 27-vCPU pod the CPU commit of trees 0–1 alone takes 123–138 s. Device LogUp (removes it) is the next lever; host witness/plans next.
- Quote pod cost from RunPod billing, not from memory.
Next: device LogUp on `cuda/device-logup`, then one pod run to validate it.

## 2026-10-12 (session 12, night) — GPU step 3: resident CUDA prover ported (host-checked, no device run)
Who: Claude (agent, Opus 5.5), worktree branch `cuda/resident`
Roadmap: GPU step 3 (CUDA): M0 design, M1 build and linked schedule, M2 host checks done; M3 (CuMetal) blocked on tooling
Done:
- docs/design/gpu-cuda.md: stage-by-stage port of stwo-zig's resident circuit pipeline (2f54632).
- src/gpu/cuda: AOT catalog (one kernel per AIR, `gpu/cuda_aot/`), plans, transcript, memory, terminal, pipeline, two-pass prover; forks of stwo-zig's topology, OODS/quotient/layout and composition controller for empty spans, wide masks and 18 α powers (3ee987a, 85df3ec).
Evidence:
- `zig build cuda-test -Dcuda=true -Doptimize=ReleaseFast`: 8/8. AOT kernels (host C++) = interpreter; plans and transcript (host and device-sink model) reproduce CPU proofs of block 0, uniform and tiered; arena of 2^20/22/23 blocks plans and binds.
- `zig build cuda-check -Dcuda=true`: the whole device schedule links against C stubs.
- `zig build test -Dtest-filter=stwzeva` and `-Dtest-filter=byte-identical` (ReleaseFast): pass.
Problems / lessons:
- stwo-zig's circuit stages hard-code two mask offsets per column, six α powers and non-empty spans; ours need 23, 18 and an empty span (block_anc). Forked minimally; upstream changes listed in gpu-cuda.md.
- Host writes are ingress-only, so host LogUp needs a roots pass first.
Next: an NVIDIA host (owner decision): build the AOT archive with `gpu/cuda_aot/`, link `prover.zig`, prove block 0 and compare bytes.

## 2026-10-12 (session 11, night) — First real 2^22 block proved tiered; CUDA step 3 started
Who: Claude (agent, Opus 5.5) with a sub-agent (CUDA resident port, branch `cuda/resident`)
Roadmap: GPU-CODEGEN step 3 in progress; VL-FRI noted upstream (42653cf)
Done:
- Block 400000 (1,660 txs) proved at production strength (70 queries, PoW 26) in the tiered profile,
  CPU, compact + discard, and verified: L = 22, component logs {22,17,22,22,17,8,22,8,17,20,20,20,20,
  17,17,12}, 145 s, peak RSS 14.4 GB (estimate was ~17 GB), proof 1.13 MB, deterministic (same proof
  SHA-256 `cbcf7026134f9a71` on two runs). `METAL_PROVE_LARGE`/`METAL_PROVE_VERIFY` (5f1fdfd).
- CUDA step 3 item 1 (5f1fdfd): stwo-zig's CUDA codegen emits kernels for all 17 of our AIRs from the
  template programs (public inputs as base params); built as host C++ they equal the interpreter
  (`zig build cuda-parity`).
Evidence:
- `METAL_PROVE_LARGE=400000 METAL_PROVE_TIERED=1 METAL_PROVE_ONLY=cpu METAL_PROVE_DISCARD=1
  METAL_PROVE_VERIFY=1 METAL_PROVE_STORAGE=compact zig build metal-prove -Doptimize=ReleaseFast`.
- `zig build cuda-parity -Doptimize=ReleaseFast`: 17/17 kernels equal.
Next: production-strength recursion node measurement; CUDA resident port (sub-agent).

## 2026-10-12 (session 11, evening) — SHA at 2^24: Lean `SizeOk` replaces the L ≤ 23 cap
Who: Claude (agent, Opus 5.5)
Roadmap: D-045 follow-up (tiered blocks up to L = 24 covered by the Lean theorems)
Done:
- Why: a consensus-valid block of ~16k minimal segwit transactions needs ~14M SHA rows (estimate:
  ~12 compressions per tx × 72 rows), above 2^23. The cap was the lookup count bound 216·2^L < P.
- Lean: `SizeOk Ls` (Link.lean) = every hashed-system component ≤ 2^24 rows and `hashRows Ls < P`; it
  replaces `∀ i < 15, Ls i ≤ 23` in every block theorem. `SizeOk.of_le23` recovers the old case, so
  the uniform statements and all 100 `Compat.lean` statements are unchanged (only their proof terms
  route through it). `BlockPubOk'` and the forest/epoch conclusions use `SizeOk`. Two bounds tuned to
  2^23 were widened (CoinLink `coin_start_strict` 2^25 → 2^26; `coin_in_lex` tx index < 2^24).
- Zig: `bs.sizeOk` mirrors `SizeOk` (site counts tested equal to the AIRs' lookups); the block
  builder refuses uncovered sizes (`SizesNotCovered`) and the forest refuses uncovered size keys
  (`keyOk`). This also closes a pre-existing gap: the forest accepted a uniform L = 24 leaf that no
  theorem covered.
Evidence:
- `lake build` 8867 jobs; `lake build StarkedAir.Compat` 8856 jobs; `#print axioms` on `SizeOk.of_le23`,
  `BlockPubOk'.mtp`, `epoch_hyps_of_rng'`, `forest_epochV`, `epoch_systems_core`: standard three.
- Zig: SizeOk, sizesFor, block VK tests (incl. the golden key) pass; full suite 111 passed + 1 skipped (opt-in). 24 exported AIRs byte-identical. Tiered L = 24 site count ≈ 4.5·10⁸.
Problems / lessons:
- Not run: a real or synthetic 2^24 block (≈ 53 GB tiered compact; beyond the Mac).
Next: prove a real 2^22 block tiered; production-strength node measurement.

## 2026-10-12 (session 11, later) — Per-component trace sizes (D-045) merged; license; lean-consensus; S31
Who: Claude (agent, Opus 5.5) with sub-agents (prover track, Lean track, s31 evaluation)
Roadmap: D-045 implemented (uniform + tiered profiles); LICENSE done (Apache-2.0); memory (a1, a2) done
Done:
- Memory (a1, a2): witness released early, LogUp fractions per row, compact + discard as the block default
  (dca6dc6). 2^23 projected ≈ 97 GB uniform.
- D-045 prover (dd42720, 7f8fb95, 31855ee, 04cc5ee): mixed sizes via lifting; profiles uniform
  (byte-identical, golden hashes) and tiered (L ≥ 12); proof file v3; leaf and VKs per (L, profile).
  Tiered block 170 padded: 2.8x less memory, ~3x faster; tiered epoch 0–3 forest verified.
- D-045 Lean (cb123ee, fbfdfa0, cd30a5e, a73e13f): `Compat.lean` keeps 100 statements verbatim (2218
  definition pins); Block layer, circuit layer (`StarkSoundV`, `plain_soundV`, `starkSoundV_const`) and
  recursion layer (`tree_soundP`, `forest_epochV`) generalized. Interface docs on both sides; hook 2 keeps
  the counter convention (k-th call = k-th part), so composition exports stay byte-identical.
- LICENSE Apache-2.0 (1baf1f4); `lean-consensus/` standalone package + generator (370ecfa); main pushed
  (866ccc9..370ecfa); S31 issue https://github.com/teddyjfpender/s31/issues/9.
Evidence:
- After merging both tracks: `lake build` 8867 jobs, Compat 8856 jobs; exports block_coin, block_anc,
  composition_leaf, deep_leaf, statement_leaf byte-identical. Large-block test alone: 4 samples hold
  (peak 11 GB). Full suite: 110 passed, 1 skipped (the opt-in tiered real-block check), 35 min.
Problems / lessons:
- Proving recursion nodes peaked at 20.5 GB (two 70-query child proofs): the next memory bottleneck.
- The tiered leaf's mixed-size logic is Zig matched by inspection (as the uniform leaf's wiring is);
  `StarkSoundV` needs review against Stwo's lifting argument before external claims.
Next: prove a real L=22 block tiered (~17 GB est.); measure a production-strength node; decide tiered
as default for L ≥ 12; sha at 2^24 (Lean: < 1 day).

## 2026-10-12 (session 11, continued) — GPU steps 1–2, memory, VL-NODE, block_coin columns
Who: Claude (agent, Opus 5.5) with three sub-agents, on the owner's decisions of the day
Roadmap: VL-NODE done (D-044: our wiring proven here; stwo-zig's verifier upstream, briefed in
~/Workshop/stwo-zig/VERIFIER_FORMALIZATION_BRIEF.md); GPU steps 1–2 done; memory (a1) in progress
Done:
- GPU step 1 (3896f2e…7b467e1): IR → STWZEVA lowering; CPU proofs byte-identical. Step 2 (cee213e,
  a9d737e): block-system proofs on `Engine(MetalCommitBackend)` with GPU composition, byte-identical;
  block 170 3.7 s CPU → 0.14 s Metal. Memory (8fbfe3c, 7245652): freeing allocator, per-component
  LogUp, `discard_mains`, storage modes; 2^23 projected 289 → 188 GB (default), 92 GB (compact).
- block_coin's 4 unread `VAMT` columns removed (6414a09; vestigial since 185d30a).
- D-044 (58ff68f). VL-NODE (e51bc30, 60c5f70): node wiring Lean-first; `tree_sound`, `forest_epoch`,
  `htree_sound`, `header_root_sound` modulo the `Trust` structure's named hypotheses.
- Merged into m3a5: 427900c, 0c4fa18.
Evidence:
- Large-block test alone after the merges: 4 samples hold and balance (peak 11 GB). Full suite
  103/103 (37 min, peak 9.1 GB). `lake build` 8866 jobs; standard axioms for the node theorems.
- `zig build metal-prove`: all six small samples byte-identical CPU vs Metal, verified.
Problems / lessons:
- The `blockrec` and `block forest` test filters match no tests (a filter matching nothing still
  reports a pass); the end-to-end evidence is the epoch 0–3 forest run and the blockrec demo.
- The working branch is m3a5; `main` is the last push (147 commits behind).
Next: memory (a1) and compact-by-default (agent); then the per-component trace sizes plan (c1), owner
review first, acceptance: everything proven today stays proven.

## 2026-10-12 (session 11) — D-043 accepted; the previous MTP inside the block proof (option A)
Who: Claude (agent, Opus 5.5), on the owner's "D-043 part 3: Option A. No need to export the timestamps."
Roadmap: D-043 accepted and fully implemented; BLOCK-REC open item left: a shipped block VK
Done:
- `block_anc`, the block system's 16th component (7b04e43): the header chain's SHA256d, plumbing and
  linkage over 12 periods (11 predecessors, oldest first, then the block); period 11's hash = public
  25–40; the MTP limbs (public 3, 7) are the median (at most 5 times above, at most 5 below); a copy of
  `FIRST` read 2048 rows down forces ≥ 4096 rows with CSV; below CSV the limbs are 0. No lookups, no new
  preprocessed columns, times private. Witness `src/block/anc.zig`; ancestors of the CSV samples in
  `testdata/anc`; `chainproof` passes `PF.ancestors`.
- Lean (4e67e84): `AncSound.anc_sound` (via `chainSat`: the ancestry trace satisfies the header chain's
  base constraints for trace-read public inputs, so `header_hash`/`header_link` apply unchanged),
  `median_of_counts`; `BlockAnc.blockSys_sat`, `block_mtp`; `BlockPubOk` is the 16-component system,
  `BlockPubOk.mtp`; `blockSys_static`.
- GPU route scoped (docs/design/gpu.md): no generic-AIR CUDA path in stwo-zig; plan IR → STWZEVA, Metal
  composition, then a generic resident CUDA prover. The owner declined CPU cloud spend.
Evidence:
- `lake build` 8864 jobs; `#print axioms` standard for `anc_sound`, `block_mtp`, `BlockPubOk.mtp`,
  `blockSys_sat`, `blockSys_static`, `epoch_hyps_of_rng`.
- Full `zig build test -Doptimize=ReleaseFast`: 96/96 passed (35 min, peak 9.5 GB). Large-block test alone:
  4 samples (log 22–23) hold and balance, 26 min. Tampers (MTP ±1, broken ancestor, other block hash,
  nonzero limbs below CSV, 2048-row CSV trace) each rejected by their constraint; a CSV-era block (height
  500000) proves and verifies. Epoch 0–3 re-proved through the forest (`data/epoch-small-anc`): same set
  `ea4af14d…`; the leaf took 161 s (was 115 s).
Problems / lessons:
- The prover does not take preprocessed columns at an offset: the size guard reads a main-column copy.
- A component without lookups must export as a v1 AIR (`anc.air.toJson`).
- Debug-mode tests abort on forced invalid witnesses (M31 range asserts); run the suite in ReleaseFast.
- The epoch proofs on disk (0–170, 171–1000) are stale after the AIR change.
Next: owner — VL-FRI/VL-NODE trust boundaries; whether to re-prove 0–1000 locally; the GPU plan. Then a
shipped block VK.

## 2026-10-11/12 (session 10) — VL-ORACLE; BLOCK-REC built end to end at small scale
Who: Claude (agent, Opus 5.5), overnight on the owner's "keep going until 9am"
Roadmap: VL-ORACLE done; BLOCK-REC in progress; D-043 proposed
Done:
- VL-ORACLE (`zig build oracle`, acd5641): native-proof mutations, the native verifier and the circuit
  agree (0 disagreements). One apparent disagreement (the preprocessed root) was the circuit pinning
  that root as a statement constant; reclassified. An executable, not a test: stwo-zig logs an error
  on every native rejection, which fails Zig tests.
- BLOCK-REC: block leaf measured (aeb6f8b: 8.27 M variables, proved in 5.2 s, 858 KB); D-043 proposed
  (seed tree-shaped, hash binding per aligned subtree, MTP in the block proof, context in the leaf);
  Lean `rng_leaf`/`rng_node`/`epoch_hyps_of_rng` (83f2c35); leaf checks `checks_sound` (24a3743); seed
  v3 and the seed leaf (305d8c6); block leaf and node circuits, blocks 0–1 demo (d3d9f4c); `SumOk`,
  `sumOk_node`, `sumOk_leaf` (507d7c2); context `ctx_sound` (072b280); the epoch forest and its outer
  verifier (95f565d); `rng_forest`.
- Epochs 0–170 and 171–1000 re-proved and verified under seed v3 (sets unchanged).
Evidence:
- `lake build` 8859 jobs; `#print axioms` standard for every new theorem.
- Tests: leaf checks, seed leaf vs native, context at boundaries with tampers, `blockrec` demo (node
  digest = native join), epoch 0–3 through the forest verified, three tampers rejected.
Problems / lessons:
- A replacement range in `store.zig` swallowed code (restored from git, redone narrowly); an export name
  `block_ctx` collided with the block context AIR's JSON (restored, renamed `block_leaf_ctx`).
- Found while specifying: the previous-block MTP has no aggregator obligation (D-043 part 3).
- Epoch 0–170 through the recursion forest (5b23099): 5 trees, proved in 90 min (peak 17.7 GB), verified in
  0.6 s after the chain, same set `7105b60f…`. Exhaustive VL-ORACLE (8934134): 46,068 sites, 0
  disagreements. Full `zig build test` after the night's changes: 93/93 passed (29m50s, peak 13 GB).
- Lean, the coin theorem's hypotheses: `created_wfe_systems`, `spent_wfe`, `epoch_systems_wf` (WFE only for
  the sets; f108574, 4dbe410); `rec_starts`, `claim_is_record_at`, `ki_count`, **`claim_at_input`** (the
  events are functions of the committed data, D-041 in Lean; 8e6af52, 7181bf6); `created_nodup_of_txids`
  (fa86d67). `decodeSet` range checks (2086bb8). `forest_rng` (ea15018).
- Epoch 171–1000 through the forest: 11 trees, 830 leaves, proved in 7.2 h (01:55–09:05, peak footprint
  40.7 GB on the 24 GB Mac), `forest-1000.bin` 10.8 MB, verified in 1.4 s (the flat run: 63.8 s); same set,
  998 coins, `29a42ec2…` = Core's HASH_SERIALIZED.
Next: owner review of D-043 (MTP option A or B); then the MTP, a shipped block VK.

## 2026-10-11 (session 9) — VL-E2E: the plain verifier end to end
Who: Claude (agent, Opus 5.5), on the owner's roadmap amendments (VL table, D-042)
Roadmap: VL-E2E, VL-POW, VL-OODS done
Done:
- `lean/StarkedAir/Circuit/EndToEnd.lean`: `plain_sound` (composition and balance programs hold ⇒ under
  `StarkSound` the AIRs hold on extracted columns ⇒ with `SZGood`, `sys.SatisfiedExt`), `plain_leaf_valid`
  (header-chain leaf ⇒ `PubValidT`), `sz_good_bound`. Steps proven: `partTerms_eq`, `evalR_row`,
  `row_batch`, `comp_frac_sum` (via `logup_sum` and batch pairing), `fingerprint_poly`, `fracSum_sites`,
  `fracSum_ext`, `static_ext`.
- Docs: verifier-formalization.md (the theorem and its hypotheses), verification.md, roadmap, status.
Evidence:
- `lake build`: 8852 jobs OK. `#print axioms` for `plain_sound`, `plain_leaf_valid`, `sz_good_bound`:
  `propext, Classical.choice, Quot.sound`.
Problems / lessons:
- `SZGood` is stated for the columns `StarkSound` returns; its probability bound needs them to be the
  committed ones (fixed before `(α, z)`). That ordering is outside the logical statement; recorded as
  such rather than encoded.
- VL-POW: `Circuit/Pow.lean` (`powCheckP`, `powCheck_sound`, `Spec.powOk`); op `guess`, hints `lsb`,
  `inv_or_zero` (Lean `Ops.lean`, `glue.zig`); `LeanChannel.pow` replays it for n_bits 0/4/26.
- VL-OODS: `Circuit/Oods.lean` (circle group spec, `shiftP`, `shift_sound`, `#guard`s on generator
  orders); `ShiftTable`/`shiftPoint` in `plain_verifier.zig`; the leaf loads `airs/oods_shift_leaf.json`.
- Evidence for both: full `zig build test` with VL-POW (exit 0, 30 min, all rec-fuzz mutations
  rejected); then `-Dtest-filter` OODS, PoW, pinned mainnet VK, glue parity, leaf wrap: 6/6 passed;
  `#print axioms` standard for `powCheck_sound`, `shift_sound`; exported JSON regenerates byte-identically.
- Lesson: this repo's test filter is `-Dtest-filter=…`; `-- --test-filter` is ignored and runs the
  whole suite.
Next: VL-ORACLE (native-verifier oracle on the REC-FUZZ mutations); BLOCK-REC design per block-rec.md.

## 2026-10-11 (session 8) — M3b coin proof layers 4–5; challenge binding fixed (D-041)
Who: Claude (agent, Opus 5.5), continuing the owner's "M3b and everything not blocked by compute"
Roadmap: UTXO (M3b) in progress (coin proof layers 1–4 done, layer 5 in progress)
Done:
- Lean layer 4 (events): each coin row is its transaction's input or output, with its tuple the event's
  encoding; `coin_block_sum` (the public partial sum, by coin events).
- Lean layer 5 so far: `encE` and its injectivity (`encE_inj`), `phiOf_poly` (with `αₖ = αᵏ`; the
  implementation now uses powers), `coin_in_lex`, `block_claims`, `block_event_sum` (a block's partial
  sum as epoch events).
- **Soundness gap, found while stating the epoch theorem and fixed (D-041):** the LogUp and fingerprint
  bounds need every event fixed before the epoch challenge, but the final set was not in the seed, the
  initial set was bound by `hash_serialized` (no transaction index), and each input's claimed `CTX` was
  a free trace column. Fixes: the seed binds both sets' full encodings (c2c859d); undo records carry the
  creating-transaction index inside the committed stream, URec yields it and the coin row's `CTX` must
  equal it (013dc7e; Lean: `coin_urec`, `urec_bytes`, `coin_in_tuple`; 214 sites per row).
Evidence:
- `zig build test` filters: coin events (with new index-tamper and commitment checks), amounts, block
  commitment, epoch, block 170, block proof file, block system small and block-hash, block negative:
  pass. `lake build` clean, no `sorry`.
Problems / lessons:
- For any challenge-based argument, list every value behind a tuple and check it is fixed before the
  challenge; "the trace is committed" is not enough when the challenge is drawn before the trace.
- All epoch proofs made before D-041 are stale (seed tag v2, undo stream format).
- Later in the session: the epoch sum and balance (`epoch_balance`), the run (`epoch_coin_run`), the
  bridge to Core's coins (`run_map`, `decSer_ser`, `epoch_connect`), the per-transaction amounts and
  `ClaimsOK` (`Block/CoinClaims.lean`), and **`epoch_core`** (standard axioms).
- **Second D-041 gap, found while assembling the epoch and fixed:** URec's record lengths were free
  (records only had to tile the stream), so the claims' boundaries were a trace choice; records now
  commit a 2-byte length (`code ‖ index ‖ length ‖ serTxOut`), URec constrains `TL` to it. Large-block
  test passes after both AIR changes (21m45s); epochs 0–170 and 171–1000 re-proved under the first fix
  (same `hash_serialized` values) and being re-proved under the second.
Next: the wrapper instantiating `block_facts` over an epoch's block systems, and the remaining
hypotheses from `block_sound` (see utxo.md, layer 5, Open).

## 2026-10-10 (session 7) — VERIFIER-LEAN steps 4–5 done; M3b proofs; an amount-check soundness bug fixed
Who: Claude (agent, Opus 5.5), on the owner's "proceed with step 5 (channel and Merkle proven, FRI
soundness stated), then M3b and everything not blocked by compute"
Roadmap: VERIFIER-LEAN step 5 done (end-to-end composition theorem open); UTXO (M3b) in progress
Done:
- VERIFIER-LEAN: Merkle leaf hashing (ecd7fbf), the DEEP response list (185a271), Merkle paths
  (59fbbad), the channel and the transcript order (d0d975f), all Lean-first and in the leaf; FRI
  soundness stated as an assumption (verifier-formalization.md).
- `glue.parse` counted constants' coordinates as registers (n_regs up to ~2^31): fixed in d0d975f;
  leaf tests' peak memory 14 GB → 6 GB.
- M3b: the fingerprint's Schwartz–Zippel step (`epoch_sound_fp`, 04efc40); the coin component's
  row-level soundness (`CoinSound.lean`, f29bbfa) and running sum (`coin_runsum`, 86807b1).
- **Soundness bug, found by the coin proof and fixed:** the coin component's high comparators (`H1`:
  inputs ≤ `MAX_MONEY`, inputs ≥ outputs; `H2`: coinbase ≤ subsidy + fees) were four full bytes, up to
  2^32 > P, so their equations could wrap modulo P: a transaction could output more than its inputs,
  or a coinbase more than subsidy plus fees. Fixed as in the fields' value check: `H1C = 7 − H1 3` and
  `H2C = 7 − H2 3`, range-checked (high limbs < 2^27). Regression test: block 170 with the subsidy one
  satoshi lower and the wrapped comparator is rejected; with the bound's constraint alone removed, the
  same trace balances.
- **Core rule added:** the block's accumulated fees within `MAX_MONEY` (Core's
  `bad-txns-accumulated-fee-outofrange`), checked after each non-coinbase transaction (comparator 3).
  It also keeps the fee accumulator from wrapping, which the coinbase check relies on.
- Amounts at the natural-number level (`in_nat`, `out_nat`, `tend_nat`, `fee_acc`, `coinbase_nat`):
  given the byte ranges the lookups provide, every sum is exact (no wrap), inputs within `MAX_MONEY`,
  outputs at most inputs, the fees the sum of the transactions' fees, the coinbase at most subsidy
  plus fees.
Evidence:
- `zig build test` filters for the recursion set (20/20), channel/Merkle/transcript parity, block system
  small samples, coin events, amounts, epoch (6/6); `lake build` clean; `#print axioms` standard for
  every new theorem.
Problems / lessons:
- A shell command with a stray `cat > file` waited on stdin for 3.5 hours; check background jobs
  actually start.
- Running a Lean build next to the leaf tests OOM-killed the test; the real cause was the register
  count bug above.
- Epoch proofs made before the comparator fix (0–170, 0–1000) use the old coin AIR and are stale.
Next: the coin system links (lookups to the fields, SHA, undo records, fingerprints), the amounts at the
natural-number level, then the step to `connect_of_run`; epochs from a previous set; the sorted pass.

## 2026-10-10 (session 6) — M3a.5 BLK-CHECKS done and proven (`block_sound`)
Who: Claude (agent, Opus 5.5), on the owner's "go forward, finish M3"
Roadmap: BLOCK-AIR → M3a.5 done (M3a.6 next); BLOCK-DATA, UTXO, CATCHUP todo
Done:
- AIRs and witnesses for the checks: fields extension, `block_tables` (8-bit range and opcode
  table), `block_walk`, `block_ctx`, `block_wmerkle`; the nine-component system proves and verifies
  on small samples and satisfies and balances on large ones (b3969e6, cb4a0e6).
- Lean: per-transaction checks (`tx_values`, `tx_prevouts`, `tx_final`), the walker's total, the
  context facts, the witness tree (`wmerkle_sound`), totals, script multiset, commitment selection,
  coinbase structure, and the assembly **`block_sound`** (`Block/BlockSound.lean`): a satisfied system
  with `BlockPubs c pub` gives `checkBlock c raw = none`, given no repeated prevout (D-031).
- Soundness fix found by the proof: `prevMtp` was public as one value with private 16-bit limbs, so
  limbs for `prevMtp + P` also passed. Now two public limbs (`pub 3`, new `pub 7`); D-035 amended.
- D-035 amended: the range table is 8-bit (one shared trace size).
- `tx_final` takes `cutoff < 2^32` (was `2^31`), so header times need no hypothesis.
Evidence:
- `lake build`: green, 8809 jobs; no `sorry`, `native_decide` or `bv_decide`.
- `#print axioms block_sound` (and `merkle_sound`, `wmerkle_sound`, `fields_sound_gen`):
  `propext, Classical.choice, Quot.sound`.
- JSON drift: all 22 exported AIRs equal the Lean export.
- `zig build test`: see the commit that merges this work.
Problems / lessons:
- A single public value split into private limbs is not bound modulo P: either bound the limbs
  (range) or make the limbs public.
- `Setup` (a structure of the parsed block and grammar facts) kept the final assembly short.
- M3a.6 BLK-COMMIT, same session: D-038 (proposed) `C = blake2s(blake2s(raw) ++ blake2s(0x01 ++ undo))`;
  AIRs `block_undo`, `block_b2msg`, `block_b2s` (the proven gadget, chained); **`commit_sound`**
  (a77183f, 86df454). Found while proving: the outer period needed `OUTP·NIL = 0`.
- Memory: the 12-component system at `2^23` rows (774628, 3.96 MB) exceeds 24 GB in the in-memory
  check; that sample is now skipped by the large test.
- BLOCK-DATA, same session: block hash public, proven (`hash_pub`, a8f57fd); `.sbblock` files,
  `chainproof prove-block`/`verify-block`, `scripts/fetch_undo.py` (ba207e0). Block 170 proved and
  verified against the mainnet chain proof. Block 400000: witness checked (2²², 235 s); proving stopped
  for low memory.
- M3b design proposed (D-040, utxo.md); CATCHUP is a compute wall.
- Owner decisions (2026-10-10): D-035 amendments confirmed; D-038 amended to `C = blake2s(undo)`
  (built, 5014aeb); D-039 self-contained block files (built, 2d3efd9); D-040 approved (multiset, epochs at
  Core's assumeUTXO heights).
- M3b, same day: `run_of_balance`, `epoch_sound`, `connect_of_run`, QM31 field, `extsum_sound`,
  `seg_sound`, `rows_sound` (Lean); coin/undo-record/fingerprint components with amount rules; the
  15-component system proves on the samples; blocks 9+170 balance; epoch 0–170 verified from genesis
  (706083a).
Next: the in-circuit plain verifier proof (owner's request), then coin-component Lean links.

## 2026-10-09 (session 5) — M3a.5 design pass
Who: Claude (agent, Opus 5.5), on the owner's request
Roadmap: BLOCK-AIR → in progress (M3a.5 BLK-CHECKS designed, not started)
Done:
- Design: [block-data.md § M3a.5](../design/block-data.md#m3a5-blk-checks-design-approved-2026-10-10-d-035).
  - It flattens `checkBlock` into `BlockOK`.
  - It adds public inputs 2–6 for the context.
  - It adds four components: a range table, an opcode table, the sigop walker and `ctx`.
  - It extends the fields component with per-token checks.
  - The witness tree and commitment reuse the Merkle and SHA components.
- D-035 recorded as proposed.
- Duplicate inputs stay with M3b (D-031, already settled).
Next: owner review of D-035, then stage M3a.5a (`Spec/BlockFlat.lean`).

## 2026-10-09/10 (session 5) — PROOF-STORE done; trust reductions; M3a.5a
Who: Claude (agent, Opus 5.5), owner away 48 h with agreed priorities
Roadmap: PROOF-STORE done; REC-FUZZ done; SPEC-FUZZ done; MMR-LEAN done; LOGUP-SZ done;
LEAF-ONE-PROOF done; BLOCK-AIR: M3a.5a done (AIR stages parked)
Done:
- **M3a.5 design (D-035, proposed), then parked** on the owner's request.
- **PROOF-STORE (D-036):**
  - the `chainproof` CLI, the pinned VK and the frozen shape;
  - pinned requests (review finding 2), checkpoints, extension, the genesis leaf;
  - `prove_loop.sh` and `extend_tip.sh`.
- **Full chain saved and verified;** `T` equals the 2026-10-09 run and an independent recomputation.
  Extended to 970,733 in 334 s; the tip matches your node.
- **REC-FUZZ:** 102,013 mutations over three campaigns, all rejected by the circuit.
- **Spec vs Core** (header and block specs): about 860k cases, 0 mismatches. Constants checked
  against `chainparams.cpp`.
- **Lean:**
  - `Mmr.lean` (`mmr_inclusion`, `fold_eq_mmr`);
  - `RootChecks.lean` (genesis checks exported; `verifyRoot` reads them);
  - `LogUpSZ.lean` and `LogUpSZSystems.lean`;
  - `Spec/BlockFlat.lean` (`checkBlock_none_iff`, `walk_eq_sigOps`, ...).
- **AIR digests** bound to Lean's exact text (byte-identical re-serialization).
- **Scoping note:** proving Core's assumeUTXO `HASH_SERIALIZED`.
Evidence:
- `chainproof verify mainnet data/store/mainnet-0-970347.sbchain`: VERIFIED in 1.5 s;
  `mainnet-to-970734.sbchain`: VERIFIED.
- `#print axioms` gives standard axioms for every new theorem; the drift check (17 exports) is
  identical.
- Tests: `proof store`, `rec fuzz`, `header tree`, `genesis checks` and `re-serializes` all pass.
Problems / lessons:
- **Log-20 leaves peak at 34–37 GB on a 24 GB machine,** so the first two attempts swapped and were
  stopped. Measuring showed transient peaks, not a leak. Fixed with log-19 segments, bounded
  per-process steps, and one-proof leaves. Measure the footprint over time before calling a leak.
- **The Mac sleeps when no `caffeinate` holds it;** keep one running for long jobs.
- **`git add docs` swept in an untracked file** the owner had not approved. Add explicit paths.
Next: owner review (D-035, D-036, the review report, push). Then M3a.5b, or keep the proof fresh with
`extend_tip.sh`.

## 2026-10-09 (session 4) — M3a.4 done: the txid Merkle root is proven
Who: Claude (agent, Opus 5.5), on the owner's "go ahead"
Roadmap: BLOCK-AIR → in progress (M3a.4 BLK-MERKLE done for the txid tree; witness tree with M3a.5)
Done:
- Design and D-034: Merkle nodes are SHA messages (`NODE`/`NPAD` blocks); a Merkle component lays out the
  tree; the transaction count is public input 1.
- AIRs: `block_sha` gains node blocks and the CVE-2012-2459 mutation check; `block_merkle` (new);
  `block_fields` checks `VAL = pub 1` on row 0.
- Zig: `src/block/merkle.zig` (tree layout, SHA plan extension, witness). Tests:
  - the 5-component system proves on blocks 0, 170 and 91812;
  - blocks 481824 and 709632 (1,866 and 2,043 transactions) satisfy the SHA and Merkle constraints with
    the header's root;
  - rejected: a tampered root limb; a duplicated transaction (fails at the mutation check).
- Proofs moved to the 5-component system (`ShaSound`, `Link`, `HashSound`), plus `MerkleSound` and
  `MerkleLink`. Headline `merkle_sound`.
Evidence:
- `lake build` OK (8,773 jobs, no `sorry`). `#print axioms merkle_sound`: `propext`, `Classical.choice`,
  `Quot.sound`.
- `zig build test -Dtest-filter=block` and `-Dtest-filter="block merkle"` pass.
Problems / lessons:
- A positive-offset-free design (comparisons at `−8`) kept the prover unchanged.
- Lookups' degree limits shaped the AIR: `NNE`, `ZZ` and the `LEFT`/`RIGHT` columns keep every
  constraint at degree ≤ 3 and every value at degree 1.
Next: M3a.5 BLK-CHECKS design (including the witness tree and commitment).

## 2026-10-09 (session 3) — M3a.3 done: digests are txids, wtxids and the header hash
Who: Claude (agent, Opus 5.5)
Roadmap: BLOCK-AIR → in progress (M3a.3 BLK-SHA done)
Done:
- `digest_sha256d`, `HashSpec.sha256d_eq`, `TxIndex.lock_unique`, `mid_tuple`, `same_bytes`, `block_word`.
- Transaction ranges: `TxSplit.txT_split`, `tx_layout`, `tx_cols`, `tx_bytes`, `lock_tx`. FieldsSound's
  byte-read lemmas are now generic over a read oracle (`Reads` section). `Link.hash_read` and
  `hash_fields_read` supply the oracle for `hashSys`.
- `whole_data`, `whole_tx`, `split_pieces`, `split_tx`, `txs_rows`, `block_index`, and the headline
  `digest_tx`: the block parses as `b`, and each digest is `SHA256d(b.header)` or the `wtxid`/`txid` of
  `b.txs[TI]`.
Evidence:
- `lake build` OK (8,769 jobs, no `sorry`). `#print axioms` on every new theorem: `propext`, `Classical.choice`,
  `Quot.sound` only.
Problems / lessons:
- `unfold P` inside goals with `ZMod.val` makes `omega` fail with bogus counterexamples (recorded in
  reference/lean.md).
Next: M3a.4 BLK-MERKLE (Merkle component).

## 2026-10-09 (session 2) — M3a.3: message and SHA components built; component soundness proven
Who: Claude (agent, Opus 5.5), with the owner
Roadmap: BLOCK-AIR → in progress (M3a.3 BLK-SHA: AIRs, witnesses, component proofs done; linking next)
Done:
- Fields yield each transaction's byte ranges (62f8838). `block_msg` (bf260ea) and `block_sha` (b7b0d3b)
  AIRs, witnesses and tests, plus negative tests (0c1f74d).
- SHA soundness `digest_sound` (37bc8ab..275fc02): a second hash's digest is SHA256d of its message's
  words, read block by block from the first block.
- Message soundness (c129f50..60968c0): `whole_msg`, `split_msg`, `pad_ok`, `pad_bytes`, `belongs`,
  `word_yield`, `len_yield`.
- `msg_pad`: a message's rows are `Spec.Block.pad` of its data bytes. Linking (`Block/Link.lean`):
  `sha_word`, `sha_len`, `msg_read`, `msg_tuple_linked`.
- Soundness fix (1fffa02): the length rows were checked only mod `P`, and a top length byte up to 255
  allowed `8 · len + P`. Bits 3..7 of that byte must now be clear; `top_lt` proves the bound.
- The owner's `bitcoind` node is reachable over SSH and an RPC tunnel. It is a data source only: the
  machine is too small to prove on. Credentials stay in `prove-any-chain/.env.local`, which is gitignored
  here.
Evidence:
- `lake build`: 8,763 jobs, OK. `#print axioms` on `digest_sound`, `whole_msg`, `split_msg`,
  `pad_bytes`, `word_yield`, `len_yield`, `belongs`, `msg_pad`, `sha_word`, `sha_len`, `msg_read`,
  `msg_tuple_linked`: only `propext`, `Classical.choice`, `Quot.sound`.
- `zig build test -Dtest-filter=block` passes (exit 0). (bytes, fields, msg, sha) proves and verifies
  on blocks 0, 170 and 91812. Txid digests reproduce the Merkle roots, including on segwit blocks
  481824 and 709632.
Problems / lessons:
- The prover rejects preprocessed columns read at a nonzero offset (`PreprocessedOffsetUnsupported`).
  Use an extra periodic indicator for the shifted row instead (`IS56`, `IS0`).
- Proving the length rows against the spec exposed the mod-`P` gap. Check for wrap-around whenever a
  constraint compares a multi-byte value.
Next: one message per id, then compose into "digest = `Spec.Block.sha256d` of the message"; the fields' tx
yield semantics (tuples are `serNoWit`/`serWit` ranges).

## 2026-10-09 — Full chain re-proven with the header tree
Who: Claude (agent, Opus 5.5)
Roadmap: HC-HASHTREE → done
Done:
- `spike chain 20 70 26`: 243 leaves, 242 nodes, root verified with the public-data VK; `T` equals the natively
  recomputed MMR root over 970,348 block hashes ([report](../reports/2026-10-09-full-chain-tree.md)).
Evidence:
- Log `data/chain_full_tree.log`: leaves 45,317 s, fold 5,098 s, verify 1.09 s, root proof 981,000 bytes.
Problems / lessons:
- Leaves cost about 2.5× the previous run: the segment proof now includes the tree component at the same row
  count (no lifting yet).
Next: M3a.3 BLK-SHA.

## 2026-10-08 (session 4) — M3a.1 and M3a.2 done and proven
Who: Claude (agent, Opus 5.5), with the owner
Roadmap: BLOCK-AIR → in progress (M3a.1 BLK-BYTES, M3a.2 BLK-FIELDS done)
Done:
- M3a.1 block byte table: `bytes_rows`, `read_byte` (33e3237).
- M3a.2 grammar layer `toksBlock_parse` (b898e56); fields AIR, tokenizer and witness (310ab0d); AIR-layer proof
  through `fields_sound` (8bb66a9 … this commit).
- Soundness fix found while proving: bound the 5-byte CompactSize's top byte (95a05bc).
Evidence:
- `zig build -Dtest-filter=block -Doptimize=ReleaseFast test`: 11/11 (6 small samples prove and verify with the byte table;
  5 large ones satisfy the constraints; tampered rows and bytes rejected).
- `lake build` clean, no sorry; `#print axioms fields_sound`: propext, Classical.choice, Quot.sound; JSON drift: ok.
Problems / lessons:
- `set` abbreviations break rewrites against lemma outputs stated on the original terms; state lemmas
  over abstract `M`/`R` with hypotheses instead.
- `by` blocks inside applications elaborate before implicit naturals are unified; use `refine … ?_`.
- `unfold P` inside goals that mention `ZMod P` values creates distinct omega atoms; bound via `lt_P`.
Next: M3a.3 BLK-SHA; the full-chain run with the tree continues (see status).

## 2026-10-08 (session 3) — Prover race fixed; CIRCUIT-GLUE done
Who: Claude (agent, Opus 5.5), with the owner
Roadmap: CIRCUIT-GLUE → done; PROOF-STORE proposed; HC-HASHTREE full run in progress
Done:
- Fixed an intermittent `ConstraintsNotSatisfied` in multi-component proofs (fdd5a03): two components evaluate
  concurrently and allocated from one arena; `system.prove` now wraps the allocator thread-safely.
- Glue defined in Lean, exported, replayed (15b6496); proofs: `blake2s_sound`, `node_sound`, `node_compose`, digests, key.
Evidence:
- Before the fix about 1 in 4-5 runs of `spike chain 16` failed (ReleaseSafe: integer overflow in the accumulator
  merge); after it, 10/10 pass.
- `glue parity` tests: leaf, and node in topology and value mode, gate-identical to the hand-written builders; the
  node proves and verifies.
- `lake build` clean, no sorry; `#print axioms` of the new theorems: propext, Classical.choice, Quot.sound.
Problems / lessons:
- The first full run with the tree died at start (the race); restarted at fdd5a03, running.
- A word-level Blake2s spec with the chaining value as a function evaluated exponentially (16^blocks); materialize lists.
Next: let the full-chain run finish and write its report; then M3a.1.

## 2026-10-08 (session 2) — IR-LOGUP, BLAKE2S, M3a spec, HC-HASHTREE built and proven
Who: Claude (agent, Opus 5.5), with the owner
Roadmap: IR-LOGUP, BLAKE2S, BLOCK-SAMPLES, BLOCK-SPEC, BLOCK-AUDIT → done; HC-HASHTREE → built and proven, full-chain re-run todo
Done:
- Owner decisions D-027..D-033 (multi-component LogUp, spent-output slots, Blake2s commitments, duplicate inputs in M3b, header commitment = MMR).
- Private repo starknet-innovation/starked-bitcoin created; authors rewritten to the GitHub noreply address. Nothing pushed.
- IR-LOGUP (Lean semantics, system prover, in-circuit), BLAKE2S (`compress_sound_air`), block spec and serialization round trip.
- HC-HASHTREE: tree + header-v7 components and `tree_root_sound` (a2066db); leaf over the system with the root entry (bb1a9c0);
  Lean aggregation with `T` (b668b4e); node computes `T` in-circuit, MMR fold, VK sizes, inclusion proofs, native `T` check (this commit).
Evidence:
- `zig build -Dtest-filter=...`: leaf, node (T = perfect root over 32 hashes; node 229–328 s Debug), header tree (MMR, inclusion, blockHash) pass.
- `spike chain 12 3 10 data/headers.bin 53`: 4 segments (16+16+16+4), 3 nodes, root verified; `T` equals the native MMR root over 52 hashes.
- `lake build` clean; `#print axioms` for `pub_compose_T`, `leaf_valid_T`, `chain_from_genesis_T`: propext, Classical.choice, Quot.sound.
Problems / lessons:
- A first background chain run stopped silently after leaf 1 (exit status hidden by a pipe); the direct rerun completed. Not reproduced.
- 1-header segments have no tree node: the plan now uses ≥ 2-header segments and leaves an odd last header out.
Next: full-chain re-run with the tree (`spike chain 20 70 26 data/headers.bin`, about 8 h+), then M3a.1 (block AIR).

## 2026-10-08 — M1 and M2 done: full chain checked and proven to one root
Who: Claude (agent, Opus 5.5)
Roadmap: HC-FULLRUN, AGG, RECURSION, VK → done; IR-LOGUP → moved to M3; REC-STMT-EQ → partly done
Done:
- `fullrun 16 check`: heights 0..970,347, 0 failures; chainwork equals Core's (blockchair).
- `spike chain 20 70 26`: 243 leaves, 242 nodes, root verified; 8.2 h CPU wall.
- `leafIdentity`: the verifier derives leaf identities from public data; drivers use it.
Evidence: [report](../reports/2026-10-08-full-chain.md); `zig build test` 32/32.
Problems / lessons:
- The full run's VK used the leaf proofs' own hashes; fixed afterwards and checked at
  every leaf size used, but the 8 h run was not repeated.
Next: REC-FUZZ, then M3 after the owner's decisions (status.md, Needs owner).
## 2026-10-07 — M2: plain in-circuit verifier, leaf, node, aggregation (Lean + Zig); headers downloaded
Who: Claude (agent, Opus 5.5), with the owner (Q-MASK choice B)
Roadmap: REC-PROFILE, REC-COMPOSE, REC-MASK, REC-LEAF, REC-FOLD → done; AGG → in-progress (full-chain run); HC-FULLRUN → in-progress (check running)
Done:
- REC-PROFILE (ab8d1fc), REC-COMPOSE `segment_compose` (31e1db4), `dag_correct` (1c973bb).
- D-024 plain in-circuit verifier for multi-offset, no-LogUp proofs (089faee).
- REC-LEAF (0eb473a): leaf circuit, proved and verified natively.
- AGG-LEAN (d4b5714): `pub_compose`, `leaf_valid`, `chain_from_genesis`.
- REC-FOLD (2d89e67, D-025): node circuit with in-circuit `PubLink` and identity key.
- AGG (933b7a8, 9267084): fold driver, node identity from topology, `verifyRoot`, `spike chain`.
- All 970,348 mainnet headers (0..970347) downloaded and merged, every link checked.
Evidence:
- `zig build test`: 32/32. Lean builds; new theorems use standard axioms only.
- `spike agg 16 4 70 26`: 1,024 headers → one root proof (0.98 MB), verified in 0.23 s.
- `spike agg 20 2 70 26`: 8,192 headers; leaf 31–33 s + 33 s segment, node 24 s, 13.3 GB peak.
- `spike chain 12 3 10 … 40`: mixed leaf sizes and an odd carry; chainwork 40 × 0x100010001.
Problems / lessons:
- `verifyProofBytes` returns the verifier circuit's own output, not the proven circuit's
  digest; the proven digest is `request.output_digest`, bound by acceptance.
- Adding a package that a dependency already imports creates a duplicate module; use the
  dependency's re-export (`circuit_cpu.verify.Request`).
- Zero component sizes are not a valid padding target; start the fixpoint from a leaf's padded sizes.
Next: finish `spike chain 20 70 26 data/headers.bin` (data/chain_full.log) and `fullrun 16 check`
(data/fullrun_check.log); write the report; close M1 and M2.

## 2026-10-07 (session 4) — HC-V6 proven, Core audit, full-chain tooling; download running
Who: Claude (agent), with the owner
Roadmap: HC-V6, HC-AUDIT → done; HC-FULLRUN → in-progress. Decision D-022 (owner): defer GPU/H200.
Done:
- HC-V6 minimum block version (BIP34/66/65; heights verified in Core `chainparams.cpp`): spec,
  AIR v6, witness, real segment at 400000, `version_sound`, added to `SegmentValid` (f8dc841).
- HC-AUDIT against Core master: `SegmentValid` covers every mainnet header rule except
  `time-too-new` (verification.md § Coverage audit).
- `scripts/fetch_headers.py` (verified header download) and `spike fullrun` (2873f78).
  Heights 0..2047: check mode OK, Metal prove+verify OK, chaining OK, chainwork exact.
Evidence:
- `lake build` OK (8733 jobs); `#print axioms header_chain_sound` → standard axioms only.
- `zig build test`: 27/27.
Problems / lessons:
- Blockstream started returning 429 under 4 parallel workers; the fetcher now puts a failing
  source on cooldown and uses the other.
- An overclaiming test comment ("version 3 refused" may fail on PoW first) was corrected.
Next: when the download finishes, merge the chunks (`fetch_headers.py --merge data/chunk_{0,1,2,3}.bin`)
and run `spike fullrun 16 check data/headers.bin`; then `fullrun 18 metal` to measure the full-chain proving time.

## 2026-10-07 (session 3) — HC-V5, HC-TOP, BENCH-RAITO, FV-Z3; version rule found missing
Who: Claude (agent), with the owner
Roadmap: HC-V5, HC-TOP, BENCH-RAITO, FV-Z3 → done. New: HC-V6 (next), HC-AUDIT, HC-FULLRUN.
Decisions: D-020 (exact chainwork, owner), D-021 (s ≥ 16, agent).
Done:
- HC-V5 exact chainwork: definition 5199752, proof 79d2fde (`work_q`, `work_step`, `work_out`,
  built on the generic `carry_chain`/`shift_sum`/`cauchy`).
- HC-TOP: `Spec/Chain.lean` `SegmentValid` and `header_chain_sound` (9a6ea99).
- BENCH-RAITO: our SHA AIR is about 250× faster than Raito's Cairo SHA-256 under `scarb prove` (84a42fe).
- FV-Z3: `scripts/air_z3.py`. Four windows unique, SHA round unknown, control behaves (this commit).
Evidence:
- `lake build` OK (8731 jobs). No sorry/native_decide/bv_decide. `#print axioms header_chain_sound`
  → propext, Classical.choice, Quot.sound.
- `zig build test`: 26/26. JSON drift: in sync. Benchmarks and Z3 runs: see the reports.
Problems / lessons:
- **A consensus rule was missing.** Core rejects low block versions after BIP34/66/65
  ("bad-version"). I had wrongly recorded that version rules never matter. Found while answering
  the owner; now HC-V6, plus HC-AUDIT so that a line-by-line check of Core replaces memory.
- Z3: integer encoding hopeless at this size; cone of influence + bit-vectors made 4/5 tractable.
- Lean: `set` trap again (facts derived after `set` keep the unfolded form); derive first, set last.
Next: HC-V6 (version rule). Q-HEADERS is open for HC-FULLRUN.

## 2026-10-07 (session 2) — HC-V4 median time past: defined, tested, proven
Who: Claude (agent), with the owner
Roadmap: HC-V4 → done; HC-V5 → next. Owner decisions D-018 (counting) and D-019 (M1 before M2).
Done:
- Spec `mtpOk` (Core `GetMedianTimePast`) with `#guard`s, including mainnet height 101982 whose
  time is below two predecessors. Counting equivalence `mtpOk_iff_count` and `sentinel_sound` proven.
- v4 AIR (`Mtp.lean`, rows 229–240, 394 constraints, 52 preprocessed, 88 pubs), Zig witness,
  tests, real pre-history test data (6fa5376, c903ecb).
- Soundness (`MtpSound.lean`): `mtp_window`, `mtp_cmp`, `mtp_count`, `mtp_out`, `mtp_core`.
Evidence:
- `lake build`: OK, 8727 jobs. No sorry/native_decide/bv_decide. `#print axioms` on all 10 main
  theorems → `propext, Classical.choice, Quot.sound`.
- `zig build test`: 23/23 passed. JSON drift: all 4 files in sync.
- Python brute force (200k cases) and a Zig randomized test (100k) agree: the sentinel counting
  rule matches Core's sorted median (sound always, and complete for t > 0).
- Benchmark: 1024 headers at 2^18 rows, Metal, 70 queries/26-bit PoW: 3.65 s prove (≈ 280
  headers/s, down from ≈ 350), 0.13 s verify, 1.07 MB.
Problems / lessons:
- My first `#guard` had the median of 1..11 wrong; the guard caught it. Keep writing guards
  before the circuit.
- The Blockstream API rate-limited after the timestamp scans. Fetched the new test data from
  mempool.space (same Esplora API) and recorded the source.
- The doc-edit script aborted midway but the shell chain still committed. Fixed in c903ecb.
  Run edit scripts so a failure stops the commit (`&&`, assertions).
- `set` lesson again: facts obtained after `set x := e` mention `e`, not `x`; state them with
  the `set` name.
Next: HC-V5 (chainwork). Start with the design note in `docs/design/consensus-rules.md` § v5.

## 2026-10-07 — v3b retarget proven; docs and PM process
Who: Claude (agent), with the owner
Roadmap: HC-V3B → done (5e219bb); DOCS → done
Done:
- `retarget_sound` proven (5e219bb). The new file `RetargetDiv.lean` holds
  `rt_divq`, `rt_rem`, `rt_cap` and the final assembly. `header_pow_ex`
  exports the PoW row's exponent and powLimit facts.
- Documentation tree, README map and PM process (4df8c1e). The old docs
  moved to `docs/design`, `docs/airs` and `docs/reports`.
Evidence:
- `lake build`: all 8724 jobs OK. No `sorry`, `native_decide` or `bv_decide`.
  `#print axioms` on `retarget_sound`, `chain_sound_v2` and `state_sound` →
  `propext, Classical.choice, Quot.sound`.
- `zig build test`: green.
- JSON drift check: all four `airs/*.json` files match the Lean export.
Problems / lessons:
- A single proof took 47 minutes and hit the heartbeat limit. The causes:
  `omega` over a ~70-fact context (including `(by omega : …)` inside a term),
  let-bound `set` variables, and bounds stated about the unfolded expression.
  Fixed with `clear * -`, `clear_value` and top-level helper lemmas; the
  proof now takes 15 s. Bisecting with truncated copies of the module built
  in parallel found the culprit quickly. The rules are recorded in
  [reference/lean.md](../reference/lean.md).
- Retarget soundness depends on the PoW row's powLimit constraints. This is
  recorded in [verification.md](../reference/verification.md).
Next: HC-V4 (median time past). Start with the design section in
`docs/design/consensus-rules.md` and a layout plan in `docs/airs/header-chain.md`.

## 2026-10-06 — Repo bootstrap through header chain v3b (definition)
Who: Claude (agent), with the owner
Roadmap: SPIKE, STWO-225, SHA, IR-V1, HC-V1, HC-V2, HC-V3A → done; HC-V3B definition done
Done:
- Scaffold and Lean-first spike (9b95bb6); Zig↔Lean differential test (a0e54a5).
- Filed teddyjfpender/stwo-zig#225 (the verifier doesn't pin the
  preprocessed root; forgery reproduced).
- SHA-256 compression AIR (665b732) and its soundness proof (daae642,
  69ba59a, f18e90d).
- IR v1 (1e3a824). Header chain v1 (2fa7211, 69b2335), v2 (829a7e4,
  3323650), v3a (f9f7a95, 508cfd8), v3b definition and tests (b7ab5ce), and
  the retarget proof groundwork (0a808ce, f0297d8).
Evidence:
- The per-AIR docs list the tests, theorems and benchmarks.
Problems / lessons:
- A claim about stwo-zig's CUDA support taken from its README was wrong.
  Verify upstream claims in source code.
- `lake env lean` ignores `autoImplicit=false`; use `lake build`.
- `norm_num` cannot prove M31 prime; use Lucas–Lehmer.
Next: finish the v3b proof.
