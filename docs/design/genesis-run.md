# The run from genesis: plan and cost (GENESIS-PLAN)

Status: **proposal for the owner**, 2026-11-24. Nothing here is started. Figures marked *measured* come
from runs in the log (sessions 46b, 47, 48); the others are estimates and say from what.

> **Update 2026-11-25:** the block proofs need not run on H100s. Measured on the same sample, an L40S
> ($1.09/h) is at 92 % of an H100's speed with byte-identical proofs, and an RTX 4090 equals it on the
> classes it fits: block proofs about $315 instead of $1,170–1,270 (secure prices). See
> [gpu-util.md](gpu-util.md). The table below is not yet redone; the trees and set passes are not
> measured on those cards.

## What the run produces

One sealed proof that blocks 0 to 972,500 connect as Bitcoin Core connects them (with the rules of
[connect-rules.md](connect-rules.md), now including BIP68 and the full sigop cost), ending in the coin set
after block 972,500 with Core's `hash_serialized`. It starts from the empty set, so the snapshot limit of
D-059 (coin times taken from a set file) does not apply. The limit of D-060 stays: coins created at heights
0–10 carry time 0.

## Cost in one table

GPU prices are RunPod's on 2026-11-24: H100 $2.69/h (community) or $4.39/h (secure); H200 $3.59/h or
$5.29/h. The community cloud had no H100 on each of the last four tries, so the right-hand column is the
one to plan on.

| Part | Work | Community | Secure | From |
|---|---|---|---|---|
| Block proofs, 972,501 blocks | 262 H100-hours, +10 % for retries and the ~130 blocks that need an H200 | $780 | $1,270 | *measured* model, below |
| Block trees (one leaf per block, nodes) | 110–130 H100-hours | $300–350 | $480–570 | 0.40 s per block *measured* on 10,000 blocks in October, with the old AIRs; not re-measured |
| Set passes, 6 boundary sets twice and the final set | about 92 H200-hours | $330 | $490 | about 16 M coins per H200-hour (October's passes); set sizes partly estimated |
| Epoch roots, joins, seal | a few GPU-hours and one large-memory CPU pod | $30 | $50 | October's runs |
| Data: replay of the chain, transfer, storage | CPU pod with 64 GB for a day, AWS egress of about 800 GB, volumes | $150 | $200 | AWS's public egress price; see "Data" |
| Rehearsal first (one epoch end to end on the new AIRs) | | $40 | $60 | October's rehearsal cost $51 |
| **Total** | | **about $1,650** | **about $2,650** | |

I would plan on **$2,500–3,000** and treat anything under $2,000 as luck with the community cloud.
Wall-clock: the block proofs and trees are about 400 GPU-hours and split across machines, so about 4–5
days on four H100s, plus the set passes (they can overlap), plus the preparation below.

What could move the total: the tree figure (the leaf circuit verifies a block proof whose AIRs grew since
October; I have not re-timed it); the set sizes at the boundaries; failures that need reruns.

## Where the block-proof figure comes from (measured)

- Needs of every block to 492,992 and from 935,001, and of 1 block in 10 between
  (`data/survey/`, log session 47).
- An H100 run of 590 blocks spread over every era (`cuda-epoch --heights`, log session 48): 459 s,
  0.78 s per block, GPU 84 % busy. Fit: **time per block = 0.082 s + 0.738 s per 10^9 proven cells**
  (pipeline wall time per block on one H100 with 20 vCPUs; residual 0.29 s rms).
- Applied to every measured block under `sizesAuto` (tight, early, tiered, uniform):

| Heights | GPU-hours, four profiles | with `tiered` only |
|---|---|---|
| 0–99,999 | 2.3 | 2.3 |
| 100,000–199,999 | 3.4 | 4.0 |
| 200,000–299,999 | 7.7 | 10.2 |
| 300,000–399,999 | 16.8 | 23.1 |
| 400,000–499,999 | 29.2 | 41.3 |
| 500,000–599,999 | 34.2 | 47.9 |
| 600,000–699,999 | 40.0 | 54.3 |
| 700,000–799,999 | 42.0 | 58.5 |
| 800,000–899,999 | 50.6 | 78.5 |
| 900,000–972,500 | 35.4 | 56.7 |
| **Chain** | **262** | **377** |

The fixed part (0.082 s on every block) is 22 hours of the 262. About 130 blocks need the uniform profile
at 2^22 (a 108 GiB arena): they go to an H200, as six did in October.

## Epochs

An epoch is a range of blocks proven under one challenge. The seal's statement bounds an epoch: its input
count plus the coin counts of its start and end sets must stay below 2^30 (`EpochOk`), and its coin events
below 2^31. Inputs per 100,000 blocks, from the needs: about 0.3 billion in all below 400,000, then 409 M,
444 M, 553 M, 578 M, 732 M, and 527 M for 900,000–972,500.

Proposed: seven epochs, `[0, 500,000)`, three of 100,000 blocks to 800,000, `[800,000, 850,000)`,
`[850,000, 900,000)`, `[900,000, 972,500]`. Six boundary sets (about 60 M, 62 M, 75 M, 110 M, 175 M and
170 M coins; the first is near a measured 53.6 M at 492,992, the last three are estimated from set-file
sizes), each proven under two challenges, and the final set once: about 1.47 billion coin records.
Fewer epochs would save set passes but do not fit the 2^30 bound; more epochs cost about $50–110 each.

## Rehearsal on the new AIRs (2026-11-25 to 27): done

Blocks 0 to 3999 as two epochs from genesis, proved end to end on GPUs and sealed: block proofs, both
trees, both epochs verified, three set passes on the GPU (each with a CPU byte check), roots, join,
chain verification with set proofs, seal (588,753 bytes), verified on the pod and again on the Mac
(3,836 coins, 19,995,000,000,000 sat, `hash_serialized fd469d52…`). Logs and outputs in
`data/store/gpu/2026-11-2{5,7}-rehearsal/` (local). Measured there (*measured*, 6 vCPU-class pods):

| Step | A40 48 GB ($0.59/h) | A100 80 GB ($2.19/h) |
|---|---|---|
| Block proofs, genesis era | 0.111 s/block | 0.108–0.118 s/block |
| Block proofs, 935,001–935,300 | 3.09 s/block | 2.14 s/block |
| Tree leaves, genesis blocks (2^21) | 0.37 s | 0.23 s |
| Tree leaves, recent blocks (2^22) | 0.62 s | 0.39 s |
| Tree nodes (2^24, peak 47 GB) | do not fit | 2,000-block tree in 19–20 min with leaves |
| Set-pass segment (test logs) | – | 0.14 s + tree |

Found and fixed on the way: `PreRoots` sized for two profiles (crash on `tight`/`early`), the tree
prover's GPU list fixed at sm_80/sm_90 (refused every 48 GB card), `prove_set.sh build` relinking
`cuda-epoch-tree` against the stubs, the catalog allocator race (session 49b).

**New prerequisites the rehearsal showed:**
- **Exported circuits per shape.** Epoch roots exist per child count and the seal per exact list of
  the epochs' child counts (`chain_seal <m,m,…> genesis`, plus the SEAL-T variant). The rehearsal
  needed `epoch_root_6`, `_7`, `_7_prev` and `chain_seal(_t32)_6_7_genesis`, exported from Lean.
  The run needs the same once its forests are known: export after the trees, before the join.
- **Nodes need 80 GB.** Leaves (8 GB peak) fit any card; tree nodes do not fit 48 GB. Split the
  trees: leaves on cheap cards, nodes on A100/H100 80 GB.
- **Transfers.** Uploads ran at 8–30 MB/s on these hosts (not the 1 MB/s of October), but one 5.6 GB
  scp reported success with 2.5 GB written: check sizes after every transfer.
- **Pod watching.** An A100 idled about 7 hours after its script ended (about $15); see the log.

## What must be built or checked first

1. **A rehearsal on the new AIRs.** Completed for blocks 0–3,999 across two epochs, above.
2. **Prepare each epoch once.** The preparer streams block and undo inputs, retains the live coin set,
   and sorts it to write the ending set. Measure preparation peak RSS for the selected boundaries.
   Proving workers can reuse the resulting preparation without loading either boundary set.
3. **The chain's data at the provers.** See "Data".
4. **Driving several GPUs** for days. Use separate worker directories with disjoint height lists,
   then collect the block proofs. Device assignment, transfer, and aggregation still need a run plan.
5. **Open defects to look at before the run:** a forced `--tiered` run failed at its first block with
   `CudaCatalogBodyMismatch` (session 48; the automatic choice proved 590 blocks without it); the set-pass
   driver's test-strength decode error (session 45b).

### Reusing epoch preparation across workers

Run `chainproof prepare-epoch <headers.bin> <epoch-dir> <to> <file.sbchain>` once per epoch.
Add `--from <start> <previous-set.bin>` for an epoch after genesis. The command writes
`set-<to>.bin` for assembly and publishes `prepared-<to>.bin` after the set write succeeds.

Copy the preparation file to each worker's directory with its assigned block, undo and context files.
Use the same header prefix and chain proof on every worker. Run
`cuda-epoch <headers.bin> <worker-dir> <to> <file.sbchain> --prepared --only <height-list> --resume`
with one list and directory per worker so their deferred-height files stay independent.
`chainproof prove-epoch` also accepts `--prepared` when proving the whole epoch on CPU.
The preparation supplies the start height. Keep the epoch inputs and preparation fixed while workers run.

The preparation has a checksum, the header prefix digest and length, the epoch range, boundary
set digests and ending-set facts, and one 32-byte commitment per height. A worker reconstructs the
standard epoch challenge and checks its assigned witnesses against the stored commitments.
On resume it checks existing proofs' public inputs and proving profile configuration before
skipping them. Move a stale proof out of the worker's proof directory to regenerate that height.
Collect each worker's `proofs/<h>.sbblock` in the assembly directory, along with the preparer's
ending set. The normal verifier recomputes the challenge from the proofs and sets.

## Data

Every block, its undo data and the boundary sets must reach the provers: about 700 GB of blocks plus the
undo streams.
- **Making it:** `replay` from genesis writes blocks, undo, `.ctx` and the sets. The node (16 GB) cannot
  replay past about height 490,000; a CPU pod with 64 GB can ($0.44/h).
- **Moving it:** uploads into a pod through its SSH port are capped near 1 MB/s (log, the set-pass runs of late October), which
  would take over a week. The pods download at about 90 MB/s, so the data should sit somewhere they can
  pull from: an object store (the project already uses Cloudflare R2, which does not charge for downloads),
  filled once from the node. That one upload leaves AWS and is billed by AWS: about $0.09 per GB, so
  roughly $70 for 800 GB. *This is a charge on the node's AWS account, not RunPod's.*
- An alternative with no AWS egress: a pod syncs its own Bitcoin Core (about a day on a fast machine) and
  replays there. More pod time, no transfer.

## What the owner decides

- The genesis rehearsal is complete. The next measurement is peak RSS and elapsed time for one representative recent epoch preparation.
- The data route: R2 with a one-time AWS egress charge, or a Core sync on a pod.
- A budget for the run itself, once the rehearsal has re-timed the trees.
