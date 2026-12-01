#!/usr/bin/env bash
# SEAL-ROOT (issue #2; docs/design/chain-seal.md § "The root proof for the Cairo verifier"): checks a
# seal root proof end to end, as a consumer outside this repository's verifier would.
#
#   scripts/verify_seal_root.sh <root.proof> <stwo_cairo_verifier dir> <verify-seal args...>
#
# 1. `chainproof verify-seal <verify-seal args...>` recomputes the seal's output digest from public data
#    (the native checks of chain-seal.md § "What stays native") and prints the Cairo verifier output a
#    root proof under the pinned root VK (vk/epoch/sealroot-*) must give for that digest.
# 2. `scarb execute` of upstream's unmodified `stwo_circuit_verifier` (proving@5a7c5ed, the
#    `stwo_cairo_verifier` workspace of https://github.com/starkware-libs/proving) on <root.proof>.
# 3. The two outputs must be equal. Exits 0 and prints "SEAL ROOT ACCEPTED" only then.
#
# Mainnet (inputs under the gitignored data/; the upstream clone at data/upstream/proving):
#   scripts/verify_seal_root.sh data/sealroot972/root.proof data/upstream/proving/stwo_cairo_verifier \
#     data/store/mainnet-q70-p26-l20.vk data/store/mainnet-to-972502.compact.sbchain data/seal972/outT \
#     data/seal972/e945:945000:935001:none data/seal972/e972:972500:945001:none
set -euo pipefail
[ $# -ge 5 ] || { sed -n 2,17p "$0" >&2; exit 2; }
proof=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
verifier=$2
shift 2
root=$(cd "$(dirname "$0")/.." && pwd)

seal_log=$("$root/zig-out/bin/chainproof" verify-seal "$@" 2>&1) || { echo "$seal_log" >&2; echo "REJECTED: verify-seal failed" >&2; exit 1; }
echo "$seal_log" | grep -E "^VERIFIED|seal output digest|Cairo verifier output expected"
want=$(echo "$seal_log" | sed -n 's/.*Cairo verifier output expected for the root proof ([^)]*): { \(.*\) }/\1/p' | tr -d ' ' | tr ',' ' ')
[ -n "$want" ] || { echo "REJECTED: no pinned root VK names this seal's VK" >&2; exit 1; }

cairo_log=$(cd "$verifier" && scarb --profile proving execute -p stwo_circuit_verifier --features qm31_opcode \
  --print-program-output --print-resource-usage --output none --arguments-file "$proof" 2>&1) \
  || { echo "$cairo_log" | tail -5 >&2; echo "REJECTED: the Cairo circuit verifier rejected the root proof" >&2; exit 1; }
got=$(echo "$cairo_log" | awk '/^Program output:/{f=1;next} /^Resources:/{f=0} f{printf "%s ", $1}' | sed 's/ $//')
steps=$(echo "$cairo_log" | sed -n 's/^[[:space:]]*steps: //p')
echo "Cairo verifier: accepted, ${steps} steps; output ${got}"
if [ "$got" != "$want" ]; then
  echo "REJECTED: the Cairo verifier's output is not the pinned root over this seal's digest (want ${want})" >&2
  exit 1
fi
echo "SEAL ROOT ACCEPTED: upstream's Cairo verifier accepted a proof of the pinned root circuit over the pinned seal with the digest verify-seal recomputed"
