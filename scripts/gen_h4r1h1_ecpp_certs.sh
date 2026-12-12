#!/usr/bin/env bash
# One-shot: all PARI JSON in A234451_ECPP_CERT_DIR → h4r1h1_ecpp_certs.lean, then optional rebuild.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
CERT_DIR="${A234451_ECPP_CERT_DIR:-$ROOT/.oma/scratch/certs}"
OUT="${1:-$ROOT/.oma/scratch/h4r1h1_ecpp_certs.lean}"
PY="$ROOT/scripts/pari_ecpp_to_lean.py"

E_LIST=(1704 2139 2191 2367 2370 4002 4060 4062)
: >"$OUT"
for e in "${E_LIST[@]}"; do
  j="$CERT_DIR/e${e}-ecpp-cert.json"
  if [[ -f "$j" ]]; then
    echo "# generating e=$e from $j" >&2
    python3 "$PY" "$e" "$j" >>"$OUT"
  else
    echo "oma: skip e=$e (no $j)" >&2
  fi
done
echo "wrote $OUT ($(wc -c <"$OUT") bytes)" >&2
if [[ "${2:-}" == --rebuild ]]; then
  python3 "$ROOT/.oma/scratch/build_h4r1h1_proof.py"
fi