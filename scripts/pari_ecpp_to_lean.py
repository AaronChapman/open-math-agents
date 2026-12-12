#!/usr/bin/env python3
"""Convert PARI primecert JSON to Lean lemmas using Hex.ECPP.compact_sound.

Usage:
  python3 scripts/pari_ecpp_to_lean.py <e> <path-to-eNNNN-ecpp-cert.json> [-o outfile.lean]

Writes a TotientPowers fragment: terminal norm_num + bottom-up compact_sound chain
and `certPrime<id>` alias for the staged A234451 proof (see h4r1h1_new_certs.map.json).

Expects JSON array of steps {N,t,s,a4,x,y} (decimal strings or ints), top-first.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

# Staged H1 witness band (must match build_h4r1h1_proof.py eList).
E_LIST = [784, 1110, 1704, 2008, 2139, 2191, 2367, 2370, 4002, 4060, 4062]
CERT_PRIME_BASE = {784: 119, 1110: 120, 2008: 121}


def cert_prime_name(e: int) -> str:
    if e in CERT_PRIME_BASE:
        return f"certPrime{CERT_PRIME_BASE[e]}"
    try:
        i = E_LIST.index(e)
    except ValueError as err:
        raise SystemExit(f"unknown exponent e={e}, not in eList") from err
    return f"certPrime{122 + i}"


def step_q(step: dict) -> int:
    n, t, s = int(step["N"]), int(step["t"]), int(step["s"])
    m = n + 1 - t
    if m % s != 0:
        raise ValueError(f"bad step: (N+1-t)={m} not divisible by s={s}")
    return m // s


def lit(n: int) -> str:
    if n < 0:
        raise ValueError(n)
    if n <= 0xFFFF_FFFF or n.bit_length() <= 32:
        return str(n)
    h = f"{n:x}"
    # Lean allows underscores in numeric literals
    if len(h) > 16:
        parts = [h[i : i + 16] for i in range(0, len(h), 16)]
        h = "_".join(parts)
    return f"0x{h}"


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("e", type=int, help="exponent (e.g. 1704 for N=2^e+3)")
    ap.add_argument("json_path", type=Path)
    ap.add_argument("-o", "--output", type=Path, help="Lean fragment (default stdout)")
    args = ap.parse_args()

    steps = json.loads(args.json_path.read_text())
    if not steps:
        raise SystemExit("empty certificate")

    expect_top = 2**args.e + 3
    if int(steps[0]["N"]) != expect_top:
        raise SystemExit(
            f"top N mismatch: got {steps[0]['N']}, expected 2^{args.e}+3 = {expect_top}"
        )

    for i, st in enumerate(steps[:-1]):
        q = step_q(st)
        nxt = int(steps[i + 1]["N"])
        if q != nxt:
            raise SystemExit(f"chain break at step {i}: q={q} != next N={nxt}")

    e_tag = f"e{args.e}"
    cert_name = cert_prime_name(args.e)
    lines: list[str] = [
        f"-- ECPP chain for 2^{args.e} + 3 from {args.json_path.name} ({len(steps)} steps)",
        "set_option maxRecDepth 50000 in",
        "set_option maxHeartbeats 0 in",
        "",
    ]

    last = steps[-1]
    term_n = int(last["N"])
    term_id = f"ecpp_{e_tag}_s{len(steps) - 1:02d}"
    lines += [
        f"private lemma {term_id} : Nat.Prime {lit(term_n)} := by norm_num",
        "",
    ]

    for idx in range(len(steps) - 2, -1, -1):
        st = steps[idx]
        n = int(st["N"])
        a4 = int(st["a4"])
        x = int(st["x"])
        y = int(st["y"])
        q = int(steps[idx + 1]["N"])
        child = f"ecpp_{e_tag}_s{idx + 1:02d}"
        sid = f"ecpp_{e_tag}_s{idx:02d}"
        lines += [
            f"private lemma {sid} : Nat.Prime {lit(n)} := by",
            "  apply Hex.ECPP.compact_sound",
            f"  · exact {lit(n)}",
            f"  · exact {lit(a4)}",
            f"  · exact {lit(x)}",
            f"  · exact {lit(y)}",
            f"  · exact {lit(q)}",
            f"  · exact {child}",
            "  · decide +kernel",
            "",
        ]

    lines += [
        f"private lemma {cert_name} : Nat.Prime {lit(expect_top)} := ecpp_{e_tag}_s00",
        "",
    ]

    text = "\n".join(lines)
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)
        print(f"wrote {args.output} ({len(lines)} lines, {len(steps)} steps)", file=sys.stderr)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()