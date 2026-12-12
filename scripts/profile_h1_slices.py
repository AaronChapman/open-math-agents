#!/usr/bin/env python3
"""Build Lean slice files from the monolithic H1 proof for timing (tools/check.sh)."""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
H1 = ROOT / "proofs/oeis-a234451.R1.H2.R1.H4.R1.H1.lean"
OUT_DIR = ROOT / ".oma/scratch/profile_slices"

# certPrime124 = e1704 top; chain blocks end before next cert or witness section
CERT_MARKERS = [
    ("ecpp_e1704", "ecpp_e1704_s00", "certPrime126"),
    ("ecpp_e2139", "ecpp_e2139_s00", "certPrime127"),
    ("ecpp_e2191", "ecpp_e2191_s00", "certPrime128"),
    ("ecpp_e2367", "ecpp_e2367_s00", "certPrime129"),
    ("ecpp_e2370", "ecpp_e2370_s00", "certPrime130"),
    ("ecpp_e4002", "ecpp_e4002_s00", "certPrime131"),
    ("ecpp_e4060", "ecpp_e4060_s00", "certPrime132"),
    ("ecpp_e4062", "ecpp_e4062_s00", "checkWitTile_8_0"),
]


def line_index(lines: list[str], needle: str) -> int:
    for i, ln in enumerate(lines):
        if needle in ln:
            return i
    raise SystemExit(f"marker not found: {needle!r}")


def slice_ecpp_only(lines: list[str], start_mark: str, end_mark: str) -> str:
    lo = line_index(lines, start_mark)
    hi = line_index(lines, end_mark) if end_mark.startswith("cert") else line_index(lines, end_mark)
    head_end = line_index(lines, "private lemma phiTab_eq")
    head = "\n".join(lines[:head_end])
    body = "\n".join(lines[lo:hi])
    return (
        head
        + "\n\n-- slice: one ECPP chain only\n"
        + body
        + "\n\nend TotientPowers\n"
        + "\n-- profile dummy (not submitted)\n"
    )


def slice_no_ecpp(lines: list[str]) -> str:
    lo = line_index(lines, "private lemma certPrime124")
    hi = line_index(lines, "private lemma checkWitTile_8_0")
    return "\n".join(lines[:lo]) + "\n" + "\n".join(lines[hi:])


def kernel_counts(text: str) -> dict[str, int]:
    return {
        "decide_kernel": len(re.findall(r"decide \+kernel", text)),
        "compact_sound": len(re.findall(r"compact_sound", text)),
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--build-only", action="store_true")
    ap.add_argument("--check", action="store_true", help="run tools/check.sh per slice")
    args = ap.parse_args()

    lines = H1.read_text().splitlines()
    OUT_DIR.mkdir(parents=True, exist_ok=True)

    slices: list[tuple[str, str]] = []
    no_ecpp = slice_no_ecpp(lines)
    path = OUT_DIR / "h1_no_ecpp.lean"
    path.write_text(no_ecpp)
    slices.append(("no_ecpp_phi_wit", str(path)))

    for name, start, end in CERT_MARKERS:
        frag = slice_ecpp_only(lines, start, end)
        p = OUT_DIR / f"h1_{name}.lean"
        p.write_text(frag)
        slices.append((name, str(p)))

    print("Slice stats:")
    for name, p in slices:
        t = Path(p).read_text()
        k = kernel_counts(t)
        print(f"  {name}: {len(t)//1024} KiB, {k}")

    if args.check and not args.build_only:
        check = ROOT / "tools/check.sh"
        for name, p in slices:
            print(f"\n=== check {name} ===", flush=True)
            rel = Path(p).relative_to(ROOT)
            # profile slices are not valid submission paths; copy to scratch proof name
            dest = OUT_DIR / f"check_{name}.lean"
            dest.write_text(Path(p).read_text())
            # lint will reject wrong filename — use lake directly if needed
            subprocess.run(
                ["bash", str(check), str(dest), f"/tmp/verdict-{name}.json"],
                cwd=ROOT,
                check=False,
            )


if __name__ == "__main__":
    main()