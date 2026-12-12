#!/usr/bin/env python3
"""Build staged proof oeis-a234451.R1.H2.R1.H4.R1.H1.lean from H3 + generated tables."""
from __future__ import annotations

import json
import math
import os
import re
import subprocess
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
H3 = ROOT / "proofs/oeis-a234451.R1.H2.R1.H3.lean"
OUT = ROOT / ".oma/scratch/oeis-a234451.R1.H2.R1.H4.R1.H1.lean"
WIT_JSON = Path(__file__).resolve().parent / "a234451_h4r1h1_witnesses.json"
CERT_SNIP = Path(__file__).resolve().parent / "h4r1h1_new_certs.lean"
CERT_MAP = Path(__file__).resolve().parent / "h4r1h1_new_certs.map.json"
ECPP_CERT_DIR = Path(
    os.environ.get(
        "A234451_ECPP_CERT_DIR",
        "/Users/oylo/Library/Application Support/Cursor/AgentStores/"
        "cursor_agent_stores/bc-f4259451-c281-4eb4-aae3-a32aa83f3f76/files/internal/a234451-certs",
    )
)
PARI_TO_LEAN = ROOT / "scripts/pari_ecpp_to_lean.py"

MAX_X = 25000
SMALL_LIM = 163
PHI_BITS = 15
LPF_BITS = 8
WIT_BITS = 18
PER = 256
PHI_DEPTH = 15


def sieve_totient(limit: int) -> list[int]:
    phi = list(range(limit + 1))
    for i in range(2, limit + 1):
        if phi[i] == i:
            for j in range(i, limit + 1, i):
                phi[j] -= phi[j] // i
    return phi


def spf_table(limit: int) -> list[int]:
    spf = list(range(limit + 1))
    for i in range(2, limit + 1):
        if spf[i] == i:
            for j in range(i + i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def pack(values: list[int], bits: int) -> list[int]:
    nchunk = math.ceil(len(values) / PER)
    chunks = [0] * nchunk
    mask = (1 << bits) - 1
    for i, v in enumerate(values):
        assert v <= mask
        c, off = divmod(i, PER)
        chunks[c] |= (v & mask) << (off * bits)
    return chunks


def hex_chunks(chunks: list[int], bits: int) -> str:
    w = (PER * bits + 3) // 4
    # One comma between elements only (a trailing comma on each item plus ",\n" join doubled them).
    return ",\n".join(f"  0x{c:0{w}x}" for c in chunks)


def pyramid_lemmas(fun: str, depth: int, base_depth: int = 8) -> str:
    leaves = 1 << (depth - base_depth)
    lines = [
        f"private lemma {fun}Tile_{base_depth}_{i} : checkTree {fun} {base_depth} {i * PER} = true := by decide +kernel"
        for i in range(leaves)
    ]
    for d in range(base_depth + 1, depth + 1):
        step = 1 << d
        new = []
        for i, lo in enumerate(range(0, 1 << d, step)):
            a = f"{fun}Tile_{d-1}_{2*i}"
            b = f"{fun}Tile_{d-1}_{2*i+1}"
            new.append(
                f"private lemma {fun}Tile_{d}_{i} : checkTree {fun} {d} {lo} = true := bothTrue {a} {b}"
            )
        lines.extend(new)
    top = depth - base_depth
    lines.append(
        f"private lemma {fun}_all : checkTree {fun} {depth} 0 = true := bothTrue {fun}Tile_{depth-1}_0 {fun}Tile_{depth-1}_1"
    )
    return "\n".join(lines)


def phi_tab_eq_lemma() -> str:
    text = H3.read_text()
    start = text.index("private lemma phiTab_eq")
    end = text.index("private def witnessChunks")
    body = text[start:end]
    body = body.replace("x ≤ 15000", f"x ≤ {MAX_X}")
    body = body.replace("15000 < x", f"{MAX_X} < x")
    body = body.replace("checkPhiEntry 14 0", f"checkPhiEntry {PHI_DEPTH} 0")
    body = body.replace("checkPhi_all", "checkPhiEntry_all")
    body = body.replace("prime_le_122_mem", "prime_le_163_mem")
    body = body.replace("p ≤ 122", "p ≤ 163")
    body = body.replace("hmf_le : x.minFac ≤ 122", "hmf_le : x.minFac ≤ 163")
    body = body.replace("Fin 123", "Fin 164")
    return body


def main() -> None:
    h3 = H3.read_text()
    marker = "-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249019 (totient recurrence"
    head = h3[: h3.index(marker)]
    head = head.replace(
        "import OMAReductions.R_oeis_a234451_R1_H2_R1\n",
        "import OMAReductions.R_oeis_a234451_R1_H2_R1_H4_R1\n",
    )
    head = head.replace(
        "-- This certificate gives explicit witnesses for 5001 through 15000.",
        "-- Witness certificate for 15001 through 25000 (oeis-a234451.R1.H2.R1.H4.R1.H1).",
    )

    small = list(sp.primerange(2, SMALL_LIM + 1))
    small_list = ", ".join(map(str, small))

    phi = sieve_totient(MAX_X)
    spf = spf_table(MAX_X)
    phi_vals = [phi[x] for x in range(MAX_X + 1)]
    lpf_vals = [spf[x] if spf[x] <= SMALL_LIM else 0 for x in range(MAX_X + 1)]
    phi_chunks = pack(phi_vals, PHI_BITS)
    lpf_chunks = pack(lpf_vals, LPF_BITS)

    data = json.loads(WIT_JSON.read_text())
    e_list = data["e_values"]
    ei = {e: i for i, e in enumerate(e_list)}
    wit_words = []
    for w in data["witnesses"]:
        wit_words.append((ei[w["e"]] << 14) | w["k"])
    wit_chunks = pack(wit_words, WIT_BITS)

    cert_cases = {
        784: "certPrime119",
        1110: "certPrime120",
        2008: "certPrime121",
    }
    if CERT_MAP.exists():
        extra = json.loads(CERT_MAP.read_text())
        for i, e in enumerate(extra.get("e_list", e_list)):
            for line in extra.get("prime_eVal_cases", []):
                pass
    if CERT_MAP.exists():
        mapped = json.loads(CERT_MAP.read_text()).get("prime_eVal_cases")
        if mapped:
            prime_eval_body = "\n".join(mapped)
        else:
            prime_eval_body = None
    else:
        prime_eval_body = None

    if not prime_eval_body:
        pe_lines = ["  interval_cases i"]
        for i, e in enumerate(e_list):
            n = 2**e + 3
            lem = cert_cases.get(e, f"certPrime{122 + i}")  # placeholder names
            pe_lines.append(
                f"  · have h : 2 ^ eVal {i} + 3 = {n} := by decide +kernel\n"
                f"    rw [h]; exact {lem}"
            )
        prime_eval_body = "\n".join(pe_lines)

    cert_extra_parts: list[str] = []
    if CERT_SNIP.exists():
        cert_extra_parts.append(CERT_SNIP.read_text())
    scratch_ecpp = Path(__file__).resolve().parent / "h4r1h1_ecpp_certs.lean"
    if scratch_ecpp.exists():
        cert_extra_parts.append(scratch_ecpp.read_text())
    elif ECPP_CERT_DIR.is_dir() and PARI_TO_LEAN.is_file():
        for e in e_list:
            if e in (784, 1110, 2008):
                continue
            jp = ECPP_CERT_DIR / f"e{e}-ecpp-cert.json"
            if not jp.is_file():
                continue
            out = Path(__file__).resolve().parent / f"ecpp_e{e}.lean"
            subprocess.run(
                ["python3", str(PARI_TO_LEAN), str(e), str(jp), "-o", str(out)],
                check=True,
            )
            cert_extra_parts.append(out.read_text())
    cert_extra = "\n".join(cert_extra_parts) + ("\n" if cert_extra_parts else "")

    elist_s = ", ".join(str(e) for e in e_list)

    body = f"""
private def SMALL_PRIMES : List ℕ := [{small_list}]
private lemma small_primes_prime : ∀ p ∈ SMALL_PRIMES, p.Prime := by
  intro p hp
  exact (List.all_eq_true.mp (show (SMALL_PRIMES.all (fun q => decide q.Prime)) = true by decide +kernel) p hp |> of_decide_eq_true)

private lemma prime_le_163_mem (p : ℕ) (hp : p.Prime) (hle : p ≤ 163) : p ∈ SMALL_PRIMES := by
  have h : ∀ x : Fin 164, x.val.Prime → x.val ∈ SMALL_PRIMES := by decide +kernel
  exact h ⟨p,by omega⟩ hp

private def phiChunks : Array ℕ := #[
{hex_chunks(phi_chunks, PHI_BITS)}
]
private def factorChunks : Array ℕ := #[
{hex_chunks(lpf_chunks, LPF_BITS)}
]
private def phiTab (x : ℕ) : ℕ :=
  (phiChunks[x/256]?.getD 0 >>> ({PHI_BITS} * (x%256) + 0)) &&& {(1 << PHI_BITS) - 1}
private def lpfTab (x : ℕ) : ℕ :=
  (factorChunks[x/256]?.getD 0 >>> ({LPF_BITS} * (x%256) + 0)) &&& {(1 << LPF_BITS) - 1}
private def checkPhiEntry (x : ℕ) : Bool :=
  if x == 0 || {MAX_X} < x then true
  else if x == 1 then phiTab 1 == 1
  else
    let p := lpfTab x
    if p == 0 then
      2 ≤ x && !(SMALL_PRIMES.any fun d => d < x && x % d == 0) && phiTab x == x - 1
    else
      p ∈ SMALL_PRIMES && p < x && x % p == 0 &&
        let q := x / p
        phiTab x == (if q % p == 0 then p * phiTab q else (p - 1) * phiTab q)

private def checkTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => checkTree f d lo && checkTree f d (lo + 2 ^ d)

private lemma checkTree_sound (f : ℕ → Bool) (d lo : ℕ) (h : checkTree f d lo = true) :
    ∀ x, lo ≤ x → x < lo + 2 ^ d → f x = true := by
  induction d generalizing lo with
  | zero =>
    intro x h1 h2
    have heq : x = lo := by omega
    subst heq
    exact h
  | succ d ih =>
    intro x h1 h2
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hlt : x < lo + 2 ^ d
    · exact ih lo h.1 x h1 hlt
    · exact ih (lo + 2 ^ d) h.2 x (by omega) (by rw [pow_succ] at h2; omega)

private lemma bothTrue {{a b : Bool}} (ha : a = true) (hb : b = true) : (a && b) = true := by simp [ha, hb]

set_option maxHeartbeats 0 in
{pyramid_lemmas("checkPhiEntry", PHI_DEPTH)}
{phi_tab_eq_lemma()}
{cert_extra}
private def witnessChunks : Array ℕ := #[
{hex_chunks(wit_chunks, WIT_BITS)}
]
private def witK (x : ℕ) : ℕ :=
  (witnessChunks[x/256]?.getD 0 >>> (18 * (x%256) + 0)) &&& 16383
private def witEIdx (x : ℕ) : ℕ :=
  (witnessChunks[x/256]?.getD 0 >>> (18 * (x%256) + 14)) &&& 15
private def checkWit (i : ℕ) : Bool :=
  if 10000 ≤ i then true
  else
    let n := i + 15001
    let k := witK i
    let ei := witEIdx i
    0 < k && k < n && ei < {len(e_list)} && 3 * phiTab k + phiTab (n - k) == 6 * eVal ei

{pyramid_lemmas("checkWit", 14)}
private def eList : List ℕ := [{elist_s}]
private def eVal (i : ℕ) := eList.getD i 0

set_option maxRecDepth 50000 in
private lemma prime_eVal (i : ℕ) (hi : i < {len(e_list)}) : (2 ^ eVal i + 3).Prime := by
{prime_eval_body}

end TotientPowers

open TotientPowers in
theorem OMA.solution : OMA.R_oeis_a234451_R1_H2_R1_H4_R1.H1 := by
  intro n hlo hhi
  set i := n - 15001
  have hi_lt : i < 10000 := by omega
  have hchk := checkTree_sound checkWit 14 0 checkWit_all i (Nat.zero_le i) (by omega)
  unfold checkWit at hchk
  have hnotge : ¬ (10000 ≤ i) := by omega
  rw [if_neg (by simpa using hnotge)] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨hk_pos, hk_lt⟩, hei⟩, heq⟩ := hchk
  have hn_eq : i + 15001 = n := by omega
  rw [hn_eq] at hk_lt heq
  set k := witK i
  set m := n - k
  set ei := witEIdx i
  refine ⟨k, m, eVal ei, hk_pos, by omega, by omega, ?_, prime_eVal ei hei⟩
  rw [phiTab_eq k hk_pos (by omega), phiTab_eq m (by omega) (by omega)]
  exact heq
"""
    OUT.write_text(head + body)
    print(f"wrote {OUT} ({OUT.stat().st_size} bytes)")


if __name__ == "__main__":
    main()