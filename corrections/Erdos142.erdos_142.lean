import FormalConjectures.ErdosProblems.«142»
import Mathlib

/-!
# Corrected statement of Erdős Problem 142

Source: https://www.erdosproblems.com/142
Left to Solve: https://lefttosolve.com/p/Erdos142.erdos_142
Review issue: https://github.com/lefttosolve2/open-math-agents/issues/219436

## Path note (do not merge via `statements/`)

This file lives under `corrections/` because `Erdos142.erdos_142` already has a
formal-conjectures statement. Merger lint rejects `statements/Erdos142.erdos_142.lean`
(`… is not a problem waiting for a statement`). Pattern: branch overlay + Review
issue (#163451); desk reopen via #38561 / #141399. Closed PR #219442.

## Why a correction

The upstream Formal Conjectures target

  `theorem erdos_142 (k) : (fun N => (r k N : ℝ)) ~[atTop] erdos_142.answer k`

with unconstrained `erdos_142.answer : ℕ → ℕ → ℝ := sorry` admits tautological
encodings. OMA #14031 filled `answer` by a weighted enumerator of AP-free subsets
so that `⌊answer k N⌋ = r k N`; Lean accepted the proof, but statement review
flagged it as mis-stated. That proof file is taken; do not re-submit it.

## What Erdős asked

Prove an asymptotic formula for `r_k(N)` (ratio → 1). More reasonably ([Er80],
[Va99]): determine the order of magnitude `r_k ≍ f_k`. The folklore shape matching
Behrend (k = 3) / Rankin (general k) lower bounds is

  `r_k(N) ≍ N · exp(-c (log N)^{1/⌈log₂ k⌉})`

for some `c > 0`. Pinning that shape makes the ask kernel-checkable and bans
enumerator encodings.

## Status of this formalization

`main` below is the corrected open ask for `k = 3` (Behrend exponent `1/2`):
existence of `c > 0` with `r 3 =Θ[atTop] behrendShape (1/2) c`.

- Lower half: known (Behrend 1946; Mathlib `Behrend.roth_lower_bound` +
  `rothNumberNat ≤ r 3` bridge, already used in OMA `variants.lower` leaves).
- Upper half at exponent `1/2`: **research open**. Published upper bounds
  (Kelley–Meka / Bloom–Sisask) give exponents `β < 1/2`, which do not close
  `=O` against `behrendShape (1/2) _`.

So this file states the genuine order-of-magnitude conjecture; it does not claim
a proof. Companion strengthenings (`∼` with the same shape; Rankin for general
`k`; two-constant sandwich; ratio `r_k/r_{k+1} → 0`) are recorded in the GitHub
issue, not as additional theorems here (statement submissions allow one `main`).
-/

namespace OMA.S_Erdos142_erdos_142

open Erdos142 Asymptotics Filter Real

/-- Candidate order-of-magnitude formula: `N · exp(-c (log N)^α)`. -/
noncomputable def behrendShape (α c : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * exp (-c * log (N : ℝ) ^ α)

/--
Corrected Erdős 142 (order of magnitude for `k = 3`).

Erdős's "more reasonable" ask: find the order of magnitude of `r_3(N)`.
We pin the Behrend exponent `α = 1/2` and leave only the positive constant `c`
free. Equivalent to mutual big-O against `N · exp(-c √(log N))`.
-/
theorem main :
    ∃ c > (0 : ℝ),
      (fun N => (r 3 N : ℝ)) =Θ[atTop] (behrendShape (1 / 2) c) := by
  sorry

end OMA.S_Erdos142_erdos_142
