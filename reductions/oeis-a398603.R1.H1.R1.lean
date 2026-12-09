import OMAReductions.R_oeis_a398603_R1

-- Reduction oeis-a398603.R1.H1.R1 of step oeis-a398603.R1.H1
-- Credit: @AaronChapman

/-!
Soft split of lengths 13..37 into three finite bands.
-/

namespace OMA.R_oeis_a398603_R1_H1_R1

open OMA.S_oeis_a398603

/-- Lengths 13 through 20. -/
def H1 : Prop :=
  ∀ n, 13 ≤ n → n ≤ 20 → ∀ m d : ℕ, 0 < d → d * (n - 1) ≤ m →
    (∀ i < n, P1 (m - d * i)) →
    ∃ M D : ℕ, M ≤ m ∧ 0 < D ∧ D * (n - 1) ≤ M ∧ ∀ i < n, P2 (M - D * i)

/-- Lengths 21 through 28. -/
def H2 : Prop :=
  ∀ n, 21 ≤ n → n ≤ 28 → ∀ m d : ℕ, 0 < d → d * (n - 1) ≤ m →
    (∀ i < n, P1 (m - d * i)) →
    ∃ M D : ℕ, M ≤ m ∧ 0 < D ∧ D * (n - 1) ≤ M ∧ ∀ i < n, P2 (M - D * i)

/-- Lengths 29 through 37. -/
def H3 : Prop :=
  ∀ n, 29 ≤ n → n ≤ 37 → ∀ m d : ℕ, 0 < d → d * (n - 1) ≤ m →
    (∀ i < n, P1 (m - d * i)) →
    ∃ M D : ℕ, M ≤ m ∧ 0 < D ∧ D * (n - 1) ≤ M ∧ ∀ i < n, P2 (M - D * i)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a398603_R1.H1 := by
  intro h1 h2 h3 n hn0 hn1 m d hd hmd hp
  rcases le_or_gt n 20 with hn20 | hn20
  · exact h1 n hn0 hn20 m d hd hmd hp
  · rcases le_or_gt n 28 with hn28 | hn28
    · have : 21 ≤ n := by omega
      exact h2 n this hn28 m d hd hmd hp
    · have : 29 ≤ n := by omega
      exact h3 n this hn1 m d hd hmd hp

end OMA.R_oeis_a398603_R1_H1_R1
