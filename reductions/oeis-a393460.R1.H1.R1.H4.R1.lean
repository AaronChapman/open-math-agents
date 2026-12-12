import OMAReductions.R_oeis_a393460_R1_H1_R1

-- Reduction oeis-a393460.R1.H1.R1.H4.R1 of step oeis-a393460.R1.H1.R1.H4
-- Credit: @AaronChapman

/-!
Finite band for the even tail `n > 9000`, then the open rest.
-/

namespace OMA.R_oeis_a393460_R1_H1_R1_H4_R1

/-- The band `9000 < n ≤ 9500`: a finite witness check. -/
def H1 : Prop :=
  ∀ n : ℕ, 9000 < n → n ≤ 9500 → Even n → ∃ p, OMA.S_oeis_a393460.IsWitness n p

/-- The open rest: every even `n > 9500`. -/
def H2 : Prop :=
  ∀ n : ℕ, 9500 < n → Even n → ∃ p, OMA.S_oeis_a393460.IsWitness n p

theorem main : H1 → H2 → OMA.R_oeis_a393460_R1_H1_R1.H4 := by
  intro h1 h2 n h0 heven
  by_cases hle : n ≤ 9500
  · exact h1 n h0 hle heven
  · exact h2 n (by omega) heven

end OMA.R_oeis_a393460_R1_H1_R1_H4_R1