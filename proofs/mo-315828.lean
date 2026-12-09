import OMAStatements.S_mo_315828
import Mathlib

open OMA.S_mo_315828

set_option maxRecDepth 8192 in
/-- `p(16) = 125 = 5^3` refutes the MO conjecture that partition counts are never perfect powers. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315828.main) := by
  intro h
  have hp : Fintype.card (Nat.Partition 16) = 125 := by decide
  have hpow : (5 : ℕ) ^ 3 = 125 := by decide
  have hne := h 16 5 3 (by omega) (by omega)
  rw [hp, hpow] at hne
  exact absurd rfl hne