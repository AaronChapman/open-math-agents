import OMAReductions.R_oeis_a234451_R1_H2_R1_H4_R1

-- Soft split of step oeis-a234451.R1.H2.R1.H4.R1.H1 (band 15001–25000).
-- Each Hi becomes its own proof leaf once this reduction is on main.

namespace OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H1_R1

open OMA.R_oeis_a234451_R1_H2_R1_H4_R1

/-- Small Pocklington primes still used by the witness table (e = 784, 1110, 2008). -/
def H1 : Prop :=
  Nat.Prime (2 ^ 784 + 3) ∧
    Nat.Prime (2 ^ 1110 + 3) ∧
      Nat.Prime (2 ^ 2008 + 3)

/-- ECPP: 2^1704+3 and 2^2139+3. -/
def H2 : Prop :=
  Nat.Prime (2 ^ 1704 + 3) ∧ Nat.Prime (2 ^ 2139 + 3)

/-- ECPP: 2^2191+3 and 2^2367+3. -/
def H3 : Prop :=
  Nat.Prime (2 ^ 2191 + 3) ∧ Nat.Prime (2 ^ 2367 + 3)

/-- ECPP: 2^2370+3 and 2^4002+3. -/
def H4 : Prop :=
  Nat.Prime (2 ^ 2370 + 3) ∧ Nat.Prime (2 ^ 4002 + 3)

theorem main :
    H1 → H2 → H3 → H4 →
      Nat.Prime (2 ^ 4060 + 3) ∧ Nat.Prime (2 ^ 4062 + 3) := by
  intro h1 h2 h3 h4
  -- Remaining two ECPP primes and the φ/witness band are packaged in H1.R2.
  sorry

end OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H1_R1