import OMAReductions.R_oeis_a234451_R1_H2_R1_H4_R1_H1_R1

-- Reduction oeis-a234451.R1.H2.R1.H4.R1.H1.R1.H4.R1 of step oeis-a234451.R1.H2.R1.H4.R1.H1.R1.H4
-- Splits the eleven prime certificates into four proof leaves.

namespace OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H1_R1_H4_R1

open OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H1_R1

/-- Pocklington primes in the witness table. -/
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

/-- ECPP: 2^2370+3, 2^4002+3, 2^4060+3, 2^4062+3. -/
def H4 : Prop :=
  Nat.Prime (2 ^ 2370 + 3) ∧
    Nat.Prime (2 ^ 4002 + 3) ∧
      Nat.Prime (2 ^ 4060 + 3) ∧
        Nat.Prime (2 ^ 4062 + 3)

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  rcases h1 with ⟨h784, h1110, h2008⟩
  rcases h2 with ⟨h1704, h2139⟩
  rcases h3 with ⟨h2191, h2367⟩
  rcases h4 with ⟨h2370, h4002, h4060, h4062⟩
  exact ⟨h784, h1110, h2008, h1704, h2139, h2191, h2367, h2370, h4002, h4060, h4062⟩

end OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H1_R1_H4_R1