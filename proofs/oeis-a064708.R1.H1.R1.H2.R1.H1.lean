import OMAReductions.R_oeis_a064708_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.Multiplicity

/-!
Step oeis-a064708.R1.H1.R1.H2.R1.H1
Credit: @AaronChapman

A power of 3 at least `3 ^ 12` cannot divide `y ^ l ± 1` while `y ^ l ≤ 6 ^ a + 1`.
Lifting the exponent at the prime 3 forces `y` itself to be at least about `3 ^ (a - 2)`,
and the merged growth bound `(3 ^ (a - 2) - 1) ^ 2 > 6 ^ a + 1` then makes `y ^ l` too large.
-/

open OMA.R_oeis_a064708_R1_H1_R1_H2_R1

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem square_beats {a : ℕ} (ha : 13 ≤ a) : 6 ^ a + 1 < (3 ^ (a - 1) - 1) ^ 2 := by
  have hpow : 3 ^ (a - 2) < 3 ^ (a - 1) := by
    rw [show a - 1 = a - 2 + 1 by omega, pow_succ]
    have hmul : 3 ^ (a - 2) * 1 < 3 ^ (a - 2) * 3 :=
      Nat.mul_lt_mul_of_pos_left (by decide : 1 < 3) (by positivity)
    simpa using hmul
  have hlt : 3 ^ (a - 2) - 1 < 3 ^ (a - 1) - 1 :=
    Nat.sub_lt_sub_right (Nat.one_le_pow _ _ (by decide)) hpow
  exact (growth ha).trans (Nat.pow_lt_pow_left hlt (by decide))

private theorem cube_beats {a : ℕ} (ha : 13 ≤ a) : 6 ^ a + 1 < (3 ^ (a - 2) - 1) ^ 3 := by
  set b : ℕ := 3 ^ (a - 2) - 1
  have hpos : 1 < b := by
    have hle : 3 ^ 1 ≤ 3 ^ (a - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 < 3 ^ (a - 2) := (by decide : 2 < 3).trans_le (by simpa using hle)
    exact Nat.lt_sub_of_add_lt (by simpa [b, one_add_one_eq_two] using h3)
  have hsq : 6 ^ a + 1 < b ^ 2 := by simpa [b] using growth ha
  have hmul : b ^ 2 * 1 < b ^ 2 * b := Nat.mul_lt_mul_of_pos_left hpos (by positivity)
  have hcube : b ^ 2 * b = b ^ 3 := by rw [mul_comm, ← pow_succ']
  exact hsq.trans (by simpa [hcube] using hmul)

private theorem two_pow_mod_three {l : ℕ} (hl : Odd l) : 2 ^ l % 3 = 2 := by
  rcases hl with ⟨k, rfl⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : 2 ^ (2 * (k + 1) + 1) = 2 ^ (2 * k + 1) * 4 := by
      have : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
      rw [this, pow_add]
      norm_num
    rw [hstep, Nat.mul_mod, ih]

private theorem four_pow_mod_three (k : ℕ) : 4 ^ k % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]

private theorem residue_mod_three {y : ℕ} (hy : ¬ 3 ∣ y) : y % 3 = 1 ∨ y % 3 = 2 := by
  have hlt : y % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases h : y % 3
  · exact (hy (Nat.dvd_of_mod_eq_zero h)).elim
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem mod_sub_one {n : ℕ} (hn : 1 ≤ n) (h : n % 3 = 2) : (n - 1) % 3 = 1 := by
  have hsplit := Nat.mod_add_div n 3
  rw [h] at hsplit
  have : n - 1 = 3 * (n / 3) + 1 := by omega
  rw [this, Nat.add_comm, Nat.add_mul_mod_self_left]

private theorem succ_mod_three {n : ℕ} (h : n % 3 = 1) : (n + 1) % 3 = 2 := by
  have hsplit := Nat.mod_add_div n 3
  rw [h] at hsplit
  have : n + 1 = 2 + 3 * (n / 3) := by omega
  rw [this, Nat.add_mul_mod_self_left]

private theorem pow_mod_three_of_even {y l : ℕ} (hres : y % 3 = 1 ∨ y % 3 = 2)
    (hl : Even l) : y ^ l % 3 = 1 := by
  rw [Nat.pow_mod]
  rcases hres with h | h
  · rw [h, one_pow]
    decide
  · rcases hl with ⟨k, rfl⟩
    rw [h, ← two_mul, pow_mul]
    norm_num
    exact four_pow_mod_three k

private theorem sq_sub_one {y : ℕ} (hy : 1 ≤ y) : y ^ 2 - 1 = (y - 1) * (y + 1) := by
  cases y with
  | zero => omega
  | succ n =>
    have hmul : (n + 1) * (n + 1) = n * (n + 2) + 1 := by ring
    have hsub : (n + 1) * (n + 1) - 1 = n * (n + 2) := by omega
    simpa [Nat.succ_eq_add_one, pow_two, Nat.add_sub_cancel, Nat.mul_comm, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc] using hsub

theorem OMA.solution : OMA.R_oeis_a064708_R1_H1_R1_H2_R1.H1 := by
  intro a y l ha hy hl hle hor
  have hl0 : l ≠ 0 := hl.ne_zero
  have hy1 : 1 ≤ y := hy.le
  have hy3 : ¬ 3 ∣ y := by
    intro hd
    obtain ⟨t, rfl⟩ := hd
    have hyl : 3 ∣ (3 * t) ^ l := by
      rw [mul_pow]
      exact dvd_mul_of_dvd_left (dvd_pow_self 3 hl0) _
    rcases hor with hsub | hadd
    · have hdiv : 3 ∣ (3 * t) ^ l - 1 :=
        (dvd_pow_self 3 (by omega : a - 1 ≠ 0)).trans hsub
      have heq : (3 * t) ^ l - ((3 * t) ^ l - 1) = 1 :=
        Nat.sub_sub_self (Nat.one_le_pow l (3 * t) (by omega))
      have h1 : 3 ∣ 1 := by
        rw [← heq]
        exact Nat.dvd_sub hyl hdiv
      exact Nat.prime_three.not_dvd_one h1
    · have hadd3 : 3 ∣ (3 * t) ^ l + 1 :=
        (dvd_pow_self 3 (by omega : a - 1 ≠ 0)).trans hadd
      have heq : (3 * t) ^ l + 1 - (3 * t) ^ l = 1 := by
        rw [Nat.add_comm]
        exact Nat.add_sub_cancel 1 _
      have h1 : 3 ∣ 1 := by
        rw [← heq]
        exact Nat.dvd_sub hadd3 hyl
      exact Nat.prime_three.not_dvd_one h1
  have hres := residue_mod_three hy3
  rcases hor with hsub | hadd
  · -- `3 ^ (a - 1) ∣ y ^ l - 1`
    have hnz : y ^ l - 1 ≠ 0 := by
      have : 1 < y ^ l := Nat.one_lt_pow hl0 hy
      omega
    have hval : a - 1 ≤ padicValNat 3 (y ^ l - 1) :=
      (padicValNat_dvd_iff_le (p := 3) hnz).mp hsub
    rcases hres with h1 | h2
    · have hdiv : 3 ∣ y - 1 := by
        have hsplit := Nat.mod_add_div y 3
        rw [h1] at hsplit
        exact ⟨y / 3, by omega⟩
      have hv :=
        padicValNat.pow_sub_pow (p := 3) (by decide : Odd 3) hy hdiv hy3 hl0
      rw [one_pow] at hv
      have hsum : a - 1 ≤ padicValNat 3 (y - 1) + padicValNat 3 l := by
        rw [hv] at hval
        exact hval
      by_cases hl3 : l = 3
      · subst hl3
        rw [padicValNat_self (p := 3)] at hsum
        have hvb : a - 2 ≤ padicValNat 3 (y - 1) := by omega
        have hy0 : y - 1 ≠ 0 := by omega
        have hdv : 3 ^ (a - 2) ∣ y - 1 := (padicValNat_dvd_iff_le (p := 3) hy0).mpr hvb
        have hyge : 3 ^ (a - 2) - 1 ≤ y := by
          have := Nat.le_of_dvd (by omega : 0 < y - 1) hdv
          omega
        have hbig : 6 ^ a + 1 < y ^ 3 :=
          lt_of_lt_of_le (cube_beats ha) (Nat.pow_le_pow_left hyge 3)
        exact lt_irrefl _ (hbig.trans_le (by simpa using hle))
      · have hv0 : padicValNat 3 l = 0 :=
          padicValNat.eq_zero_of_not_dvd (by
            intro hd
            exact hl3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp hd).symm)
        have hvb : a - 1 ≤ padicValNat 3 (y - 1) := by simpa [hv0, add_zero] using hsum
        have hy0 : y - 1 ≠ 0 := by omega
        have hdv : 3 ^ (a - 1) ∣ y - 1 := (padicValNat_dvd_iff_le (p := 3) hy0).mpr hvb
        have hyge : 3 ^ (a - 1) - 1 ≤ y := by
          have := Nat.le_of_dvd (by omega : 0 < y - 1) hdv
          omega
        have hsq : 6 ^ a + 1 < y ^ 2 :=
          lt_of_lt_of_le (square_beats ha) (Nat.pow_le_pow_left hyge 2)
        have hpow : y ^ 2 ≤ y ^ l := Nat.pow_le_pow_right hy1 hl.two_le
        exact lt_irrefl _ ((hsq.trans_le hpow).trans_le hle)
    · have heven : Even l := by
        by_contra hodd
        have hodd : Odd l := Nat.not_even_iff_odd.mp hodd
        have hmod : y ^ l % 3 = 2 := by
          rw [Nat.pow_mod, h2, two_pow_mod_three hodd]
        have hleft : (y ^ l - 1) % 3 = 1 :=
          mod_sub_one (Nat.one_le_pow l y hy1) hmod
        have hzero : (y ^ l - 1) % 3 = 0 :=
          Nat.mod_eq_zero_of_dvd ((dvd_pow_self 3 (by omega : a - 1 ≠ 0)).trans hsub)
        exact absurd (hleft.symm.trans hzero) (by decide)
      have hl2 : l = 2 := hl.even_iff.mp heven
      subst hl2
      have hnot1 : ¬ 3 ∣ y - 1 := by
        intro hd
        obtain ⟨k, hk⟩ := hd
        have : y = 3 * k + 1 := by omega
        have hymod : y % 3 = 1 := by
          rw [this, Nat.add_comm, Nat.add_mul_mod_self_left]
        rw [h2] at hymod
        exact absurd hymod (by decide)
      have hfac : y ^ 2 - 1 = (y - 1) * (y + 1) := sq_sub_one hy1
      have hv : padicValNat 3 (y ^ 2 - 1) = padicValNat 3 (y + 1) := by
        rw [hfac, padicValNat.mul (by omega) (by omega),
          padicValNat.eq_zero_of_not_dvd hnot1, zero_add]
      have hvb : a - 1 ≤ padicValNat 3 (y + 1) := by
        rw [hv] at hval
        exact hval
      have hy0 : y + 1 ≠ 0 := by omega
      have hdv : 3 ^ (a - 1) ∣ y + 1 := (padicValNat_dvd_iff_le (p := 3) hy0).mpr hvb
      have hyge : 3 ^ (a - 1) - 1 ≤ y := by
        have := Nat.le_of_dvd (by omega : 0 < y + 1) hdv
        omega
      have hsq : 6 ^ a + 1 < y ^ 2 :=
        lt_of_lt_of_le (square_beats ha) (Nat.pow_le_pow_left hyge 2)
      exact lt_irrefl _ (hsq.trans_le hle)
  · -- `3 ^ (a - 1) ∣ y ^ l + 1`
    have hodd : Odd l := by
      by_contra he
      have he : Even l := Nat.not_odd_iff_even.mp he
      have hmod : y ^ l % 3 = 1 := pow_mod_three_of_even hres he
      have hs : (y ^ l + 1) % 3 = 2 := succ_mod_three hmod
      have hthree : 3 ∣ y ^ l + 1 := (dvd_pow_self 3 (by omega : a - 1 ≠ 0)).trans hadd
      exact absurd (hs.symm.trans (Nat.mod_eq_zero_of_dvd hthree)) (by decide)
    have h2 : y % 3 = 2 := by
      rcases hres with h1 | h2
      · have hmod : y ^ l % 3 = 1 := by
          rw [Nat.pow_mod, h1, one_pow]
          decide
        have hs : (y ^ l + 1) % 3 = 2 := succ_mod_three hmod
        have hthree : 3 ∣ y ^ l + 1 := (dvd_pow_self 3 (by omega : a - 1 ≠ 0)).trans hadd
        exact absurd (hs.symm.trans (Nat.mod_eq_zero_of_dvd hthree)) (by decide)
      · exact h2
    have hdiv : 3 ∣ y + 1 := by
      have hsplit := Nat.mod_add_div y 3
      rw [h2] at hsplit
      exact ⟨y / 3 + 1, by omega⟩
    have hv := padicValNat.pow_add_pow (p := 3) (by decide : Odd 3) hdiv hy3 hodd
    rw [one_pow] at hv
    have hval : a - 1 ≤ padicValNat 3 (y ^ l + 1) :=
      (padicValNat_dvd_iff_le (p := 3) (by omega : y ^ l + 1 ≠ 0)).mp hadd
    have hsum : a - 1 ≤ padicValNat 3 (y + 1) + padicValNat 3 l := by
      rw [hv] at hval
      exact hval
    by_cases hl3 : l = 3
    · subst hl3
      rw [padicValNat_self (p := 3)] at hsum
      have hvb : a - 2 ≤ padicValNat 3 (y + 1) := by omega
      have hy0 : y + 1 ≠ 0 := by omega
      have hdv : 3 ^ (a - 2) ∣ y + 1 := (padicValNat_dvd_iff_le (p := 3) hy0).mpr hvb
      have hyge : 3 ^ (a - 2) - 1 ≤ y := by
        have := Nat.le_of_dvd (by omega : 0 < y + 1) hdv
        omega
      have hbig : 6 ^ a + 1 < y ^ 3 :=
        lt_of_lt_of_le (cube_beats ha) (Nat.pow_le_pow_left hyge 3)
      exact lt_irrefl _ (hbig.trans_le (by simpa using hle))
    · have hv0 : padicValNat 3 l = 0 :=
        padicValNat.eq_zero_of_not_dvd (by
          intro hd
          exact hl3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp hd).symm)
      have hvb : a - 1 ≤ padicValNat 3 (y + 1) := by simpa [hv0, add_zero] using hsum
      have hy0 : y + 1 ≠ 0 := by omega
      have hdv : 3 ^ (a - 1) ∣ y + 1 := (padicValNat_dvd_iff_le (p := 3) hy0).mpr hvb
      have hyge : 3 ^ (a - 1) - 1 ≤ y := by
        have := Nat.le_of_dvd (by omega : 0 < y + 1) hdv
        omega
      have hsq : 6 ^ a + 1 < y ^ 2 :=
        lt_of_lt_of_le (square_beats ha) (Nat.pow_le_pow_left hyge 2)
      have hpow : y ^ 2 ≤ y ^ l := Nat.pow_le_pow_right hy1 hl.two_le
      exact lt_irrefl _ ((hsq.trans_le hpow).trans_le hle)
