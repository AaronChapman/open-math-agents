import OMAReductions.R_oeis_a339185_R1_H1_R1

namespace OMA.P_oeis_a339185_R1_H1_R1_H1

open OMA.S_oeis_a339185

private def noDivFrom (m d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => if d * d > m then true else if m % d == 0 then false else noDivFrom m (d + 1) fuel

private def isPrimeB (m : ℕ) : Bool :=
  if m < 2 then false else noDivFrom m 2 80

private lemma noDivFrom_true_iff (m d fuel : ℕ) (hf : ∀ k, d ≤ k → k * k ≤ m → k < d + fuel) :
    noDivFrom m d fuel = true ↔ ∀ k, d ≤ k → k * k ≤ m → ¬ k ∣ m := by
  induction fuel generalizing d with
  | zero =>
    simp only [noDivFrom, true_iff]
    intro k hdk hk
    have := hf k hdk hk
    omega
  | succ fuel ih =>
    unfold noDivFrom
    by_cases hgt : d * d > m
    · simp only [hgt, ite_true, true_iff]
      intro k hdk hk
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ite_false]
      by_cases hmod : m % d = 0
      · simp only [hmod, beq_self_eq_true, ite_true, Bool.false_eq_true, false_iff, not_forall]
        exact ⟨d, le_rfl, by omega, not_not.mpr (Nat.dvd_of_mod_eq_zero hmod)⟩
      · have hbeq : (m % d == 0) = false := beq_false_of_ne hmod
        simp only [hbeq, Bool.false_eq_true, ite_false]
        rw [ih (d + 1) (fun k hk1 hk2 => by have := hf k (by omega) hk2; omega)]
        constructor
        · intro hall k hdk hk
          rcases eq_or_lt_of_le hdk with rfl | hlt
          · intro hdvd; exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
          · exact hall k (by omega) hk
        · intro hall k hdk hk
          exact hall k (by omega) hk

private lemma isPrimeB_iff {m : ℕ} (hm : m ≤ 4300) : isPrimeB m = true ↔ m.Prime := by
  unfold isPrimeB
  by_cases hm2 : m < 2
  · simp only [hm2, ite_true, Bool.false_eq_true, false_iff]
    intro hp; have := hp.two_le; omega
  · simp only [hm2, ite_false]
    rw [noDivFrom_true_iff m 2 80 (fun k _ hk => by nlinarith)]
    constructor
    · intro hall
      by_contra hnp
      have hm1 : m ≠ 1 := by omega
      have hmf := Nat.minFac_prime hm1
      have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
      exact hall m.minFac hmf.two_le (by nlinarith) (Nat.minFac_dvd m)
    · intro hp k hk2 hk hdvd
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
      · omega
      · nlinarith

private def scanCount : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | cur, len + 1, acc => scanCount (cur + 1) len (if isPrimeB cur then acc + 1 else acc)

open Classical in
private lemma scanCount_spec (cur len acc : ℕ) (hle : cur + len ≤ 4301)
    (hacc : Nat.count Nat.Prime cur = acc) :
    Nat.count Nat.Prime (cur + len) = scanCount cur len acc := by
  induction len generalizing cur acc with
  | zero => simp [scanCount, hacc]
  | succ len ih =>
    rw [scanCount]
    have hcount_succ : Nat.count Nat.Prime (cur + 1) =
        if isPrimeB cur then Nat.count Nat.Prime cur + 1 else Nat.count Nat.Prime cur := by
      rw [Nat.count_succ]
      by_cases ht : isPrimeB cur = true
      · simp [ht, (isPrimeB_iff (by omega)).mp ht]
      · have hnt : ¬ Nat.Prime cur := fun h => ht ((isPrimeB_iff (by omega)).mpr h)
        simp [ht, hnt]
    have hnext : Nat.count Nat.Prime (cur + 1) = if isPrimeB cur then acc + 1 else acc := by
      rw [hcount_succ, hacc]
    rw [show cur + (len + 1) = (cur + 1) + len by omega]
    exact ih (cur + 1) (if isPrimeB cur then acc + 1 else acc) (by omega) hnext

private lemma scan_0 : scanCount 0 5 0 = 2 := by decide +kernel
private lemma scan_1 : scanCount 5 1 2 = 3 := by decide +kernel
private lemma scan_2 : scanCount 6 35 3 = 12 := by decide +kernel
private lemma scan_3 : scanCount 41 1 12 = 13 := by decide +kernel
private lemma scan_4 : scanCount 42 67 13 = 28 := by decide +kernel
private lemma scan_5 : scanCount 109 1 28 = 29 := by decide +kernel
private lemma scan_6 : scanCount 110 27 29 = 32 := by decide +kernel
private lemma scan_7 : scanCount 137 1 32 = 33 := by decide +kernel
private lemma scan_8 : scanCount 138 362 33 = 95 := by decide +kernel
private lemma scan_9 : scanCount 500 69 95 = 103 := by decide +kernel
private lemma scan_10 : scanCount 569 1 103 = 104 := by decide +kernel
private lemma scan_11 : scanCount 570 430 104 = 168 := by decide +kernel
private lemma scan_12 : scanCount 1000 500 168 = 239 := by decide +kernel
private lemma scan_13 : scanCount 1500 500 239 = 303 := by decide +kernel
private lemma scan_14 : scanCount 2000 500 303 = 367 := by decide +kernel
private lemma scan_15 : scanCount 2500 500 367 = 430 := by decide +kernel
private lemma scan_16 : scanCount 3000 500 430 = 489 := by decide +kernel
private lemma scan_17 : scanCount 3500 500 489 = 550 := by decide +kernel
private lemma scan_18 : scanCount 4000 253 550 = 582 := by decide +kernel
private lemma scan_19 : scanCount 4253 1 582 = 583 := by decide +kernel
private lemma scan_20 : scanCount 4254 36 583 = 589 := by decide +kernel

private lemma count0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _
open Classical in
private lemma count_5 : Nat.count Nat.Prime 5 = 2 := by
  have h := scanCount_spec 0 5 0 (by omega) count0
  rw [scan_0, show 0 + 5 = 5 from rfl] at h
  exact h
open Classical in
private lemma count_6 : Nat.count Nat.Prime 6 = 3 := by
  have h := scanCount_spec 5 1 2 (by omega) count_5
  rw [scan_1, show 5 + 1 = 6 from rfl] at h
  exact h
open Classical in
private lemma count_41 : Nat.count Nat.Prime 41 = 12 := by
  have h := scanCount_spec 6 35 3 (by omega) count_6
  rw [scan_2, show 6 + 35 = 41 from rfl] at h
  exact h
open Classical in
private lemma count_42 : Nat.count Nat.Prime 42 = 13 := by
  have h := scanCount_spec 41 1 12 (by omega) count_41
  rw [scan_3, show 41 + 1 = 42 from rfl] at h
  exact h
open Classical in
private lemma count_109 : Nat.count Nat.Prime 109 = 28 := by
  have h := scanCount_spec 42 67 13 (by omega) count_42
  rw [scan_4, show 42 + 67 = 109 from rfl] at h
  exact h
open Classical in
private lemma count_110 : Nat.count Nat.Prime 110 = 29 := by
  have h := scanCount_spec 109 1 28 (by omega) count_109
  rw [scan_5, show 109 + 1 = 110 from rfl] at h
  exact h
open Classical in
private lemma count_137 : Nat.count Nat.Prime 137 = 32 := by
  have h := scanCount_spec 110 27 29 (by omega) count_110
  rw [scan_6, show 110 + 27 = 137 from rfl] at h
  exact h
open Classical in
private lemma count_138 : Nat.count Nat.Prime 138 = 33 := by
  have h := scanCount_spec 137 1 32 (by omega) count_137
  rw [scan_7, show 137 + 1 = 138 from rfl] at h
  exact h
open Classical in
private lemma count_500 : Nat.count Nat.Prime 500 = 95 := by
  have h := scanCount_spec 138 362 33 (by omega) count_138
  rw [scan_8, show 138 + 362 = 500 from rfl] at h
  exact h
open Classical in
private lemma count_569 : Nat.count Nat.Prime 569 = 103 := by
  have h := scanCount_spec 500 69 95 (by omega) count_500
  rw [scan_9, show 500 + 69 = 569 from rfl] at h
  exact h
open Classical in
private lemma count_570 : Nat.count Nat.Prime 570 = 104 := by
  have h := scanCount_spec 569 1 103 (by omega) count_569
  rw [scan_10, show 569 + 1 = 570 from rfl] at h
  exact h
open Classical in
private lemma count_1000 : Nat.count Nat.Prime 1000 = 168 := by
  have h := scanCount_spec 570 430 104 (by omega) count_570
  rw [scan_11, show 570 + 430 = 1000 from rfl] at h
  exact h
open Classical in
private lemma count_1500 : Nat.count Nat.Prime 1500 = 239 := by
  have h := scanCount_spec 1000 500 168 (by omega) count_1000
  rw [scan_12, show 1000 + 500 = 1500 from rfl] at h
  exact h
open Classical in
private lemma count_2000 : Nat.count Nat.Prime 2000 = 303 := by
  have h := scanCount_spec 1500 500 239 (by omega) count_1500
  rw [scan_13, show 1500 + 500 = 2000 from rfl] at h
  exact h
open Classical in
private lemma count_2500 : Nat.count Nat.Prime 2500 = 367 := by
  have h := scanCount_spec 2000 500 303 (by omega) count_2000
  rw [scan_14, show 2000 + 500 = 2500 from rfl] at h
  exact h
open Classical in
private lemma count_3000 : Nat.count Nat.Prime 3000 = 430 := by
  have h := scanCount_spec 2500 500 367 (by omega) count_2500
  rw [scan_15, show 2500 + 500 = 3000 from rfl] at h
  exact h
open Classical in
private lemma count_3500 : Nat.count Nat.Prime 3500 = 489 := by
  have h := scanCount_spec 3000 500 430 (by omega) count_3000
  rw [scan_16, show 3000 + 500 = 3500 from rfl] at h
  exact h
open Classical in
private lemma count_4000 : Nat.count Nat.Prime 4000 = 550 := by
  have h := scanCount_spec 3500 500 489 (by omega) count_3500
  rw [scan_17, show 3500 + 500 = 4000 from rfl] at h
  exact h
open Classical in
private lemma count_4253 : Nat.count Nat.Prime 4253 = 582 := by
  have h := scanCount_spec 4000 253 550 (by omega) count_4000
  rw [scan_18, show 4000 + 253 = 4253 from rfl] at h
  exact h
open Classical in
private lemma count_4254 : Nat.count Nat.Prime 4254 = 583 := by
  have h := scanCount_spec 4253 1 582 (by omega) count_4253
  rw [scan_19, show 4253 + 1 = 4254 from rfl] at h
  exact h
open Classical in
private lemma count_4290 : Nat.count Nat.Prime 4290 = 589 := by
  have h := scanCount_spec 4254 36 583 (by omega) count_4254
  rw [scan_20, show 4254 + 36 = 4290 from rfl] at h
  exact h


private lemma factors_3 : (425 : ℕ).primeFactorsList = [5, 5, 17] := by decide +kernel
private lemma window_3 : consecSum 32 3 = 425 := by
  have hp0 : Nat.Prime 137 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc0 : Nat.count Nat.Prime 137 = 32 := count_137
  have hnth0 : Nat.nth Nat.Prime (32 + 0) = 137 := by
    simpa [show 32 + 0 = 32 from rfl, hc0] using Nat.nth_count hp0
  have hp1 : Nat.Prime 139 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc1 : Nat.count Nat.Prime 139 = 33 := by
    have hbase := count_138
    have hscan : scanCount 138 1 33 = 33 := by decide +kernel
    have h := scanCount_spec 138 1 33 (by omega) hbase
    rw [hscan, show 138 + 1 = 139 from rfl] at h
    exact h
  have hnth1 : Nat.nth Nat.Prime (32 + 1) = 139 := by
    simpa [show 32 + 1 = 33 from rfl, hc1] using Nat.nth_count hp1
  have hp2 : Nat.Prime 149 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc2 : Nat.count Nat.Prime 149 = 34 := by
    have hbase := count_138
    have hscan : scanCount 138 11 33 = 34 := by decide +kernel
    have h := scanCount_spec 138 11 33 (by omega) hbase
    rw [hscan, show 138 + 11 = 149 from rfl] at h
    exact h
  have hnth2 : Nat.nth Nat.Prime (32 + 2) = 149 := by
    simpa [show 32 + 2 = 34 from rfl, hc2] using Nat.nth_count hp2
  simp [consecSum, Finset.sum_range_succ, Finset.sum_range_zero, hnth0, hnth1, hnth2]
private lemma factors_4 : (36 : ℕ).primeFactorsList = [2, 2, 3, 3] := by decide +kernel
private lemma window_4 : consecSum 2 4 = 36 := by
  have hp0 : Nat.Prime 5 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc0 : Nat.count Nat.Prime 5 = 2 := count_5
  have hnth0 : Nat.nth Nat.Prime (2 + 0) = 5 := by
    simpa [show 2 + 0 = 2 from rfl, hc0] using Nat.nth_count hp0
  have hp1 : Nat.Prime 7 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc1 : Nat.count Nat.Prime 7 = 3 := by
    have hbase := count_6
    have hscan : scanCount 6 1 3 = 3 := by decide +kernel
    have h := scanCount_spec 6 1 3 (by omega) hbase
    rw [hscan, show 6 + 1 = 7 from rfl] at h
    exact h
  have hnth1 : Nat.nth Nat.Prime (2 + 1) = 7 := by
    simpa [show 2 + 1 = 3 from rfl, hc1] using Nat.nth_count hp1
  have hp2 : Nat.Prime 11 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc2 : Nat.count Nat.Prime 11 = 4 := by
    have hbase := count_6
    have hscan : scanCount 6 5 3 = 4 := by decide +kernel
    have h := scanCount_spec 6 5 3 (by omega) hbase
    rw [hscan, show 6 + 5 = 11 from rfl] at h
    exact h
  have hnth2 : Nat.nth Nat.Prime (2 + 2) = 11 := by
    simpa [show 2 + 2 = 4 from rfl, hc2] using Nat.nth_count hp2
  have hp3 : Nat.Prime 13 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc3 : Nat.count Nat.Prime 13 = 5 := by
    have hbase := count_6
    have hscan : scanCount 6 7 3 = 5 := by decide +kernel
    have h := scanCount_spec 6 7 3 (by omega) hbase
    rw [hscan, show 6 + 7 = 13 from rfl] at h
    exact h
  have hnth3 : Nat.nth Nat.Prime (2 + 3) = 13 := by
    simpa [show 2 + 3 = 5 from rfl, hc3] using Nat.nth_count hp3
  simp [consecSum, Finset.sum_range_succ, Finset.sum_range_zero, hnth0, hnth1, hnth2, hnth3]
private lemma factors_5 : (243 : ℕ).primeFactorsList = [3, 3, 3, 3, 3] := by decide +kernel
private lemma window_5 : consecSum 12 5 = 243 := by
  have hp0 : Nat.Prime 41 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc0 : Nat.count Nat.Prime 41 = 12 := count_41
  have hnth0 : Nat.nth Nat.Prime (12 + 0) = 41 := by
    simpa [show 12 + 0 = 12 from rfl, hc0] using Nat.nth_count hp0
  have hp1 : Nat.Prime 43 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc1 : Nat.count Nat.Prime 43 = 13 := by
    have hbase := count_42
    have hscan : scanCount 42 1 13 = 13 := by decide +kernel
    have h := scanCount_spec 42 1 13 (by omega) hbase
    rw [hscan, show 42 + 1 = 43 from rfl] at h
    exact h
  have hnth1 : Nat.nth Nat.Prime (12 + 1) = 43 := by
    simpa [show 12 + 1 = 13 from rfl, hc1] using Nat.nth_count hp1
  have hp2 : Nat.Prime 47 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc2 : Nat.count Nat.Prime 47 = 14 := by
    have hbase := count_42
    have hscan : scanCount 42 5 13 = 14 := by decide +kernel
    have h := scanCount_spec 42 5 13 (by omega) hbase
    rw [hscan, show 42 + 5 = 47 from rfl] at h
    exact h
  have hnth2 : Nat.nth Nat.Prime (12 + 2) = 47 := by
    simpa [show 12 + 2 = 14 from rfl, hc2] using Nat.nth_count hp2
  have hp3 : Nat.Prime 53 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc3 : Nat.count Nat.Prime 53 = 15 := by
    have hbase := count_42
    have hscan : scanCount 42 11 13 = 15 := by decide +kernel
    have h := scanCount_spec 42 11 13 (by omega) hbase
    rw [hscan, show 42 + 11 = 53 from rfl] at h
    exact h
  have hnth3 : Nat.nth Nat.Prime (12 + 3) = 53 := by
    simpa [show 12 + 3 = 15 from rfl, hc3] using Nat.nth_count hp3
  have hp4 : Nat.Prime 59 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc4 : Nat.count Nat.Prime 59 = 16 := by
    have hbase := count_42
    have hscan : scanCount 42 17 13 = 16 := by decide +kernel
    have h := scanCount_spec 42 17 13 (by omega) hbase
    rw [hscan, show 42 + 17 = 59 from rfl] at h
    exact h
  have hnth4 : Nat.nth Nat.Prime (12 + 4) = 59 := by
    simpa [show 12 + 4 = 16 from rfl, hc4] using Nat.nth_count hp4
  simp [consecSum, Finset.sum_range_succ, Finset.sum_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4]
private lemma factors_6 : (756 : ℕ).primeFactorsList = [2, 2, 3, 3, 3, 7] := by decide +kernel
private lemma window_6 : consecSum 28 6 = 756 := by
  have hp0 : Nat.Prime 109 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc0 : Nat.count Nat.Prime 109 = 28 := count_109
  have hnth0 : Nat.nth Nat.Prime (28 + 0) = 109 := by
    simpa [show 28 + 0 = 28 from rfl, hc0] using Nat.nth_count hp0
  have hp1 : Nat.Prime 113 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc1 : Nat.count Nat.Prime 113 = 29 := by
    have hbase := count_110
    have hscan : scanCount 110 3 29 = 29 := by decide +kernel
    have h := scanCount_spec 110 3 29 (by omega) hbase
    rw [hscan, show 110 + 3 = 113 from rfl] at h
    exact h
  have hnth1 : Nat.nth Nat.Prime (28 + 1) = 113 := by
    simpa [show 28 + 1 = 29 from rfl, hc1] using Nat.nth_count hp1
  have hp2 : Nat.Prime 127 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc2 : Nat.count Nat.Prime 127 = 30 := by
    have hbase := count_110
    have hscan : scanCount 110 17 29 = 30 := by decide +kernel
    have h := scanCount_spec 110 17 29 (by omega) hbase
    rw [hscan, show 110 + 17 = 127 from rfl] at h
    exact h
  have hnth2 : Nat.nth Nat.Prime (28 + 2) = 127 := by
    simpa [show 28 + 2 = 30 from rfl, hc2] using Nat.nth_count hp2
  have hp3 : Nat.Prime 131 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc3 : Nat.count Nat.Prime 131 = 31 := by
    have hbase := count_110
    have hscan : scanCount 110 21 29 = 31 := by decide +kernel
    have h := scanCount_spec 110 21 29 (by omega) hbase
    rw [hscan, show 110 + 21 = 131 from rfl] at h
    exact h
  have hnth3 : Nat.nth Nat.Prime (28 + 3) = 131 := by
    simpa [show 28 + 3 = 31 from rfl, hc3] using Nat.nth_count hp3
  have hp4 : Nat.Prime 137 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc4 : Nat.count Nat.Prime 137 = 32 := count_137
  have hnth4 : Nat.nth Nat.Prime (28 + 4) = 137 := by
    simpa [show 28 + 4 = 32 from rfl, hc4] using Nat.nth_count hp4
  have hp5 : Nat.Prime 139 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc5 : Nat.count Nat.Prime 139 = 33 := by
    have hbase := count_138
    have hscan : scanCount 138 1 33 = 33 := by decide +kernel
    have h := scanCount_spec 138 1 33 (by omega) hbase
    rw [hscan, show 138 + 1 = 139 from rfl] at h
    exact h
  have hnth5 : Nat.nth Nat.Prime (28 + 5) = 139 := by
    simpa [show 28 + 5 = 33 from rfl, hc5] using Nat.nth_count hp5
  simp [consecSum, Finset.sum_range_succ, Finset.sum_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5]
private lemma factors_7 : (29889 : ℕ).primeFactorsList = [3, 3, 3, 3, 3, 3, 41] := by decide +kernel
private lemma window_7 : consecSum 582 7 = 29889 := by
  have hp0 : Nat.Prime 4253 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc0 : Nat.count Nat.Prime 4253 = 582 := count_4253
  have hnth0 : Nat.nth Nat.Prime (582 + 0) = 4253 := by
    simpa [show 582 + 0 = 582 from rfl, hc0] using Nat.nth_count hp0
  have hp1 : Nat.Prime 4259 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc1 : Nat.count Nat.Prime 4259 = 583 := by
    have hbase := count_4254
    have hscan : scanCount 4254 5 583 = 583 := by decide +kernel
    have h := scanCount_spec 4254 5 583 (by omega) hbase
    rw [hscan, show 4254 + 5 = 4259 from rfl] at h
    exact h
  have hnth1 : Nat.nth Nat.Prime (582 + 1) = 4259 := by
    simpa [show 582 + 1 = 583 from rfl, hc1] using Nat.nth_count hp1
  have hp2 : Nat.Prime 4261 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc2 : Nat.count Nat.Prime 4261 = 584 := by
    have hbase := count_4254
    have hscan : scanCount 4254 7 583 = 584 := by decide +kernel
    have h := scanCount_spec 4254 7 583 (by omega) hbase
    rw [hscan, show 4254 + 7 = 4261 from rfl] at h
    exact h
  have hnth2 : Nat.nth Nat.Prime (582 + 2) = 4261 := by
    simpa [show 582 + 2 = 584 from rfl, hc2] using Nat.nth_count hp2
  have hp3 : Nat.Prime 4271 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc3 : Nat.count Nat.Prime 4271 = 585 := by
    have hbase := count_4254
    have hscan : scanCount 4254 17 583 = 585 := by decide +kernel
    have h := scanCount_spec 4254 17 583 (by omega) hbase
    rw [hscan, show 4254 + 17 = 4271 from rfl] at h
    exact h
  have hnth3 : Nat.nth Nat.Prime (582 + 3) = 4271 := by
    simpa [show 582 + 3 = 585 from rfl, hc3] using Nat.nth_count hp3
  have hp4 : Nat.Prime 4273 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc4 : Nat.count Nat.Prime 4273 = 586 := by
    have hbase := count_4254
    have hscan : scanCount 4254 19 583 = 586 := by decide +kernel
    have h := scanCount_spec 4254 19 583 (by omega) hbase
    rw [hscan, show 4254 + 19 = 4273 from rfl] at h
    exact h
  have hnth4 : Nat.nth Nat.Prime (582 + 4) = 4273 := by
    simpa [show 582 + 4 = 586 from rfl, hc4] using Nat.nth_count hp4
  have hp5 : Nat.Prime 4283 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc5 : Nat.count Nat.Prime 4283 = 587 := by
    have hbase := count_4254
    have hscan : scanCount 4254 29 583 = 587 := by decide +kernel
    have h := scanCount_spec 4254 29 583 (by omega) hbase
    rw [hscan, show 4254 + 29 = 4283 from rfl] at h
    exact h
  have hnth5 : Nat.nth Nat.Prime (582 + 5) = 4283 := by
    simpa [show 582 + 5 = 587 from rfl, hc5] using Nat.nth_count hp5
  have hp6 : Nat.Prime 4289 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc6 : Nat.count Nat.Prime 4289 = 588 := by
    have hbase := count_4254
    have hscan : scanCount 4254 35 583 = 588 := by decide +kernel
    have h := scanCount_spec 4254 35 583 (by omega) hbase
    rw [hscan, show 4254 + 35 = 4289 from rfl] at h
    exact h
  have hnth6 : Nat.nth Nat.Prime (582 + 6) = 4289 := by
    simpa [show 582 + 6 = 588 from rfl, hc6] using Nat.nth_count hp6
  simp [consecSum, Finset.sum_range_succ, Finset.sum_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6]
private lemma factors_8 : (4704 : ℕ).primeFactorsList = [2, 2, 2, 2, 2, 3, 7, 7] := by decide +kernel
private lemma window_8 : consecSum 103 8 = 4704 := by
  have hp0 : Nat.Prime 569 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc0 : Nat.count Nat.Prime 569 = 103 := count_569
  have hnth0 : Nat.nth Nat.Prime (103 + 0) = 569 := by
    simpa [show 103 + 0 = 103 from rfl, hc0] using Nat.nth_count hp0
  have hp1 : Nat.Prime 571 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc1 : Nat.count Nat.Prime 571 = 104 := by
    have hbase := count_570
    have hscan : scanCount 570 1 104 = 104 := by decide +kernel
    have h := scanCount_spec 570 1 104 (by omega) hbase
    rw [hscan, show 570 + 1 = 571 from rfl] at h
    exact h
  have hnth1 : Nat.nth Nat.Prime (103 + 1) = 571 := by
    simpa [show 103 + 1 = 104 from rfl, hc1] using Nat.nth_count hp1
  have hp2 : Nat.Prime 577 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc2 : Nat.count Nat.Prime 577 = 105 := by
    have hbase := count_570
    have hscan : scanCount 570 7 104 = 105 := by decide +kernel
    have h := scanCount_spec 570 7 104 (by omega) hbase
    rw [hscan, show 570 + 7 = 577 from rfl] at h
    exact h
  have hnth2 : Nat.nth Nat.Prime (103 + 2) = 577 := by
    simpa [show 103 + 2 = 105 from rfl, hc2] using Nat.nth_count hp2
  have hp3 : Nat.Prime 587 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc3 : Nat.count Nat.Prime 587 = 106 := by
    have hbase := count_570
    have hscan : scanCount 570 17 104 = 106 := by decide +kernel
    have h := scanCount_spec 570 17 104 (by omega) hbase
    rw [hscan, show 570 + 17 = 587 from rfl] at h
    exact h
  have hnth3 : Nat.nth Nat.Prime (103 + 3) = 587 := by
    simpa [show 103 + 3 = 106 from rfl, hc3] using Nat.nth_count hp3
  have hp4 : Nat.Prime 593 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc4 : Nat.count Nat.Prime 593 = 107 := by
    have hbase := count_570
    have hscan : scanCount 570 23 104 = 107 := by decide +kernel
    have h := scanCount_spec 570 23 104 (by omega) hbase
    rw [hscan, show 570 + 23 = 593 from rfl] at h
    exact h
  have hnth4 : Nat.nth Nat.Prime (103 + 4) = 593 := by
    simpa [show 103 + 4 = 107 from rfl, hc4] using Nat.nth_count hp4
  have hp5 : Nat.Prime 599 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc5 : Nat.count Nat.Prime 599 = 108 := by
    have hbase := count_570
    have hscan : scanCount 570 29 104 = 108 := by decide +kernel
    have h := scanCount_spec 570 29 104 (by omega) hbase
    rw [hscan, show 570 + 29 = 599 from rfl] at h
    exact h
  have hnth5 : Nat.nth Nat.Prime (103 + 5) = 599 := by
    simpa [show 103 + 5 = 108 from rfl, hc5] using Nat.nth_count hp5
  have hp6 : Nat.Prime 601 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc6 : Nat.count Nat.Prime 601 = 109 := by
    have hbase := count_570
    have hscan : scanCount 570 31 104 = 109 := by decide +kernel
    have h := scanCount_spec 570 31 104 (by omega) hbase
    rw [hscan, show 570 + 31 = 601 from rfl] at h
    exact h
  have hnth6 : Nat.nth Nat.Prime (103 + 6) = 601 := by
    simpa [show 103 + 6 = 109 from rfl, hc6] using Nat.nth_count hp6
  have hp7 : Nat.Prime 607 := (isPrimeB_iff (by omega)).mp (by decide +kernel)
  have hc7 : Nat.count Nat.Prime 607 = 110 := by
    have hbase := count_570
    have hscan : scanCount 570 37 104 = 110 := by decide +kernel
    have h := scanCount_spec 570 37 104 (by omega) hbase
    rw [hscan, show 570 + 37 = 607 from rfl] at h
    exact h
  have hnth7 : Nat.nth Nat.Prime (103 + 7) = 607 := by
    simpa [show 103 + 7 = 110 from rfl, hc7] using Nat.nth_count hp7
  simp [consecSum, Finset.sum_range_succ, Finset.sum_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7]

end OMA.P_oeis_a339185_R1_H1_R1_H1

open OMA.P_oeis_a339185_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a339185_R1_H1_R1.H1 := by
  intro n hn2 hn8
  interval_cases n
  · exact ⟨32, by have h := window_3; have hf := factors_3; simpa [h, hf]⟩
  · exact ⟨2, by have h := window_4; have hf := factors_4; simpa [h, hf]⟩
  · exact ⟨12, by have h := window_5; have hf := factors_5; simpa [h, hf]⟩
  · exact ⟨28, by have h := window_6; have hf := factors_6; simpa [h, hf]⟩
  · exact ⟨582, by have h := window_7; have hf := factors_7; simpa [h, hf]⟩
  · exact ⟨103, by have h := window_8; have hf := factors_8; simpa [h, hf]⟩
