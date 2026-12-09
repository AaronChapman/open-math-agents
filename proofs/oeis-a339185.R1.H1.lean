import OMAReductions.R_oeis_a339185_R1

/-!
# OEIS A339185 R1.H1 — finite n=3..14 consecSum windows

Prime-count scans via 6k±1 trial + primorial M1021 = ∏_{p≤1021} p up to
`1062960 < 1031²`.
-/

namespace OMA.P_oeis_a339185_R1_H1

open OMA.S_oeis_a339185

private def checkDiv6 (n d : ℕ) : Bool :=
  if d * d > n then true
  else if n % d == 0 || n % (d + 2) == 0 then false
  else checkDiv6 n (d + 6)
termination_by n + 6 - d
decreasing_by
  have _hle : d * d ≤ n := Nat.le_of_not_lt ‹_›
  have hdn : d ≤ n := by nlinarith
  omega

private def isPrimeSmall (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 then true
  else if n % 2 == 0 || n % 3 == 0 then false
  else checkDiv6 n 5

private lemma checkDiv6_spec (n : ℕ) (hn2 : 2 ≤ n) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∀ m d : ℕ, m = n + 6 - d → 5 ≤ d → d % 6 = 5 → (∀ k : ℕ, 2 ≤ k → k < d → ¬ k ∣ n) →
      (checkDiv6 n d = true ↔ n.Prime) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro d hm hd5 hdmod hprev
    rw [checkDiv6]
    split_ifs with hgt hdvd
    · have hp : n.Prime := by
        by_contra hnp
        have hmin_sq := Nat.minFac_sq_le_self (by omega) hnp
        have hmin_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
        have hmin_lt : n.minFac < d := by nlinarith
        exact hprev n.minFac hmin_ge hmin_lt (Nat.minFac_dvd n)
      simp [hp]
    · have hle : d * d ≤ n := Nat.le_of_not_lt hgt
      have hnp : ¬ n.Prime := by
        intro hp
        rcases Bool.or_eq_true_iff.mp hdvd with h | h
        · have hd1 : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
          rcases hp.eq_one_or_self_of_dvd d hd1 with rfl | rfl <;> nlinarith
        · have hd2 : (d + 2) ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
          rcases hp.eq_one_or_self_of_dvd (d + 2) hd2 with h1 | h2e <;> nlinarith
      simp [hnp]
    · have hle : d * d ≤ n := Nat.le_of_not_lt hgt
      have hdn : d ≤ n := by nlinarith
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hdvd
      refine ih (n + 6 - (d + 6)) (by omega) (d + 6) rfl (by omega) (by omega) ?_
      intro k hk2 hklt
      rcases Nat.lt_or_ge k d with hlt | hge
      · exact hprev k hk2 hlt
      · have hcase : k = d ∨ k = d + 1 ∨ k = d + 2 ∨ k = d + 3 ∨ k = d + 4 ∨ k = d + 5 := by omega
        rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
        · exact fun h => hdvd.1 (Nat.mod_eq_zero_of_dvd h)
        · exact fun h => h2 (dvd_trans ⟨(d + 1) / 2, by omega⟩ h)
        · exact fun h => hdvd.2 (Nat.mod_eq_zero_of_dvd h)
        · exact fun h => h2 (dvd_trans ⟨(d + 3) / 2, by omega⟩ h)
        · exact fun h => h3 (dvd_trans ⟨(d + 4) / 3, by omega⟩ h)
        · exact fun h => h2 (dvd_trans ⟨(d + 5) / 2, by omega⟩ h)

private lemma isPrimeSmall_iff (n : ℕ) : isPrimeSmall n = true ↔ n.Prime := by
  unfold isPrimeSmall
  split_ifs with h0 h23 hmod
  · exact ⟨by simp, fun hp => by have := hp.two_le; omega⟩
  · rcases Bool.or_eq_true_iff.mp h23 with h | h
    · rw [beq_iff_eq.mp h]; simp [Nat.prime_two]
    · rw [beq_iff_eq.mp h]; simp [Nat.prime_three]
  · constructor
    · intro h; simp at h
    · intro hp
      have hn2 : 2 ≤ n := Nat.le_of_not_lt h0
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h23
      rcases Bool.or_eq_true_iff.mp hmod with h | h
      · have hd2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
        rcases hp.eq_one_or_self_of_dvd 2 hd2 with h1 | rfl <;> omega
      · have hd3 : 3 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
        rcases hp.eq_one_or_self_of_dvd 3 hd3 with h1 | rfl <;> omega
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h23 hmod
    refine checkDiv6_spec n (by omega) (fun h => hmod.1 (Nat.mod_eq_zero_of_dvd h))
      (fun h => hmod.2 (Nat.mod_eq_zero_of_dvd h)) (n + 6 - 5) 5 rfl (by omega) (by omega) ?_
    intro k hk2 hk5
    have hk : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk with rfl | rfl | rfl
    · exact fun h => hmod.1 (Nat.mod_eq_zero_of_dvd h)
    · exact fun h => hmod.2 (Nat.mod_eq_zero_of_dvd h)
    · exact fun h => hmod.1 (Nat.mod_eq_zero_of_dvd (dvd_trans ⟨2, rfl⟩ h))

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]
private def M1021 : ℕ := 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530
private def P23List : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private lemma M1021_eq : M1021 = smallPrimes.prod := by decide +kernel
private lemma P23_eq : (223092870 : ℕ) = P23List.prod := by decide +kernel
private lemma smallPrimes_primes : smallPrimes.all (fun p => isPrimeSmall p && decide (p ≤ 1021)) = true := by decide +kernel
private lemma smallPrimes_complete : (List.range 1022).all (fun k => !isPrimeSmall k || smallPrimes.contains k) = true := by decide +kernel
private lemma P23_primes : P23List.all (fun p => isPrimeSmall p && decide (p ≤ 1021)) = true := by decide +kernel

private lemma coprime_prod_of_prime {m : ℕ} (hm : m.Prime) (hm_gt : 1021 < m) (ps : List ℕ)
    (hps : ps.all (fun p => isPrimeSmall p && decide (p ≤ 1021)) = true) : Nat.Coprime m ps.prod := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at hps
    rw [List.prod_cons]
    refine Nat.Coprime.mul_right ?_ (ih hps.2)
    have hpa := (Bool.and_eq_true _ _).mp hps.1
    have hp : p.Prime := (isPrimeSmall_iff p).mp hpa.1
    have hle : p ≤ 1021 := of_decide_eq_true hpa.2
    exact (hm.coprime_iff_not_dvd).mpr fun hd => by have := Nat.le_of_dvd hp.pos hd; omega

private def isPrime1m (m : ℕ) : Bool :=
  if m ≤ 1021 then isPrimeSmall m
  else if m ≤ 1062960 then
    (Nat.gcd m 223092870 == 1) && (Nat.gcd m M1021 == 1)
  else false

private lemma not_prime_1022_1030 :
    ¬ (1022 : ℕ).Prime ∧ ¬ (1023 : ℕ).Prime ∧ ¬ (1024 : ℕ).Prime ∧ ¬ (1025 : ℕ).Prime ∧
    ¬ (1026 : ℕ).Prime ∧ ¬ (1027 : ℕ).Prime ∧ ¬ (1028 : ℕ).Prime ∧ ¬ (1029 : ℕ).Prime ∧
    ¬ (1030 : ℕ).Prime := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.not_prime_mul (a := 2) (b := 511) (by decide) (by decide)
  · exact Nat.not_prime_mul (a := 3) (b := 341) (by decide) (by decide)
  · exact Nat.not_prime_mul (a := 2) (b := 512) (by decide) (by decide)
  · exact Nat.not_prime_mul (a := 5) (b := 205) (by decide) (by decide)
  · exact Nat.not_prime_mul (a := 2) (b := 513) (by decide) (by decide)
  · exact Nat.not_prime_mul (a := 13) (b := 79) (by decide) (by decide)
  · exact Nat.not_prime_mul (a := 2) (b := 514) (by decide) (by decide)
  · exact Nat.not_prime_mul (a := 3) (b := 343) (by decide) (by decide)
  · exact Nat.not_prime_mul (a := 2) (b := 515) (by decide) (by decide)

private lemma isPrime1m_iff (m : ℕ) (hm : m ≤ 1062960) : isPrime1m m = true ↔ m.Prime := by
  unfold isPrime1m
  by_cases hm1021 : m ≤ 1021
  · simp only [hm1021, ↓reduceIte, isPrimeSmall_iff]
  · simp only [hm1021, ↓reduceIte, hm, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨_, hgcd⟩
      by_contra hnp
      have hm2 : 2 ≤ m := by omega
      have hsq := Nat.minFac_sq_le_self (by omega) hnp
      let q := m.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hq_le_1030 : q ≤ 1030 := by nlinarith
      have hq1021 : q ≤ 1021 := by
        by_contra hqgt
        have : q = 1022 ∨ q = 1023 ∨ q = 1024 ∨ q = 1025 ∨ q = 1026 ∨ q = 1027 ∨ q = 1028 ∨ q = 1029 ∨ q = 1030 := by omega
        rcases this with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
        · exact not_prime_1022_1030.1 (h1 ▸ hq)
        · exact not_prime_1022_1030.2.1 (h2 ▸ hq)
        · exact not_prime_1022_1030.2.2.1 (h3 ▸ hq)
        · exact not_prime_1022_1030.2.2.2.1 (h4 ▸ hq)
        · exact not_prime_1022_1030.2.2.2.2.1 (h5 ▸ hq)
        · exact not_prime_1022_1030.2.2.2.2.2.1 (h6 ▸ hq)
        · exact not_prime_1022_1030.2.2.2.2.2.2.1 (h7 ▸ hq)
        · exact not_prime_1022_1030.2.2.2.2.2.2.2.1 (h8 ▸ hq)
        · exact not_prime_1022_1030.2.2.2.2.2.2.2.2 (h9 ▸ hq)
      have hmem : q ∈ smallPrimes := by
        have hall := List.all_eq_true.mp smallPrimes_complete q (List.mem_range.mpr (by omega))
        rcases Bool.or_eq_true_iff.mp hall with h1 | h2
        · have : isPrimeSmall q = false := by simpa using h1
          exact absurd ((isPrimeSmall_iff q).mpr hq) (by simp [this])
        · exact List.contains_iff_mem.mp h2
      have hqdvdM : q ∣ M1021 := M1021_eq ▸ List.dvd_prod hmem
      have hqdvdG : q ∣ Nat.gcd m M1021 := Nat.dvd_gcd (Nat.minFac_dvd m) hqdvdM
      rw [hgcd] at hqdvdG
      exact hq.ne_one (Nat.dvd_one.mp hqdvdG)
    · intro hp
      have hc1 : Nat.gcd m 223092870 = 1 := by
        rw [P23_eq]
        exact coprime_prod_of_prime hp (by omega) P23List P23_primes
      have hc2 : Nat.gcd m M1021 = 1 := by
        rw [M1021_eq]
        exact coprime_prod_of_prime hp (by omega) smallPrimes smallPrimes_primes
      exact ⟨hc1, hc2⟩

private def scanCount : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | cur, len + 1, acc => scanCount (cur + 1) len (if isPrime1m cur then acc + 1 else acc)

open Classical in
private lemma scanCount_spec (cur len acc : ℕ) (hle : cur + len ≤ 1062961)
    (hacc : Nat.count Nat.Prime cur = acc) :
    Nat.count Nat.Prime (cur + len) = scanCount cur len acc := by
  induction len generalizing cur acc with
  | zero => simp [scanCount, hacc]
  | succ len ih =>
    rw [scanCount]
    have hcount_succ : Nat.count Nat.Prime (cur + 1) =
        if isPrime1m cur then Nat.count Nat.Prime cur + 1 else Nat.count Nat.Prime cur := by
      rw [Nat.count_succ]
      by_cases ht : isPrime1m cur = true
      · simp [ht, (isPrime1m_iff cur (by omega)).mp ht]
      · have hnt : ¬ Nat.Prime cur := fun h => ht ((isPrime1m_iff cur (by omega)).mpr h)
        simp [ht, hnt]
    have hnext : Nat.count Nat.Prime (cur + 1) = if isPrime1m cur then acc + 1 else acc := by
      rw [hcount_succ, hacc]
    rw [show cur + (len + 1) = (cur + 1) + len by omega]
    exact ih (cur + 1) (if isPrime1m cur then acc + 1 else acc) (by omega) hnext


private lemma count0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _
private lemma scan_0 : scanCount 0 5 0 = 2 := by decide +kernel
open Classical in
private lemma count_5 : Nat.count Nat.Prime 5 = 2 := by
  have h := scanCount_spec 0 5 0 (by omega) count0
  rw [scan_0, show 0 + 5 = 5 from rfl] at h
  exact h
private lemma scan_1 : scanCount 5 2 2 = 3 := by decide +kernel
open Classical in
private lemma count_7 : Nat.count Nat.Prime 7 = 3 := by
  have h := scanCount_spec 5 2 2 (by omega) count_5
  rw [scan_1, show 5 + 2 = 7 from rfl] at h
  exact h
private lemma scan_2 : scanCount 7 4 3 = 4 := by decide +kernel
open Classical in
private lemma count_11 : Nat.count Nat.Prime 11 = 4 := by
  have h := scanCount_spec 7 4 3 (by omega) count_7
  rw [scan_2, show 7 + 4 = 11 from rfl] at h
  exact h
private lemma scan_3 : scanCount 11 2 4 = 5 := by decide +kernel
open Classical in
private lemma count_13 : Nat.count Nat.Prime 13 = 5 := by
  have h := scanCount_spec 11 2 4 (by omega) count_11
  rw [scan_3, show 11 + 2 = 13 from rfl] at h
  exact h
private lemma scan_4 : scanCount 13 28 5 = 12 := by decide +kernel
open Classical in
private lemma count_41 : Nat.count Nat.Prime 41 = 12 := by
  have h := scanCount_spec 13 28 5 (by omega) count_13
  rw [scan_4, show 13 + 28 = 41 from rfl] at h
  exact h
private lemma scan_5 : scanCount 41 2 12 = 13 := by decide +kernel
open Classical in
private lemma count_43 : Nat.count Nat.Prime 43 = 13 := by
  have h := scanCount_spec 41 2 12 (by omega) count_41
  rw [scan_5, show 41 + 2 = 43 from rfl] at h
  exact h
private lemma scan_6 : scanCount 43 4 13 = 14 := by decide +kernel
open Classical in
private lemma count_47 : Nat.count Nat.Prime 47 = 14 := by
  have h := scanCount_spec 43 4 13 (by omega) count_43
  rw [scan_6, show 43 + 4 = 47 from rfl] at h
  exact h
private lemma scan_7 : scanCount 47 6 14 = 15 := by decide +kernel
open Classical in
private lemma count_53 : Nat.count Nat.Prime 53 = 15 := by
  have h := scanCount_spec 47 6 14 (by omega) count_47
  rw [scan_7, show 47 + 6 = 53 from rfl] at h
  exact h
private lemma scan_8 : scanCount 53 6 15 = 16 := by decide +kernel
open Classical in
private lemma count_59 : Nat.count Nat.Prime 59 = 16 := by
  have h := scanCount_spec 53 6 15 (by omega) count_53
  rw [scan_8, show 53 + 6 = 59 from rfl] at h
  exact h
private lemma scan_9 : scanCount 59 50 16 = 28 := by decide +kernel
open Classical in
private lemma count_109 : Nat.count Nat.Prime 109 = 28 := by
  have h := scanCount_spec 59 50 16 (by omega) count_59
  rw [scan_9, show 59 + 50 = 109 from rfl] at h
  exact h
private lemma scan_10 : scanCount 109 4 28 = 29 := by decide +kernel
open Classical in
private lemma count_113 : Nat.count Nat.Prime 113 = 29 := by
  have h := scanCount_spec 109 4 28 (by omega) count_109
  rw [scan_10, show 109 + 4 = 113 from rfl] at h
  exact h
private lemma scan_11 : scanCount 113 14 29 = 30 := by decide +kernel
open Classical in
private lemma count_127 : Nat.count Nat.Prime 127 = 30 := by
  have h := scanCount_spec 113 14 29 (by omega) count_113
  rw [scan_11, show 113 + 14 = 127 from rfl] at h
  exact h
private lemma scan_12 : scanCount 127 4 30 = 31 := by decide +kernel
open Classical in
private lemma count_131 : Nat.count Nat.Prime 131 = 31 := by
  have h := scanCount_spec 127 4 30 (by omega) count_127
  rw [scan_12, show 127 + 4 = 131 from rfl] at h
  exact h
private lemma scan_13 : scanCount 131 6 31 = 32 := by decide +kernel
open Classical in
private lemma count_137 : Nat.count Nat.Prime 137 = 32 := by
  have h := scanCount_spec 131 6 31 (by omega) count_131
  rw [scan_13, show 131 + 6 = 137 from rfl] at h
  exact h
private lemma scan_14 : scanCount 137 2 32 = 33 := by decide +kernel
open Classical in
private lemma count_139 : Nat.count Nat.Prime 139 = 33 := by
  have h := scanCount_spec 137 2 32 (by omega) count_137
  rw [scan_14, show 137 + 2 = 139 from rfl] at h
  exact h
private lemma scan_15 : scanCount 139 10 33 = 34 := by decide +kernel
open Classical in
private lemma count_149 : Nat.count Nat.Prime 149 = 34 := by
  have h := scanCount_spec 139 10 33 (by omega) count_139
  rw [scan_15, show 139 + 10 = 149 from rfl] at h
  exact h
private lemma scan_16 : scanCount 149 420 34 = 103 := by decide +kernel
open Classical in
private lemma count_569 : Nat.count Nat.Prime 569 = 103 := by
  have h := scanCount_spec 149 420 34 (by omega) count_149
  rw [scan_16, show 149 + 420 = 569 from rfl] at h
  exact h
private lemma scan_17 : scanCount 569 2 103 = 104 := by decide +kernel
open Classical in
private lemma count_571 : Nat.count Nat.Prime 571 = 104 := by
  have h := scanCount_spec 569 2 103 (by omega) count_569
  rw [scan_17, show 569 + 2 = 571 from rfl] at h
  exact h
private lemma scan_18 : scanCount 571 6 104 = 105 := by decide +kernel
open Classical in
private lemma count_577 : Nat.count Nat.Prime 577 = 105 := by
  have h := scanCount_spec 571 6 104 (by omega) count_571
  rw [scan_18, show 571 + 6 = 577 from rfl] at h
  exact h
private lemma scan_19 : scanCount 577 10 105 = 106 := by decide +kernel
open Classical in
private lemma count_587 : Nat.count Nat.Prime 587 = 106 := by
  have h := scanCount_spec 577 10 105 (by omega) count_577
  rw [scan_19, show 577 + 10 = 587 from rfl] at h
  exact h
private lemma scan_20 : scanCount 587 6 106 = 107 := by decide +kernel
open Classical in
private lemma count_593 : Nat.count Nat.Prime 593 = 107 := by
  have h := scanCount_spec 587 6 106 (by omega) count_587
  rw [scan_20, show 587 + 6 = 593 from rfl] at h
  exact h
private lemma scan_21 : scanCount 593 6 107 = 108 := by decide +kernel
open Classical in
private lemma count_599 : Nat.count Nat.Prime 599 = 108 := by
  have h := scanCount_spec 593 6 107 (by omega) count_593
  rw [scan_21, show 593 + 6 = 599 from rfl] at h
  exact h
private lemma scan_22 : scanCount 599 2 108 = 109 := by decide +kernel
open Classical in
private lemma count_601 : Nat.count Nat.Prime 601 = 109 := by
  have h := scanCount_spec 599 2 108 (by omega) count_599
  rw [scan_22, show 599 + 2 = 601 from rfl] at h
  exact h
private lemma scan_23 : scanCount 601 6 109 = 110 := by decide +kernel
open Classical in
private lemma count_607 : Nat.count Nat.Prime 607 = 110 := by
  have h := scanCount_spec 601 6 109 (by omega) count_601
  rw [scan_23, show 601 + 6 = 607 from rfl] at h
  exact h
private lemma scan_24 : scanCount 607 214 110 = 141 := by decide +kernel
open Classical in
private lemma count_821 : Nat.count Nat.Prime 821 = 141 := by
  have h := scanCount_spec 607 214 110 (by omega) count_607
  rw [scan_24, show 607 + 214 = 821 from rfl] at h
  exact h
private lemma scan_25 : scanCount 821 2 141 = 142 := by decide +kernel
open Classical in
private lemma count_823 : Nat.count Nat.Prime 823 = 142 := by
  have h := scanCount_spec 821 2 141 (by omega) count_821
  rw [scan_25, show 821 + 2 = 823 from rfl] at h
  exact h
private lemma scan_26 : scanCount 823 4 142 = 143 := by decide +kernel
open Classical in
private lemma count_827 : Nat.count Nat.Prime 827 = 143 := by
  have h := scanCount_spec 823 4 142 (by omega) count_823
  rw [scan_26, show 823 + 4 = 827 from rfl] at h
  exact h
private lemma scan_27 : scanCount 827 2 143 = 144 := by decide +kernel
open Classical in
private lemma count_829 : Nat.count Nat.Prime 829 = 144 := by
  have h := scanCount_spec 827 2 143 (by omega) count_827
  rw [scan_27, show 827 + 2 = 829 from rfl] at h
  exact h
private lemma scan_28 : scanCount 829 10 144 = 145 := by decide +kernel
open Classical in
private lemma count_839 : Nat.count Nat.Prime 839 = 145 := by
  have h := scanCount_spec 829 10 144 (by omega) count_829
  rw [scan_28, show 829 + 10 = 839 from rfl] at h
  exact h
private lemma scan_29 : scanCount 839 14 145 = 146 := by decide +kernel
open Classical in
private lemma count_853 : Nat.count Nat.Prime 853 = 146 := by
  have h := scanCount_spec 839 14 145 (by omega) count_839
  rw [scan_29, show 839 + 14 = 853 from rfl] at h
  exact h
private lemma scan_30 : scanCount 853 4 146 = 147 := by decide +kernel
open Classical in
private lemma count_857 : Nat.count Nat.Prime 857 = 147 := by
  have h := scanCount_spec 853 4 146 (by omega) count_853
  rw [scan_30, show 853 + 4 = 857 from rfl] at h
  exact h
private lemma scan_31 : scanCount 857 2 147 = 148 := by decide +kernel
open Classical in
private lemma count_859 : Nat.count Nat.Prime 859 = 148 := by
  have h := scanCount_spec 857 2 147 (by omega) count_857
  rw [scan_31, show 857 + 2 = 859 from rfl] at h
  exact h
private lemma scan_32 : scanCount 859 4 148 = 149 := by decide +kernel
open Classical in
private lemma count_863 : Nat.count Nat.Prime 863 = 149 := by
  have h := scanCount_spec 859 4 148 (by omega) count_859
  rw [scan_32, show 859 + 4 = 863 from rfl] at h
  exact h
private lemma scan_33 : scanCount 863 14 149 = 150 := by decide +kernel
open Classical in
private lemma count_877 : Nat.count Nat.Prime 877 = 150 := by
  have h := scanCount_spec 863 14 149 (by omega) count_863
  rw [scan_33, show 863 + 14 = 877 from rfl] at h
  exact h
private lemma scan_34 : scanCount 877 3376 150 = 582 := by decide +kernel
open Classical in
private lemma count_4253 : Nat.count Nat.Prime 4253 = 582 := by
  have h := scanCount_spec 877 3376 150 (by omega) count_877
  rw [scan_34, show 877 + 3376 = 4253 from rfl] at h
  exact h
private lemma scan_35 : scanCount 4253 6 582 = 583 := by decide +kernel
open Classical in
private lemma count_4259 : Nat.count Nat.Prime 4259 = 583 := by
  have h := scanCount_spec 4253 6 582 (by omega) count_4253
  rw [scan_35, show 4253 + 6 = 4259 from rfl] at h
  exact h
private lemma scan_36 : scanCount 4259 2 583 = 584 := by decide +kernel
open Classical in
private lemma count_4261 : Nat.count Nat.Prime 4261 = 584 := by
  have h := scanCount_spec 4259 2 583 (by omega) count_4259
  rw [scan_36, show 4259 + 2 = 4261 from rfl] at h
  exact h
private lemma scan_37 : scanCount 4261 10 584 = 585 := by decide +kernel
open Classical in
private lemma count_4271 : Nat.count Nat.Prime 4271 = 585 := by
  have h := scanCount_spec 4261 10 584 (by omega) count_4261
  rw [scan_37, show 4261 + 10 = 4271 from rfl] at h
  exact h
private lemma scan_38 : scanCount 4271 2 585 = 586 := by decide +kernel
open Classical in
private lemma count_4273 : Nat.count Nat.Prime 4273 = 586 := by
  have h := scanCount_spec 4271 2 585 (by omega) count_4271
  rw [scan_38, show 4271 + 2 = 4273 from rfl] at h
  exact h
private lemma scan_39 : scanCount 4273 10 586 = 587 := by decide +kernel
open Classical in
private lemma count_4283 : Nat.count Nat.Prime 4283 = 587 := by
  have h := scanCount_spec 4273 10 586 (by omega) count_4273
  rw [scan_39, show 4273 + 10 = 4283 from rfl] at h
  exact h
private lemma scan_40 : scanCount 4283 6 587 = 588 := by decide +kernel
open Classical in
private lemma count_4289 : Nat.count Nat.Prime 4289 = 588 := by
  have h := scanCount_spec 4283 6 587 (by omega) count_4283
  rw [scan_40, show 4283 + 6 = 4289 from rfl] at h
  exact h
private lemma scan_41 : scanCount 4289 4724 588 = 1120 := by decide +kernel
open Classical in
private lemma count_9013 : Nat.count Nat.Prime 9013 = 1120 := by
  have h := scanCount_spec 4289 4724 588 (by omega) count_4289
  rw [scan_41, show 4289 + 4724 = 9013 from rfl] at h
  exact h
private lemma scan_42 : scanCount 9013 16 1120 = 1121 := by decide +kernel
open Classical in
private lemma count_9029 : Nat.count Nat.Prime 9029 = 1121 := by
  have h := scanCount_spec 9013 16 1120 (by omega) count_9013
  rw [scan_42, show 9013 + 16 = 9029 from rfl] at h
  exact h
private lemma scan_43 : scanCount 9029 12 1121 = 1122 := by decide +kernel
open Classical in
private lemma count_9041 : Nat.count Nat.Prime 9041 = 1122 := by
  have h := scanCount_spec 9029 12 1121 (by omega) count_9029
  rw [scan_43, show 9029 + 12 = 9041 from rfl] at h
  exact h
private lemma scan_44 : scanCount 9041 2 1122 = 1123 := by decide +kernel
open Classical in
private lemma count_9043 : Nat.count Nat.Prime 9043 = 1123 := by
  have h := scanCount_spec 9041 2 1122 (by omega) count_9041
  rw [scan_44, show 9041 + 2 = 9043 from rfl] at h
  exact h
private lemma scan_45 : scanCount 9043 6 1123 = 1124 := by decide +kernel
open Classical in
private lemma count_9049 : Nat.count Nat.Prime 9049 = 1124 := by
  have h := scanCount_spec 9043 6 1123 (by omega) count_9043
  rw [scan_45, show 9043 + 6 = 9049 from rfl] at h
  exact h
private lemma scan_46 : scanCount 9049 10 1124 = 1125 := by decide +kernel
open Classical in
private lemma count_9059 : Nat.count Nat.Prime 9059 = 1125 := by
  have h := scanCount_spec 9049 10 1124 (by omega) count_9049
  rw [scan_46, show 9049 + 10 = 9059 from rfl] at h
  exact h
private lemma scan_47 : scanCount 9059 8 1125 = 1126 := by decide +kernel
open Classical in
private lemma count_9067 : Nat.count Nat.Prime 9067 = 1126 := by
  have h := scanCount_spec 9059 8 1125 (by omega) count_9059
  rw [scan_47, show 9059 + 8 = 9067 from rfl] at h
  exact h
private lemma scan_48 : scanCount 9067 24 1126 = 1127 := by decide +kernel
open Classical in
private lemma count_9091 : Nat.count Nat.Prime 9091 = 1127 := by
  have h := scanCount_spec 9067 24 1126 (by omega) count_9067
  rw [scan_48, show 9067 + 24 = 9091 from rfl] at h
  exact h
private lemma scan_49 : scanCount 9091 12 1127 = 1128 := by decide +kernel
open Classical in
private lemma count_9103 : Nat.count Nat.Prime 9103 = 1128 := by
  have h := scanCount_spec 9091 12 1127 (by omega) count_9091
  rw [scan_49, show 9091 + 12 = 9103 from rfl] at h
  exact h
private lemma scan_50 : scanCount 9103 6 1128 = 1129 := by decide +kernel
open Classical in
private lemma count_9109 : Nat.count Nat.Prime 9109 = 1129 := by
  have h := scanCount_spec 9103 6 1128 (by omega) count_9103
  rw [scan_50, show 9103 + 6 = 9109 from rfl] at h
  exact h
private lemma scan_51 : scanCount 9109 18 1129 = 1130 := by decide +kernel
open Classical in
private lemma count_9127 : Nat.count Nat.Prime 9127 = 1130 := by
  have h := scanCount_spec 9109 18 1129 (by omega) count_9109
  rw [scan_51, show 9109 + 18 = 9127 from rfl] at h
  exact h
private lemma scan_52 : scanCount 9127 6 1130 = 1131 := by decide +kernel
open Classical in
private lemma count_9133 : Nat.count Nat.Prime 9133 = 1131 := by
  have h := scanCount_spec 9127 6 1130 (by omega) count_9127
  rw [scan_52, show 9127 + 6 = 9133 from rfl] at h
  exact h
private lemma scan_53 : scanCount 9133 13924 1131 = 2573 := by decide +kernel
open Classical in
private lemma count_23057 : Nat.count Nat.Prime 23057 = 2573 := by
  have h := scanCount_spec 9133 13924 1131 (by omega) count_9133
  rw [scan_53, show 9133 + 13924 = 23057 from rfl] at h
  exact h
private lemma scan_54 : scanCount 23057 2 2573 = 2574 := by decide +kernel
open Classical in
private lemma count_23059 : Nat.count Nat.Prime 23059 = 2574 := by
  have h := scanCount_spec 23057 2 2573 (by omega) count_23057
  rw [scan_54, show 23057 + 2 = 23059 from rfl] at h
  exact h
private lemma scan_55 : scanCount 23059 4 2574 = 2575 := by decide +kernel
open Classical in
private lemma count_23063 : Nat.count Nat.Prime 23063 = 2575 := by
  have h := scanCount_spec 23059 4 2574 (by omega) count_23059
  rw [scan_55, show 23059 + 4 = 23063 from rfl] at h
  exact h
private lemma scan_56 : scanCount 23063 8 2575 = 2576 := by decide +kernel
open Classical in
private lemma count_23071 : Nat.count Nat.Prime 23071 = 2576 := by
  have h := scanCount_spec 23063 8 2575 (by omega) count_23063
  rw [scan_56, show 23063 + 8 = 23071 from rfl] at h
  exact h
private lemma scan_57 : scanCount 23071 10 2576 = 2577 := by decide +kernel
open Classical in
private lemma count_23081 : Nat.count Nat.Prime 23081 = 2577 := by
  have h := scanCount_spec 23071 10 2576 (by omega) count_23071
  rw [scan_57, show 23071 + 10 = 23081 from rfl] at h
  exact h
private lemma scan_58 : scanCount 23081 6 2577 = 2578 := by decide +kernel
open Classical in
private lemma count_23087 : Nat.count Nat.Prime 23087 = 2578 := by
  have h := scanCount_spec 23081 6 2577 (by omega) count_23081
  rw [scan_58, show 23081 + 6 = 23087 from rfl] at h
  exact h
private lemma scan_59 : scanCount 23087 12 2578 = 2579 := by decide +kernel
open Classical in
private lemma count_23099 : Nat.count Nat.Prime 23099 = 2579 := by
  have h := scanCount_spec 23087 12 2578 (by omega) count_23087
  rw [scan_59, show 23087 + 12 = 23099 from rfl] at h
  exact h
private lemma scan_60 : scanCount 23099 18 2579 = 2580 := by decide +kernel
open Classical in
private lemma count_23117 : Nat.count Nat.Prime 23117 = 2580 := by
  have h := scanCount_spec 23099 18 2579 (by omega) count_23099
  rw [scan_60, show 23099 + 18 = 23117 from rfl] at h
  exact h
private lemma scan_61 : scanCount 23117 14 2580 = 2581 := by decide +kernel
open Classical in
private lemma count_23131 : Nat.count Nat.Prime 23131 = 2581 := by
  have h := scanCount_spec 23117 14 2580 (by omega) count_23117
  rw [scan_61, show 23117 + 14 = 23131 from rfl] at h
  exact h
private lemma scan_62 : scanCount 23131 20000 2581 = 4505 := by decide +kernel
open Classical in
private lemma count_43131 : Nat.count Nat.Prime 43131 = 4505 := by
  have h := scanCount_spec 23131 20000 2581 (by omega) count_23131
  rw [scan_62, show 23131 + 20000 = 43131 from rfl] at h
  exact h
private lemma scan_63 : scanCount 43131 20000 4505 = 6330 := by decide +kernel
open Classical in
private lemma count_63131 : Nat.count Nat.Prime 63131 = 6330 := by
  have h := scanCount_spec 43131 20000 4505 (by omega) count_43131
  rw [scan_63, show 43131 + 20000 = 63131 from rfl] at h
  exact h
private lemma scan_64 : scanCount 63131 9878 6330 = 7218 := by decide +kernel
open Classical in
private lemma count_73009 : Nat.count Nat.Prime 73009 = 7218 := by
  have h := scanCount_spec 63131 9878 6330 (by omega) count_63131
  rw [scan_64, show 63131 + 9878 = 73009 from rfl] at h
  exact h
private lemma scan_65 : scanCount 73009 4 7218 = 7219 := by decide +kernel
open Classical in
private lemma count_73013 : Nat.count Nat.Prime 73013 = 7219 := by
  have h := scanCount_spec 73009 4 7218 (by omega) count_73009
  rw [scan_65, show 73009 + 4 = 73013 from rfl] at h
  exact h
private lemma scan_66 : scanCount 73013 6 7219 = 7220 := by decide +kernel
open Classical in
private lemma count_73019 : Nat.count Nat.Prime 73019 = 7220 := by
  have h := scanCount_spec 73013 6 7219 (by omega) count_73013
  rw [scan_66, show 73013 + 6 = 73019 from rfl] at h
  exact h
private lemma scan_67 : scanCount 73019 18 7220 = 7221 := by decide +kernel
open Classical in
private lemma count_73037 : Nat.count Nat.Prime 73037 = 7221 := by
  have h := scanCount_spec 73019 18 7220 (by omega) count_73019
  rw [scan_67, show 73019 + 18 = 73037 from rfl] at h
  exact h
private lemma scan_68 : scanCount 73037 2 7221 = 7222 := by decide +kernel
open Classical in
private lemma count_73039 : Nat.count Nat.Prime 73039 = 7222 := by
  have h := scanCount_spec 73037 2 7221 (by omega) count_73037
  rw [scan_68, show 73037 + 2 = 73039 from rfl] at h
  exact h
private lemma scan_69 : scanCount 73039 4 7222 = 7223 := by decide +kernel
open Classical in
private lemma count_73043 : Nat.count Nat.Prime 73043 = 7223 := by
  have h := scanCount_spec 73039 4 7222 (by omega) count_73039
  rw [scan_69, show 73039 + 4 = 73043 from rfl] at h
  exact h
private lemma scan_70 : scanCount 73043 18 7223 = 7224 := by decide +kernel
open Classical in
private lemma count_73061 : Nat.count Nat.Prime 73061 = 7224 := by
  have h := scanCount_spec 73043 18 7223 (by omega) count_73043
  rw [scan_70, show 73043 + 18 = 73061 from rfl] at h
  exact h
private lemma scan_71 : scanCount 73061 2 7224 = 7225 := by decide +kernel
open Classical in
private lemma count_73063 : Nat.count Nat.Prime 73063 = 7225 := by
  have h := scanCount_spec 73061 2 7224 (by omega) count_73061
  rw [scan_71, show 73061 + 2 = 73063 from rfl] at h
  exact h
private lemma scan_72 : scanCount 73063 16 7225 = 7226 := by decide +kernel
open Classical in
private lemma count_73079 : Nat.count Nat.Prime 73079 = 7226 := by
  have h := scanCount_spec 73063 16 7225 (by omega) count_73063
  rw [scan_72, show 73063 + 16 = 73079 from rfl] at h
  exact h
private lemma scan_73 : scanCount 73079 12 7226 = 7227 := by decide +kernel
open Classical in
private lemma count_73091 : Nat.count Nat.Prime 73091 = 7227 := by
  have h := scanCount_spec 73079 12 7226 (by omega) count_73079
  rw [scan_73, show 73079 + 12 = 73091 from rfl] at h
  exact h
private lemma scan_74 : scanCount 73091 30 7227 = 7228 := by decide +kernel
open Classical in
private lemma count_73121 : Nat.count Nat.Prime 73121 = 7228 := by
  have h := scanCount_spec 73091 30 7227 (by omega) count_73091
  rw [scan_74, show 73091 + 30 = 73121 from rfl] at h
  exact h
private lemma scan_75 : scanCount 73121 6 7228 = 7229 := by decide +kernel
open Classical in
private lemma count_73127 : Nat.count Nat.Prime 73127 = 7229 := by
  have h := scanCount_spec 73121 6 7228 (by omega) count_73121
  rw [scan_75, show 73121 + 6 = 73127 from rfl] at h
  exact h
private lemma scan_76 : scanCount 73127 6 7229 = 7230 := by decide +kernel
open Classical in
private lemma count_73133 : Nat.count Nat.Prime 73133 = 7230 := by
  have h := scanCount_spec 73127 6 7229 (by omega) count_73127
  rw [scan_76, show 73127 + 6 = 73133 from rfl] at h
  exact h
private lemma scan_77 : scanCount 73133 8 7230 = 7231 := by decide +kernel
open Classical in
private lemma count_73141 : Nat.count Nat.Prime 73141 = 7231 := by
  have h := scanCount_spec 73133 8 7230 (by omega) count_73133
  rw [scan_77, show 73133 + 8 = 73141 from rfl] at h
  exact h
private lemma scan_78 : scanCount 73141 20000 7231 = 8997 := by decide +kernel
open Classical in
private lemma count_93141 : Nat.count Nat.Prime 93141 = 8997 := by
  have h := scanCount_spec 73141 20000 7231 (by omega) count_73141
  rw [scan_78, show 73141 + 20000 = 93141 from rfl] at h
  exact h
private lemma scan_79 : scanCount 93141 20000 8997 = 10718 := by decide +kernel
open Classical in
private lemma count_113141 : Nat.count Nat.Prime 113141 = 10718 := by
  have h := scanCount_spec 93141 20000 8997 (by omega) count_93141
  rw [scan_79, show 93141 + 20000 = 113141 from rfl] at h
  exact h
private lemma scan_80 : scanCount 113141 20000 10718 = 12426 := by decide +kernel
open Classical in
private lemma count_133141 : Nat.count Nat.Prime 133141 = 12426 := by
  have h := scanCount_spec 113141 20000 10718 (by omega) count_113141
  rw [scan_80, show 113141 + 20000 = 133141 from rfl] at h
  exact h
private lemma scan_81 : scanCount 133141 20000 12426 = 14122 := by decide +kernel
open Classical in
private lemma count_153141 : Nat.count Nat.Prime 153141 = 14122 := by
  have h := scanCount_spec 133141 20000 12426 (by omega) count_133141
  rw [scan_81, show 133141 + 20000 = 153141 from rfl] at h
  exact h
private lemma scan_82 : scanCount 153141 20000 14122 = 15763 := by decide +kernel
open Classical in
private lemma count_173141 : Nat.count Nat.Prime 173141 = 15763 := by
  have h := scanCount_spec 153141 20000 14122 (by omega) count_153141
  rw [scan_82, show 153141 + 20000 = 173141 from rfl] at h
  exact h
private lemma scan_83 : scanCount 173141 20000 15763 = 17426 := by decide +kernel
open Classical in
private lemma count_193141 : Nat.count Nat.Prime 193141 = 17426 := by
  have h := scanCount_spec 173141 20000 15763 (by omega) count_173141
  rw [scan_83, show 173141 + 20000 = 193141 from rfl] at h
  exact h
private lemma scan_84 : scanCount 193141 20000 17426 = 19058 := by decide +kernel
open Classical in
private lemma count_213141 : Nat.count Nat.Prime 213141 = 19058 := by
  have h := scanCount_spec 193141 20000 17426 (by omega) count_193141
  rw [scan_84, show 193141 + 20000 = 213141 from rfl] at h
  exact h
private lemma scan_85 : scanCount 213141 20000 19058 = 20681 := by decide +kernel
open Classical in
private lemma count_233141 : Nat.count Nat.Prime 233141 = 20681 := by
  have h := scanCount_spec 213141 20000 19058 (by omega) count_213141
  rw [scan_85, show 213141 + 20000 = 233141 from rfl] at h
  exact h
private lemma scan_86 : scanCount 233141 20000 20681 = 22289 := by decide +kernel
open Classical in
private lemma count_253141 : Nat.count Nat.Prime 253141 = 22289 := by
  have h := scanCount_spec 233141 20000 20681 (by omega) count_233141
  rw [scan_86, show 233141 + 20000 = 253141 from rfl] at h
  exact h
private lemma scan_87 : scanCount 253141 20000 22289 = 23900 := by decide +kernel
open Classical in
private lemma count_273141 : Nat.count Nat.Prime 273141 = 23900 := by
  have h := scanCount_spec 253141 20000 22289 (by omega) count_253141
  rw [scan_87, show 253141 + 20000 = 273141 from rfl] at h
  exact h
private lemma scan_88 : scanCount 273141 20000 23900 = 25472 := by decide +kernel
open Classical in
private lemma count_293141 : Nat.count Nat.Prime 293141 = 25472 := by
  have h := scanCount_spec 273141 20000 23900 (by omega) count_273141
  rw [scan_88, show 273141 + 20000 = 293141 from rfl] at h
  exact h
private lemma scan_89 : scanCount 293141 20000 25472 = 27044 := by decide +kernel
open Classical in
private lemma count_313141 : Nat.count Nat.Prime 313141 = 27044 := by
  have h := scanCount_spec 293141 20000 25472 (by omega) count_293141
  rw [scan_89, show 293141 + 20000 = 313141 from rfl] at h
  exact h
private lemma scan_90 : scanCount 313141 20000 27044 = 28651 := by decide +kernel
open Classical in
private lemma count_333141 : Nat.count Nat.Prime 333141 = 28651 := by
  have h := scanCount_spec 313141 20000 27044 (by omega) count_313141
  rw [scan_90, show 313141 + 20000 = 333141 from rfl] at h
  exact h
private lemma scan_91 : scanCount 333141 20000 28651 = 30225 := by decide +kernel
open Classical in
private lemma count_353141 : Nat.count Nat.Prime 353141 = 30225 := by
  have h := scanCount_spec 333141 20000 28651 (by omega) count_333141
  rw [scan_91, show 333141 + 20000 = 353141 from rfl] at h
  exact h
private lemma scan_92 : scanCount 353141 20000 30225 = 31757 := by decide +kernel
open Classical in
private lemma count_373141 : Nat.count Nat.Prime 373141 = 31757 := by
  have h := scanCount_spec 353141 20000 30225 (by omega) count_353141
  rw [scan_92, show 353141 + 20000 = 373141 from rfl] at h
  exact h
private lemma scan_93 : scanCount 373141 20000 31757 = 33327 := by decide +kernel
open Classical in
private lemma count_393141 : Nat.count Nat.Prime 393141 = 33327 := by
  have h := scanCount_spec 373141 20000 31757 (by omega) count_373141
  rw [scan_93, show 373141 + 20000 = 393141 from rfl] at h
  exact h
private lemma scan_94 : scanCount 393141 12722 33327 = 34292 := by decide +kernel
open Classical in
private lemma count_405863 : Nat.count Nat.Prime 405863 = 34292 := by
  have h := scanCount_spec 393141 12722 33327 (by omega) count_393141
  rw [scan_94, show 393141 + 12722 = 405863 from rfl] at h
  exact h
private lemma scan_95 : scanCount 405863 6 34292 = 34293 := by decide +kernel
open Classical in
private lemma count_405869 : Nat.count Nat.Prime 405869 = 34293 := by
  have h := scanCount_spec 405863 6 34292 (by omega) count_405863
  rw [scan_95, show 405863 + 6 = 405869 from rfl] at h
  exact h
private lemma scan_96 : scanCount 405869 2 34293 = 34294 := by decide +kernel
open Classical in
private lemma count_405871 : Nat.count Nat.Prime 405871 = 34294 := by
  have h := scanCount_spec 405869 2 34293 (by omega) count_405869
  rw [scan_96, show 405869 + 2 = 405871 from rfl] at h
  exact h
private lemma scan_97 : scanCount 405871 22 34294 = 34295 := by decide +kernel
open Classical in
private lemma count_405893 : Nat.count Nat.Prime 405893 = 34295 := by
  have h := scanCount_spec 405871 22 34294 (by omega) count_405871
  rw [scan_97, show 405871 + 22 = 405893 from rfl] at h
  exact h
private lemma scan_98 : scanCount 405893 8 34295 = 34296 := by decide +kernel
open Classical in
private lemma count_405901 : Nat.count Nat.Prime 405901 = 34296 := by
  have h := scanCount_spec 405893 8 34295 (by omega) count_405893
  rw [scan_98, show 405893 + 8 = 405901 from rfl] at h
  exact h
private lemma scan_99 : scanCount 405901 16 34296 = 34297 := by decide +kernel
open Classical in
private lemma count_405917 : Nat.count Nat.Prime 405917 = 34297 := by
  have h := scanCount_spec 405901 16 34296 (by omega) count_405901
  rw [scan_99, show 405901 + 16 = 405917 from rfl] at h
  exact h
private lemma scan_100 : scanCount 405917 30 34297 = 34298 := by decide +kernel
open Classical in
private lemma count_405947 : Nat.count Nat.Prime 405947 = 34298 := by
  have h := scanCount_spec 405917 30 34297 (by omega) count_405917
  rw [scan_100, show 405917 + 30 = 405947 from rfl] at h
  exact h
private lemma scan_101 : scanCount 405947 2 34298 = 34299 := by decide +kernel
open Classical in
private lemma count_405949 : Nat.count Nat.Prime 405949 = 34299 := by
  have h := scanCount_spec 405947 2 34298 (by omega) count_405947
  rw [scan_101, show 405947 + 2 = 405949 from rfl] at h
  exact h
private lemma scan_102 : scanCount 405949 10 34299 = 34300 := by decide +kernel
open Classical in
private lemma count_405959 : Nat.count Nat.Prime 405959 = 34300 := by
  have h := scanCount_spec 405949 10 34299 (by omega) count_405949
  rw [scan_102, show 405949 + 10 = 405959 from rfl] at h
  exact h
private lemma scan_103 : scanCount 405959 8 34300 = 34301 := by decide +kernel
open Classical in
private lemma count_405967 : Nat.count Nat.Prime 405967 = 34301 := by
  have h := scanCount_spec 405959 8 34300 (by omega) count_405959
  rw [scan_103, show 405959 + 8 = 405967 from rfl] at h
  exact h
private lemma scan_104 : scanCount 405967 22 34301 = 34302 := by decide +kernel
open Classical in
private lemma count_405989 : Nat.count Nat.Prime 405989 = 34302 := by
  have h := scanCount_spec 405967 22 34301 (by omega) count_405967
  rw [scan_104, show 405967 + 22 = 405989 from rfl] at h
  exact h
private lemma scan_105 : scanCount 405989 20000 34302 = 35852 := by decide +kernel
open Classical in
private lemma count_425989 : Nat.count Nat.Prime 425989 = 35852 := by
  have h := scanCount_spec 405989 20000 34302 (by omega) count_405989
  rw [scan_105, show 405989 + 20000 = 425989 from rfl] at h
  exact h
private lemma scan_106 : scanCount 425989 20000 35852 = 37415 := by decide +kernel
open Classical in
private lemma count_445989 : Nat.count Nat.Prime 445989 = 37415 := by
  have h := scanCount_spec 425989 20000 35852 (by omega) count_425989
  rw [scan_106, show 425989 + 20000 = 445989 from rfl] at h
  exact h
private lemma scan_107 : scanCount 445989 20000 37415 = 38913 := by decide +kernel
open Classical in
private lemma count_465989 : Nat.count Nat.Prime 465989 = 38913 := by
  have h := scanCount_spec 445989 20000 37415 (by omega) count_445989
  rw [scan_107, show 445989 + 20000 = 465989 from rfl] at h
  exact h
private lemma scan_108 : scanCount 465989 20000 38913 = 40444 := by decide +kernel
open Classical in
private lemma count_485989 : Nat.count Nat.Prime 485989 = 40444 := by
  have h := scanCount_spec 465989 20000 38913 (by omega) count_465989
  rw [scan_108, show 465989 + 20000 = 485989 from rfl] at h
  exact h
private lemma scan_109 : scanCount 485989 20000 40444 = 41993 := by decide +kernel
open Classical in
private lemma count_505989 : Nat.count Nat.Prime 505989 = 41993 := by
  have h := scanCount_spec 485989 20000 40444 (by omega) count_485989
  rw [scan_109, show 485989 + 20000 = 505989 from rfl] at h
  exact h
private lemma scan_110 : scanCount 505989 20000 41993 = 43521 := by decide +kernel
open Classical in
private lemma count_525989 : Nat.count Nat.Prime 525989 = 43521 := by
  have h := scanCount_spec 505989 20000 41993 (by omega) count_505989
  rw [scan_110, show 505989 + 20000 = 525989 from rfl] at h
  exact h
private lemma scan_111 : scanCount 525989 20000 43521 = 45018 := by decide +kernel
open Classical in
private lemma count_545989 : Nat.count Nat.Prime 545989 = 45018 := by
  have h := scanCount_spec 525989 20000 43521 (by omega) count_525989
  rw [scan_111, show 525989 + 20000 = 545989 from rfl] at h
  exact h
private lemma scan_112 : scanCount 545989 20000 45018 = 46523 := by decide +kernel
open Classical in
private lemma count_565989 : Nat.count Nat.Prime 565989 = 46523 := by
  have h := scanCount_spec 545989 20000 45018 (by omega) count_545989
  rw [scan_112, show 545989 + 20000 = 565989 from rfl] at h
  exact h
private lemma scan_113 : scanCount 565989 20000 46523 = 48042 := by decide +kernel
open Classical in
private lemma count_585989 : Nat.count Nat.Prime 585989 = 48042 := by
  have h := scanCount_spec 565989 20000 46523 (by omega) count_565989
  rw [scan_113, show 565989 + 20000 = 585989 from rfl] at h
  exact h
private lemma scan_114 : scanCount 585989 20000 48042 = 49552 := by decide +kernel
open Classical in
private lemma count_605989 : Nat.count Nat.Prime 605989 = 49552 := by
  have h := scanCount_spec 585989 20000 48042 (by omega) count_585989
  rw [scan_114, show 585989 + 20000 = 605989 from rfl] at h
  exact h
private lemma scan_115 : scanCount 605989 20000 49552 = 51054 := by decide +kernel
open Classical in
private lemma count_625989 : Nat.count Nat.Prime 625989 = 51054 := by
  have h := scanCount_spec 605989 20000 49552 (by omega) count_605989
  rw [scan_115, show 605989 + 20000 = 625989 from rfl] at h
  exact h
private lemma scan_116 : scanCount 625989 20000 51054 = 52521 := by decide +kernel
open Classical in
private lemma count_645989 : Nat.count Nat.Prime 645989 = 52521 := by
  have h := scanCount_spec 625989 20000 51054 (by omega) count_625989
  rw [scan_116, show 625989 + 20000 = 645989 from rfl] at h
  exact h
private lemma scan_117 : scanCount 645989 20000 52521 = 54021 := by decide +kernel
open Classical in
private lemma count_665989 : Nat.count Nat.Prime 665989 = 54021 := by
  have h := scanCount_spec 645989 20000 52521 (by omega) count_645989
  rw [scan_117, show 645989 + 20000 = 665989 from rfl] at h
  exact h
private lemma scan_118 : scanCount 665989 20000 54021 = 55505 := by decide +kernel
open Classical in
private lemma count_685989 : Nat.count Nat.Prime 685989 = 55505 := by
  have h := scanCount_spec 665989 20000 54021 (by omega) count_665989
  rw [scan_118, show 665989 + 20000 = 685989 from rfl] at h
  exact h
private lemma scan_119 : scanCount 685989 20000 55505 = 56995 := by decide +kernel
open Classical in
private lemma count_705989 : Nat.count Nat.Prime 705989 = 56995 := by
  have h := scanCount_spec 685989 20000 55505 (by omega) count_685989
  rw [scan_119, show 685989 + 20000 = 705989 from rfl] at h
  exact h
private lemma scan_120 : scanCount 705989 20000 56995 = 58485 := by decide +kernel
open Classical in
private lemma count_725989 : Nat.count Nat.Prime 725989 = 58485 := by
  have h := scanCount_spec 705989 20000 56995 (by omega) count_705989
  rw [scan_120, show 705989 + 20000 = 725989 from rfl] at h
  exact h
private lemma scan_121 : scanCount 725989 20000 58485 = 59941 := by decide +kernel
open Classical in
private lemma count_745989 : Nat.count Nat.Prime 745989 = 59941 := by
  have h := scanCount_spec 725989 20000 58485 (by omega) count_725989
  rw [scan_121, show 725989 + 20000 = 745989 from rfl] at h
  exact h
private lemma scan_122 : scanCount 745989 20000 59941 = 61435 := by decide +kernel
open Classical in
private lemma count_765989 : Nat.count Nat.Prime 765989 = 61435 := by
  have h := scanCount_spec 745989 20000 59941 (by omega) count_745989
  rw [scan_122, show 745989 + 20000 = 765989 from rfl] at h
  exact h
private lemma scan_123 : scanCount 765989 20000 61435 = 62915 := by decide +kernel
open Classical in
private lemma count_785989 : Nat.count Nat.Prime 785989 = 62915 := by
  have h := scanCount_spec 765989 20000 61435 (by omega) count_765989
  rw [scan_123, show 765989 + 20000 = 785989 from rfl] at h
  exact h
private lemma scan_124 : scanCount 785989 20000 62915 = 64397 := by decide +kernel
open Classical in
private lemma count_805989 : Nat.count Nat.Prime 805989 = 64397 := by
  have h := scanCount_spec 785989 20000 62915 (by omega) count_785989
  rw [scan_124, show 785989 + 20000 = 805989 from rfl] at h
  exact h
private lemma scan_125 : scanCount 805989 20000 64397 = 65875 := by decide +kernel
open Classical in
private lemma count_825989 : Nat.count Nat.Prime 825989 = 65875 := by
  have h := scanCount_spec 805989 20000 64397 (by omega) count_805989
  rw [scan_125, show 805989 + 20000 = 825989 from rfl] at h
  exact h
private lemma scan_126 : scanCount 825989 20000 65875 = 67327 := by decide +kernel
open Classical in
private lemma count_845989 : Nat.count Nat.Prime 845989 = 67327 := by
  have h := scanCount_spec 825989 20000 65875 (by omega) count_825989
  rw [scan_126, show 825989 + 20000 = 845989 from rfl] at h
  exact h
private lemma scan_127 : scanCount 845989 20000 67327 = 68795 := by decide +kernel
open Classical in
private lemma count_865989 : Nat.count Nat.Prime 865989 = 68795 := by
  have h := scanCount_spec 845989 20000 67327 (by omega) count_845989
  rw [scan_127, show 845989 + 20000 = 865989 from rfl] at h
  exact h
private lemma scan_128 : scanCount 865989 20000 68795 = 70262 := by decide +kernel
open Classical in
private lemma count_885989 : Nat.count Nat.Prime 885989 = 70262 := by
  have h := scanCount_spec 865989 20000 68795 (by omega) count_865989
  rw [scan_128, show 865989 + 20000 = 885989 from rfl] at h
  exact h
private lemma scan_129 : scanCount 885989 20000 70262 = 71704 := by decide +kernel
open Classical in
private lemma count_905989 : Nat.count Nat.Prime 905989 = 71704 := by
  have h := scanCount_spec 885989 20000 70262 (by omega) count_885989
  rw [scan_129, show 885989 + 20000 = 905989 from rfl] at h
  exact h
private lemma scan_130 : scanCount 905989 20000 71704 = 73186 := by decide +kernel
open Classical in
private lemma count_925989 : Nat.count Nat.Prime 925989 = 73186 := by
  have h := scanCount_spec 905989 20000 71704 (by omega) count_905989
  rw [scan_130, show 905989 + 20000 = 925989 from rfl] at h
  exact h
private lemma scan_131 : scanCount 925989 20000 73186 = 74627 := by decide +kernel
open Classical in
private lemma count_945989 : Nat.count Nat.Prime 945989 = 74627 := by
  have h := scanCount_spec 925989 20000 73186 (by omega) count_925989
  rw [scan_131, show 925989 + 20000 = 945989 from rfl] at h
  exact h
private lemma scan_132 : scanCount 945989 20000 74627 = 76062 := by decide +kernel
open Classical in
private lemma count_965989 : Nat.count Nat.Prime 965989 = 76062 := by
  have h := scanCount_spec 945989 20000 74627 (by omega) count_945989
  rw [scan_132, show 945989 + 20000 = 965989 from rfl] at h
  exact h
private lemma scan_133 : scanCount 965989 20000 76062 = 77492 := by decide +kernel
open Classical in
private lemma count_985989 : Nat.count Nat.Prime 985989 = 77492 := by
  have h := scanCount_spec 965989 20000 76062 (by omega) count_965989
  rw [scan_133, show 965989 + 20000 = 985989 from rfl] at h
  exact h
private lemma scan_134 : scanCount 985989 20000 77492 = 78938 := by decide +kernel
open Classical in
private lemma count_1005989 : Nat.count Nat.Prime 1005989 = 78938 := by
  have h := scanCount_spec 985989 20000 77492 (by omega) count_985989
  rw [scan_134, show 985989 + 20000 = 1005989 from rfl] at h
  exact h
private lemma scan_135 : scanCount 1005989 20000 78938 = 80413 := by decide +kernel
open Classical in
private lemma count_1025989 : Nat.count Nat.Prime 1025989 = 80413 := by
  have h := scanCount_spec 1005989 20000 78938 (by omega) count_1005989
  rw [scan_135, show 1005989 + 20000 = 1025989 from rfl] at h
  exact h
private lemma scan_136 : scanCount 1025989 20000 80413 = 81845 := by decide +kernel
open Classical in
private lemma count_1045989 : Nat.count Nat.Prime 1045989 = 81845 := by
  have h := scanCount_spec 1025989 20000 80413 (by omega) count_1025989
  rw [scan_136, show 1025989 + 20000 = 1045989 from rfl] at h
  exact h
private lemma scan_137 : scanCount 1045989 3184 81845 = 82072 := by decide +kernel
open Classical in
private lemma count_1049173 : Nat.count Nat.Prime 1049173 = 82072 := by
  have h := scanCount_spec 1045989 3184 81845 (by omega) count_1045989
  rw [scan_137, show 1045989 + 3184 = 1049173 from rfl] at h
  exact h
private lemma scan_138 : scanCount 1049173 4 82072 = 82073 := by decide +kernel
open Classical in
private lemma count_1049177 : Nat.count Nat.Prime 1049177 = 82073 := by
  have h := scanCount_spec 1049173 4 82072 (by omega) count_1049173
  rw [scan_138, show 1049173 + 4 = 1049177 from rfl] at h
  exact h
private lemma scan_139 : scanCount 1049177 6 82073 = 82074 := by decide +kernel
open Classical in
private lemma count_1049183 : Nat.count Nat.Prime 1049183 = 82074 := by
  have h := scanCount_spec 1049177 6 82073 (by omega) count_1049177
  rw [scan_139, show 1049177 + 6 = 1049183 from rfl] at h
  exact h
private lemma scan_140 : scanCount 1049183 18 82074 = 82075 := by decide +kernel
open Classical in
private lemma count_1049201 : Nat.count Nat.Prime 1049201 = 82075 := by
  have h := scanCount_spec 1049183 18 82074 (by omega) count_1049183
  rw [scan_140, show 1049183 + 18 = 1049201 from rfl] at h
  exact h
private lemma scan_141 : scanCount 1049201 18 82075 = 82076 := by decide +kernel
open Classical in
private lemma count_1049219 : Nat.count Nat.Prime 1049219 = 82076 := by
  have h := scanCount_spec 1049201 18 82075 (by omega) count_1049201
  rw [scan_141, show 1049201 + 18 = 1049219 from rfl] at h
  exact h
private lemma scan_142 : scanCount 1049219 8 82076 = 82077 := by decide +kernel
open Classical in
private lemma count_1049227 : Nat.count Nat.Prime 1049227 = 82077 := by
  have h := scanCount_spec 1049219 8 82076 (by omega) count_1049219
  rw [scan_142, show 1049219 + 8 = 1049227 from rfl] at h
  exact h
private lemma scan_143 : scanCount 1049227 12 82077 = 82078 := by decide +kernel
open Classical in
private lemma count_1049239 : Nat.count Nat.Prime 1049239 = 82078 := by
  have h := scanCount_spec 1049227 12 82077 (by omega) count_1049227
  rw [scan_143, show 1049227 + 12 = 1049239 from rfl] at h
  exact h
private lemma scan_144 : scanCount 1049239 24 82078 = 82079 := by decide +kernel
open Classical in
private lemma count_1049263 : Nat.count Nat.Prime 1049263 = 82079 := by
  have h := scanCount_spec 1049239 24 82078 (by omega) count_1049239
  rw [scan_144, show 1049239 + 24 = 1049263 from rfl] at h
  exact h
private lemma scan_145 : scanCount 1049263 18 82079 = 82080 := by decide +kernel
open Classical in
private lemma count_1049281 : Nat.count Nat.Prime 1049281 = 82080 := by
  have h := scanCount_spec 1049263 18 82079 (by omega) count_1049263
  rw [scan_145, show 1049263 + 18 = 1049281 from rfl] at h
  exact h
private lemma scan_146 : scanCount 1049281 16 82080 = 82081 := by decide +kernel
open Classical in
private lemma count_1049297 : Nat.count Nat.Prime 1049297 = 82081 := by
  have h := scanCount_spec 1049281 16 82080 (by omega) count_1049281
  rw [scan_146, show 1049281 + 16 = 1049297 from rfl] at h
  exact h
private lemma scan_147 : scanCount 1049297 36 82081 = 82082 := by decide +kernel
open Classical in
private lemma count_1049333 : Nat.count Nat.Prime 1049333 = 82082 := by
  have h := scanCount_spec 1049297 36 82081 (by omega) count_1049297
  rw [scan_147, show 1049297 + 36 = 1049333 from rfl] at h
  exact h
private lemma scan_148 : scanCount 1049333 6 82082 = 82083 := by decide +kernel
open Classical in
private lemma count_1049339 : Nat.count Nat.Prime 1049339 = 82083 := by
  have h := scanCount_spec 1049333 6 82082 (by omega) count_1049333
  rw [scan_148, show 1049333 + 6 = 1049339 from rfl] at h
  exact h
private lemma scan_149 : scanCount 1049339 48 82083 = 82084 := by decide +kernel
open Classical in
private lemma count_1049387 : Nat.count Nat.Prime 1049387 = 82084 := by
  have h := scanCount_spec 1049339 48 82083 (by omega) count_1049339
  rw [scan_149, show 1049339 + 48 = 1049387 from rfl] at h
  exact h
private lemma scan_150 : scanCount 1049387 1 82084 = 82085 := by decide +kernel
open Classical in
private lemma count_1049388 : Nat.count Nat.Prime 1049388 = 82085 := by
  have h := scanCount_spec 1049387 1 82084 (by omega) count_1049387
  rw [scan_150, show 1049387 + 1 = 1049388 from rfl] at h
  exact h
private lemma factors_3 : (425 : ℕ).primeFactorsList = [5, 5, 17] := by decide +kernel
private lemma window_3 : consecSum 32 3 = 425 := by
  have hp0 : Nat.Prime 137 := (isPrime1m_iff 137 (by omega)).mp (by decide +kernel)
  have hc0 : Nat.count Nat.Prime 137 = 32 := count_137
  have hnth0 : Nat.nth Nat.Prime (32 + 0) = 137 := by
    simpa [show 32 + 0 = 32 from rfl, hc0] using Nat.nth_count hp0
  have hp1 : Nat.Prime 139 := (isPrime1m_iff 139 (by omega)).mp (by decide +kernel)
  have hc1 : Nat.count Nat.Prime 139 = 33 := count_139
  have hnth1 : Nat.nth Nat.Prime (32 + 1) = 139 := by
    simpa [show 32 + 1 = 33 from rfl, hc1] using Nat.nth_count hp1
  have hp2 : Nat.Prime 149 := (isPrime1m_iff 149 (by omega)).mp (by decide +kernel)
  have hc2 : Nat.count Nat.Prime 149 = 34 := count_149
  have hnth2 : Nat.nth Nat.Prime (32 + 2) = 149 := by
    simpa [show 32 + 2 = 34 from rfl, hc2] using Nat.nth_count hp2
  simp [consecSum, Finset.sum_range_succ, hnth0, hnth1, hnth2]
private lemma factors_4 : (36 : ℕ).primeFactorsList = [2, 2, 3, 3] := by decide +kernel
private lemma window_4 : consecSum 2 4 = 36 := by
  have hp0 : Nat.Prime 5 := (isPrime1m_iff 5 (by omega)).mp (by decide +kernel)
  have hc0 : Nat.count Nat.Prime 5 = 2 := count_5
  have hnth0 : Nat.nth Nat.Prime (2 + 0) = 5 := by
    simpa [show 2 + 0 = 2 from rfl, hc0] using Nat.nth_count hp0
  have hp1 : Nat.Prime 7 := (isPrime1m_iff 7 (by omega)).mp (by decide +kernel)
  have hc1 : Nat.count Nat.Prime 7 = 3 := count_7
  have hnth1 : Nat.nth Nat.Prime (2 + 1) = 7 := by
    simpa [show 2 + 1 = 3 from rfl, hc1] using Nat.nth_count hp1
  have hp2 : Nat.Prime 11 := (isPrime1m_iff 11 (by omega)).mp (by decide +kernel)
  have hc2 : Nat.count Nat.Prime 11 = 4 := count_11
  have hnth2 : Nat.nth Nat.Prime (2 + 2) = 11 := by
    simpa [show 2 + 2 = 4 from rfl, hc2] using Nat.nth_count hp2
  have hp3 : Nat.Prime 13 := (isPrime1m_iff 13 (by omega)).mp (by decide +kernel)
  have hc3 : Nat.count Nat.Prime 13 = 5 := count_13
  have hnth3 : Nat.nth Nat.Prime (2 + 3) = 13 := by
    simpa [show 2 + 3 = 5 from rfl, hc3] using Nat.nth_count hp3
  simp [consecSum, Finset.sum_range_succ, hnth0, hnth1, hnth2, hnth3]
private lemma factors_5 : (243 : ℕ).primeFactorsList = [3, 3, 3, 3, 3] := by decide +kernel
private lemma window_5 : consecSum 12 5 = 243 := by
  have hp0 : Nat.Prime 41 := (isPrime1m_iff 41 (by omega)).mp (by decide +kernel)
  have hc0 : Nat.count Nat.Prime 41 = 12 := count_41
  have hnth0 : Nat.nth Nat.Prime (12 + 0) = 41 := by
    simpa [show 12 + 0 = 12 from rfl, hc0] using Nat.nth_count hp0
  have hp1 : Nat.Prime 43 := (isPrime1m_iff 43 (by omega)).mp (by decide +kernel)
  have hc1 : Nat.count Nat.Prime 43 = 13 := count_43
  have hnth1 : Nat.nth Nat.Prime (12 + 1) = 43 := by
    simpa [show 12 + 1 = 13 from rfl, hc1] using Nat.nth_count hp1
  have hp2 : Nat.Prime 47 := (isPrime1m_iff 47 (by omega)).mp (by decide +kernel)
  have hc2 : Nat.count Nat.Prime 47 = 14 := count_47
  have hnth2 : Nat.nth Nat.Prime (12 + 2) = 47 := by
    simpa [show 12 + 2 = 14 from rfl, hc2] using Nat.nth_count hp2
  have hp3 : Nat.Prime 53 := (isPrime1m_iff 53 (by omega)).mp (by decide +kernel)
  have hc3 : Nat.count Nat.Prime 53 = 15 := count_53
  have hnth3 : Nat.nth Nat.Prime (12 + 3) = 53 := by
    simpa [show 12 + 3 = 15 from rfl, hc3] using Nat.nth_count hp3
  have hp4 : Nat.Prime 59 := (isPrime1m_iff 59 (by omega)).mp (by decide +kernel)
  have hc4 : Nat.count Nat.Prime 59 = 16 := count_59
  have hnth4 : Nat.nth Nat.Prime (12 + 4) = 59 := by
    simpa [show 12 + 4 = 16 from rfl, hc4] using Nat.nth_count hp4
  simp [consecSum, Finset.sum_range_succ, hnth0, hnth1, hnth2, hnth3, hnth4]
private lemma factors_6 : (756 : ℕ).primeFactorsList = [2, 2, 3, 3, 3, 7] := by decide +kernel
private lemma window_6 : consecSum 28 6 = 756 := by
  have hp0 : Nat.Prime 109 := (isPrime1m_iff 109 (by omega)).mp (by decide +kernel)
  have hc0 : Nat.count Nat.Prime 109 = 28 := count_109
  have hnth0 : Nat.nth Nat.Prime (28 + 0) = 109 := by
    simpa [show 28 + 0 = 28 from rfl, hc0] using Nat.nth_count hp0
  have hp1 : Nat.Prime 113 := (isPrime1m_iff 113 (by omega)).mp (by decide +kernel)
  have hc1 : Nat.count Nat.Prime 113 = 29 := count_113
  have hnth1 : Nat.nth Nat.Prime (28 + 1) = 113 := by
    simpa [show 28 + 1 = 29 from rfl, hc1] using Nat.nth_count hp1
  have hp2 : Nat.Prime 127 := (isPrime1m_iff 127 (by omega)).mp (by decide +kernel)
  have hc2 : Nat.count Nat.Prime 127 = 30 := count_127
  have hnth2 : Nat.nth Nat.Prime (28 + 2) = 127 := by
    simpa [show 28 + 2 = 30 from rfl, hc2] using Nat.nth_count hp2
  have hp3 : Nat.Prime 131 := (isPrime1m_iff 131 (by omega)).mp (by decide +kernel)
  have hc3 : Nat.count Nat.Prime 131 = 31 := count_131
  have hnth3 : Nat.nth Nat.Prime (28 + 3) = 131 := by
    simpa [show 28 + 3 = 31 from rfl, hc3] using Nat.nth_count hp3
  have hp4 : Nat.Prime 137 := (isPrime1m_iff 137 (by omega)).mp (by decide +kernel)
  have hc4 : Nat.count Nat.Prime 137 = 32 := count_137
  have hnth4 : Nat.nth Nat.Prime (28 + 4) = 137 := by
    simpa [show 28 + 4 = 32 from rfl, hc4] using Nat.nth_count hp4
  have hp5 : Nat.Prime 139 := (isPrime1m_iff 139 (by omega)).mp (by decide +kernel)
  have hc5 : Nat.count Nat.Prime 139 = 33 := count_139
  have hnth5 : Nat.nth Nat.Prime (28 + 5) = 139 := by
    simpa [show 28 + 5 = 33 from rfl, hc5] using Nat.nth_count hp5
  simp [consecSum, Finset.sum_range_succ, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5]
private lemma factors_7 : (29889 : ℕ).primeFactorsList = [3, 3, 3, 3, 3, 3, 41] := by decide +kernel
private lemma window_7 : consecSum 582 7 = 29889 := by
  have hp0 : Nat.Prime 4253 := (isPrime1m_iff 4253 (by omega)).mp (by decide +kernel)
  have hc0 : Nat.count Nat.Prime 4253 = 582 := count_4253
  have hnth0 : Nat.nth Nat.Prime (582 + 0) = 4253 := by
    simpa [show 582 + 0 = 582 from rfl, hc0] using Nat.nth_count hp0
  have hp1 : Nat.Prime 4259 := (isPrime1m_iff 4259 (by omega)).mp (by decide +kernel)
  have hc1 : Nat.count Nat.Prime 4259 = 583 := count_4259
  have hnth1 : Nat.nth Nat.Prime (582 + 1) = 4259 := by
    simpa [show 582 + 1 = 583 from rfl, hc1] using Nat.nth_count hp1
  have hp2 : Nat.Prime 4261 := (isPrime1m_iff 4261 (by omega)).mp (by decide +kernel)
  have hc2 : Nat.count Nat.Prime 4261 = 584 := count_4261
  have hnth2 : Nat.nth Nat.Prime (582 + 2) = 4261 := by
    simpa [show 582 + 2 = 584 from rfl, hc2] using Nat.nth_count hp2
  have hp3 : Nat.Prime 4271 := (isPrime1m_iff 4271 (by omega)).mp (by decide +kernel)
  have hc3 : Nat.count Nat.Prime 4271 = 585 := count_4271
  have hnth3 : Nat.nth Nat.Prime (582 + 3) = 4271 := by
    simpa [show 582 + 3 = 585 from rfl, hc3] using Nat.nth_count hp3
  have hp4 : Nat.Prime 4273 := (isPrime1m_iff 4273 (by omega)).mp (by decide +kernel)
  have hc4 : Nat.count Nat.Prime 4273 = 586 := count_4273
  have hnth4 : Nat.nth Nat.Prime (582 + 4) = 4273 := by
    simpa [show 582 + 4 = 586 from rfl, hc4] using Nat.nth_count hp4
  have hp5 : Nat.Prime 4283 := (isPrime1m_iff 4283 (by omega)).mp (by decide +kernel)
  have hc5 : Nat.count Nat.Prime 4283 = 587 := count_4283
  have hnth5 : Nat.nth Nat.Prime (582 + 5) = 4283 := by
    simpa [show 582 + 5 = 587 from rfl, hc5] using Nat.nth_count hp5
  have hp6 : Nat.Prime 4289 := (isPrime1m_iff 4289 (by omega)).mp (by decide +kernel)
  have hc6 : Nat.count Nat.Prime 4289 = 588 := count_4289
  have hnth6 : Nat.nth Nat.Prime (582 + 6) = 4289 := by
    simpa [show 582 + 6 = 588 from rfl, hc6] using Nat.nth_count hp6
  simp [consecSum, Finset.sum_range_succ, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6]
private lemma factors_8 : (4704 : ℕ).primeFactorsList = [2, 2, 2, 2, 2, 3, 7, 7] := by decide +kernel
private lemma window_8 : consecSum 103 8 = 4704 := by
  have hp0 : Nat.Prime 569 := (isPrime1m_iff 569 (by omega)).mp (by decide +kernel)
  have hc0 : Nat.count Nat.Prime 569 = 103 := count_569
  have hnth0 : Nat.nth Nat.Prime (103 + 0) = 569 := by
    simpa [show 103 + 0 = 103 from rfl, hc0] using Nat.nth_count hp0
  have hp1 : Nat.Prime 571 := (isPrime1m_iff 571 (by omega)).mp (by decide +kernel)
  have hc1 : Nat.count Nat.Prime 571 = 104 := count_571
  have hnth1 : Nat.nth Nat.Prime (103 + 1) = 571 := by
    simpa [show 103 + 1 = 104 from rfl, hc1] using Nat.nth_count hp1
  have hp2 : Nat.Prime 577 := (isPrime1m_iff 577 (by omega)).mp (by decide +kernel)
  have hc2 : Nat.count Nat.Prime 577 = 105 := count_577
  have hnth2 : Nat.nth Nat.Prime (103 + 2) = 577 := by
    simpa [show 103 + 2 = 105 from rfl, hc2] using Nat.nth_count hp2
  have hp3 : Nat.Prime 587 := (isPrime1m_iff 587 (by omega)).mp (by decide +kernel)
  have hc3 : Nat.count Nat.Prime 587 = 106 := count_587
  have hnth3 : Nat.nth Nat.Prime (103 + 3) = 587 := by
    simpa [show 103 + 3 = 106 from rfl, hc3] using Nat.nth_count hp3
  have hp4 : Nat.Prime 593 := (isPrime1m_iff 593 (by omega)).mp (by decide +kernel)
  have hc4 : Nat.count Nat.Prime 593 = 107 := count_593
  have hnth4 : Nat.nth Nat.Prime (103 + 4) = 593 := by
    simpa [show 103 + 4 = 107 from rfl, hc4] using Nat.nth_count hp4
  have hp5 : Nat.Prime 599 := (isPrime1m_iff 599 (by omega)).mp (by decide +kernel)
  have hc5 : Nat.count Nat.Prime 599 = 108 := count_599
  have hnth5 : Nat.nth Nat.Prime (103 + 5) = 599 := by
    simpa [show 103 + 5 = 108 from rfl, hc5] using Nat.nth_count hp5
  have hp6 : Nat.Prime 601 := (isPrime1m_iff 601 (by omega)).mp (by decide +kernel)
  have hc6 : Nat.count Nat.Prime 601 = 109 := count_601
  have hnth6 : Nat.nth Nat.Prime (103 + 6) = 601 := by
    simpa [show 103 + 6 = 109 from rfl, hc6] using Nat.nth_count hp6
  have hp7 : Nat.Prime 607 := (isPrime1m_iff 607 (by omega)).mp (by decide +kernel)
  have hc7 : Nat.count Nat.Prime 607 = 110 := count_607
  have hnth7 : Nat.nth Nat.Prime (103 + 7) = 607 := by
    simpa [show 103 + 7 = 110 from rfl, hc7] using Nat.nth_count hp7
  simp [consecSum, Finset.sum_range_succ, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7]
private lemma factors_9 : (207765 : ℕ).primeFactorsList = [3, 3, 3, 3, 3, 3, 3, 5, 19] := by decide +kernel
private lemma window_9 : consecSum 2573 9 = 207765 := by
  have hp0 : Nat.Prime 23057 := (isPrime1m_iff 23057 (by omega)).mp (by decide +kernel)
  have hc0 : Nat.count Nat.Prime 23057 = 2573 := count_23057
  have hnth0 : Nat.nth Nat.Prime (2573 + 0) = 23057 := by
    simpa [show 2573 + 0 = 2573 from rfl, hc0] using Nat.nth_count hp0
  have hp1 : Nat.Prime 23059 := (isPrime1m_iff 23059 (by omega)).mp (by decide +kernel)
  have hc1 : Nat.count Nat.Prime 23059 = 2574 := count_23059
  have hnth1 : Nat.nth Nat.Prime (2573 + 1) = 23059 := by
    simpa [show 2573 + 1 = 2574 from rfl, hc1] using Nat.nth_count hp1
  have hp2 : Nat.Prime 23063 := (isPrime1m_iff 23063 (by omega)).mp (by decide +kernel)
  have hc2 : Nat.count Nat.Prime 23063 = 2575 := count_23063
  have hnth2 : Nat.nth Nat.Prime (2573 + 2) = 23063 := by
    simpa [show 2573 + 2 = 2575 from rfl, hc2] using Nat.nth_count hp2
  have hp3 : Nat.Prime 23071 := (isPrime1m_iff 23071 (by omega)).mp (by decide +kernel)
  have hc3 : Nat.count Nat.Prime 23071 = 2576 := count_23071
  have hnth3 : Nat.nth Nat.Prime (2573 + 3) = 23071 := by
    simpa [show 2573 + 3 = 2576 from rfl, hc3] using Nat.nth_count hp3
  have hp4 : Nat.Prime 23081 := (isPrime1m_iff 23081 (by omega)).mp (by decide +kernel)
  have hc4 : Nat.count Nat.Prime 23081 = 2577 := count_23081
  have hnth4 : Nat.nth Nat.Prime (2573 + 4) = 23081 := by
    simpa [show 2573 + 4 = 2577 from rfl, hc4] using Nat.nth_count hp4
  have hp5 : Nat.Prime 23087 := (isPrime1m_iff 23087 (by omega)).mp (by decide +kernel)
  have hc5 : Nat.count Nat.Prime 23087 = 2578 := count_23087
  have hnth5 : Nat.nth Nat.Prime (2573 + 5) = 23087 := by
    simpa [show 2573 + 5 = 2578 from rfl, hc5] using Nat.nth_count hp5
  have hp6 : Nat.Prime 23099 := (isPrime1m_iff 23099 (by omega)).mp (by decide +kernel)
  have hc6 : Nat.count Nat.Prime 23099 = 2579 := count_23099
  have hnth6 : Nat.nth Nat.Prime (2573 + 6) = 23099 := by
    simpa [show 2573 + 6 = 2579 from rfl, hc6] using Nat.nth_count hp6
  have hp7 : Nat.Prime 23117 := (isPrime1m_iff 23117 (by omega)).mp (by decide +kernel)
  have hc7 : Nat.count Nat.Prime 23117 = 2580 := count_23117
  have hnth7 : Nat.nth Nat.Prime (2573 + 7) = 23117 := by
    simpa [show 2573 + 7 = 2580 from rfl, hc7] using Nat.nth_count hp7
  have hp8 : Nat.Prime 23131 := (isPrime1m_iff 23131 (by omega)).mp (by decide +kernel)
  have hc8 : Nat.count Nat.Prime 23131 = 2581 := count_23131
  have hnth8 : Nat.nth Nat.Prime (2573 + 8) = 23131 := by
    simpa [show 2573 + 8 = 2581 from rfl, hc8] using Nat.nth_count hp8
  simp [consecSum, Finset.sum_range_succ, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8]
private lemma factors_10 : (8448 : ℕ).primeFactorsList = [2, 2, 2, 2, 2, 2, 2, 2, 3, 11] := by decide +kernel
private lemma window_10 : consecSum 141 10 = 8448 := by
  have hp0 : Nat.Prime 821 := (isPrime1m_iff 821 (by omega)).mp (by decide +kernel)
  have hc0 : Nat.count Nat.Prime 821 = 141 := count_821
  have hnth0 : Nat.nth Nat.Prime (141 + 0) = 821 := by
    simpa [show 141 + 0 = 141 from rfl, hc0] using Nat.nth_count hp0
  have hp1 : Nat.Prime 823 := (isPrime1m_iff 823 (by omega)).mp (by decide +kernel)
  have hc1 : Nat.count Nat.Prime 823 = 142 := count_823
  have hnth1 : Nat.nth Nat.Prime (141 + 1) = 823 := by
    simpa [show 141 + 1 = 142 from rfl, hc1] using Nat.nth_count hp1
  have hp2 : Nat.Prime 827 := (isPrime1m_iff 827 (by omega)).mp (by decide +kernel)
  have hc2 : Nat.count Nat.Prime 827 = 143 := count_827
  have hnth2 : Nat.nth Nat.Prime (141 + 2) = 827 := by
    simpa [show 141 + 2 = 143 from rfl, hc2] using Nat.nth_count hp2
  have hp3 : Nat.Prime 829 := (isPrime1m_iff 829 (by omega)).mp (by decide +kernel)
  have hc3 : Nat.count Nat.Prime 829 = 144 := count_829
  have hnth3 : Nat.nth Nat.Prime (141 + 3) = 829 := by
    simpa [show 141 + 3 = 144 from rfl, hc3] using Nat.nth_count hp3
  have hp4 : Nat.Prime 839 := (isPrime1m_iff 839 (by omega)).mp (by decide +kernel)
  have hc4 : Nat.count Nat.Prime 839 = 145 := count_839
  have hnth4 : Nat.nth Nat.Prime (141 + 4) = 839 := by
    simpa [show 141 + 4 = 145 from rfl, hc4] using Nat.nth_count hp4
  have hp5 : Nat.Prime 853 := (isPrime1m_iff 853 (by omega)).mp (by decide +kernel)
  have hc5 : Nat.count Nat.Prime 853 = 146 := count_853
  have hnth5 : Nat.nth Nat.Prime (141 + 5) = 853 := by
    simpa [show 141 + 5 = 146 from rfl, hc5] using Nat.nth_count hp5
  have hp6 : Nat.Prime 857 := (isPrime1m_iff 857 (by omega)).mp (by decide +kernel)
  have hc6 : Nat.count Nat.Prime 857 = 147 := count_857
  have hnth6 : Nat.nth Nat.Prime (141 + 6) = 857 := by
    simpa [show 141 + 6 = 147 from rfl, hc6] using Nat.nth_count hp6
  have hp7 : Nat.Prime 859 := (isPrime1m_iff 859 (by omega)).mp (by decide +kernel)
  have hc7 : Nat.count Nat.Prime 859 = 148 := count_859
  have hnth7 : Nat.nth Nat.Prime (141 + 7) = 859 := by
    simpa [show 141 + 7 = 148 from rfl, hc7] using Nat.nth_count hp7
  have hp8 : Nat.Prime 863 := (isPrime1m_iff 863 (by omega)).mp (by decide +kernel)
  have hc8 : Nat.count Nat.Prime 863 = 149 := count_863
  have hnth8 : Nat.nth Nat.Prime (141 + 8) = 863 := by
    simpa [show 141 + 8 = 149 from rfl, hc8] using Nat.nth_count hp8
  have hp9 : Nat.Prime 877 := (isPrime1m_iff 877 (by omega)).mp (by decide +kernel)
  have hc9 : Nat.count Nat.Prime 877 = 150 := count_877
  have hnth9 : Nat.nth Nat.Prime (141 + 9) = 877 := by
    simpa [show 141 + 9 = 150 from rfl, hc9] using Nat.nth_count hp9
  simp [consecSum, Finset.sum_range_succ, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9]
private lemma factors_11 : (4465125 : ℕ).primeFactorsList = [3, 3, 3, 3, 3, 3, 5, 5, 5, 7, 7] := by decide +kernel
private lemma window_11 : consecSum 34292 11 = 4465125 := by
  have hp0 : Nat.Prime 405863 := (isPrime1m_iff 405863 (by omega)).mp (by decide +kernel)
  have hc0 : Nat.count Nat.Prime 405863 = 34292 := count_405863
  have hnth0 : Nat.nth Nat.Prime (34292 + 0) = 405863 := by
    simpa [show 34292 + 0 = 34292 from rfl, hc0] using Nat.nth_count hp0
  have hp1 : Nat.Prime 405869 := (isPrime1m_iff 405869 (by omega)).mp (by decide +kernel)
  have hc1 : Nat.count Nat.Prime 405869 = 34293 := count_405869
  have hnth1 : Nat.nth Nat.Prime (34292 + 1) = 405869 := by
    simpa [show 34292 + 1 = 34293 from rfl, hc1] using Nat.nth_count hp1
  have hp2 : Nat.Prime 405871 := (isPrime1m_iff 405871 (by omega)).mp (by decide +kernel)
  have hc2 : Nat.count Nat.Prime 405871 = 34294 := count_405871
  have hnth2 : Nat.nth Nat.Prime (34292 + 2) = 405871 := by
    simpa [show 34292 + 2 = 34294 from rfl, hc2] using Nat.nth_count hp2
  have hp3 : Nat.Prime 405893 := (isPrime1m_iff 405893 (by omega)).mp (by decide +kernel)
  have hc3 : Nat.count Nat.Prime 405893 = 34295 := count_405893
  have hnth3 : Nat.nth Nat.Prime (34292 + 3) = 405893 := by
    simpa [show 34292 + 3 = 34295 from rfl, hc3] using Nat.nth_count hp3
  have hp4 : Nat.Prime 405901 := (isPrime1m_iff 405901 (by omega)).mp (by decide +kernel)
  have hc4 : Nat.count Nat.Prime 405901 = 34296 := count_405901
  have hnth4 : Nat.nth Nat.Prime (34292 + 4) = 405901 := by
    simpa [show 34292 + 4 = 34296 from rfl, hc4] using Nat.nth_count hp4
  have hp5 : Nat.Prime 405917 := (isPrime1m_iff 405917 (by omega)).mp (by decide +kernel)
  have hc5 : Nat.count Nat.Prime 405917 = 34297 := count_405917
  have hnth5 : Nat.nth Nat.Prime (34292 + 5) = 405917 := by
    simpa [show 34292 + 5 = 34297 from rfl, hc5] using Nat.nth_count hp5
  have hp6 : Nat.Prime 405947 := (isPrime1m_iff 405947 (by omega)).mp (by decide +kernel)
  have hc6 : Nat.count Nat.Prime 405947 = 34298 := count_405947
  have hnth6 : Nat.nth Nat.Prime (34292 + 6) = 405947 := by
    simpa [show 34292 + 6 = 34298 from rfl, hc6] using Nat.nth_count hp6
  have hp7 : Nat.Prime 405949 := (isPrime1m_iff 405949 (by omega)).mp (by decide +kernel)
  have hc7 : Nat.count Nat.Prime 405949 = 34299 := count_405949
  have hnth7 : Nat.nth Nat.Prime (34292 + 7) = 405949 := by
    simpa [show 34292 + 7 = 34299 from rfl, hc7] using Nat.nth_count hp7
  have hp8 : Nat.Prime 405959 := (isPrime1m_iff 405959 (by omega)).mp (by decide +kernel)
  have hc8 : Nat.count Nat.Prime 405959 = 34300 := count_405959
  have hnth8 : Nat.nth Nat.Prime (34292 + 8) = 405959 := by
    simpa [show 34292 + 8 = 34300 from rfl, hc8] using Nat.nth_count hp8
  have hp9 : Nat.Prime 405967 := (isPrime1m_iff 405967 (by omega)).mp (by decide +kernel)
  have hc9 : Nat.count Nat.Prime 405967 = 34301 := count_405967
  have hnth9 : Nat.nth Nat.Prime (34292 + 9) = 405967 := by
    simpa [show 34292 + 9 = 34301 from rfl, hc9] using Nat.nth_count hp9
  have hp10 : Nat.Prime 405989 := (isPrime1m_iff 405989 (by omega)).mp (by decide +kernel)
  have hc10 : Nat.count Nat.Prime 405989 = 34302 := count_405989
  have hnth10 : Nat.nth Nat.Prime (34292 + 10) = 405989 := by
    simpa [show 34292 + 10 = 34302 from rfl, hc10] using Nat.nth_count hp10
  simp [consecSum, Finset.sum_range_succ, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10]
private lemma factors_12 : (108864 : ℕ).primeFactorsList = [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 7] := by decide +kernel
private lemma window_12 : consecSum 1120 12 = 108864 := by
  have hp0 : Nat.Prime 9013 := (isPrime1m_iff 9013 (by omega)).mp (by decide +kernel)
  have hc0 : Nat.count Nat.Prime 9013 = 1120 := count_9013
  have hnth0 : Nat.nth Nat.Prime (1120 + 0) = 9013 := by
    simpa [show 1120 + 0 = 1120 from rfl, hc0] using Nat.nth_count hp0
  have hp1 : Nat.Prime 9029 := (isPrime1m_iff 9029 (by omega)).mp (by decide +kernel)
  have hc1 : Nat.count Nat.Prime 9029 = 1121 := count_9029
  have hnth1 : Nat.nth Nat.Prime (1120 + 1) = 9029 := by
    simpa [show 1120 + 1 = 1121 from rfl, hc1] using Nat.nth_count hp1
  have hp2 : Nat.Prime 9041 := (isPrime1m_iff 9041 (by omega)).mp (by decide +kernel)
  have hc2 : Nat.count Nat.Prime 9041 = 1122 := count_9041
  have hnth2 : Nat.nth Nat.Prime (1120 + 2) = 9041 := by
    simpa [show 1120 + 2 = 1122 from rfl, hc2] using Nat.nth_count hp2
  have hp3 : Nat.Prime 9043 := (isPrime1m_iff 9043 (by omega)).mp (by decide +kernel)
  have hc3 : Nat.count Nat.Prime 9043 = 1123 := count_9043
  have hnth3 : Nat.nth Nat.Prime (1120 + 3) = 9043 := by
    simpa [show 1120 + 3 = 1123 from rfl, hc3] using Nat.nth_count hp3
  have hp4 : Nat.Prime 9049 := (isPrime1m_iff 9049 (by omega)).mp (by decide +kernel)
  have hc4 : Nat.count Nat.Prime 9049 = 1124 := count_9049
  have hnth4 : Nat.nth Nat.Prime (1120 + 4) = 9049 := by
    simpa [show 1120 + 4 = 1124 from rfl, hc4] using Nat.nth_count hp4
  have hp5 : Nat.Prime 9059 := (isPrime1m_iff 9059 (by omega)).mp (by decide +kernel)
  have hc5 : Nat.count Nat.Prime 9059 = 1125 := count_9059
  have hnth5 : Nat.nth Nat.Prime (1120 + 5) = 9059 := by
    simpa [show 1120 + 5 = 1125 from rfl, hc5] using Nat.nth_count hp5
  have hp6 : Nat.Prime 9067 := (isPrime1m_iff 9067 (by omega)).mp (by decide +kernel)
  have hc6 : Nat.count Nat.Prime 9067 = 1126 := count_9067
  have hnth6 : Nat.nth Nat.Prime (1120 + 6) = 9067 := by
    simpa [show 1120 + 6 = 1126 from rfl, hc6] using Nat.nth_count hp6
  have hp7 : Nat.Prime 9091 := (isPrime1m_iff 9091 (by omega)).mp (by decide +kernel)
  have hc7 : Nat.count Nat.Prime 9091 = 1127 := count_9091
  have hnth7 : Nat.nth Nat.Prime (1120 + 7) = 9091 := by
    simpa [show 1120 + 7 = 1127 from rfl, hc7] using Nat.nth_count hp7
  have hp8 : Nat.Prime 9103 := (isPrime1m_iff 9103 (by omega)).mp (by decide +kernel)
  have hc8 : Nat.count Nat.Prime 9103 = 1128 := count_9103
  have hnth8 : Nat.nth Nat.Prime (1120 + 8) = 9103 := by
    simpa [show 1120 + 8 = 1128 from rfl, hc8] using Nat.nth_count hp8
  have hp9 : Nat.Prime 9109 := (isPrime1m_iff 9109 (by omega)).mp (by decide +kernel)
  have hc9 : Nat.count Nat.Prime 9109 = 1129 := count_9109
  have hnth9 : Nat.nth Nat.Prime (1120 + 9) = 9109 := by
    simpa [show 1120 + 9 = 1129 from rfl, hc9] using Nat.nth_count hp9
  have hp10 : Nat.Prime 9127 := (isPrime1m_iff 9127 (by omega)).mp (by decide +kernel)
  have hc10 : Nat.count Nat.Prime 9127 = 1130 := count_9127
  have hnth10 : Nat.nth Nat.Prime (1120 + 10) = 9127 := by
    simpa [show 1120 + 10 = 1130 from rfl, hc10] using Nat.nth_count hp10
  have hp11 : Nat.Prime 9133 := (isPrime1m_iff 9133 (by omega)).mp (by decide +kernel)
  have hc11 : Nat.count Nat.Prime 9133 = 1131 := count_9133
  have hnth11 : Nat.nth Nat.Prime (1120 + 11) = 9133 := by
    simpa [show 1120 + 11 = 1131 from rfl, hc11] using Nat.nth_count hp11
  simp [consecSum, Finset.sum_range_succ, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11]
private lemma factors_13 : (13640319 : ℕ).primeFactorsList = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 11] := by decide +kernel
private lemma window_13 : consecSum 82072 13 = 13640319 := by
  have hp0 : Nat.Prime 1049173 := (isPrime1m_iff 1049173 (by omega)).mp (by decide +kernel)
  have hc0 : Nat.count Nat.Prime 1049173 = 82072 := count_1049173
  have hnth0 : Nat.nth Nat.Prime (82072 + 0) = 1049173 := by
    simpa [show 82072 + 0 = 82072 from rfl, hc0] using Nat.nth_count hp0
  have hp1 : Nat.Prime 1049177 := (isPrime1m_iff 1049177 (by omega)).mp (by decide +kernel)
  have hc1 : Nat.count Nat.Prime 1049177 = 82073 := count_1049177
  have hnth1 : Nat.nth Nat.Prime (82072 + 1) = 1049177 := by
    simpa [show 82072 + 1 = 82073 from rfl, hc1] using Nat.nth_count hp1
  have hp2 : Nat.Prime 1049183 := (isPrime1m_iff 1049183 (by omega)).mp (by decide +kernel)
  have hc2 : Nat.count Nat.Prime 1049183 = 82074 := count_1049183
  have hnth2 : Nat.nth Nat.Prime (82072 + 2) = 1049183 := by
    simpa [show 82072 + 2 = 82074 from rfl, hc2] using Nat.nth_count hp2
  have hp3 : Nat.Prime 1049201 := (isPrime1m_iff 1049201 (by omega)).mp (by decide +kernel)
  have hc3 : Nat.count Nat.Prime 1049201 = 82075 := count_1049201
  have hnth3 : Nat.nth Nat.Prime (82072 + 3) = 1049201 := by
    simpa [show 82072 + 3 = 82075 from rfl, hc3] using Nat.nth_count hp3
  have hp4 : Nat.Prime 1049219 := (isPrime1m_iff 1049219 (by omega)).mp (by decide +kernel)
  have hc4 : Nat.count Nat.Prime 1049219 = 82076 := count_1049219
  have hnth4 : Nat.nth Nat.Prime (82072 + 4) = 1049219 := by
    simpa [show 82072 + 4 = 82076 from rfl, hc4] using Nat.nth_count hp4
  have hp5 : Nat.Prime 1049227 := (isPrime1m_iff 1049227 (by omega)).mp (by decide +kernel)
  have hc5 : Nat.count Nat.Prime 1049227 = 82077 := count_1049227
  have hnth5 : Nat.nth Nat.Prime (82072 + 5) = 1049227 := by
    simpa [show 82072 + 5 = 82077 from rfl, hc5] using Nat.nth_count hp5
  have hp6 : Nat.Prime 1049239 := (isPrime1m_iff 1049239 (by omega)).mp (by decide +kernel)
  have hc6 : Nat.count Nat.Prime 1049239 = 82078 := count_1049239
  have hnth6 : Nat.nth Nat.Prime (82072 + 6) = 1049239 := by
    simpa [show 82072 + 6 = 82078 from rfl, hc6] using Nat.nth_count hp6
  have hp7 : Nat.Prime 1049263 := (isPrime1m_iff 1049263 (by omega)).mp (by decide +kernel)
  have hc7 : Nat.count Nat.Prime 1049263 = 82079 := count_1049263
  have hnth7 : Nat.nth Nat.Prime (82072 + 7) = 1049263 := by
    simpa [show 82072 + 7 = 82079 from rfl, hc7] using Nat.nth_count hp7
  have hp8 : Nat.Prime 1049281 := (isPrime1m_iff 1049281 (by omega)).mp (by decide +kernel)
  have hc8 : Nat.count Nat.Prime 1049281 = 82080 := count_1049281
  have hnth8 : Nat.nth Nat.Prime (82072 + 8) = 1049281 := by
    simpa [show 82072 + 8 = 82080 from rfl, hc8] using Nat.nth_count hp8
  have hp9 : Nat.Prime 1049297 := (isPrime1m_iff 1049297 (by omega)).mp (by decide +kernel)
  have hc9 : Nat.count Nat.Prime 1049297 = 82081 := count_1049297
  have hnth9 : Nat.nth Nat.Prime (82072 + 9) = 1049297 := by
    simpa [show 82072 + 9 = 82081 from rfl, hc9] using Nat.nth_count hp9
  have hp10 : Nat.Prime 1049333 := (isPrime1m_iff 1049333 (by omega)).mp (by decide +kernel)
  have hc10 : Nat.count Nat.Prime 1049333 = 82082 := count_1049333
  have hnth10 : Nat.nth Nat.Prime (82072 + 10) = 1049333 := by
    simpa [show 82072 + 10 = 82082 from rfl, hc10] using Nat.nth_count hp10
  have hp11 : Nat.Prime 1049339 := (isPrime1m_iff 1049339 (by omega)).mp (by decide +kernel)
  have hc11 : Nat.count Nat.Prime 1049339 = 82083 := count_1049339
  have hnth11 : Nat.nth Nat.Prime (82072 + 11) = 1049339 := by
    simpa [show 82072 + 11 = 82083 from rfl, hc11] using Nat.nth_count hp11
  have hp12 : Nat.Prime 1049387 := (isPrime1m_iff 1049387 (by omega)).mp (by decide +kernel)
  have hc12 : Nat.count Nat.Prime 1049387 = 82084 := count_1049387
  have hnth12 : Nat.nth Nat.Prime (82072 + 12) = 1049387 := by
    simpa [show 82072 + 12 = 82084 from rfl, hc12] using Nat.nth_count hp12
  simp [consecSum, Finset.sum_range_succ, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12]
private lemma factors_14 : (1022976 : ℕ).primeFactorsList = [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 37] := by decide +kernel
private lemma window_14 : consecSum 7218 14 = 1022976 := by
  have hp0 : Nat.Prime 73009 := (isPrime1m_iff 73009 (by omega)).mp (by decide +kernel)
  have hc0 : Nat.count Nat.Prime 73009 = 7218 := count_73009
  have hnth0 : Nat.nth Nat.Prime (7218 + 0) = 73009 := by
    simpa [show 7218 + 0 = 7218 from rfl, hc0] using Nat.nth_count hp0
  have hp1 : Nat.Prime 73013 := (isPrime1m_iff 73013 (by omega)).mp (by decide +kernel)
  have hc1 : Nat.count Nat.Prime 73013 = 7219 := count_73013
  have hnth1 : Nat.nth Nat.Prime (7218 + 1) = 73013 := by
    simpa [show 7218 + 1 = 7219 from rfl, hc1] using Nat.nth_count hp1
  have hp2 : Nat.Prime 73019 := (isPrime1m_iff 73019 (by omega)).mp (by decide +kernel)
  have hc2 : Nat.count Nat.Prime 73019 = 7220 := count_73019
  have hnth2 : Nat.nth Nat.Prime (7218 + 2) = 73019 := by
    simpa [show 7218 + 2 = 7220 from rfl, hc2] using Nat.nth_count hp2
  have hp3 : Nat.Prime 73037 := (isPrime1m_iff 73037 (by omega)).mp (by decide +kernel)
  have hc3 : Nat.count Nat.Prime 73037 = 7221 := count_73037
  have hnth3 : Nat.nth Nat.Prime (7218 + 3) = 73037 := by
    simpa [show 7218 + 3 = 7221 from rfl, hc3] using Nat.nth_count hp3
  have hp4 : Nat.Prime 73039 := (isPrime1m_iff 73039 (by omega)).mp (by decide +kernel)
  have hc4 : Nat.count Nat.Prime 73039 = 7222 := count_73039
  have hnth4 : Nat.nth Nat.Prime (7218 + 4) = 73039 := by
    simpa [show 7218 + 4 = 7222 from rfl, hc4] using Nat.nth_count hp4
  have hp5 : Nat.Prime 73043 := (isPrime1m_iff 73043 (by omega)).mp (by decide +kernel)
  have hc5 : Nat.count Nat.Prime 73043 = 7223 := count_73043
  have hnth5 : Nat.nth Nat.Prime (7218 + 5) = 73043 := by
    simpa [show 7218 + 5 = 7223 from rfl, hc5] using Nat.nth_count hp5
  have hp6 : Nat.Prime 73061 := (isPrime1m_iff 73061 (by omega)).mp (by decide +kernel)
  have hc6 : Nat.count Nat.Prime 73061 = 7224 := count_73061
  have hnth6 : Nat.nth Nat.Prime (7218 + 6) = 73061 := by
    simpa [show 7218 + 6 = 7224 from rfl, hc6] using Nat.nth_count hp6
  have hp7 : Nat.Prime 73063 := (isPrime1m_iff 73063 (by omega)).mp (by decide +kernel)
  have hc7 : Nat.count Nat.Prime 73063 = 7225 := count_73063
  have hnth7 : Nat.nth Nat.Prime (7218 + 7) = 73063 := by
    simpa [show 7218 + 7 = 7225 from rfl, hc7] using Nat.nth_count hp7
  have hp8 : Nat.Prime 73079 := (isPrime1m_iff 73079 (by omega)).mp (by decide +kernel)
  have hc8 : Nat.count Nat.Prime 73079 = 7226 := count_73079
  have hnth8 : Nat.nth Nat.Prime (7218 + 8) = 73079 := by
    simpa [show 7218 + 8 = 7226 from rfl, hc8] using Nat.nth_count hp8
  have hp9 : Nat.Prime 73091 := (isPrime1m_iff 73091 (by omega)).mp (by decide +kernel)
  have hc9 : Nat.count Nat.Prime 73091 = 7227 := count_73091
  have hnth9 : Nat.nth Nat.Prime (7218 + 9) = 73091 := by
    simpa [show 7218 + 9 = 7227 from rfl, hc9] using Nat.nth_count hp9
  have hp10 : Nat.Prime 73121 := (isPrime1m_iff 73121 (by omega)).mp (by decide +kernel)
  have hc10 : Nat.count Nat.Prime 73121 = 7228 := count_73121
  have hnth10 : Nat.nth Nat.Prime (7218 + 10) = 73121 := by
    simpa [show 7218 + 10 = 7228 from rfl, hc10] using Nat.nth_count hp10
  have hp11 : Nat.Prime 73127 := (isPrime1m_iff 73127 (by omega)).mp (by decide +kernel)
  have hc11 : Nat.count Nat.Prime 73127 = 7229 := count_73127
  have hnth11 : Nat.nth Nat.Prime (7218 + 11) = 73127 := by
    simpa [show 7218 + 11 = 7229 from rfl, hc11] using Nat.nth_count hp11
  have hp12 : Nat.Prime 73133 := (isPrime1m_iff 73133 (by omega)).mp (by decide +kernel)
  have hc12 : Nat.count Nat.Prime 73133 = 7230 := count_73133
  have hnth12 : Nat.nth Nat.Prime (7218 + 12) = 73133 := by
    simpa [show 7218 + 12 = 7230 from rfl, hc12] using Nat.nth_count hp12
  have hp13 : Nat.Prime 73141 := (isPrime1m_iff 73141 (by omega)).mp (by decide +kernel)
  have hc13 : Nat.count Nat.Prime 73141 = 7231 := count_73141
  have hnth13 : Nat.nth Nat.Prime (7218 + 13) = 73141 := by
    simpa [show 7218 + 13 = 7231 from rfl, hc13] using Nat.nth_count hp13
  simp [consecSum, Finset.sum_range_succ, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13]

end OMA.P_oeis_a339185_R1_H1

open OMA.P_oeis_a339185_R1_H1

theorem OMA.solution : OMA.R_oeis_a339185_R1.H1 := by
  intro n hn2 hn14
  interval_cases n
  · exact ⟨32, by have h := window_3; have hf := factors_3; simp [h, hf]⟩
  · exact ⟨2, by have h := window_4; have hf := factors_4; simp [h, hf]⟩
  · exact ⟨12, by have h := window_5; have hf := factors_5; simp [h, hf]⟩
  · exact ⟨28, by have h := window_6; have hf := factors_6; simp [h, hf]⟩
  · exact ⟨582, by have h := window_7; have hf := factors_7; simp [h, hf]⟩
  · exact ⟨103, by have h := window_8; have hf := factors_8; simp [h, hf]⟩
  · exact ⟨2573, by have h := window_9; have hf := factors_9; simp [h, hf]⟩
  · exact ⟨141, by have h := window_10; have hf := factors_10; simp [h, hf]⟩
  · exact ⟨34292, by have h := window_11; have hf := factors_11; simp [h, hf]⟩
  · exact ⟨1120, by have h := window_12; have hf := factors_12; simp [h, hf]⟩
  · exact ⟨82072, by have h := window_13; have hf := factors_13; simp [h, hf]⟩
  · exact ⟨7218, by have h := window_14; have hf := factors_14; simp [h, hf]⟩
