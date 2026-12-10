import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a083382.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: an explicit witness table, checked in the kernel.
-- Credit: @AaronChapman

namespace OMA.W2_oeis_a083382_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

/-- Trial division by the odd numbers `d, d + 2, ...` while `d * d ≤ x`, with fuel `f`. -/
def tdiv : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && tdiv f x (d + 2))

theorem tdiv_sound : ∀ f x d, d % 2 = 1 → tdiv f x d = true →
    ∀ m, d ≤ m → m % 2 = 1 → m * m ≤ x → x % m ≠ 0 := by
  intro f
  induction f with
  | zero => intro x d _ h; simp [tdiv] at h
  | succ f ih =>
    intro x d hd h m hm hmo hmx
    simp only [tdiv, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) (by omega) h2 m (by omega) hmo hmx

/-- A Boolean primality test with fuel `f`, sound for `Nat.Prime`. -/
def isPr (f x : ℕ) : Bool := Nat.beq x 2 || (Nat.blt 2 x && Nat.beq (x % 2) 1 && tdiv f x 3)

theorem isPr_sound (f x : ℕ) (h : isPr f x = true) : x.Prime := by
  simp only [isPr, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with rfl | ⟨⟨h1, h2⟩, h3⟩
  · exact Nat.prime_two
  · by_contra hp
    have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
    have hd := Nat.minFac_dvd x
    have hodd : x.minFac % 2 = 1 := by
      rcases h4.eq_two_or_odd with h5 | h5
      · rw [h5] at hd; omega
      · exact h5
    rcases Nat.eq_or_lt_of_le h4.two_le with h5 | h5
    · omega
    · exact tdiv_sound _ _ _ (by norm_num) h3 _ (by omega) hodd (by nlinarith)
        (Nat.mod_eq_zero_of_dvd hd)

/-- Check `Q n e` for `c` consecutive `n`, reading each witness `e` as a base-`B` digit of `N`. -/
def chk (B : ℕ) (Q : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, N, n => Q n (N % B) && chk B Q c (N / B) (n + 1)

theorem chk_spec (B : ℕ) (Q : ℕ → ℕ → Bool) : ∀ c N n, chk B Q c N n = true →
    ∀ i < c, ∃ e, Q (n + i) e = true := by
  intro c
  induction c with
  | zero => intro _ _ _ i hi; omega
  | succ c ih =>
    intro N n h i hi
    simp only [chk, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact ⟨_, h.1⟩
    · rw [show n + (i + 1) = n + 1 + i by omega]; exact ih _ _ h.2 i (by omega)

def Q (m e : ℕ) : Bool := isPr 253 (m * m + e) && Nat.blt 0 e && Nat.blt e m

set_option maxRecDepth 100000 in
theorem hchk0 : chk 64 Q 291 449556248524196223458903914078190433640837572902891581557285727105543745057917659628213136072998673533822561983611753189641081038441865423590465561205537670727283394405260255382169466730651799779657303237963354674364977239517532941363114458408504464508654086857633585359604908205044801061797792231928059076212745040852564671132847952837723095290525937730827472788577545417420081386403270633393149533275602331763108977627673062545958070367105626682942261903032857628572008018105799183693553427788860949713024056063222316307073 210 = true := by
  decide +kernel

theorem band0 (m : ℕ) (h1 : 209 < m) (h2 : m ≤ 500) : ∃ e, Q m e = true := by
  obtain ⟨e, he⟩ := chk_spec _ _ _ _ _ hchk0 (m - 210) (by omega)
  exact ⟨e, by rwa [show 210 + (m - 210) = m by omega] at he⟩

end OMA.W2_oeis_a083382_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.W2_oeis_a083382_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m h1 h2
  obtain ⟨e, he⟩ : ∃ e, Q m e = true := by
    exact band0 m (by omega) h2
  simp only [Q, Bool.and_eq_true, Nat.blt_eq] at he
  have hmm : m * (m + 1) = m * m + m := by ring
  exact ⟨m * m + e, isPr_sound _ _ he.1.1, by omega, by omega⟩
