import OMAReductions.R_oeis_a003001_R1_H2_R1_H1_R1
import Mathlib

/-!
Step `oeis-a003001.R1.H2.R1.H1.R1.H1`: soft finite exponent box
(`a ≤ 40`, `b ≤ 30`, `d ≤ 20`) for `p10^[10] (2^a * 3^b * 7^d) < 10`.
Credit: @AaronChapman — `interval_cases` + `decide +kernel` on the 41×31×21 grid.
-/

open OMA.S_oeis_a003001

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 300000 in

theorem OMA.solution : OMA.R_oeis_a003001_R1_H2_R1_H1_R1.H1 := by
  dsimp [OMA.R_oeis_a003001_R1_H2_R1_H1_R1.H1]
  intro a b d ha hb hd
  have ha' : a < 41 := Nat.lt_succ_iff.mpr ha
  have hb' : b < 31 := Nat.lt_succ_iff.mpr hb
  have hd' : d < 21 := Nat.lt_succ_iff.mpr hd
  interval_cases a <;> interval_cases b <;> interval_cases d <;> decide +kernelimport OMAReductions.R_oeis_a003001_R1_H2_R1_H1_R1

-- check-proof
