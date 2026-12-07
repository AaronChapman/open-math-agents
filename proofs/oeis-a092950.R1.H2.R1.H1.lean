import OMAReductions.R_oeis_a092950_R1_H2_R1

-- Step oeis-a092950.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a092950.R1.H2.R1
-- Credit: @AaronChapman (wrap of reduction `H1_holds`; finite slab certificates in the merged reduction)

/-!
The reduction file itself proves this hypothesis as `H1_holds`
(finite slab `300 < n ≤ 450`).
-/

theorem OMA.solution : OMA.R_oeis_a092950_R1_H2_R1.H1 :=
  OMA.R_oeis_a092950_R1_H2_R1.H1_holds
