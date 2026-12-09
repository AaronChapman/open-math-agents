import OMAReductions.R_oeis_a306225_R1_H2_R1
import Mathlib

/-!
Step `oeis-a306225.R1.H2.R1.H1`: finite band witness inlined from reduction split.
Credit: @AaronChapman — not H1_holds re-export.
-/

namespace OMA.Oeis306225Witness

open OMA.S_oeis_a306225

theorem exists_301 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (301 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (0 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_302 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (302 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-9 : ℤ), (11 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_303 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (303 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-1 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_304 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (304 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (9 : ℤ), (-11 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_305 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (305 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (9 : ℤ), (-11 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_306 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (306 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (2 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_307 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (307 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (2 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_308 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (308 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-2 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_309 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (309 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (4 : ℤ), (14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_310 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (310 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-8 : ℤ), (12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_311 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (311 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (6 : ℤ), (-13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_312 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (312 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (6 : ℤ), (-13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_313 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (313 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-9 : ℤ), (-11 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_314 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (314 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (8 : ℤ), (-12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_315 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (315 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (8 : ℤ), (-12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_316 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (316 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-3 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_317 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (317 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (7 : ℤ), (13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_318 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (318 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (7 : ℤ), (13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_319 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (319 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨1, 1, (7 : ℤ), (13 : ℤ), Or.inr rfl, by norm_num, by decide, by decide⟩
theorem exists_320 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (320 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 2, (1 : ℤ), (14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_321 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (321 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (10 : ℤ), (11 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_322 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (322 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-8 : ℤ), (-12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_323 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (323 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (4 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_324 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (324 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-7 : ℤ), (13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_325 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (325 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (-7 : ℤ), (13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_326 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (326 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨1, 1, (-7 : ℤ), (13 : ℤ), Or.inr rfl, by norm_num, by decide, by decide⟩
theorem exists_327 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (327 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (9 : ℤ), (12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_328 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (328 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (9 : ℤ), (12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_329 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (329 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨1, 1, (9 : ℤ), (12 : ℤ), Or.inr rfl, by norm_num, by decide, by decide⟩
theorem exists_330 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (330 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (7 : ℤ), (-13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_331 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (331 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-10 : ℤ), (11 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_332 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (332 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (10 : ℤ), (-11 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_333 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (333 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (10 : ℤ), (-11 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_334 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (334 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨1, 1, (10 : ℤ), (-11 : ℤ), Or.inr rfl, by norm_num, by decide, by decide⟩
theorem exists_335 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (335 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (2 : ℤ), (15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_336 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (336 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-9 : ℤ), (12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_337 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (337 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-7 : ℤ), (-13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_338 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (338 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (6 : ℤ), (14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_339 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (339 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (9 : ℤ), (-12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_340 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (340 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (9 : ℤ), (-12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_341 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (341 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-5 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_342 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (342 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-10 : ℤ), (-11 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_343 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (343 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (-10 : ℤ), (-11 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_344 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (344 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-6 : ℤ), (14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_345 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (345 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-3 : ℤ), (15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_346 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (346 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (1 : ℤ), (-15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_347 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (347 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-8 : ℤ), (13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_348 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (348 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-9 : ℤ), (-12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_349 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (349 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (-9 : ℤ), (-12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_350 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (350 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (2 : ℤ), (-15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_351 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (351 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (2 : ℤ), (-15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_352 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (352 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (8 : ℤ), (-13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_353 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (353 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (8 : ℤ), (-13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_354 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (354 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨1, 1, (8 : ℤ), (-13 : ℤ), Or.inr rfl, by norm_num, by decide, by decide⟩
theorem exists_355 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (355 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (10 : ℤ), (12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_356 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (356 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-4 : ℤ), (15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_357 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (357 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (7 : ℤ), (14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_358 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (358 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-6 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_359 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (359 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (-6 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_360 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (360 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-8 : ℤ), (-13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_361 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (361 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (-8 : ℤ), (-13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_362 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (362 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨1, 1, (-8 : ℤ), (-13 : ℤ), Or.inr rfl, by norm_num, by decide, by decide⟩
theorem exists_363 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (363 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (11 : ℤ), (-11 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_364 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (364 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (9 : ℤ), (13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_365 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (365 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-10 : ℤ), (12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_366 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (366 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (-10 : ℤ), (12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_367 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (367 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (10 : ℤ), (-12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_368 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (368 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (10 : ℤ), (-12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_369 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (369 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨1, 1, (10 : ℤ), (-12 : ℤ), Or.inr rfl, by norm_num, by decide, by decide⟩
theorem exists_370 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (370 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-5 : ℤ), (15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_371 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (371 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (7 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_372 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (372 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (7 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_373 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (373 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-9 : ℤ), (13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_374 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (374 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (-9 : ℤ), (13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_375 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (375 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨1, 1, (-9 : ℤ), (13 : ℤ), Or.inr rfl, by norm_num, by decide, by decide⟩
theorem exists_376 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (376 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (0 : ℤ), (16 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_377 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (377 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-10 : ℤ), (-12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_378 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (378 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-7 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_379 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (379 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (8 : ℤ), (14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_380 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (380 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (5 : ℤ), (-15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_381 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (381 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (6 : ℤ), (15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_382 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (382 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (6 : ℤ), (15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_383 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (383 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-2 : ℤ), (16 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_384 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (384 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (-2 : ℤ), (16 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_385 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (385 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-5 : ℤ), (-15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_386 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (386 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (11 : ℤ), (12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_387 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (387 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-8 : ℤ), (14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_388 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (388 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (3 : ℤ), (16 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_389 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (389 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (3 : ℤ), (16 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_390 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (390 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨1, 1, (3 : ℤ), (16 : ℤ), Or.inr rfl, by norm_num, by decide, by decide⟩
theorem exists_391 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (391 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-3 : ℤ), (16 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_392 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (392 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (10 : ℤ), (13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_393 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (393 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (8 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_394 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (394 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-1 : ℤ), (-16 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_395 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (395 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (-1 : ℤ), (-16 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_396 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (396 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (6 : ℤ), (-15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_397 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (397 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-11 : ℤ), (12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_398 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (398 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (11 : ℤ), (-12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_399 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (399 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-2 : ℤ), (-16 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_400 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (400 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (7 : ℤ), (15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_401 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (401 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-8 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_402 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (402 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-10 : ℤ), (13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_403 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (403 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (-10 : ℤ), (13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_404 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (404 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (9 : ℤ), (14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_405 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (405 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (10 : ℤ), (-13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_406 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (406 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (10 : ℤ), (-13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_407 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (407 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-7 : ℤ), (15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_408 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (408 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (-7 : ℤ), (15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_409 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (409 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-11 : ℤ), (-12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_410 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (410 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (-11 : ℤ), (-12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_411 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (411 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (5 : ℤ), (16 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_412 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (412 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (5 : ℤ), (16 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_413 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (413 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-9 : ℤ), (14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_414 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (414 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (4 : ℤ), (-16 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_415 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (415 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-10 : ℤ), (-13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_416 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (416 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-5 : ℤ), (16 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_417 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (417 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (-5 : ℤ), (16 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_418 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (418 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (9 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_419 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (419 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (9 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_420 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (420 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨1, 1, (9 : ℤ), (-14 : ℤ), Or.inr rfl, by norm_num, by decide, by decide⟩
theorem exists_421 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (421 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨1, 2, (3 : ℤ), (16 : ℤ), Or.inr rfl, by norm_num, by decide, by decide⟩
theorem exists_422 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (422 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (8 : ℤ), (15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_423 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (423 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (11 : ℤ), (13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_424 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (424 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (11 : ℤ), (13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_425 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (425 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (0 : ℤ), (17 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_426 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (426 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (1 : ℤ), (17 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_427 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (427 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-9 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_428 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (428 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (-9 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_429 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (429 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨1, 1, (-9 : ℤ), (-14 : ℤ), Or.inr rfl, by norm_num, by decide, by decide⟩
theorem exists_430 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (430 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-8 : ℤ), (15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_431 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (431 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (-8 : ℤ), (15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_432 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (432 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (12 : ℤ), (-12 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_433 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (433 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-6 : ℤ), (16 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_434 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (434 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-11 : ℤ), (13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_435 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (435 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (-11 : ℤ), (13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_436 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (436 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (11 : ℤ), (-13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_437 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (437 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (8 : ℤ), (-15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_438 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (438 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (8 : ℤ), (-15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_439 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (439 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨1, 1, (8 : ℤ), (-15 : ℤ), Or.inr rfl, by norm_num, by decide, by decide⟩
theorem exists_440 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (440 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-3 : ℤ), (17 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_441 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (441 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (-3 : ℤ), (17 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_442 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (442 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-10 : ℤ), (14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_443 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (443 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (6 : ℤ), (-16 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_444 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (444 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-1 : ℤ), (-17 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_445 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (445 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-8 : ℤ), (-15 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_446 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (446 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (10 : ℤ), (-14 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_447 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (447 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-11 : ℤ), (-13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_448 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (448 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (-11 : ℤ), (-13 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_449 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (449 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 0, (-6 : ℤ), (-16 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩
theorem exists_450 :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
      (450 : ℤ) = w + x ^ 5 + pen y + pen z :=
  ⟨0, 1, (-6 : ℤ), (-16 : ℤ), Or.inl rfl, by norm_num, by decide, by decide⟩

theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧ (n : ℤ) = w + x ^ 5 + pen y + pen z := by
  interval_cases n
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧ (n : ℤ) = w + x ^ 5 + pen y + pen z := by
  interval_cases n
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧ (n : ℤ) = w + x ^ 5 + pen y + pen z := by
  interval_cases n
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact exists_360
theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧ (n : ℤ) = w + x ^ 5 + pen y + pen z := by
  interval_cases n
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
  · exact exists_376
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380
theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧ (n : ℤ) = w + x ^ 5 + pen y + pen z := by
  interval_cases n
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact exists_384
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
  · exact exists_390
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact exists_400
theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧ (n : ℤ) = w + x ^ 5 + pen y + pen z := by
  interval_cases n
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact exists_408
  · exact exists_409
  · exact exists_410
  · exact exists_411
  · exact exists_412
  · exact exists_413
  · exact exists_414
  · exact exists_415
  · exact exists_416
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧ (n : ℤ) = w + x ^ 5 + pen y + pen z := by
  interval_cases n
  · exact exists_421
  · exact exists_422
  · exact exists_423
  · exact exists_424
  · exact exists_425
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
  · exact exists_430
  · exact exists_431
  · exact exists_432
  · exact exists_433
  · exact exists_434
  · exact exists_435
  · exact exists_436
  · exact exists_437
  · exact exists_438
  · exact exists_439
  · exact exists_440
theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧ (n : ℤ) = w + x ^ 5 + pen y + pen z := by
  interval_cases n
  · exact exists_441
  · exact exists_442
  · exact exists_443
  · exact exists_444
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact exists_448
  · exact exists_449
  · exact exists_450

theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) :
    ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧ (n : ℤ) = w + x ^ 5 + pen y + pen z := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321)
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341)
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361)
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381)
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401)
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421)
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441)
  exact exists_block_441_450 n hcut441 hhi

end OMA.Oeis306225Witness

theorem OMA.solution : OMA.R_oeis_a306225_R1_H2_R1.H1 := by
  intro n hn hN _h0
  exact OMA.Oeis306225Witness.exists_of_range n hn hN
