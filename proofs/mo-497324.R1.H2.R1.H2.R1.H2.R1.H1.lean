import OMAReductions.R_mo_497324_R1_H2_R1_H2_R1_H2_R1

/- MO 497324. The second prime in Sofia Lacerda's OEIS A344202 works
throughout this interval. The preceding interval used 683 (PR 421272).
The exponent certificate uses the arithmetic of PR 422789 and the
natural-number cast argument of kumagi in mo-497324.R1.H1.R1. -/

private lemma moOrder (a n : ℕ) (ha : 0 < a) (h : 599479 ∣ a^n - 1) :
    orderOf (a : ZMod 599479) ∣ n := by
  rw [← Nat.modEq_iff_dvd' (show 1 ≤ a^n by exact Nat.one_le_pow n a ha),
      Nat.ModEq.comm, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one] at h
  exact orderOf_dvd_of_pow_eq_one h

theorem OMA.solution : OMA.R_mo_497324_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N _ hi _
  refine ⟨599479, by omega, by norm_num, by decide, by decide, by decide,
    Or.inl ⟨(131072 : ZMod 599479), by decide +kernel⟩, ?_⟩
  exact Nat.Coprime.of_dvd (moOrder 2 33 (by decide) (by decide +kernel))
    (moOrder 3 18166 (by decide) (by decide +kernel)) (by decide)
