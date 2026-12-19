import OMAReductions.R_oeis_a000166_R1_H3_R4

/-- Cancel the common sign in the signed period and invert the remaining sign. -/
theorem OMA.solution : OMA.R_oeis_a000166_R1_H3_R4.H1 := by
  intro n a k e s q t hs hq ht hd hn
  have := Fact.mk hq
  have h := (ZMod.intCast_eq_intCast_iff _ _ q).mpr
    ((A000166.signed_mod_period (n-s) s).of_dvd (Int.natCast_dvd_natCast.mpr hd))
  nth_rw 2 [show s + (n-s) = n by omega] at h
  rw [e] at h
  push_cast at h ⊢
  rw [pow_add, mul_assoc] at h
  have H := (eq_inv_mul_iff_mul_eq₀ (by simp)).mpr (mul_left_cancel₀ (by simp) h)
  rw [← inv_pow, inv_neg, inv_one] at H
  rw [← H, ← pow_mul, ht]
  apply ZMod.pow_card_sub_one_eq_one
  have hk := left_ne_zero_of_mul (ht.trans_ne (Nat.sub_pos_of_lt hq.one_lt).ne')
  rw [← pow_ne_zero_iff hk, H]
  exact mul_ne_zero (by simp) (mt (ZMod.natCast_eq_zero_iff _ _).mp hn)
