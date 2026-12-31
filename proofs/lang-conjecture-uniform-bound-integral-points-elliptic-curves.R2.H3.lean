import OMAReductions.R_lang_conjecture_uniform_bound_integral_points_elliptic_curves_R2
import Mathlib

-- Target step: lang-conjecture-uniform-bound-integral-points-elliptic-curves.R2.H3 (OMA.R_lang_conjecture_uniform_bound_integral_points_elliptic_curves_R2.H3)
theorem OMA.solution : OMA.R_lang_conjecture_uniform_bound_integral_points_elliptic_curves_R2.H3 := by
  unfold OMA.R_lang_conjecture_uniform_bound_integral_points_elliptic_curves_R2.H3
  intro K _ _ a b hd hmin I ha hb u hu hint
  unfold OMA.S_lang_conjecture_uniform_bound_integral_points_elliptic_curves.QuasiMinimal at hmin
  have key : ∀ n : ℕ, ∀ x : NumberField.RingOfIntegers K, x ∈ I ^ n →
      IsIntegral ℤ (u ^ n * (x : K)) := by
    intro n
    induction n with
    | zero =>
      intro x _
      rw [pow_zero, one_mul]
      exact NumberField.RingOfIntegers.isIntegral_coe x
    | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx (fun y hy z hz => ?_) (fun y z hy hz => ?_)
      · have e1 : u ^ (n + 1) * ((y * z : NumberField.RingOfIntegers K) : K) =
            (u ^ n * (y : K)) * (u * (z : K)) := by
          push_cast
          ring
        rw [e1]
        exact (ih y hy).mul (hint z hz)
      · have e2 : u ^ (n + 1) * ((y + z : NumberField.RingOfIntegers K) : K) =
            u ^ (n + 1) * (y : K) + u ^ (n + 1) * (z : K) := by
          push_cast
          ring
        rw [e2]
        exact hy.add hz
  have h4 := key 4 a ha
  have h6 := key 6 b hb
  have h := hmin u hu h4 h6
  have e : OMA.S_lang_conjecture_uniform_bound_integral_points_elliptic_curves.disc
        (u ^ 4 * (a : K)) (u ^ 6 * (b : K)) =
      u ^ 12 * OMA.S_lang_conjecture_uniform_bound_integral_points_elliptic_curves.disc
        (a : K) (b : K) := by
    unfold OMA.S_lang_conjecture_uniform_bound_integral_points_elliptic_curves.disc
    ring
  rw [e, map_mul, map_pow, abs_mul, abs_pow] at h
  have hne : Algebra.norm ℚ
      (OMA.S_lang_conjecture_uniform_bound_integral_points_elliptic_curves.disc (a : K) (b : K)) ≠ 0 := by
    intro h0
    exact hd (Algebra.norm_eq_zero_iff.mp h0)
  have hpos : 0 < |Algebra.norm ℚ
      (OMA.S_lang_conjecture_uniform_bound_integral_points_elliptic_curves.disc (a : K) (b : K))| :=
    abs_pos.mpr hne
  by_contra hlt
  rw [not_le] at hlt
  have hp : |Algebra.norm ℚ u| ^ 12 < 1 := pow_lt_one₀ (abs_nonneg _) hlt (by norm_num)
  nlinarith [mul_lt_mul_of_pos_right hp hpos]
