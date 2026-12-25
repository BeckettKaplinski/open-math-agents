import OMAStatements.S_mo_242882
-- Constancy of det * exp(-g) and one limit |M(h e) - m| + |e|(C + m^2) -> 0 control parts 1 and 3; both Lienard integrals come from one cosine polynomial lemma I.
-- Problem: mo-242882
-- Upstream: https://mathoverflow.net/questions/242882
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
import Mathlib

open OMA.S_mo_242882 Real Set

lemma I (f : ℝ → ℝ) (a b c d : ℝ) (h : ∀ x, f x = a + b * cos x ^ 2 + c * cos x ^ 4 + d * cos x ^ 6) : ∫ x in 0..2 * π, f x = π * (2 * a + b + 3 / 4 * c + 5 / 8 * d) := by
  simp only [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp
    rw [integral_cos_pow 4, integral_cos_pow 2]
    simp
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

lemma V (a b c t : ℝ) (h : 0 < t) : lienardAbelian a b c t = -π * t * (2 * a + b * t + c * t ^ 2) ∧ lienardDivIntegral a b c t = π * (-2 * a - 2 * b * t - 3 * c * t ^ 2) := by
  have e : t = √(2 * t) ^ 2 / 2 := by rw [sq_sqrt] <;> linarith
  unfold lienardAbelian lienardDivIntegral lienardP
  generalize √(2 * t) = s at *
  subst e
  exact ⟨(I _ (-s ^ 2 * a) (s ^ 2 * a - s ^ 4 * b) (s ^ 4 * b - s ^ 6 * c) (s ^ 6 * c) fun x => by linear_combination -(a + b * s ^ 2 * cos x ^ 2 + c * s ^ 4 * cos x ^ 4) * s ^ 2 * sin_sq x).trans (by ring), (I _ (-a) (-b * s ^ 2) (-c * s ^ 4) 0 fun _ => by ring).trans (by ring)⟩

theorem OMA.solution : type_of% @OMA.S_mo_242882.main := by
  refine ⟨fun T hT a b c d p q r s g h i j => ?_, by intros; constructor <;> ring, ⟨fun M R h t m C n o H N ⟨δ, k, l⟩ => ?_, fun f g a r ρ h i j k l x y n => ?_⟩, fun a b c t h => ?_⟩
  · have D t (z : t ∈ Icc 0 T) : HasDerivAt (mat2Det p q r s) ((a t + d t) * mat2Det p q r s t) t := by
      have ⟨k, l, m, n, _⟩ := h t z
      exact ((k.mul n).sub (l.mul m)).congr_deriv (by simp [mat2Det]; ring)
    have E t (z : t ∈ Icc 0 T) : HasDerivAt (fun t => mat2Det p q r s t * exp (-g t)) 0 t :=
      ((D t z).mul (h t z).2.2.2.2.neg.exp).congr_deriv (by simp; ring)
    have F t (z : t ∈ Icc 0 T) : mat2Det p q r s t = exp (g t) := by
      have := constant_of_has_deriv_right_zero (fun x z => (E x z).continuousAt.continuousWithinAt) (fun x z => (E x (Ico_subset_Icc_self z)).hasDerivWithinAt) t z
      simpa [i, j, exp_neg, mul_inv_eq_one₀] using this
    refine ⟨D, F, ?_⟩
    simp [F T ⟨hT, le_rfl⟩, exp_pos]
  · obtain ⟨η, z, q⟩ := Metric.eventually_nhds_iff.1 ((((N.comp H).sub_const m).abs.add (Filter.tendsto_id.abs.mul_const (C + m ^ 2))).eventually_lt_const (by simpa : _ < |m| / 2))
    refine ⟨min δ η, by positivity, fun ε _ e => ?_⟩
    have q := @q ε (by simpa using (lt_min_iff.1 e).2)
    have l := l ε (lt_min_iff.1 e).1
    simp at q
    rw [← sq_abs m] at q
    have w : |ε| * |m| < 1 / 2 := lt_of_mul_lt_mul_right (by nlinarith [abs_nonneg (M (h ε) - m), mul_nonneg (abs_nonneg ε) o] : _ < 1 / 2 * |m|) (abs_nonneg m)
    have v : |1 + ε * M (h ε) + ε ^ 2 * R ε - (1 + ε * m)| ≤ 1 / 2 * |ε * m| := by
      rw [show 1 + ε * M (h ε) + ε ^ 2 * R ε - (1 + ε * m) = ε * (M (h ε) - m + ε * R ε) by ring, abs_mul, abs_mul, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg ε)
      rw [abs_mul]
      nlinarith [abs_nonneg ε, mul_le_mul_of_nonneg_left l (abs_nonneg ε), mul_nonneg (abs_nonneg ε) (sq_nonneg |m|)]
    rw [← abs_mul] at w
    grind
  · simp only [← closedBall_eq_Icc] at l y
    induction n with
    | zero => simp
    | succ n e =>
      have := (convex_closedBall a r).norm_image_sub_le_of_norm_hasDerivWithin_le (fun z h => (l z h).1.hasDerivWithinAt) (fun z h => (l z h).2) (Metric.mem_closedBall_self h.le) (e.trans ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ i j.le)).trans y))
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      rw [k] at this
      exact this.trans (mul_le_mul_of_nonneg_left e i)
  · have d := ((hasDerivAt_id' t).const_mul (-π)).mul ((((hasDerivAt_id' t).const_mul b).const_add (2 * a)).add (((hasDerivAt_id' t).pow 2).const_mul c))
    refine ⟨(V a b c t h).1, (V a b c t h).2, (d.congr_deriv (by rw [(V a b c t h).2]; simp; ring)).congr_of_eventuallyEq (by filter_upwards [Ioi_mem_nhds h] with x h using (V a b c x h).1), ?_⟩
    simp only [V _ _ _ 2 two_pos, V _ _ _ 1 one_pos]
    and_intros <;> linarith [pi_pos]
