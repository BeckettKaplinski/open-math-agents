import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R1_H2_R1.H2 := by
  intro q _ f ξ η hf hη hs
  classical
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hc : (Finset.univ : Finset (ZMod q)).card = q := by simp [ZMod.card]
  obtain ⟨F, hF⟩ : ∃ F : ZMod q → ℝ, ∀ h, F h = ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 :=
    ⟨_, fun _ => rfl⟩
  simp only [← hF] at hs ⊢
  have hFM : ∀ h, F h ≤ (q : ℝ) ^ 2 := fun h => by
    rw [hF]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ 1 fun x _ => ?_).trans (by simp [hc]))) 2
    rw [norm_mul, show 2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ) =
      ((2 * Real.pi * (x * ξ h).val / q : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (hf x) (abs_nonneg _) (hf _)
  refine ⟨Finset.univ.filter fun h => (q : ℝ) ^ 2 * η / 2 ≤ F h, ?_,
    fun h hh => (Finset.mem_filter.1 hh).2⟩
  have h0 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun h => (q : ℝ) ^ 2 * η / 2 ≤ F h) F
  have h1 := Finset.sum_le_card_nsmul (Finset.univ.filter fun h => (q : ℝ) ^ 2 * η / 2 ≤ F h) F _
    fun h _ => hFM h
  have h2 := Finset.sum_le_card_nsmul (Finset.univ.filter fun h => ¬(q : ℝ) ^ 2 * η / 2 ≤ F h) F _
    fun h hh => (not_le.1 (Finset.mem_filter.1 hh).2).le
  have h3 : ((Finset.univ.filter fun h => ¬(q : ℝ) ^ 2 * η / 2 ≤ F h).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq hc
  rw [nsmul_eq_mul] at h1 h2
  refine le_of_mul_le_mul_right ?_ (pow_pos hq 2)
  nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2 * η / 2)]
