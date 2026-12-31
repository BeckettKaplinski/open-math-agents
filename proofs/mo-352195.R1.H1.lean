import OMAReductions.R_mo_352195_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_mo_352195_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun N hn => ?_⟩
  have h2 : ((k : ℝ) + 1) * |2 * ((((OMA.S_mo_352195.S ∩ Set.Icc 1 N).ncard : ℕ) : ℝ) : ℝ) - 1 * (N : ℝ)| < 2 * (N : ℝ) := by
    exact_mod_cast hN N hn
  show dist (((((OMA.S_mo_352195.S ∩ Set.Icc 1 N).ncard : ℕ) : ℝ) : ℝ) / (N : ℝ)) _ < ε
  generalize ((((OMA.S_mo_352195.S ∩ Set.Icc 1 N).ncard : ℕ) : ℝ) : ℝ) = c at h2 ⊢
  generalize (N : ℝ) = d at h2 ⊢
  have hd : 0 < d := by nlinarith [abs_nonneg (2 * c - 1 * d)]
  rw [Real.dist_eq, show c / d - 1 / 2 = (2 * c - 1 * d) / (2 * d) by field_simp, abs_div,
    abs_of_pos (by linarith : (0 : ℝ) < 2 * d), div_lt_iff₀ (by linarith)]
  rw [div_lt_iff₀ (by positivity)] at hk
  nlinarith [mul_pos hd (sub_pos.2 hk), (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
