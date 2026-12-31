import OMAReductions.R_OeisA233544_conjecture_1_R2

-- The earlier proof adapted a checker from proofs/OeisA233544.conjecture_2.R1.H1.lean.
-- This version uses Mathlib directly for the bounded search over square indices.
open scoped ArithmeticFunction.sigma

set_option maxRecDepth 4000 in
theorem OMA.solution : OMA.R_OeisA233544_conjecture_1_R2.H1 := by
  have h : ∀ n ≤ 256, 1 < n → ∃ k ≤ 11, 1 ≤ k ∧ 2 * k ^ 2 ≤ n ∧
      Nat.Prime (σ 1 (k ^ 2) + (n - k ^ 2).totient) := by
    simp only [ArithmeticFunction.sigma_apply, pow_one]
    decide +kernel
  intro n hn hu
  obtain ⟨k, _, hk, hkn, hp⟩ := h n hu hn
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, by nlinarith⟩, hkn⟩, ?_⟩
  simp [hp]
