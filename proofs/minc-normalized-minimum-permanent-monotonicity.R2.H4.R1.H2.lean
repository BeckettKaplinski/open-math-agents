import OMAReductions.R_minc_normalized_minimum_permanent_monotonicity_R2_H4_R1

-- Step minc-normalized-minimum-permanent-monotonicity.R2.H4.R1.H2: hypothesis H2 of reduction minc-normalized-minimum-permanent-monotonicity.R2.H4.R1
-- Credit: @BeckettKaplinski
-- uses note #3424166
-- Source: https://lefttosolve.com/p/minc-normalized-minimum-permanent-monotonicity.R2.H4.R1.H2 (weighted moments and integer gap by @iKzN)
-- H2 := ∀ (α : Type) (F : Finset α) (d : α → ℕ) (t : ℕ), (∀ x ∈ F, t ≤ d x) →     let m := fun j : ℕ => ∑ x ∈ F, (d x : ℤ)^j     let r := fun j : ℕ => m (j+1) - (t : ℤ)*m j     0 ≤ r 0 ∧ r 1 ^ 2 ≤ r 0 * r 2 ∧       ∀ u : ℤ, (2*u+1)*r 1 ≤ r 2 + u*(u+1)*r 0

theorem OMA.solution : OMA.R_minc_normalized_minimum_permanent_monotonicity_R2_H4_R1.H2 := by
  intro α F d t hd m r
  let w (x : α) := (d x : ℤ) - t
  have hw : ∀ x ∈ F, 0 ≤ w x := fun x hx => sub_nonneg.mpr (Int.ofNat_le.mpr (hd x hx))
  have shift (j : ℕ) : r j = ∑ x ∈ F, w x * (d x : ℤ)^j := by
    dsimp only [r, m, w]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [shift 0, shift 1, shift 2]
  simp only [pow_zero, mul_one, pow_one]
  refine ⟨Finset.sum_nonneg hw, ?_, ?_⟩
  · apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F hw
    · exact fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)
    · intro x _
      exact le_of_eq (by ring)
  · intro u
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    have gap : 0 ≤ ((d x : ℤ) - u) * (d x - u - 1) := by
      rcases le_or_gt (d x : ℤ) u with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    linarith only [mul_nonneg (hw x hx) gap]
