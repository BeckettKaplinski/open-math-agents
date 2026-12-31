import OMAStatements.S_mo_150378_c2

open MeasureTheory Set OMA.S_mo_150378_c2

private theorem multiplySums {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (f : ι → ℝ) (g : κ → ℝ) :
    (∑ i ∈ s, f i) * (∑ j ∈ t, g j) =
      ∑ p ∈ s ×ˢ t, f p.1 * g p.2 := by
  rw [Finset.sum_product, Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem OMA.solution : type_of% @OMA.S_mo_150378_c2.main := by
  intro α δ k n _hδ h
  let K := Finset.range (k + 1)
  let N := Finset.range (n + 1)
  let S := (K ×ˢ K) ×ˢ (K ×ˢ N)
  let d := fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1 + p.1.2 + p.2.1 + p.2.2
  let c := fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
    A α k p.1.1 * A α k p.1.2 * A α k p.2.1 * A α n p.2.2
  let z := fun p => α - δ + (d p : ℝ) + 1
  let F := fun p (x : ℝ) => c p * (Real.exp (-x) * x ^ (z p - 1))
  have hz : ∀ p, 0 < z p := by
    intro p
    dsimp only [z]
    linarith [Nat.cast_nonneg (α := ℝ) (d p)]
  have hi : ∀ p ∈ S, Integrable (F p) (volume.restrict (Ioi 0)) := by
    intro p _
    exact (Real.GammaIntegral_convergent (hz p)).integrable.const_mul (c p)
  trans ∫ x : ℝ in Ioi 0, ∑ p ∈ S, F p x
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change 0 < x at hx
    have cube (a b : ℝ) : a ^ 3 * b = (a * a) * (a * b) := by ring
    dsimp only
    rw [cube]
    unfold laguerre
    rw [multiplySums, multiplySums, multiplySums, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [F, z, c, d]
    rw [add_sub_cancel_right, Real.rpow_add hx, Real.rpow_natCast]
    simp only [pow_add]
    ring
  · rw [integral_finsetSum S hi]
    change (∑ p ∈ S, ∫ x in Ioi (0 : ℝ), F p x) = ∑ p ∈ S, c p * Real.Gamma (z p)
    apply Finset.sum_congr rfl
    intro p _
    unfold F
    rw [integral_const_mul, Real.Gamma_eq_integral (hz p)]
