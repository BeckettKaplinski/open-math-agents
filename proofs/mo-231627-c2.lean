import OMAStatements.S_mo_231627_c2
open MeasureTheory UnitAddTorus OMA.S_mo_231627_c2

namespace WaveProof
noncomputable section
local instance : MeasureSpace UnitAddCircle := OMA.S_mo_231627_c2.circleVolume

private lemma along (A : Frame) (n : Mode) (j : Fin 4) (x : Torus) (t : ℝ) :
    mFourier n (x + fun i => ((t * axis A j i : ℝ) : UnitAddCircle)) =
      mFourier n x * Complex.exp (Complex.I * freq A n j * t) := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib, fourier_coe_apply']
  congr 1
  rw [← Complex.exp_sum]
  congr 1
  unfold freq
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma twice (b z : ℂ) :
    deriv (deriv (fun t : ℝ => b * Complex.exp (z * t))) 0 = b * z ^ 2 := by
  have h (t : ℝ) : HasDerivAt (fun s : ℝ => b * Complex.exp (z * s))
      (b * (Complex.exp (z * t) * z)) t := by
    exact ((hasDerivAt_const_mul z).cexp.const_mul b).comp_ofReal
  rw [show deriv (fun t : ℝ => b * Complex.exp (z * t)) =
    fun t : ℝ => b * (Complex.exp (z * t) * z) from funext fun t => (h t).deriv]
  have h₂ : HasDerivAt (fun t : ℝ => b * (Complex.exp (z * t) * z))
      (b * ((Complex.exp (z * (0 : ℂ)) * z) * z)) 0 := by
    simpa only [Complex.ofReal_zero] using
      ((((hasDerivAt_const_mul z).cexp.mul_const z).const_mul b).comp_ofReal (z := (0 : ℝ)))
  rw [h₂.deriv]
  simp [pow_two]

private lemma diagonal (A : Frame) (n : Mode) (x : Torus) :
    box A (mFourier n) x =
      ((freq A n 0 ^ 2 - momentumSq A n : ℝ) : ℂ) * mFourier n x := by
  have h (j : Fin 4) : second (axis A j) (mFourier n) x =
      mFourier n x * -(freq A n j : ℂ) ^ 2 := by
    unfold second
    simp_rw [along A n j x]
    rw [twice, mul_pow, Complex.I_sq, neg_one_mul]
  unfold box momentumSq
  simp only [h]
  push_cast
  ring

private lemma characterize (A : Frame) (u : FieldL2) : weakWave A u ↔
    ∀ n : Mode, freq A n 0 ^ 2 ≠ momentumSq A n → mFourierCoeff u n = 0 := by
  have test (n : Mode) :
      (∫ x : Torus, box A (mFourier (-n)) x * u x) = 0 ↔
        (freq A n 0 ^ 2 ≠ momentumSq A n → mFourierCoeff u n = 0) := by
    have hn (j : Fin 4) : freq A (-n) j = -freq A n j := by
      simp [freq, neg_mul, Finset.sum_neg_distrib]
    simp_rw [diagonal, momentumSq, hn, neg_sq, mul_assoc]
    rw [integral_const_mul, mul_eq_zero, Complex.ofReal_eq_zero, sub_eq_zero]
    simp only [mFourierCoeff, smul_eq_mul]
    tauto
  constructor
  · exact fun h n => (test n).mp (h (-n))
  · intro h n
    simpa only [neg_neg] using (test (-n)).mpr (h (-n))

private lemma recover (u : FieldL2) (c : Mode → ℂ)
    (h : HasSum (fun n => c n • mFourierLp 2 n) u) (n : Mode) :
    mFourierCoeff u n = c n := by
  rw [← mFourierBasis_repr, HilbertBasis.repr_apply_apply, coe_mFourierBasis]
  have hs := (innerSL ℂ (mFourierLp 2 n)).hasSum h
  apply hs.unique
  apply (hasSum_ite_eq' n (c n)).congr_fun
  intro i
  rw [map_smul, innerSL_apply_apply, orthonormal_iff_ite.mp orthonormal_mFourier]
  by_cases hi : n = i
  · subst i
    simp
  · simp [hi]

theorem result : type_of% @OMA.S_mo_231627_c2.main := by
  intro A
  refine ⟨diagonal A, characterize A, ?_⟩
  intro u
  rw [characterize]
  constructor
  · intro h
    exact ⟨mFourierCoeff u, fun n hn => Classical.byContradiction fun e => hn (h n e),
      hasSum_mFourier_series_L2 u⟩
  · rintro ⟨c, hc, hs⟩ n hn
    rw [recover u c hs n]
    exact Classical.byContradiction fun e => hn (hc n e)
end
end WaveProof

theorem OMA.solution : type_of% @OMA.S_mo_231627_c2.main := WaveProof.result
