import OMAStatements.S_mo_372931
-- Write the function as (|x|^2)^a with a = (2-n)/2, get its gradient by the chain rule, differentiate once more
-- with HasFDerivAt.smul, and sum the second derivatives over an orthonormal basis.

open scoped RealInnerProductSpace Laplacian
open InnerProductSpace Filter Topology OMA.S_mo_372931

theorem OMA.solution : type_of% @OMA.S_mo_372931.main := by
  refine ⟨fun n hn x hx => ?_, fun D₁ D₂ hV hg x hx => D₁.extension_unique D₂.extension (hV ▸ D₂.extension_harmonic)
    (fun y hy => (D₂.boundary_eq y (hV ▸ hy)).trans (by rw [hg])) (hV ▸ D₂.bounded) x hx⟩
  set a : ℝ := (2 - n) / 2
  have e : fundSolFun n = fun z => (‖z‖^2)^a := funext fun z => by
    rw [fundSolFun, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]; congr 1; ring
  have hq (y : EuclideanSpace ℝ (Fin n)) (hy : y ≠ 0) : ‖y‖^2 ≠ 0 := (pow_pos (norm_pos_iff.2 hy) 2).ne'
  rw [e]
  refine ⟨(Real.contDiffAt_rpow_const (Or.inl (hq x hx))).comp x (contDiff_norm_sq ℝ).contDiffAt, ?_⟩
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y (hy : y ≠ 0)
  have D (b : ℝ) (z : EuclideanSpace ℝ (Fin n)) (hz : z ≠ 0) : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => (‖z‖^2)^b) ((b * (‖z‖^2)^(b-1)) • (2 • innerSL ℝ z)) z := by
    have := (Real.hasDerivAt_rpow_const (p := b) (Or.inl (hq z hz))).comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    exact this
  have D2 := ((D (a-1) y hy).const_mul a).smul ((innerSL ℝ).hasFDerivAt.const_smul 2)
  rw [congr_fun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis _) y]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    (D2.congr_of_eventuallyEq (f₁ := fderiv ℝ fun z : EuclideanSpace ℝ (Fin n) => (‖z‖^2)^a) ((eventually_ne_nhds hy).mono fun z hz => (D a z hz).fderiv)).fderiv]
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  rw [Finset.sum_congr rfl fun i _ => show _ = 2*a*(‖y‖^2)^(a-1) + 4*a*(a-1)*(‖y‖^2)^(a-1-1) * ⟪y, b i⟫^2 by
    simp
    change a * _ * (2 * ⟪b i, b i⟫) + a * _ * (2 * ⟪y, b i⟫) = _
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one]
    ring]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_sq_inner_left]
  simp [Real.rpow_sub_one (hq y hy) (a-1)]
  field_simp [hq y hy]
  rw [show 2 * (n:ℝ) + (a - 1) * 4 = 0 by simp only [a]; ring, mul_zero]
