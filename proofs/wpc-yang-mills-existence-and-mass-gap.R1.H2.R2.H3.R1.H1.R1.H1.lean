import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H3_R1_H1_R1
import Mathlib

-- Proof of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H3.R1.H1.R1.H1
-- Credit: @vince-gonzalez

/-!
Matrices whose exponentials stay unitary are skew-Hermitian, so the trace form is an inner product
on the Lie algebra and an orthonormal basis is a trace-normalized frame. The jets have finite
dimension, the shell is a subspace, and the adjoint action of the group preserves it.
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills YangMills.Maxwell
open scoped Topology
noncomputable section
namespace OMA.YMCoord
section Skew
open scoped Matrix.Norms.Frobenius
variable {n : ℕ}
lemma sum_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (X Y : A) (e : ∀ t : ℝ, NormedSpace.exp (t • Y) * NormedSpace.exp (t • X) = 1) : Y + X = 0 := by
  have h2 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0:ℝ)).mul (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0:ℝ))
  have h3 : ((fun t : ℝ => NormedSpace.exp (t • Y)) * fun t : ℝ => NormedSpace.exp (t • X)) = fun _ => 1 := funext e
  rw [h3] at h2
  have := h2.unique (hasDerivAt_const _ _); simpa using this
lemma skew (X : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (h : ∀ t : ℝ, star (NormedSpace.exp (t • X)) * NormedSpace.exp (t • X) = 1) : star X = -X := by
  have e : ∀ t : ℝ, NormedSpace.exp (t • star X) * NormedSpace.exp (t • X) = 1 := fun t => by
    have h1 := h t
    rwa [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial, ← Matrix.star_eq_conjTranspose] at h1
  exact eq_neg_of_add_eq_zero_left (sum_zero X (star X) e)
end Skew
variable (g : GaugeGroup)
lemma lie_skew {X} (h : X ∈ g.lieAlgebra) : star X = -X := skew X fun t => by
  obtain ⟨u, hu⟩ := (g.generates X).1 h t
  rw [← hu]; exact Matrix.mem_unitaryGroup_iff'.1 u.1.2
lemma lie_conj {X} (h : X ∈ g.lieAlgebra) (u : g.image) : u.val.val * X * star u.val.val ∈ g.lieAlgebra := (g.generates _).2 fun t => by
  obtain ⟨w, hw⟩ := (g.generates X).1 h t
  refine ⟨u * w * u⁻¹, ?_⟩
  have h1 : u.val.val * star u.val.val = 1 := Matrix.mem_unitaryGroup_iff.1 u.1.2
  have h2 : (u.val.val)⁻¹ = star u.val.val := Matrix.inv_eq_right_inv h1
  have h3 : IsUnit u.val.val := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse h1)
  have h4 : t • (u.val.val * X * star u.val.val) = u.val.val * (t • X) * (u.val.val)⁻¹ := by rw [h2, Matrix.mul_smul, Matrix.smul_mul]
  rw [h4, Matrix.exp_conj _ _ h3, ← hw, h2]; rfl
lemma tr_nonneg {X} (h : X ∈ g.lieAlgebra) : 0 ≤ -(X * X).trace.re ∧ (-(X * X).trace.re = 0 → X = 0) := by
  have e : -(X * X).trace.re = ∑ i, ∑ j, ‖X j i‖ ^ 2 := by
    have h1 : -(X * X) = Matrix.conjTranspose X * X := by rw [← Matrix.star_eq_conjTranspose, lie_skew g h, Matrix.neg_mul]
    rw [← Complex.neg_re, ← Matrix.trace_neg, h1, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [e]
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _, fun h0 => ?_⟩
  ext j i
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _).1 h0 i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h1 j (Finset.mem_univ _)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
def core : InnerProductSpace.Core ℝ g.lieAlgebra where
  inner X Y := (((g.n+1 : ℕ) : ℝ))⁻¹ * -(X.1 * Y.1).trace.re
  conj_inner_symm X Y := by rw [Matrix.trace_mul_comm]; rfl
  re_inner_nonneg X := mul_nonneg (by positivity) (tr_nonneg g X.2).1
  add_left X Y Z := by rw [Submodule.coe_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]; ring
  smul_left X Y r := by
    rw [Submodule.coe_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re]; simp only [conj_trivial, smul_eq_mul]; ring
  definite X h := Subtype.ext ((tr_nonneg g X.2).2 ((mul_eq_zero.1 h).resolve_left (by positivity)))
lemma frame : ∃ (m : ℕ) (e : Color m ≃ₗ[ℝ] g.lieAlgebra), ∀ c k, -((e c).1 * (e k).1).trace.re = ((g.n+1 : ℕ) : ℝ) * inner ℝ c k := by
  letI : NormedAddCommGroup g.lieAlgebra := (core g).toNormedAddCommGroup
  letI : InnerProductSpace ℝ g.lieAlgebra := InnerProductSpace.ofCore (core g).toCore
  let b := stdOrthonormalBasis ℝ g.lieAlgebra
  refine ⟨_, b.repr.symm.toLinearEquiv, fun c k => ?_⟩
  rw [← b.repr.symm.inner_map_map c k]
  change _ = _ * ((((g.n+1 : ℕ) : ℝ))⁻¹ * _)
  rw [mul_inv_cancel_left₀ (by positivity)]; rfl
section Jets
variable {m j : ℕ}
def vals : TwoJet m j →ₗ[ℝ] (Axis → Axis → (Fin j → Axis) → Color m) where
  toFun A a b s := A a b fun i => EuclideanSpace.single (s i) 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
instance : FiniteDimensional ℝ (TwoJet m j) := FiniteDimensional.of_injective (vals (m := m) (j := j)) fun A A' h => by
  funext a b
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  refine Module.Basis.ext_multilinear (fun _ => (EuclideanSpace.basisFun Axis ℝ).toBasis) fun s => ?_
  have := congrFun (congrFun (congrFun h a) b) s
  simpa [vals] using this
lemma diag_diff (A : Tensor m j) (x : Spacetime) : DifferentiableAt ℝ (diagonal A) x := by
  have h : ContDiff ℝ 1 fun x : Spacetime => A fun _ => x := A.contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)
  exact (h.differentiable one_ne_zero) x
lemma pd_add (A A' : Tensor m j) (a : Axis) (x) : partialD a (diagonal (A + A')) x = partialD a (diagonal A) x + partialD a (diagonal A') x := by
  have h : diagonal (A + A') = fun y => diagonal A y + diagonal A' y := rfl
  unfold partialD; rw [h, fderiv_fun_add (diag_diff A x) (diag_diff A' x)]; rfl
def push (K : Color m →L[ℝ] Color m) (A : Tensor m j) : Tensor m j := K.compContinuousMultilinearMap A
lemma pd_push (K : Color m →L[ℝ] Color m) (A : Tensor m j) (a : Axis) (x) : partialD a (diagonal (push K A)) x = K (partialD a (diagonal A) x) := by
  have h : diagonal (push K A) = fun y => K (diagonal A y) := rfl
  have h1 : HasFDerivAt (fun y => K (diagonal A y)) (K.comp (fderiv ℝ (diagonal A) x)) x := K.hasFDerivAt.comp x (diag_diff A x).hasFDerivAt
  unfold partialD; rw [h, h1.fderiv]; rfl
lemma shell_push (K : Color m →L[ℝ] Color m) {A : TwoJet m j} (h : OnShell A) : OnShell fun a b => push K (A a b) := by
  refine ⟨fun a b v σ => congrArg K (h.1 a b v σ), fun a b => ?_, fun a b c x => ?_, fun b x => ?_⟩
  · ext1 v; change K (A a b v) = -K (A b a v); rw [h.2.1 a b, ← map_neg]; rfl
  · simp only [pd_push]; rw [← map_add, ← map_add, h.2.2.1 a b c x, map_zero]
  · simp only [pd_push]; rw [← map_sum, h.2.2.2 b x, map_zero]
def shellS (m j : ℕ) : Submodule ℝ (TwoJet m j) where
  carrier := {A | OnShell A}
  zero_mem' := by
    have h0 : ∀ a x, partialD a (diagonal (0 : Tensor m j)) x = 0 := fun a x => by
      have : diagonal (0 : Tensor m j) = fun _ => 0 := rfl
      rw [this]; simp [partialD]
    exact ⟨fun _ _ _ _ => rfl, fun _ _ => neg_zero.symm, fun a b c x => by
      change partialD a (diagonal (0 : Tensor m j)) x + partialD b (diagonal (0 : Tensor m j)) x + partialD c (diagonal (0 : Tensor m j)) x = 0
      rw [h0, h0, h0, add_zero, add_zero], fun b x => Finset.sum_eq_zero fun a _ => h0 a x⟩
  add_mem' := by
    intro A A' h h'
    refine ⟨fun a b v σ => congrArg₂ (· + ·) (h.1 a b v σ) (h'.1 a b v σ), fun a b => ?_, fun a b c x => ?_, fun b x => ?_⟩
    · change A a b + A' a b = -(A b a + A' b a); rw [h.2.1 a b, h'.2.1 a b, neg_add]
    · change partialD a (diagonal (A b c + A' b c)) x + partialD b (diagonal (A c a + A' c a)) x + partialD c (diagonal (A a b + A' a b)) x = 0
      rw [pd_add, pd_add, pd_add]
      have := congrArg₂ (· + ·) (h.2.2.1 a b c x) (h'.2.2.1 a b c x); rw [add_zero] at this; rw [← this]; abel
    · change ∑ a, partialD a (diagonal (A a b + A' a b)) x = 0
      simp only [pd_add]; rw [Finset.sum_add_distrib, h.2.2.2 b x, h'.2.2.2 b x, add_zero]
  smul_mem' := fun c A h => shell_push (c • ContinuousLinearMap.id ℝ (Color m)) h
instance : Module.Free ℝ (shellS m j) := @Module.Free.of_divisionRing ℝ (shellS m j) _ (Submodule.addCommGroup (R := ℝ) (M := TwoJet m j) (shellS m j)) _
end Jets
variable {g} {m : ℕ} (e : Color m ≃ₗ[ℝ] g.lieAlgebra)
def rho (u : g.image) : Color m →ₗ[ℝ] Color m where
  toFun c := e.symm ⟨_, lie_conj g (e c).2 u⟩
  map_add' c k := by
    rw [← map_add]; congr 1; apply Subtype.ext
    change _ * (e (c + k)).1 * _ = _ * (e c).1 * _ + _ * (e k).1 * _
    rw [map_add, Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' r c := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext
    change _ * (e (r • c)).1 * _ = r • (_ * (e c).1 * _)
    rw [map_smul, Submodule.coe_smul, Matrix.mul_smul, Matrix.smul_mul]
lemma rho_val (u : g.image) (c) : (e (rho e u c)).1 = u.val.val * (e c).1 * star u.val.val := by
  change (e (e.symm _)).1 = _; rw [LinearEquiv.apply_symm_apply]
def rot (u : g.image) (j : ℕ) : shellS m j →ₗ[ℝ] shellS m j where
  toFun A := ⟨fun a b => push (rho e u).toContinuousLinearMap (A.1 a b), shell_push _ A.2⟩
  map_add' A A' := by apply Subtype.ext; funext a b; ext1 v; exact map_add (rho e u) _ _
  map_smul' r A := by apply Subtype.ext; funext a b; ext1 v; exact map_smul (rho e u) _ _
theorem coordinates (g : GaugeGroup) : Nonempty (Coordinates g) := by
  obtain ⟨m, e, he⟩ := frame g
  exact ⟨{
    m := m
    matrix := g.lieAlgebra.subtype ∘ₗ e.toLinearMap
    colors := by rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e), Submodule.range_subtype]
    traceForm := he
    shell := shellS m
    shell_iff := fun _ _ => Iff.rfl
    rank := fun j => Module.finrank ℝ (shellS m j)
    basis := fun j => Module.finBasis ℝ (shellS m j)
    rotate := rot e
    adjoint := fun u j A a b v => rho_val e u (A.1 a b v) }⟩
end OMA.YMCoord
end

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H3_R1_H1_R1.H1 := OMA.YMCoord.coordinates
