import OMAStatements.S_mo_217986_c2
open OMA.S_mo_217986_c2 Matrix Filter Topology
open scoped Matrix.Norms.Operator

namespace LQR217986
variable {n : ℕ}

private theorem kernel_zero {F X : M n} (hf : Stable F) (hx : lyap F X = 0) :
    X = 0 := by
  obtain ⟨T, h0, hd, hl⟩ := hf
  let tr : M n →L[ℝ] M n :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  let g := fun t => (T t)ᵀ * X * T t
  have dg (t : ℝ) : HasDerivAt g 0 t := by
    have ht : HasDerivAt (fun s => (T s)ᵀ) (F * T t)ᵀ t :=
      tr.hasFDerivAt.comp_hasDerivAt t (hd t)
    have h := (ht.mul_const X).fun_mul (hd t)
    have e : (F * T t)ᵀ * X * T t + (T t)ᵀ * X * (F * T t) = 0 := by
      simpa only [lyap, transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
        Matrix.mul_zero, Matrix.zero_mul] using
        congrArg (fun Y : M n => (T t)ᵀ * Y * T t) hx
    rw [e] at h
    exact h
  have gc : g = fun _ => X := by
    funext t
    have he := is_const_of_deriv_eq_zero (f := g) (fun s => (dg s).differentiableAt)
      (fun s => (dg s).deriv) t 0
    simpa [g, h0] using he
  have lt : Tendsto (fun t => (T t)ᵀ) atTop (𝓝 0) := by
    have h := (tr.continuous.tendsto 0).comp hl
    rw [map_zero] at h
    exact h
  have lg : Tendsto g atTop (𝓝 0) := by
    simpa only [Matrix.zero_mul] using (lt.mul (tendsto_const_nhds (x := X))).mul hl
  rw [gc] at lg
  exact tendsto_nhds_unique tendsto_const_nhds lg

private theorem inj {F : M n} (hf : Stable F) : Function.Injective (lyap F) := by
  intro P U h
  apply sub_eq_zero.mp
  apply kernel_zero hf
  unfold lyap at *
  rw [Matrix.mul_sub, Matrix.sub_mul]
  exact (show Fᵀ * P - Fᵀ * U + (P * F - U * F) =
    Fᵀ * P + P * F - (Fᵀ * U + U * F) by abel).trans (sub_eq_zero.mpr h)

private theorem act (F : M n) (v : I n → ℝ) :
    operatorMat F *ᵥ v = flat (lyap F (unflat v)) := by
  unfold operatorMat
  rw [LinearMap.toMatrix'_mulVec]
  rfl

private theorem invertibleOp {F : M n} (hf : Stable F) :
    Function.Injective (operatorMat F).mulVec := by
  intro v w h
  rw [act, act] at h
  have eq : lyap F (unflat v) = lyap F (unflat w) := congrArg unflat h
  exact congrArg flat (inj hf eq)

private theorem solve {F : M n} (hf : Stable F) (W : M n) :
    ∃! P : M n, lyap F P + W = 0 := by
  have hs : Function.Surjective (operatorMat F).mulVecLin :=
    LinearMap.surjective_of_injective (invertibleOp hf)
  obtain ⟨v, hv⟩ := hs (flat (-W))
  rw [Matrix.mulVecLin_apply, act] at hv
  have e : lyap F (unflat v) = -W := congrArg unflat hv
  refine ⟨unflat v, by simp [e], ?_⟩
  intro P hp
  apply inj hf
  rw [e]
  exact eq_neg_of_add_eq_zero_left hp

private theorem level {F D S W : M n} (hf : Stable F) (hw : Wᵀ = W)
    (hs : lyap F S + W = Dᵀ * S + S * D) (x : Fin n → ℝ) (J : ℝ) :
    let L := operatorMat F
    L.det ≠ 0 ∧
    (∃! P : M n, lyap F P + W = 0) ∧
    ((∃ P : M n, Pᵀ = P ∧ lyap F P + W = 0 ∧ cost x P = J) ↔
      cost x (unflat (L.adjugate *ᵥ flat (-(Dᵀ * S + S * D)))) =
        L.det * (J - cost x S)) := by
  intro L
  have hdet : L.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det L).mp
      (Matrix.mulVec_injective_iff_isUnit.mp (invertibleOp hf))).ne_zero
  have sol := solve hf W
  refine ⟨hdet, sol, ?_⟩
  obtain ⟨P, hp, hu⟩ := sol
  have sym : Pᵀ = P := by
    apply hu
    have e := congrArg Matrix.transpose hp
    simpa only [lyap, transpose_add, transpose_mul, transpose_transpose, hw,
      transpose_zero, add_comm] using e
  have delta : lyap F (P - S) = -(Dᵀ * S + S * D) := by
    calc
      _ = (lyap F P + W) - (lyap F S + W) := by
        unfold lyap
        rw [Matrix.mul_sub, Matrix.sub_mul]
        abel
      _ = _ := by rw [hp, hs, zero_sub]
  have rhs : flat (-(Dᵀ * S + S * D)) = L *ᵥ flat (P - S) := by
    rw [← delta]
    exact (act F (flat (P - S))).symm
  have val : unflat (L.adjugate *ᵥ flat (-(Dᵀ * S + S * D))) =
      L.det • (P - S) := by
    rw [rhs, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    rfl
  rw [val]
  have ce : cost x (L.det • (P - S)) = L.det * (cost x P - cost x S) := by
    unfold cost
    rw [smul_mulVec, dotProduct_smul, Matrix.sub_mulVec, dotProduct_sub]
    rfl
  rw [ce, mul_right_inj' hdet, sub_left_inj]
  constructor
  · rintro ⟨U, _, he, hj⟩
    rwa [hu U he] at hj
  · exact fun hj => ⟨P, sym, hp, hj⟩

end LQR217986

open LQR217986

theorem OMA.solution : type_of% @OMA.S_mo_217986_c2.main := by
  intro n m A Q S B R K hQ hR hS hk hric hnom
  have sq : Qᵀ = Q := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  have sr : Rᵀ = R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  have ss : Sᵀ = S := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have base : lyap (A - B * K) S + (Q + Kᵀ * R * K) = 0 := by
    unfold lyap
    rw [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc Kᵀ Bᵀ S, ← hk, ← Matrix.mul_assoc Kᵀ R K, ← Matrix.mul_assoc S B K]
    calc
      _ = Aᵀ * S + S * A - S * B * K + Q := by abel
      _ = 0 := hric
  constructor
  · intro U
    constructor
    · intro he
      have e : U = S := inj hnom (add_right_cancel (he.trans base.symm))
      exact ⟨e, by rw [e, ss]⟩
    · rintro ⟨rfl, _⟩
      exact base
  intro i j u v x J D F W L hf
  apply level (D := D) hf
  · unfold W
    rw [transpose_add, sq, transpose_mul, transpose_mul, sr, transpose_transpose,
      Matrix.mul_assoc]
  · change lyap (A + D - B * K) S + (Q + Kᵀ * R * K) = _
    rw [show A + D - B * K = (A - B * K) + D by abel]
    calc
      _ = (lyap (A - B * K) S + (Q + Kᵀ * R * K)) + (Dᵀ * S + S * D) := by
        unfold lyap
        rw [transpose_add, Matrix.add_mul, Matrix.mul_add]
        abel
      _ = _ := by rw [base, zero_add]
