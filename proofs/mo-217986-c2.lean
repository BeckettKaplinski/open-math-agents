import OMAStatements.S_mo_217986_c2
import Mathlib

namespace OMA_Helpers
open Matrix Filter Topology
open scoped Matrix.Norms.Operator
open OMA.S_mo_217986_c2

variable {n : ℕ}

lemma lyap_inj {F U : M n} (hF : Stable F) (hU : lyap F U = 0) : U = 0 := by
  obtain ⟨T, h0, hT, hlim⟩ := hF
  let tr : M n →L[ℝ] M n :=
    LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap
  have hd : ∀ t, HasDerivAt (fun s => (T s)ᵀ * U * T s) 0 t := by
    intro t
    have h1 : HasDerivAt (fun s => (T s)ᵀ) ((F * T t)ᵀ) t :=
      tr.hasFDerivAt.comp_hasDerivAt t (hT t)
    have h2 := (h1.mul_const U).mul (hT t)
    have e : (F * T t)ᵀ * U * T t + (T t)ᵀ * U * (F * T t) = 0 := by
      have : (F * T t)ᵀ * U * T t + (T t)ᵀ * U * (F * T t) = (T t)ᵀ * lyap F U * T t := by
        rw [lyap, Matrix.transpose_mul]
        noncomm_ring
      rw [this, hU]; simp
    rw [e] at h2
    exact h2
  have hc : ∀ t, (T t)ᵀ * U * T t = U := by
    intro t
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
    simpa [h0] using this
  have hl : Tendsto (fun t => (T t)ᵀ * U * T t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s => (T s)ᵀ) atTop (𝓝 0) := by
      have := (tr.continuous.tendsto 0).comp hlim
      rw [map_zero] at this
      exact this
    have := (h1.mul_const U).mul hlim
    simpa using this
  simp only [hc] at hl
  exact tendsto_nhds_unique tendsto_const_nhds hl

lemma op_mulVec (F : M n) (v : I n → ℝ) : operatorMat F *ᵥ v = flat (lyap F (unflat v)) := by
  unfold operatorMat
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

lemma flat_inj {P P' : M n} (h : flat P = flat P') : P = P' := by
  ext i j
  exact congrFun h (i, j)

lemma det_ne {F : M n} (hF : Stable F) : (operatorMat F).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h2⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [op_mulVec] at h2
  have := lyap_inj hF (flat_inj (P' := 0) h2)
  apply hv
  ext ⟨i, j⟩
  exact congrFun (congrFun this i) j

lemma lyap_sub (F P P' : M n) : lyap F (P - P') = lyap F P - lyap F P' := by
  unfold lyap; noncomm_ring

lemma lyap_smul (F P : M n) (c : ℝ) : lyap F (c • P) = c • lyap F P := by
  unfold lyap; simp

lemma lyap_uniq {F P P' : M n} (hF : Stable F) (h : lyap F P = lyap F P') : P = P' :=
  sub_eq_zero.mp (lyap_inj hF (by rw [lyap_sub, h, sub_self]))

lemma lyap_adj (F G : M n) :
    lyap F (unflat ((operatorMat F).adjugate *ᵥ flat G)) = (operatorMat F).det • G := by
  apply flat_inj
  rw [← op_mulVec, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

lemma cost_smul (x : Fin n → ℝ) (c : ℝ) (P : M n) : cost x (c • P) = c * cost x P := by
  simp [cost, Matrix.smul_mulVec]

lemma cost_sub (x : Fin n → ℝ) (P P' : M n) : cost x (P - P') = cost x P - cost x P' := by
  simp [cost, Matrix.sub_mulVec]

end OMA_Helpers

open Matrix OMA_Helpers OMA.S_mo_217986_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_217986_c2.main := by
  intro n m A Q S B R K hQ hR hS hK hric hst
  have hSt : Sᵀ = S := by simpa using hS.isHermitian.eq
  have hQt : Qᵀ = Q := by simpa using hQ.isHermitian.eq
  have hRt : Rᵀ = R := by simpa using hR.isHermitian.eq
  have hWt : (Q + Kᵀ * R * K)ᵀ = Q + Kᵀ * R * K := by
    simp [Matrix.transpose_mul, hQt, hRt, Matrix.mul_assoc]
  have hS0 : lyap (A - B * K) S + (Q + Kᵀ * R * K) = 0 := by
    rw [← hric, lyap, Matrix.mul_assoc Kᵀ, hK, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc Kᵀ, Matrix.mul_assoc S]
    abel
  refine ⟨fun U => ⟨fun h => ?_, fun h => h.1 ▸ hS0⟩, ?_⟩
  · have : U = S := lyap_uniq hst (add_right_cancel (h.trans hS0.symm))
    exact ⟨this, this ▸ hSt⟩
  intro i j u v x J₀ D F W L hF
  have hdet : L.det ≠ 0 := det_ne hF
  have hFS : lyap F S + W = Dᵀ * S + S * D := by
    have : lyap F S = lyap (A - B * K) S + (Dᵀ * S + S * D) := by
      have e : F = (A - B * K) + D := by simp only [F]; abel
      rw [e, lyap, lyap, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
      abel
    rw [this, add_right_comm, hS0, zero_add]
  have hex : ∃ P : M n, lyap F P + W = 0 := by
    refine ⟨L.det⁻¹ • unflat (L.adjugate *ᵥ flat (-W)), ?_⟩
    rw [lyap_smul, lyap_adj, smul_smul, inv_mul_cancel₀ hdet, one_smul, neg_add_cancel]
  obtain ⟨P, hP⟩ := hex
  have huniq : ∀ P' : M n, lyap F P' + W = 0 → P' = P := fun P' h =>
    lyap_uniq hF (add_right_cancel (h.trans hP.symm))
  have hPt : Pᵀ = P := by
    apply huniq
    have := congrArg Matrix.transpose hP
    rw [Matrix.transpose_add, hWt, Matrix.transpose_zero] at this
    rw [← this]
    simp only [W, lyap, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]
    abel
  have hX : unflat (L.adjugate *ᵥ flat (-(Dᵀ * S + S * D))) = L.det • (P - S) := by
    apply lyap_uniq hF
    rw [lyap_adj, lyap_smul, lyap_sub, ← hFS, eq_neg_of_add_eq_zero_left hP]
    congr 1
    abel
  refine ⟨hdet, ⟨P, hP, huniq⟩, ?_⟩
  rw [hX, cost_smul, cost_sub, mul_right_inj' hdet, sub_left_inj]
  constructor
  · rintro ⟨P', -, h, hc⟩
    rw [← huniq P' h, hc]
  · intro h
    exact ⟨P, hPt, hP, h⟩
