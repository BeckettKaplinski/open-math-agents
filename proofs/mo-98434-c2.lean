import OMAStatements.S_mo_98434_c2

open scoped ZMod
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_98434_c2.main := by
  intro n hn a d C lam w hC hd
  let F : Matrix (ZMod n) (ZMod n) ℂ := of fun i k => ZMod.stdAddChar (-(i * k))
  have hw : (∑ σ, w σ) = F.det := (Matrix.det_apply' F).symm
  have hF : F.det ≠ 0 := by
    apply IsUnit.ne_zero
    apply (Matrix.isUnit_iff_isUnit_det F).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    have h (x : ZMod n → ℂ) : F.mulVec x = 𝓕 x := by
      funext i
      simp only [mulVec, dotProduct, F, of_apply, ZMod.dft_apply, smul_eq_mul, mul_comm i]
    intro x y e
    rw [h, h] at e
    exact ZMod.dft.injective e
  let M := C + Matrix.diagonal d
  have hM : M.PosDef := hC.add (Matrix.PosDef.diagonal hd)
  let μ := hM.isHermitian.eigenvalues
  have hp : M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (μ i)) := by
    simpa [μ] using hM.isHermitian.charpoly_eq
  refine ⟨hw ▸ hF, μ, hM.eigenvalues_pos, hp, ?_⟩
  intro z
  have he : (∏ i, (z - (μ i : ℂ))) = (M.map Complex.ofRealHom).charpoly.eval z := by
    rw [Matrix.charpoly_map, hp]
    simp [Polynomial.map_prod, Polynomial.eval_prod]
  have hc (i k : ZMod n) : (C.map Complex.ofRealHom * F) i k = F i k * lam k := by
    rw [Matrix.mul_apply, show lam k = _ from ZMod.dft_apply (fun j => (a j : ℂ)) k,
      Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ ?_
    intro j
    simp only [F, of_apply, Equiv.subRight_apply,
      smul_eq_mul]
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, ← neg_add, ← add_mul, add_sub_cancel]
    exact mul_comm _ _
  have hm : M.map Complex.ofRealHom =
      C.map Complex.ofRealHom + Matrix.diagonal (fun i => (d i : ℂ)) := by
    ext i j
    by_cases e : i = j <;> simp [M, e]
  have hb (i k : ZMod n) :
      ((Matrix.scalar (ZMod n) z - M.map Complex.ofRealHom) * F) i k =
        F i k * (z - lam k - (d i : ℂ)) := by
    rw [hm, sub_mul, add_mul, Matrix.sub_apply, Matrix.add_apply, hc,
      Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.diagonal_mul]
    ring
  rw [he, Matrix.eval_charpoly, hw, eq_div_iff hF, ← Matrix.det_mul, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  simp only [hb, Finset.prod_mul_distrib, w, mul_assoc]
  rfl
