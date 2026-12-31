import OMAStatements.S_mo_363141_c2

open Matrix

namespace WinterExample

/- Rotate the first two coordinates of a regular tetrahedron by the
3-4-5 rotation before stretching the second axis by a factor of two.
The other tetrahedron receives the same stretch without the rotation. -/
private noncomputable def p : Fin 4 → Fin 3 → ℝ :=
  ![![7/5, -2/5, 1], ![-1/5, -14/5, -1], ![1/5, 14/5, -1], ![-7/5, 2/5, 1]]

private noncomputable def q : Fin 4 → Fin 3 → ℝ :=
  ![![1, 2, 1], ![1, -2, -1], ![-1, 2, -1], ![-1, -2, 1]]

private noncomputable def S : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1/2, 1/4, 1/2]
private noncomputable def C : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![4, 16, 4]

private theorem cp : (∑ i, vecMulVec (p i) (p i)) = C := by
  ext i j
  simp only [Matrix.sum_apply, vecMulVec_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, p, C, diagonal_apply]

private theorem cq : (∑ i, vecMulVec (q i) (q i)) = C := by
  ext i j
  simp only [Matrix.sum_apply, vecMulVec_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, q, C, diagonal_apply]

private theorem invC : S * S * C = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [S, C, diagonal_mul_diagonal, diagonal_apply, Matrix.one_apply]

private theorem full (v : Fin 4 → Fin 3 → ℝ)
    (h : (∑ i, vecMulVec (v i) (v i)) = C) :
    Submodule.span ℝ (Set.range v) = ⊤ := by
  apply top_unique
  intro x _
  have hi : (∑ i, vecMulVec (v i) (v i)) * (S * S) = 1 := by
    rw [h]
    exact mul_eq_one_comm.mp invC
  have hx := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A *ᵥ x) hi
  simp only [← mulVec_mulVec, sum_mulVec, one_mulVec] at hx
  rw [← hx]
  apply Submodule.sum_mem
  intro i _
  rw [vecMulVec_mulVec]
  let w := (S * S) *ᵥ x
  have he : MulOpposite.op (v i ⬝ᵥ w) • v i = (v i ⬝ᵥ w) • v i := by
    ext j
    change v i j * (v i ⬝ᵥ w) = (v i ⬝ᵥ w) * v i j
    exact mul_comm _ _
  simp only [mulVec_mulVec]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

private theorem corr :
    (∑ i, vecMulVec (S *ᵥ p i) (S *ᵥ q i)).det = 1 := by
  have hm : (∑ i, vecMulVec (S *ᵥ p i) (S *ᵥ q i)) =
      !![3/5, 4/5, 0; -4/5, 3/5, 0; 0, 0, 1] := by
    ext i j
    simp only [Matrix.sum_apply, vecMulVec_apply, S, mulVec_diagonal]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ, p, q]
  rw [hm, det_fin_three]
  change (3:ℝ)/5 * (3/5) * 1 - 3/5 * 0 * 0 - 4/5 * (-4/5) * 1 +
    4/5 * 0 * 0 + 0 * (-4/5) * 0 - 0 * (3/5) * 0 = 1
  norm_num

private theorem mismatch (X : Matrix (Fin 3) (Fin 3) ℝ)
    (h : X.transpose * X = 1) (j : Fin 4) : p 0 ≠ X *ᵥ q j := by
  intro e
  have hn : p 0 ⬝ᵥ p 0 = q j ⬝ᵥ q j := by
    rw [e]
    nth_rw 1 [← vecMul_transpose X (q j)]
    rw [← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]
  fin_cases j <;> norm_num [p, q, dotProduct, Fin.sum_univ_succ] at hn

theorem refute : ¬ (type_of% @OMA.S_mo_363141_c2.main) := by
  intro H
  have hs : S.PosDef := by
    apply PosDef.diagonal
    intro i
    fin_cases i <;> norm_num
  have hp : ∑ i, p i = 0 := by
    ext i
    fin_cases i <;> norm_num [p, Fin.sum_univ_succ]
  have hq : ∑ i, q i = 0 := by
    ext i
    fin_cases i <;> norm_num [q, Fin.sum_univ_succ]
  obtain ⟨X, hX, _, he⟩ := H 3 4 p q S S hp hq (full p cp) (full q cq)
    (by rw [cp, cq]) hs hs (by rw [cp, invC]) (by rw [cq, invC]) (Or.inl corr)
  exact mismatch X hX 0 (he 0)

end WinterExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363141_c2.main) :=
  WinterExample.refute
