import OMAStatements.S_mo_125277_c2

open OMA.S_mo_125277_c2 Matrix Polynomial

variable {n : ℕ}

private theorem away (x : Fin (n+1) → ℝ) (hx : ∀ k, x k ≠ 0) (t : ℝ) :
    ∀ k ∈ Finset.univ, (t : ℂ) * Complex.I ≠ (x k : ℂ) := by
  intro k _ h
  apply hx k
  simpa using (congrArg Complex.re h.symm)

private theorem reconstruct (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (n+1) → ℝ) (hi : Function.Injective x) (hx : ∀ k, x k ≠ 0) (t : ℝ) :
    (affine A B (t * Complex.I)).det =
      eval (t * Complex.I) (Lagrange.nodal Finset.univ (fun k => (x k : ℂ))) *
      query x (weights x) t (fun k => (x k • B + A).det) := by
  let P := (X : ℂ[X]) • (B.map Complex.ofReal).map C + (A.map Complex.ofReal).map C
  have he (z : ℂ) : eval z P.det = (affine A B z).det := by
    change evalRingHom z P.det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext i j
    simp [P, affine]
    exact mul_comm _ _
  have hd : P.det.degree < ↑(Finset.univ : Finset (Fin (n+1))).card := by
    apply lt_of_le_of_lt degree_le_natDegree
    have h : P.det.natDegree ≤ n := by
      simpa only [Fintype.card_fin] using
        natDegree_det_X_add_C_le (B.map Complex.ofReal) (A.map Complex.ofReal)
    simp only [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le h
  have hin : Set.InjOn (fun k => (x k : ℂ)) (Finset.univ : Finset (Fin (n+1))) :=
    fun _ _ _ _ h => hi (Complex.ofReal_injective h)
  rw [← he, Lagrange.eq_interpolate hin hd, Lagrange.eval_interpolate_not_at_node _ (away x hx t)]
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro k _
  rw [he]
  apply congrArg (fun u : ℂ => weights x k * ((t : ℂ) * Complex.I - (x k : ℂ))⁻¹ * u)
  change _ = Complex.ofRealHom (x k • B + A).det
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i j
  simp [affine]

theorem OMA.solution : type_of% @OMA.S_mo_125277_c2.main := by
  intro n d B hB x hi hx t
  let z : ℂ := t * Complex.I
  let c := eval z (Lagrange.nodal Finset.univ (fun k => (x k : ℂ)))
  have hc : c ≠ 0 := Lagrange.eval_nodal_not_at_node (away x hx t)
  have hdet : (pencil d B t).det = c * query x (weights x) t (detTable d B x) :=
    reconstruct (diagonal d) B x hi hx t
  constructor
  · rw [hdet, mul_eq_zero, or_iff_right hc]
  intro _ i j
  let A := (diagonal d).updateRow j (Pi.single i 1)
  let D := B.updateRow j 0
  have hm : (pencil d B t).updateRow j (Pi.single i 1) = affine A D z := by
    ext r s
    by_cases hr : r = j
    · by_cases hs : s = i <;> simp [pencil, affine, A, D, updateRow_apply, hr, hs]
    · simp [pencil, affine, A, D, updateRow_apply, hr, z]
      by_cases he : r = s
      · subst s
        simp
      · rw [diagonal_apply_ne _ he, diagonal_apply_ne _ he, Complex.ofReal_zero]
  have ht : entryTable d B x i j = fun k => (x k • D + A).det := by
    funext k
    let M := samples d B x k
    have hs : Mᵀ = M := by
      unfold M samples
      rw [transpose_add, transpose_smul, diagonal_transpose, show Bᵀ = B from hB]
    have ha : M.adjugateᵀ = M.adjugate := by rw [adjugate_transpose, hs]
    have hij : entryTable d B x i j k = M.adjugate i j := by
      rcases le_total i j with h | h
      · simp [entryTable, min_eq_left h, max_eq_right h, M]
      · unfold entryTable
        rw [min_eq_right h, max_eq_left h]
        exact congrArg (fun N : Matrix (Fin n) (Fin n) ℝ => N i j) ha
    rw [hij, adjugate_apply]
    congr 1
    ext r s
    by_cases hr : r = j <;> simp [M, samples, A, D, updateRow_apply, hr]
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    adjugate_apply, hm, hdet, ht, show (affine A D z).det = _ from reconstruct A D x hi hx t]
  rw [mul_comm, ← div_eq_mul_inv, mul_div_mul_left _ _ hc]
