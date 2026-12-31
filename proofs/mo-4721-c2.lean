import OMAStatements.S_mo_4721_c2

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/- 在 X - Y 的正特征子空间上，X 是正定的。因此该子空间的维数至多为 X 的秩。 -/
private theorem card_pos_le_rank {X Y : Matrix (Fin n) (Fin n) ℂ}
    (h : (X - Y).IsHermitian) (hY : Y.PosSemidef) :
    Fintype.card {i : Fin n // 0 < h.eigenvalues i} ≤ X.rank := by
  let U : Matrix (Fin n) (Fin n) ℂ := h.eigenvectorUnitary
  let e : {i : Fin n // 0 < h.eigenvalues i} → Fin n := Subtype.val
  have hd : Uᴴ * X * U - Uᴴ * Y * U = diagonal (fun i => (h.eigenvalues i : ℂ)) := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    have he := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at he
    exact he
  have hp : ((Uᴴ * X * U).submatrix e e).PosDef := by
    rw [sub_eq_iff_eq_add.mp hd, submatrix_add, Pi.add_apply, Pi.add_apply,
      submatrix_diagonal _ e (show Function.Injective e from Subtype.val_injective)]
    apply PosDef.add_posSemidef
    · exact PosDef.diagonal fun i => Complex.zero_lt_real.mpr i.property
    · exact (hY.conjTranspose_mul_mul_same U).submatrix e
  calc
    _ = ((Uᴴ * X * U).submatrix e e).rank := (rank_of_isUnit _ hp.isUnit).symm
    _ ≤ (Uᴴ * X * U).rank := rank_submatrix_le _ _ _
    _ ≤ (Uᴴ * X).rank := rank_mul_le_left _ _
    _ ≤ X.rank := rank_mul_le_right _ _

/- 按特征值的正负部分分解 A。两部分各自的秩由相应的特征值个数控制。 -/
private theorem spectral_parts {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) :
    ∃ X Y : Matrix (Fin n) (Fin n) ℂ, X.PosSemidef ∧ Y.PosSemidef ∧
      X.rank ≤ Fintype.card {i : Fin n // 0 < h.eigenvalues i} ∧
      Y.rank ≤ Fintype.card {i : Fin n // h.eigenvalues i < 0} ∧ X - Y = A := by
  let U : Matrix (Fin n) (Fin n) ℂ := h.eigenvectorUnitary
  let D (d : Fin n → ℝ) := diagonal (fun i => ((max (d i) 0 : ℝ) : ℂ))
  let P (d : Fin n → ℝ) := U * D d * Uᴴ
  have hp (d : Fin n → ℝ) : (P d).PosSemidef := by
    apply PosSemidef.mul_mul_conjTranspose_same
    exact PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (le_max_right (d i) 0)
  have hr (d : Fin n → ℝ) : (P d).rank ≤ Fintype.card {i : Fin n // 0 < d i} := by
    calc
      _ ≤ (U * D d).rank := rank_mul_le_left _ _
      _ ≤ (D d).rank := rank_mul_le_right _ _
      _ = _ := by
        unfold D
        rw [rank_diagonal]
        apply Fintype.card_congr
        apply Equiv.subtypeEquivRight
        intro i
        simp only [ne_eq, Complex.ofReal_eq_zero, max_eq_right_iff, not_le]
  refine ⟨P h.eigenvalues, P (-h.eigenvalues), hp _, hp _, hr _, ?_, ?_⟩
  · simpa only [Pi.neg_apply, neg_pos] using hr (-h.eigenvalues)
  · have hd : D h.eigenvalues - D (-h.eigenvalues) =
        diagonal (fun i => (h.eigenvalues i : ℂ)) := by
      unfold D
      rw [diagonal_sub]
      apply congrArg diagonal
      funext i
      rw [Pi.neg_apply, ← Complex.ofReal_sub]
      rcases le_total 0 (h.eigenvalues i) with hi | hi
      · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
      · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]
    unfold P
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hd]
    exact h.spectral_theorem.symm

theorem OMA.solution : type_of% @OMA.S_mo_4721_c2.main := by
  intro n k H hH
  constructor
  · intro h X Y _ hx hY hmem
    by_contra hne
    have hk := (h (X - Y) hmem (sub_ne_zero.mpr hne)).1
    exact hx.not_ge (hk.trans (card_pos_le_rank (hH _ hmem) hY))
  · intro h A hA hne
    obtain ⟨X, Y, hX, hY, hx, hy, hxy⟩ := spectral_parts (hH A hA)
    have hmem : X - Y ∈ H := hxy.symm ▸ hA
    have hdiff : X ≠ Y := sub_ne_zero.mp (hxy ▸ hne)
    constructor
    · by_contra! hlt
      exact hdiff (h X Y hX (hx.trans_lt hlt) hY hmem)
    · by_contra! hlt
      have hrev : Y - X ∈ H := by simpa only [neg_sub] using H.neg_mem hmem
      exact hdiff (h Y X hY (hy.trans_lt hlt) hX hrev).symm
