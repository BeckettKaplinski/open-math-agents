import OMAStatements.S_mo_77549_c2

open Matrix OMA.S_mo_77549_c2

namespace RowSumCriterion

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}

private theorem moveAcross (h : Aᵀ = A) (x y : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h]

private theorem entryBound (ha : A.PosSemidef) (hd : ∀ i, A i i ≤ 1)
    (i j : Fin n) : A i j ≤ 1 := by
  have hs : Aᵀ = A := isHermitian_iff_isSymm.mp ha.isHermitian
  have hij : A j i = A i j := congrArg (fun M => M i j) hs
  have h := ha.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, mulVec_sub, mulVec_single_one, sub_dotProduct,
    single_dotProduct, Pi.sub_apply, col_apply, one_mul, hij] at h
  linarith [hd i, hd j]

private theorem criterion (ha : A.PosSemidef) (hb : IsMoorePenrose A B)
    (e : Fin n → ℝ) :
    e ⬝ᵥ (B *ᵥ e) ≤ (n : ℝ) ↔
      ((n : ℝ) • (A * A * A) - vecMulVec (A *ᵥ e) (A *ᵥ e)).PosSemidef := by
  have hs : Aᵀ = A := isHermitian_iff_isSymm.mp ha.isHermitian
  obtain ⟨haba, hbab, hab, hba⟩ := hb
  let v := B *ᵥ e
  have hv : A *ᵥ (Bᵀ *ᵥ v) = v := by
    rw [mulVec_mulVec, show A * Bᵀ = B * A by rw [transpose_mul, hs] at hba; exact hba]
    unfold v
    rw [mulVec_mulVec, hbab]
  have cross (x : Fin n → ℝ) :
      (A *ᵥ x) ⬝ᵥ (A *ᵥ v) = e ⬝ᵥ (A *ᵥ x) := by
    unfold v
    rw [mulVec_mulVec e, moveAcross hab, mulVec_mulVec, haba, dotProduct_comm]
  have energy : v ⬝ᵥ (A *ᵥ v) = e ⬝ᵥ v := by
    simpa only [hv] using cross (Bᵀ *ᵥ v)
  have symmTest :
      ((n : ℝ) • (A * A * A) - vecMulVec (A *ᵥ e) (A *ᵥ e)).IsHermitian := by
    apply isHermitian_iff_isSymm.mpr
    unfold IsSymm
    rw [transpose_sub, transpose_smul, transpose_mul, transpose_mul, hs,
      transpose_vecMulVec, mul_assoc]
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right symmTest]
  have form (x : Fin n → ℝ) :
      star x ⬝ᵥ (((n : ℝ) • (A * A * A) - vecMulVec (A *ᵥ e) (A *ᵥ e)) *ᵥ x) =
      (n : ℝ) * ((A *ᵥ x) ⬝ᵥ (A *ᵥ (A *ᵥ x))) - (e ⬝ᵥ (A *ᵥ x)) ^ 2 := by
    rw [star_trivial, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, show ∀ a b : ℝ, MulOpposite.op a • b = b * a from fun _ _ => rfl,
      ← mulVec_mulVec, ← mulVec_mulVec, moveAcross hs x, moveAcross hs e,
      dotProduct_comm x, pow_two]
  change e ⬝ᵥ v ≤ (n : ℝ) ↔ _
  constructor
  · intro h x
    rw [form]
    by_cases hn : n = 0
    · subst n
      simp [dotProduct]
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    let s := e ⬝ᵥ (A *ᵥ x)
    have rev : v ⬝ᵥ (A *ᵥ (A *ᵥ x)) = s := by
      rw [moveAcross hs, dotProduct_comm, cross]
    have hp := ha.dotProduct_mulVec_nonneg ((n : ℝ) • (A *ᵥ x) - s • v)
    simp only [star_trivial, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, cross, rev, energy] at hp
    apply nonneg_of_mul_nonneg_right _ hn'
    dsimp [s] at *
    linarith only [hp, mul_nonneg (sq_nonneg (e ⬝ᵥ (A *ᵥ x))) (sub_nonneg.mpr h)]
  · intro h
    have hp := h (Bᵀ *ᵥ v)
    rw [form, hv, energy] at hp
    by_contra! hgt
    have hpos : 0 < e ⬝ᵥ v := lt_of_le_of_lt (Nat.cast_nonneg n) hgt
    nlinarith

end RowSumCriterion

open RowSumCriterion

theorem OMA.solution : type_of% @OMA.S_mo_77549_c2.main := by
  intro n A B hb e
  constructor
  · rintro ⟨ha, hu, h⟩
    exact ⟨ha, fun i j => (hu i j).1, fun i => (hu i i).2, (criterion ha hb e).mp h⟩
  · rintro ⟨ha, hl, hd, h⟩
    exact ⟨ha, fun i j => ⟨hl i j, entryBound ha hd i j⟩, (criterion ha hb e).mpr h⟩
