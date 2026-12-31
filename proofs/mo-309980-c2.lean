import OMAStatements.S_mo_309980_c2

open Matrix Finset Equiv.Perm OMA.S_mo_309980_c2

variable {n : ℕ}

-- 替换列上的因子为 1，其余列中任何对角因子都会使整项消失。
private lemma weight_eq_sum (A : Matrix (Fin n) (Fin n) ℝ)
    (hz : ∀ i, A i i = 0) (k : Fin n) (s : ℤˣ) :
    matchingWeight A k s =
      ∑ σ ∈ (ofSign s : Finset (Equiv.Perm (Fin n))),
        ∏ i, (A.updateCol k (fun _ => 1)) (σ i) i := by
  unfold matchingWeight
  calc
    _ = ∑ σ ∈ (ofSign s : Finset (Equiv.Perm (Fin n))),
        ∏ i ∈ univ.erase k, A (σ i) i := by
      refine sum_subset (filter_subset _ _) ?_
      intro σ hσ hout
      by_contra hne
      apply hout
      refine mem_filter.mpr ⟨hσ, ?_⟩
      intro i hi hfix
      apply hne
      exact prod_eq_zero (mem_erase.mpr ⟨hi, mem_univ i⟩) (by rw [hfix, hz])
    _ = _ := by
      refine sum_congr rfl ?_
      intro σ _
      rw [← mul_prod_erase univ (fun i => (A.updateCol k (fun _ => 1)) (σ i) i)
        (mem_univ k), updateCol_self, one_mul]
      exact prod_congr rfl fun i hi => (updateCol_ne (mem_erase.mp hi).1).symm

private lemma weight_gap (A : Matrix (Fin n) (Fin n) ℝ)
    (hz : ∀ i, A i i = 0) (k : Fin n) :
    matchingWeight A k 1 - matchingWeight A k (-1) =
      A.cramer (fun _ => 1) k := by
  rw [weight_eq_sum A hz, weight_eq_sum A hz, cramer_apply, det_apply,
    ← ofSign_disjUnion, sum_disjUnion, sub_eq_add_neg, ← sum_neg_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun σ hσ => ?_) (sum_congr rfl fun σ hσ => ?_)
  · rw [mem_ofSign.mp hσ, one_smul]
  · rw [mem_ofSign.mp hσ, Units.neg_smul, one_smul]

-- 选取差值等于解向量正倍数的次序。若反向处处占优，解向量必处处非正。
private lemma compare_weights (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (x : Fin n → ℝ) (hx : A *ᵥ x = fun _ => 1)
    (p q : Fin n → ℝ) (d : ℝ) (hd : 0 < d) (gap : ∀ i, p i - q i = d * x i) :
    ((∀ i, 0 ≤ x i) ↔ (∀ i, q i ≤ p i) ∨ (∀ i, p i ≤ q i)) ∧
    ((∀ i, 0 < x i) ↔ (∀ i, q i < p i) ∨ (∀ i, p i < q i)) := by
  have weak (i) : q i ≤ p i ↔ 0 ≤ x i := by
    rw [← sub_nonneg, gap, mul_nonneg_iff_of_pos_left hd]
  have strict (i) : q i < p i ↔ 0 < x i := by
    rw [← sub_pos, gap, mul_pos_iff_of_pos_left hd]
  have impossible (h : ∀ j, p j ≤ q j) (i : Fin n) : False := by
    have hn (j) : x j ≤ 0 := le_of_not_gt fun ht => (h j).not_gt ((strict j).mpr ht)
    have he : (A *ᵥ x) i ≤ 0 := by
      rw [mulVec_apply_eq_sum]
      exact sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (ha i j) (hn j)
    rw [hx] at he
    exact one_pos.not_ge he
  constructor
  · constructor
    · exact fun h => Or.inl fun i => (weak i).mpr (h i)
    · rintro (h | h) i
      · exact (weak i).mp (h i)
      · exact (impossible h i).elim
  · constructor
    · exact fun h => Or.inl fun i => (strict i).mpr (h i)
    · rintro (h | h) i
      · exact (strict i).mp (h i)
      · exact (impossible (fun j => (h j).le) i).elim

theorem OMA.solution : type_of% @OMA.S_mo_309980_c2.main := by
  intro n A ha hz hdet
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  let x := A⁻¹ *ᵥ (fun _ => (1 : ℝ))
  have hx : A *ᵥ x = fun _ => 1 := by
    unfold x
    rw [mulVec_mulVec, A.mul_nonsing_inv hu, one_mulVec]
  have unique (P : ℝ → Prop) :
      (∃ y : Fin n → ℝ, (∀ i, P (y i)) ∧ A *ᵥ y = fun _ => 1) ↔ ∀ i, P (x i) := by
    refine ⟨?_, fun h => ⟨x, h, hx⟩⟩
    rintro ⟨y, hy, he⟩
    have hxy : x = y := by
      unfold x
      rw [← he, mulVec_mulVec, A.nonsing_inv_mul hu, one_mulVec]
    rwa [hxy]
  rw [unique (fun z => 0 ≤ z), unique (fun z => 0 < z)]
  let even := fun i => matchingWeight A i 1
  let odd := fun i => matchingWeight A i (-1)
  have gap (i) : even i - odd i = A.det * x i := by
    unfold even odd
    rw [weight_gap A hz, ← A.det_smul_inv_mulVec_eq_cramer _ hu]
    rfl
  rcases hdet.lt_or_gt with hd | hd
  · have rev (i) : odd i - even i = -A.det * x i := by
      rw [← neg_sub (even i), gap, neg_mul]
    simpa only [or_comm] using
      compare_weights A ha x hx odd even (-A.det) (neg_pos.mpr hd) rev
  · exact compare_weights A ha x hx even odd A.det hd gap
