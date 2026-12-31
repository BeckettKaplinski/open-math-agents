import OMAStatements.S_mo_130562_c2

/-! # Proof of `mo-130562-c2`

1. Jacobi's complementary minor identity via a single block-matrix multiplication
   `fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * fromBlocks (A⁻¹)₁₁ 0 (A⁻¹)₂₁ 1 = fromBlocks 1 A₁₂ 0 A₂₂`.
2. Complementary-minor characterization immediately from (1) and `α = ∅`.
3. Expansion `det (t • 1 - A) = ∑ α, t ^ αᶜ.card * (-1) ^ α.card * det (principalSub A α)`
   implies `A.charpoly = A⁻¹.charpoly` and the palindromic/antipalindromic coefficient identity.
4. Direct `2 × 2` computation over all 4 subsets of `Fin 2`.
5. Diagonal similarity multiplies row/col entries by `d i * (d j)⁻¹`, preserving every principal
   minor; involutory (`A⁻¹ = A`) and orthogonal (`A⁻¹ = Aᵀ`) cases follow from `det_transpose`.
6. Explicit `3 × 3` verification for `mo130562Family a b` (`b ≠ 0`) across all 8 subsets of `Fin 3`,
   plus `(A * A) 1 0 = a` (ruling out involutory conjugates) and `(Bᵀ * B) 0 1 = (d 1)⁻¹ * a * d 0`
   (ruling out matrices diagonally similar to orthogonal matrices).
-/

open OMA.S_mo_130562_c2 Matrix BigOperators

namespace Mo130562Proof

private theorem jacobi_complementary_minor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hdet : IsUnit A.det) (α : Finset (Fin n)) :
    (principalSub A⁻¹ α).det = (principalSub A αᶜ).det / A.det := by
  let e : (α ⊕ (αᶜ : Finset (Fin n))) ≃ Fin n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i =>
        if hi : i ∈ α then Sum.inl ⟨i, hi⟩
        else Sum.inr ⟨i, Finset.mem_compl.mpr hi⟩
      left_inv := by
        rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · simp [hi]
        · have hni : i ∉ α := Finset.mem_compl.mp hi
          simp [hni]
      right_inv := fun i => by
        by_cases hi : i ∈ α <;> simp [hi] }
  let A11 : Matrix α α ℝ := A.submatrix Subtype.val Subtype.val
  let A12 : Matrix α (αᶜ : Finset (Fin n)) ℝ := A.submatrix Subtype.val Subtype.val
  let A21 : Matrix (αᶜ : Finset (Fin n)) α ℝ := A.submatrix Subtype.val Subtype.val
  let A22 : Matrix (αᶜ : Finset (Fin n)) (αᶜ : Finset (Fin n)) ℝ := A.submatrix Subtype.val Subtype.val
  let B11 : Matrix α α ℝ := A⁻¹.submatrix Subtype.val Subtype.val
  let B21 : Matrix (αᶜ : Finset (Fin n)) α ℝ := A⁻¹.submatrix Subtype.val Subtype.val
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hmul : Matrix.fromBlocks A11 A12 A21 A22 * Matrix.fromBlocks B11 0 B21 1 =
      Matrix.fromBlocks 1 A12 0 A22 := by
    rw [Matrix.fromBlocks_multiply]
    have h11 : A11 * B11 + A12 * B21 = 1 := by
      ext i j
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i.val j.val) hAAinv
      simp only [Matrix.mul_apply, Matrix.one_apply, Subtype.coe_inj] at h
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, A11, A12, B11, B21,
        Matrix.submatrix_apply]
      rw [← h, Finset.sum_coe_sort α (fun k => A i.val k * A⁻¹ k j.val),
        Finset.sum_coe_sort αᶜ (fun k => A i.val k * A⁻¹ k j.val),
        ← Finset.sum_union (disjoint_compl_right : Disjoint α αᶜ),
        Finset.union_compl]
    have h21 : A21 * B11 + A22 * B21 = 0 := by
      ext i j
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i.val j.val) hAAinv
      have hne : i.val ≠ j.val := fun heq => (Finset.mem_compl.mp i.prop) (heq ▸ j.prop)
      simp only [Matrix.mul_apply, Matrix.one_apply, hne, ↓reduceIte] at h
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, A21, A22, B11, B21,
        Matrix.submatrix_apply]
      rw [← h, Finset.sum_coe_sort α (fun k => A i.val k * A⁻¹ k j.val),
        Finset.sum_coe_sort αᶜ (fun k => A i.val k * A⁻¹ k j.val),
        ← Finset.sum_union (disjoint_compl_right : Disjoint α αᶜ),
        Finset.union_compl]
    simp only [h11, h21, Matrix.mul_zero, Matrix.mul_one, zero_add]
  have hblocks : Matrix.fromBlocks A11 A12 A21 A22 = A.submatrix e e := by
    ext (i | i) (j | j) <;> rfl
  have hdet_eq := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hblocks, Matrix.det_submatrix_equiv_self e A,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one, mul_one, one_mul] at hdet_eq
  exact (eq_div_iff (isUnit_iff_ne_zero.mp hdet)).mpr (by rw [mul_comm]; exact hdet_eq)

private theorem char_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hdet : IsUnit A.det) :
    SameInvPrincipalMinors A ↔
      (A.det = 1 ∨ A.det = -1) ∧
      ∀ α : Finset (Fin n), (principalSub A α).det = A.det * (principalSub A αᶜ).det := by
  have hne : A.det ≠ 0 := isUnit_iff_ne_zero.mp hdet
  constructor
  · intro h
    have h0 := h ∅
    rw [jacobi_complementary_minor A hdet ∅] at h0
    have hdet_empty : ∀ M : Matrix (Fin n) (Fin n) ℝ, (principalSub M ∅).det = 1 := fun M => by
      simp [principalSub]
    have hdet_univ : (principalSub A ∅ᶜ).det = A.det := by
      let e : (∅ᶜ : Finset (Fin n)) ≃ Fin n :=
        { toFun := Subtype.val
          invFun := fun i => ⟨i, by simp⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      change (A.submatrix e e).det = A.det
      exact Matrix.det_submatrix_equiv_self e A
    rw [hdet_empty A, Finset.compl_empty] at h0
    have hdet_univ' : (principalSub A Finset.univ).det = A.det := by
      rw [← Finset.compl_empty]
      exact hdet_univ
    have hsq : A.det * A.det = 1 := by
      have hfull := h Finset.univ
      rw [jacobi_complementary_minor A hdet Finset.univ, Finset.compl_univ,
        hdet_empty A, hdet_univ'] at hfull
      exact (eq_div_iff hne).mp hfull
    have hpm : A.det = 1 ∨ A.det = -1 := by
      have hfac : (A.det - 1) * (A.det + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    refine ⟨hpm, fun α => ?_⟩
    have hα := h α
    rw [jacobi_complementary_minor A hdet α] at hα
    rcases hpm with h1 | hm1
    · rw [h1] at hα ⊢; linarith
    · rw [hm1] at hα ⊢; linarith
  · rintro ⟨hpm, hcomp⟩ α
    rw [jacobi_complementary_minor A hdet α, hcomp α]
    rcases hpm with h1 | hm1
    · simp [h1]
    · simp [hm1]; ring

private theorem det_scalar_sub_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A).det =
      ∑ α : Finset (Fin n), t ^ αᶜ.card * (-1 : ℝ) ^ α.card * (principalSub A α).det := by
  rw [Matrix.det_apply']
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A) (σ i) i =
        ∑ α : Finset (Fin n),
          (∏ i ∈ α, (-A (σ i) i)) * (∏ i ∈ αᶜ, if σ i = i then t else 0) := by
    intro σ
    have heq : (fun i : Fin n => (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A) (σ i) i) =
        fun i => (-A (σ i) i) + (if σ i = i then t else 0) := by
      funext i
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      ring
    rw [heq, Finset.prod_add]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [Finset.sdiff_eq_inter_compl, Finset.univ_inter]
  simp_rw [hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hfix : ∀ σ : Equiv.Perm (Fin n),
      (∏ i ∈ αᶜ, if σ i = i then t else 0) =
        if (∀ i, i ∉ α → σ i = i) then t ^ αᶜ.card else 0 := by
    intro σ
    by_cases h : ∀ i, i ∉ α → σ i = i
    · rw [if_pos h]
      calc ∏ i ∈ αᶜ, (if σ i = i then t else 0)
          = ∏ _ ∈ αᶜ, t := Finset.prod_congr rfl fun i hi => by
              rw [if_pos (h i (Finset.mem_compl.mp hi))]
        _ = t ^ αᶜ.card := by simp
    · rw [if_neg h]
      push Not at h
      obtain ⟨i, hi, hne⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_compl.mpr hi) (if_neg hne)
  simp_rw [hfix]
  let emb : Equiv.Perm α → Equiv.Perm (Fin n) := fun τ =>
    Equiv.Perm.ofSubtype τ
  have hsub_sum : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, i ∉ α → σ i = i),
      (Equiv.Perm.sign σ : ℝ) * ((∏ i ∈ α, (-A (σ i) i)) * t ^ αᶜ.card) =
      t ^ αᶜ.card * (-1 : ℝ) ^ α.card * (principalSub A α).det := by
    have hbij : ∑ τ : Equiv.Perm α,
        (Equiv.Perm.sign (emb τ) : ℝ) * ((∏ i ∈ α, (-A (emb τ i) i)) * t ^ αᶜ.card) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, i ∉ α → σ i = i),
          (Equiv.Perm.sign σ : ℝ) * ((∏ i ∈ α, (-A (σ i) i)) * t ^ αᶜ.card) := by
      refine Finset.sum_nbij emb ?_ ?_ ?_ (fun _ _ => rfl)
      · intro τ _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi
        exact Equiv.Perm.ofSubtype_apply_of_not_mem τ hi
      · intro τ1 _ τ2 _ heq
        refine Equiv.ext fun x => Subtype.ext ?_
        have hx := congrArg (fun σ : Equiv.Perm (Fin n) => σ x.val) heq
        simpa [emb, Equiv.Perm.ofSubtype_apply_of_mem] using hx
      · intro σ hσ
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have hmem : ∀ x : α, σ x.val ∈ α := fun x => by
          by_contra hn
          have h1 := hσ (σ x.val) hn
          have h2 : σ x.val = x.val := σ.injective h1
          rw [h2] at hn
          exact hn x.prop
        have hmem_inv : ∀ x : α, σ⁻¹ x.val ∈ α := fun x => by
          by_contra hn
          have h1 := hσ (σ⁻¹ x.val) hn
          have h2 : σ⁻¹ x.val = x.val := by simpa using h1.symm
          rw [h2] at hn
          exact hn x.prop
        let τ : Equiv.Perm α :=
          { toFun := fun x => ⟨σ x.val, hmem x⟩
            invFun := fun x => ⟨σ⁻¹ x.val, hmem_inv x⟩
            left_inv := fun x => Subtype.ext (σ.left_inv x.val)
            right_inv := fun x => Subtype.ext (σ.right_inv x.val) }
        refine ⟨τ, Finset.mem_univ _, ?_⟩
        ext i
        by_cases hi : i ∈ α
        · simp [emb, τ, Equiv.Perm.ofSubtype_apply_of_mem _ hi]
        · simp [emb, Equiv.Perm.ofSubtype_apply_of_not_mem _ hi, hσ i hi]
    rw [← hbij]
    have hsign_emb : ∀ τ : Equiv.Perm α, Equiv.Perm.sign (emb τ) = Equiv.Perm.sign τ :=
      fun τ => Equiv.Perm.sign_ofSubtype τ
    have hprod_emb : ∀ τ : Equiv.Perm α,
        ∏ i ∈ α, (-A (emb τ i) i) = (-1 : ℝ) ^ α.card * ∏ x : α, A (τ x).val x.val := by
      intro τ
      rw [← Finset.prod_coe_sort α (fun i => -A (emb τ i) i)]
      simp_rw [show ∀ x : α, -A (emb τ x.val) x.val = (-1 : ℝ) * A (τ x).val x.val from
        fun x => by simp [emb, Equiv.Perm.ofSubtype_apply_of_mem _ x.prop]]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    simp_rw [hsign_emb, hprod_emb]
    rw [Matrix.det_apply']
    simp only [principalSub, Matrix.submatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    ring
  rw [← hsub_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : ∀ i, i ∉ α → σ i = i <;> simp [h]

private theorem charpoly_eval_eq_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    A.charpoly.eval t = (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A).det := by
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.charmatrix_apply, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

private theorem charpoly_props {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hdet : IsUnit A.det) (hsame : SameInvPrincipalMinors A) :
    A.charpoly = A⁻¹.charpoly ∧
    ∀ k : ℕ, k ≤ n →
      A.charpoly.coeff k = (-1 : ℝ) ^ n * A.det * A.charpoly.coeff (n - k) := by
  have heq : A.charpoly = A⁻¹.charpoly := by
    apply Polynomial.funext
    intro t
    rw [charpoly_eval_eq_det, charpoly_eval_eq_det, det_scalar_sub_eq_sum, det_scalar_sub_eq_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [hsame α]
  refine ⟨heq, ?_⟩
  let Q : Polynomial ℝ := ∑ k ∈ Finset.range (n + 1),
    Polynomial.monomial k (A.charpoly.coeff (n - k))
  have hQ_coeff : ∀ k : ℕ, k ≤ n → Q.coeff k = A.charpoly.coeff (n - k) := by
    intro k hk
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hnk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnk
  have hdeg : A.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hQ_eval : ∀ t : ℝ, t ≠ 0 → t ^ n * A.charpoly.eval t⁻¹ = Q.eval t := by
    intro t ht
    have hP : A.charpoly.eval t⁻¹ =
        ∑ j ∈ Finset.range (n + 1), A.charpoly.coeff j * (t⁻¹) ^ j := by
      rw [Polynomial.eval_eq_sum_range, hdeg]
    rw [hP, Finset.mul_sum]
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    refine Finset.sum_nbij (fun j => n - j) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (by omega)
    · intro j1 hj1 j2 hj2 heq'
      have h1 := Finset.mem_range.mp hj1
      have h2 := Finset.mem_range.mp hj2
      dsimp only at heq'
      omega
    · intro k hk
      have h := Finset.mem_range.mp hk
      exact ⟨n - k, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro j hj
      have h := Finset.mem_range.mp hj
      have hsub : n - (n - j) = j := by omega
      rw [hsub]
      have htpow : t ^ n * (t⁻¹) ^ j = t ^ (n - j) := by
        rw [inv_pow, mul_comm, show t ^ n = t ^ j * t ^ (n - j) by
          rw [← pow_add, show j + (n - j) = n by omega]]
        field_simp [pow_ne_zero j ht]
      calc t ^ n * (A.charpoly.coeff j * (t⁻¹) ^ j)
          = A.charpoly.coeff j * (t ^ n * (t⁻¹) ^ j) := by ring
        _ = A.charpoly.coeff j * t ^ (n - j) := by rw [htpow]
  have hrec_eval : ∀ t : ℝ, t ≠ 0 →
      A.charpoly.eval t = (-1 : ℝ) ^ n * A.det * Q.eval t := by
    intro t ht
    rw [← hQ_eval t ht]
    conv_lhs => rw [heq]
    rw [charpoly_eval_eq_det, charpoly_eval_eq_det]
    have hmat : t • (1 : Matrix (Fin n) (Fin n) ℝ) - A⁻¹ =
        (-t • A⁻¹) * (t⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) - A) := by
      rw [mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.nonsing_inv_mul A hdet, smul_smul]
      simp [ht, sub_eq_add_neg, add_comm]
    rw [hmat, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin]
    have hdet_inv : A⁻¹.det = A.det⁻¹ := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have hpm : A.det = 1 ∨ A.det = -1 := ((char_iff A hdet).mp hsame).1
    have hinv_eq : A.det⁻¹ = A.det := by
      rcases hpm with h1 | hm1
      · simp [h1]
      · simp [hm1]
    rw [hdet_inv, hinv_eq]
    ring
  have hpoly : A.charpoly = Polynomial.C ((-1 : ℝ) ^ n * A.det) * Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m + 1 : ℝ))
      (fun m1 m2 h => by
        have h' : ((m1 + 1 : ℕ) : ℝ) = ((m2 + 1 : ℕ) : ℝ) := by push_cast; exact h
        exact Nat.succ.inj (by exact_mod_cast h'))
      (fun m => ?_))
    have hm : (m + 1 : ℝ) ≠ 0 := by positivity
    simp [Polynomial.eval_mul, Polynomial.eval_C, hrec_eval (m + 1 : ℝ) hm]
  intro k hk
  conv_lhs => rw [hpoly]
  rw [Polynomial.coeff_C_mul, hQ_coeff k hk]

private theorem n2_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (hdet : IsUnit A.det) :
    SameInvPrincipalMinors A ↔
      (A.det = 1 ∧ A 0 0 = A 1 1) ∨ (A.det = -1 ∧ A * A = 1) := by
  rw [char_iff A hdet]
  have hdet2 : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  have hsub0 : (principalSub A {0}).det = A 0 0 := by
    have e : ({0} : Finset (Fin 2)) ≃ Fin 1 :=
      { toFun := fun _ => 0, invFun := fun _ => ⟨0, by simp⟩
        left_inv := fun ⟨x, hx⟩ => by simp at hx; subst hx; rfl
        right_inv := fun x => Subsingleton.elim _ _ }
    simp [principalSub]
  have hsub1 : (principalSub A {1}).det = A 1 1 := by
    have e : ({1} : Finset (Fin 2)) ≃ Fin 1 :=
      { toFun := fun _ => 0, invFun := fun _ => ⟨1, by simp⟩
        left_inv := fun ⟨x, hx⟩ => by simp at hx; subst hx; rfl
        right_inv := fun x => Subsingleton.elim _ _ }
    simp [principalSub]
  have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  have hcu : (Finset.univ : Finset (Fin 2))ᶜ = ∅ := by decide
  have hce : (∅ : Finset (Fin 2))ᶜ = Finset.univ := by decide
  have hdu : (principalSub A Finset.univ).det = A.det := by
    let e : (Finset.univ : Finset (Fin 2)) ≃ Fin 2 :=
      { toFun := Subtype.val, invFun := fun i => ⟨i, Finset.mem_univ _⟩
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl }
    change (A.submatrix e e).det = A.det
    exact Matrix.det_submatrix_equiv_self e A
  have hde : (principalSub A ∅).det = 1 := by simp [principalSub]
  constructor
  · rintro ⟨hpm, hcomp⟩
    have h0 := hcomp {0}
    rw [hc0, hsub0, hsub1] at h0
    rcases hpm with h1 | hm1
    · left; exact ⟨h1, by rw [h1] at h0; linarith⟩
    · right
      refine ⟨hm1, ?_⟩
      have htr : A 0 0 + A 1 1 = 0 := by rw [hm1] at h0; linarith
      have hA11 : A 1 1 = -A 0 0 := by linarith
      rw [hm1, hA11] at hdet2
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hA11] <;> linarith
  · intro h
    rcases h with ⟨h1, hdiag⟩ | ⟨hm1, hsq⟩
    · refine ⟨Or.inl h1, fun α => ?_⟩
      have hα : α = ∅ ∨ α = {0} ∨ α = {1} ∨ α = Finset.univ := by
        fin_cases α <;> decide
      rcases hα with rfl | rfl | rfl | rfl
      · rw [hce, hde, hdu, h1, one_mul]
      · rw [hc0, hsub0, hsub1, h1, one_mul, hdiag]
      · rw [hc1, hsub1, hsub0, h1, one_mul, hdiag]
      · rw [hcu, hdu, hde, h1, mul_one]
    · have htr : A 0 0 + A 1 1 = 0 := by
        have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hsq
        have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hsq
        have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) hsq
        have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) hsq
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
        by_cases h01z : A 0 1 = 0
        · by_cases h10z : A 1 0 = 0
          · rw [h01z, h10z] at hdet2
            have ha2 : A 0 0 ^ 2 = 1 := by nlinarith
            have hd2 : A 1 1 ^ 2 = 1 := by nlinarith
            nlinarith
          · nlinarith
        · nlinarith
      refine ⟨Or.inr hm1, fun α => ?_⟩
      have hα : α = ∅ ∨ α = {0} ∨ α = {1} ∨ α = Finset.univ := by
        fin_cases α <;> decide
      rcases hα with rfl | rfl | rfl | rfl
      · rw [hce, hde, hdu, hm1]; norm_num
      · rw [hc0, hsub0, hsub1, hm1]; linarith
      · rw [hc1, hsub1, hsub0, hm1]; linarith
      · rw [hcu, hdu, hde, hm1]; norm_num

private theorem principalSub_diag_sim {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) (α : Finset (Fin n)) :
    (principalSub (Matrix.diagonal d * B * Matrix.diagonal (fun i => (d i)⁻¹)) α).det =
      (principalSub B α).det := by
  have heq : principalSub (Matrix.diagonal d * B * Matrix.diagonal (fun i => (d i)⁻¹)) α =
      Matrix.diagonal (fun i : α => d i.val) * principalSub B α *
        Matrix.diagonal (fun i : α => (d i.val)⁻¹) := by
    ext i j
    simp [principalSub, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hinv : (∏ i : α, d i.val) * (∏ i : α, (d i.val)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (hd i.val)
  calc (∏ i : α, d i.val) * (principalSub B α).det * (∏ i : α, (d i.val)⁻¹)
      = ((∏ i : α, d i.val) * (∏ i : α, (d i.val)⁻¹)) * (principalSub B α).det := by ring
    _ = (principalSub B α).det := by rw [hinv, one_mul]

private theorem diag_sim_suff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (_hdet : IsUnit A.det)
    (hB : ∃ B : Matrix (Fin n) (Fin n) ℝ, IsUnit B.det ∧
      (B⁻¹ = B ∨ B⁻¹ = B.transpose) ∧ IsDiagSimilar A B) :
    SameInvPrincipalMinors A := by
  obtain ⟨B, hBdet, hcase, d, hd, hA⟩ := hB
  have hD1 : IsUnit (Matrix.diagonal d).det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  have hD2 : IsUnit (Matrix.diagonal (fun i => (d i)⁻¹)).det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hd i))
  have hDD : Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one
    exact mul_inv_cancel₀ (hd _)
  have hDD' : Matrix.diagonal (fun i => (d i)⁻¹) * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one
    exact inv_mul_cancel₀ (hd _)
  have hAinv : A⁻¹ = Matrix.diagonal d * B⁻¹ * Matrix.diagonal (fun i => (d i)⁻¹) := by
    have hmul : A * (Matrix.diagonal d * B⁻¹ * Matrix.diagonal (fun i => (d i)⁻¹)) = 1 := by
      rw [hA]
      calc Matrix.diagonal d * B * Matrix.diagonal (fun i => (d i)⁻¹) *
              (Matrix.diagonal d * B⁻¹ * Matrix.diagonal (fun i => (d i)⁻¹))
          = Matrix.diagonal d * (B * (Matrix.diagonal (fun i => (d i)⁻¹) * Matrix.diagonal d) * B⁻¹) *
              Matrix.diagonal (fun i => (d i)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal d * (B * B⁻¹) * Matrix.diagonal (fun i => (d i)⁻¹) := by
              rw [hDD', Matrix.mul_one]
        _ = 1 := by rw [Matrix.mul_nonsing_inv B hBdet, Matrix.mul_one, hDD]
    have hleft : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A _hdet
    calc A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = A⁻¹ * (A * (Matrix.diagonal d * B⁻¹ * Matrix.diagonal (fun i => (d i)⁻¹))) := by rw [hmul]
      _ = (A⁻¹ * A) * (Matrix.diagonal d * B⁻¹ * Matrix.diagonal (fun i => (d i)⁻¹)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d * B⁻¹ * Matrix.diagonal (fun i => (d i)⁻¹) := by
            rw [hleft, Matrix.one_mul]
  intro α
  conv_lhs => rw [hA]
  conv_rhs => rw [hAinv]
  rw [principalSub_diag_sim B d hd α, principalSub_diag_sim B⁻¹ d hd α]
  rcases hcase with hinv | htr
  · rw [hinv]
  · rw [htr]
    change (principalSub B α).det = ((principalSub B α).transpose).det
    rw [Matrix.det_transpose]

private theorem mo130562_family_props (a b : ℝ) (hb : b ≠ 0) :
    IsUnit (mo130562Family a b).det ∧
    SameInvPrincipalMinors (mo130562Family a b) ∧
    (a ≠ 0 → ∀ B : Matrix (Fin 3) (Fin 3) ℝ, IsUnit B.det →
      (B⁻¹ = B ∨ B⁻¹ = B.transpose) → ¬ IsDiagSimilar (mo130562Family a b) B) := by
  set A := mo130562Family a b
  have hdetA : A.det = 1 := by
    rw [Matrix.det_fin_three]
    simp [A, mo130562Family, hb]
  have hdet_u : IsUnit A.det := by rw [hdetA]; exact isUnit_one
  let C : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, b⁻¹], ![0, 1, -a * b⁻¹], ![-b, 0, 0]]
  have hAC : A * C = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [A, C, mo130562Family, hb]
  have hAinv : A⁻¹ = C := by
    have hleft : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet_u
    calc A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = A⁻¹ * (A * C) := by rw [hAC]
      _ = (A⁻¹ * A) * C := (Matrix.mul_assoc _ _ _).symm
      _ = C := by rw [hleft, Matrix.one_mul]
  have hsame : SameInvPrincipalMinors A := by
    intro α
    rw [hAinv]
    have hα : α = ∅ ∨ α = {0} ∨ α = {1} ∨ α = {2} ∨
        α = {0, 1} ∨ α = {0, 2} ∨ α = {1, 2} ∨ α = Finset.univ := by
      fin_cases α <;> decide
    have hdet1 : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3),
        (principalSub M {x}).det = M x x := fun M x => by
      have e : ({x} : Finset (Fin 3)) ≃ Fin 1 :=
        { toFun := fun _ => 0, invFun := fun _ => ⟨x, by simp⟩
          left_inv := fun ⟨y, hy⟩ => by simp at hy; subst hy; rfl
          right_inv := fun y => Subsingleton.elim _ _ }
      simp [principalSub]
    have hdet2 : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3) (hxy : x ≠ y),
        (principalSub M {x, y}).det = M x x * M y y - M x y * M y x := fun M x y hxy => by
      let e : ({x, y} : Finset (Fin 3)) ≃ Fin 2 :=
        { toFun := fun z => if z.val = x then 0 else 1
          invFun := fun i => if i = 0 then ⟨x, by simp⟩ else ⟨y, by simp⟩
          left_inv := fun ⟨z, hz⟩ => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> simp [hxy.symm]
          right_inv := fun i => by fin_cases i <;> simp [hxy.symm] }
      have h := Matrix.det_submatrix_equiv_self e.symm (principalSub M {x, y})
      rw [← h, Matrix.det_fin_two]
      simp [e, principalSub]
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [principalSub]
    · rw [hdet1 A 0, hdet1 C 0]; simp [A, C, mo130562Family]
    · rw [hdet1 A 1, hdet1 C 1]; simp [A, C, mo130562Family]
    · rw [hdet1 A 2, hdet1 C 2]; simp [A, C, mo130562Family]
    · rw [hdet2 A 0 1 (by decide), hdet2 C 0 1 (by decide)]; simp [A, C, mo130562Family]
    · rw [hdet2 A 0 2 (by decide), hdet2 C 0 2 (by decide)]; simp [A, C, mo130562Family, hb]
    · rw [hdet2 A 1 2 (by decide), hdet2 C 1 2 (by decide)]; simp [A, C, mo130562Family]
    · let e : (Finset.univ : Finset (Fin 3)) ≃ Fin 3 :=
        { toFun := Subtype.val, invFun := fun i => ⟨i, Finset.mem_univ _⟩
          left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl }
      change (A.submatrix e e).det = (C.submatrix e e).det
      rw [Matrix.det_submatrix_equiv_self e A, Matrix.det_submatrix_equiv_self e C,
        Matrix.det_fin_three, Matrix.det_fin_three]
      simp [A, C, mo130562Family, hb]
  refine ⟨hdet_u, hsame, fun ha B hBdet hcase ⟨d, hd, hsim⟩ => ?_⟩
  have hDD : Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one
    exact mul_inv_cancel₀ (hd _)
  have hDD' : Matrix.diagonal (fun i => (d i)⁻¹) * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one
    exact inv_mul_cancel₀ (hd _)
  rcases hcase with hinv | htr
  · have hBsq : B * B = 1 := by
      have := Matrix.mul_nonsing_inv B hBdet
      rwa [hinv] at this
    have hAsq : A * A = 1 := by
      rw [hsim]
      calc Matrix.diagonal d * B * Matrix.diagonal (fun i => (d i)⁻¹) *
              (Matrix.diagonal d * B * Matrix.diagonal (fun i => (d i)⁻¹))
          = Matrix.diagonal d * (B * (Matrix.diagonal (fun i => (d i)⁻¹) * Matrix.diagonal d) * B) *
              Matrix.diagonal (fun i => (d i)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal d * (B * B) * Matrix.diagonal (fun i => (d i)⁻¹) := by
              rw [hDD', Matrix.mul_one]
        _ = 1 := by rw [hBsq, Matrix.mul_one, hDD]
    have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 0) hAsq
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h10
    simp [A, mo130562Family] at h10
    exact ha h10
  · have hBorth : B.transpose * B = 1 := by
      have := Matrix.nonsing_inv_mul B hBdet
      rwa [htr] at this
    have hBeq : B = Matrix.diagonal (fun i => (d i)⁻¹) * A * Matrix.diagonal d := by
      rw [hsim]
      calc B = 1 * B * 1 := by simp
        _ = (Matrix.diagonal (fun i => (d i)⁻¹) * Matrix.diagonal d) * B *
              (Matrix.diagonal (fun i => (d i)⁻¹) * Matrix.diagonal d) := by rw [hDD']
        _ = Matrix.diagonal (fun i => (d i)⁻¹) *
              (Matrix.diagonal d * B * Matrix.diagonal (fun i => (d i)⁻¹)) * Matrix.diagonal d := by
              simp only [Matrix.mul_assoc]
    have hB_entry : ∀ i j, B i j = (d i)⁻¹ * A i j * d j := fun i j => by
      rw [hBeq, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) hBorth
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h01
    simp only [Matrix.transpose_apply, hB_entry] at h01
    simp [A, mo130562Family, hd 0, hd 1, ha] at h01

end Mo130562Proof

theorem OMA.solution : type_of% @OMA.S_mo_130562_c2.main :=
  ⟨fun _ A hdet α => Mo130562Proof.jacobi_complementary_minor A hdet α,
   fun _ A hdet => Mo130562Proof.char_iff A hdet,
   fun _ A hdet hsame => Mo130562Proof.charpoly_props A hdet hsame,
   fun A hdet => Mo130562Proof.n2_iff A hdet,
   fun _ A hdet hB => Mo130562Proof.diag_sim_suff A hdet hB,
   fun a b hb => Mo130562Proof.mo130562_family_props a b hb⟩
