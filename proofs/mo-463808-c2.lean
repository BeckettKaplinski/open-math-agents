import OMAStatements.S_mo_463808_c2

open Matrix OMA.S_mo_463808_c2

/-! ### Helper lemmas for almost Hamiltonian block matrices -/

private lemma charpoly_eval_eq_det {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (lam : ℂ) :
    M.charpoly.eval lam = (lam • (1 : Matrix m m ℂ) - M).det := by
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

private lemma det_one_sub_rank_one {n : ℕ} (u w : Fin n → ℂ) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.vecMulVec u w).det = 1 - dotProduct w u := by
  let U : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ => -u i
  let V : Matrix (Fin 1) (Fin n) ℂ := Matrix.of fun _ j => w j
  have heq : (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.vecMulVec u w = 1 + U * V := by
    ext i j
    simp [U, V, Matrix.vecMulVec_apply, Matrix.mul_apply, sub_eq_add_neg]
  rw [heq, Matrix.det_one_add_mul_comm U V, Matrix.det_unique]
  simp [U, V, Matrix.mul_apply, dotProduct, sub_eq_add_neg]

private lemma det_one_sub_rank_two {n : ℕ} (u₁ u₂ w₁ w₂ : Fin n → ℂ) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) -
        (Matrix.vecMulVec u₁ w₁ + Matrix.vecMulVec u₂ w₂)).det =
      (1 - dotProduct w₁ u₁) * (1 - dotProduct w₂ u₂) -
        dotProduct w₁ u₂ * dotProduct w₂ u₁ := by
  let U : Matrix (Fin n) (Fin 2) ℂ := Matrix.of fun i k => if k = 0 then -u₁ i else -u₂ i
  let V : Matrix (Fin 2) (Fin n) ℂ := Matrix.of fun k j => if k = 0 then w₁ j else w₂ j
  have heq : (1 : Matrix (Fin n) (Fin n) ℂ) -
      (Matrix.vecMulVec u₁ w₁ + Matrix.vecMulVec u₂ w₂) = 1 + U * V := by
    ext i j
    simp [U, V, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply]
    ring
  rw [heq, Matrix.det_one_add_mul_comm U V, Matrix.det_fin_two]
  have h00 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + V * U) 0 0 = 1 - dotProduct w₁ u₁ := by
    simp [U, V, Matrix.mul_apply, dotProduct, sub_eq_add_neg]
  have h11 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + V * U) 1 1 = 1 - dotProduct w₂ u₂ := by
    simp [U, V, Matrix.mul_apply, dotProduct, sub_eq_add_neg]
  have h01 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + V * U) 0 1 = -dotProduct w₁ u₂ := by
    simp [U, V, Matrix.mul_apply, dotProduct]
  have h10 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + V * U) 1 0 = -dotProduct w₂ u₁ := by
    simp [U, V, Matrix.mul_apply, dotProduct]
  rw [h00, h11, h01, h10]
  ring

private lemma det_blockN_eq {n : ℕ} (d : Fin n → ℂ) (B C : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ)
    (hreg : ∀ i : Fin n, lam ≠ d i ∧ lam ≠ -(starRingEnd ℂ (d i))) :
    (blockN d B C).charpoly.eval lam =
      diagChar d lam *
        ((1 : Matrix (Fin n) (Fin n) ℂ) -
          C * Matrix.of (fun i j => B i j / ((lam - d i) * (lam + starRingEnd ℂ (d j))))).det := by
  rw [charpoly_eval_eq_det]
  have hd1 : ∀ i : Fin n, lam - d i ≠ 0 := fun i => sub_ne_zero.mpr (hreg i).1
  have hd2 : ∀ i : Fin n, lam + starRingEnd ℂ (d i) ≠ 0 := fun i h =>
    (hreg i).2 (by linear_combination h)
  let D1 : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => lam - d i)
  let D1i : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => (lam - d i)⁻¹)
  let D2 : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => lam + starRingEnd ℂ (d i))
  let D2i : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => (lam + starRingEnd ℂ (d i))⁻¹)
  let R : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of (fun i j => B i j / ((lam - d i) * (lam + starRingEnd ℂ (d j))))
  have hD1_unit : IsUnit D1 := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd1 i)
  have hD1_inv : D1⁻¹ = D1i := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext i; exact mul_inv_cancel₀ (hd1 i)
  have hD2_mul : D2i * D2 = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext i; exact inv_mul_cancel₀ (hd2 i)
  have hmat : lam • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - blockN d B C =
      fromBlocks D1 (-B) (-C) D2 := by
    ext (i | i) (j | j) <;>
      simp [blockN, D1, D2, Matrix.diagonal_apply, Matrix.one_apply] <;> split_ifs <;> ring
  rw [hmat]
  let _ : Invertible D1 := hD1_unit.invertible
  have hinv_eq : ⅟D1 = D1i := by
    have : D1 * ⅟D1 = 1 := mul_invOf_self D1
    rw [← Matrix.inv_eq_right_inv this, hD1_inv]
  rw [Matrix.det_fromBlocks₁₁ D1 (-B) (-C) D2, hinv_eq]
  have hschur : D2 - (-C) * D1i * (-B) = (1 - C * R) * D2 := by
    have hR : R = D1i * B * D2i := by
      ext i j
      simp [R, D1i, D2i, Matrix.diagonal_mul, Matrix.mul_diagonal, div_eq_mul_inv]
      ring
    rw [hR, sub_mul, one_mul]
    simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc, hD2_mul, Matrix.mul_one]
  rw [hschur, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  simp [diagChar]
  ring

private lemma weinstein_line {n : ℕ} (d : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (u v : Fin n → ℂ) (t lam : ℂ)
    (hreg : ∀ i : Fin n, lam ≠ d i ∧ lam ≠ -(starRingEnd ℂ (d i))) :
    let C := Matrix.vecMulVec u (star v)
    let f := quadR d B v u lam
    let g := quadR d B u v lam
    let p := quadR d B u u lam
    let q := quadR d B v v lam
    (blockN d B (t • C + (1 - t) • C.conjTranspose)).charpoly.eval lam =
      diagChar d lam * (1 - (t * f + (1 - t) * g) + t * (1 - t) * (f * g - p * q)) := by
  intro C f g p q
  rw [det_blockN_eq d B _ lam hreg]
  congr 1
  let R : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of (fun i j => B i j / ((lam - d i) * (lam + starRingEnd ℂ (d j))))
  have hC1 : (t • C) * R = Matrix.vecMulVec (t • u) (fun j => ∑ k, star (v k) * R k j) := by
    ext i j
    simp [C, Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_; ring
  have hC2 : ((1 - t) • C.conjTranspose) * R =
      Matrix.vecMulVec ((1 - t) • v) (fun j => ∑ k, star (u k) * R k j) := by
    ext i j
    simp [C, Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_; ring
  rw [add_mul, hC1, hC2, det_one_sub_rank_two]
  have hdot : ∀ (x y : Fin n → ℂ),
      dotProduct (fun j => ∑ k, star (x k) * R k j) y = quadR d B x y lam := by
    intro x y
    simp only [dotProduct, quadR, R, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [RCLike.star_def, div_eq_mul_inv]; ring
  have hd_vu : dotProduct (fun j => ∑ k, star (v k) * R k j) (t • u) = t * f := by
    rw [dotProduct_smul, smul_eq_mul, hdot]
  have hd_uv : dotProduct (fun j => ∑ k, star (u k) * R k j) ((1 - t) • v) = (1 - t) * g := by
    rw [dotProduct_smul, smul_eq_mul, hdot]
  have hd_vv : dotProduct (fun j => ∑ k, star (v k) * R k j) ((1 - t) • v) = (1 - t) * q := by
    rw [dotProduct_smul, smul_eq_mul, hdot]
  have hd_uu : dotProduct (fun j => ∑ k, star (u k) * R k j) (t • u) = t * p := by
    rw [dotProduct_smul, smul_eq_mul, hdot]
  rw [hd_vu, hd_uv, hd_vv, hd_uu]
  ring

private lemma charpoly_conj_neg_conj {n : ℕ} (d : Fin n → ℂ) (B C : Matrix (Fin n) (Fin n) ℂ)
    (hB : B.conjTranspose = B) (lam : ℂ) :
    starRingEnd ℂ ((blockN d B C).charpoly.eval (-(starRingEnd ℂ lam))) =
      (blockM d B C).charpoly.eval lam := by
  rw [charpoly_eval_eq_det, charpoly_eval_eq_det]
  rw [RingHom.map_det]
  have h1 : (starRingEnd ℂ).mapMatrix
      ((-(starRingEnd ℂ lam)) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - blockN d B C) =
      (((-(starRingEnd ℂ lam)) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) -
        blockN d B C).conjTranspose)ᵀ := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.one_apply]; by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [h1, Matrix.det_transpose]
  let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℂ) (-1 : Matrix (Fin n) (Fin n) ℂ) 0
  let Pi : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    fromBlocks 0 (-1 : Matrix (Fin n) (Fin n) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) 0
  have hPP : P * Pi = 1 := by
    simp [P, Pi, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hdet_PP : P.det * Pi.det = 1 := by rw [← Matrix.det_mul, hPP, Matrix.det_one]
  have hconj_mat :
      P * (-( (-(starRingEnd ℂ lam)) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) -
        blockN d B C ).conjTranspose) * Pi =
      lam • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - blockM d B C := by
    have hneg_ct : -(((-(starRingEnd ℂ lam)) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) -
        blockN d B C).conjTranspose) =
        fromBlocks (lam • 1 + (diagonal d).conjTranspose) C.conjTranspose
          B (lam • 1 - diagonal d) := by
      ext (i | i) (j | j)
      · by_cases hij : i = j
        · subst hij; simp [blockN, Matrix.conjTranspose_apply]; ring
        · simp [hij, Ne.symm hij, blockN, Matrix.conjTranspose_apply]
      · simp [blockN, Matrix.conjTranspose_apply]
      · have := congrArg (fun M => M i j) hB
        simp only [Matrix.conjTranspose_apply] at this
        simp [blockN, Matrix.conjTranspose_apply, this]
      · by_cases hij : i = j
        · subst hij; simp [blockN, Matrix.conjTranspose_apply]; ring
        · simp [hij, Ne.symm hij, blockN, Matrix.conjTranspose_apply]
    rw [hneg_ct]
    simp [P, Pi, blockM, blockN, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;>
      (try by_cases hij : i = j) <;>
      simp_all [Matrix.conjTranspose_apply, sub_eq_add_neg]
  have heven : Even (Fintype.card (Fin n ⊕ Fin n)) := by
    simp [Fintype.card_sum]
  have hdet_neg :
      ((-( (-(starRingEnd ℂ lam)) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) -
        blockN d B C ).conjTranspose)).det =
      (((-(starRingEnd ℂ lam)) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) -
        blockN d B C).conjTranspose).det := by
    rw [Matrix.det_neg, heven.neg_one_pow, one_mul]
  calc (((-(starRingEnd ℂ lam)) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) -
          blockN d B C).conjTranspose).det
      = (-( (-(starRingEnd ℂ lam)) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) -
          blockN d B C ).conjTranspose).det := hdet_neg.symm
    _ = (P * (-( (-(starRingEnd ℂ lam)) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) -
          blockN d B C ).conjTranspose) * Pi).det := by
        rw [Matrix.det_mul, Matrix.det_mul]; linear_combination -hdet_PP *
          (-((-(starRingEnd ℂ lam)) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) -
            blockN d B C).conjTranspose).det
    _ = (lam • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - blockM d B C).det := by
        rw [hconj_mat]

private lemma quadR_conj_neg_conj {n : ℕ} (d : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (hB : B.conjTranspose = B) (x y : Fin n → ℂ) (lam : ℂ) :
    starRingEnd ℂ (quadR d B x y (-(starRingEnd ℂ lam))) = quadR d B y x lam := by
  simp only [quadR, map_sum, map_div₀, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, map_sub, map_add, map_neg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hBij : starRingEnd ℂ (B i j) = B j i := by
    have := congrArg (fun M => M j i) hB
    simpa [Matrix.conjTranspose_apply] using this
  rw [hBij]
  congr 1
  · ring
  · ring

private lemma diagChar_ne_zero {n : ℕ} (d : Fin n → ℂ) (lam : ℂ)
    (hreg : ∀ i : Fin n, lam ≠ d i ∧ lam ≠ -(starRingEnd ℂ (d i))) :
    diagChar d lam ≠ 0 := by
  apply mul_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hreg i).1
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => fun h => (hreg i).2 (by linear_combination h)

private lemma poly_eq_of_eq_off_finite {P Q : Polynomial ℂ} {S : Set ℂ} (hS : S.Finite)
    (heq : ∀ lam : ℂ, lam ∉ S → P.eval lam = Q.eval lam) : P = Q := by
  by_contra hne
  have hinf : (Set.univ \ S).Infinite := Set.infinite_univ.sdiff hS
  have hfin : {lam : ℂ | (P - Q).IsRoot lam}.Finite := by
    have h0 : P - Q ≠ 0 := sub_ne_zero.mpr hne
    exact (P - Q).roots.finite_toSet.subset (fun z hz => by
      simp [Polynomial.mem_roots h0, Polynomial.IsRoot] at hz ⊢; exact hz)
  have hsub : Set.univ \ S ⊆ {lam : ℂ | (P - Q).IsRoot lam} := fun z hz => by
    simp [Polynomial.IsRoot, Polynomial.eval_sub, heq z hz.2]
  exact hinf (hfin.subset hsub)

private lemma rank_one_eq_vecMulVec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (hC : C.rank = 1) :
    ∃ u v : Fin n → ℂ, u ≠ 0 ∧ v ≠ 0 ∧ C = Matrix.vecMulVec u (star v) := by
  have hfr : Module.finrank ℂ (LinearMap.range C.mulVecLin) = 1 := by
    simpa [Matrix.rank] using hC
  obtain ⟨⟨u, hu⟩, hu_ne_sub, hspan⟩ := finrank_eq_one_iff'.mp hfr
  have hu_ne : u ≠ 0 := fun h => hu_ne_sub (Subtype.ext h)
  have hcol : ∀ j : Fin n, ∃ c : ℂ, ∀ i : Fin n, C i j = u i * c := by
    intro j
    have hmem : C.mulVec (Pi.single j 1) ∈ LinearMap.range C.mulVecLin := ⟨Pi.single j 1, rfl⟩
    obtain ⟨c, hc⟩ := hspan ⟨C.mulVec (Pi.single j 1), hmem⟩
    refine ⟨c, fun i => ?_⟩
    have hi := congrFun (congrArg Subtype.val hc) i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply] at hi
    exact hi.symm.trans (mul_comm _ _)
  choose w hw using hcol
  let v : Fin n → ℂ := star w
  have hv_ne : v ≠ 0 := by
    intro h0
    have hw0 : w = 0 := by
      ext j; have := congrFun h0 j; simpa [v] using this
    have hC0 : C = 0 := by
      ext i j; rw [hw j i, hw0]; simp
    rw [hC0, Matrix.rank_zero] at hC
    exact zero_ne_one hC
  refine ⟨u, v, hu_ne, hv_ne, ?_⟩
  ext i j
  rw [hw j i]
  simp [Matrix.vecMulVec_apply, v]

private lemma comm_diag_support {n : ℕ} (d : Fin n → ℂ) (u v : Fin n → ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hcomm : diagonal d * Matrix.vecMulVec u (star v) = Matrix.vecMulVec u (star v) * diagonal d) :
    ∃ μ : ℂ, (∀ i : Fin n, u i ≠ 0 → d i = μ) ∧ (∀ j : Fin n, v j ≠ 0 → d j = μ) := by
  have hi0 : ∃ i₀ : Fin n, u i₀ ≠ 0 := Function.ne_iff.mp hu
  have hj0 : ∃ j₀ : Fin n, v j₀ ≠ 0 := Function.ne_iff.mp hv
  obtain ⟨i₀, hui₀⟩ := hi0
  obtain ⟨j₀, hvj₀⟩ := hj0
  have hentry : ∀ i j : Fin n, d i * (u i * star (v j)) = (u i * star (v j)) * d j := by
    intro i j
    have := congrArg (fun M => M i j) hcomm
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.vecMulVec_apply] using this
  refine ⟨d j₀, ?_, ?_⟩
  · intro i hui
    have h := hentry i j₀
    have hv_ne : star (v j₀) ≠ 0 := star_ne_zero.mpr hvj₀
    have hne : u i * star (v j₀) ≠ 0 := mul_ne_zero hui hv_ne
    exact mul_right_cancel₀ hne (by linear_combination h)
  · intro j hvj
    have h1 := hentry i₀ j
    have h2 := hentry i₀ j₀
    have hv_ne : star (v j) ≠ 0 := star_ne_zero.mpr hvj
    have hv0_ne : star (v j₀) ≠ 0 := star_ne_zero.mpr hvj₀
    have hd1 : d i₀ = d j := mul_right_cancel₀ (mul_ne_zero hui₀ hv_ne) (by linear_combination h1)
    have hd2 : d i₀ = d j₀ := mul_right_cancel₀ (mul_ne_zero hui₀ hv0_ne) (by linear_combination h2)
    exact hd1.symm.trans hd2

private lemma quadR_of_comm_support {n : ℕ} (d : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (μ lam : ℂ) (x y : Fin n → ℂ)
    (hx : ∀ i : Fin n, x i ≠ 0 → d i = μ) (hy : ∀ j : Fin n, y j ≠ 0 → d j = μ) :
    quadR d B x y lam = hermForm B x y / ((lam - μ) * (lam + starRingEnd ℂ μ)) := by
  simp only [quadR, hermForm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hxi : x i = 0
  · simp [hxi]
  · by_cases hyj : y j = 0
    · simp [hyj]
    · rw [hx i hxi, hy j hyj]

private lemma hermForm_conj_symm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (hB : B.conjTranspose = B) (x y : Fin n → ℂ) :
    starRingEnd ℂ (hermForm B x y) = hermForm B y x := by
  simp only [hermForm, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hBij : starRingEnd ℂ (B i j) = B j i := by
    have := congrArg (fun M => M j i) hB
    simpa [Matrix.conjTranspose_apply] using this
  rw [hBij]; ring

private lemma hermForm_eq_dotProduct {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    hermForm B x y = star x ⬝ᵥ B.mulVec y := by
  simp [hermForm, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

private lemma quadR_zero_of_mulVec_zero {n : ℕ} (d : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (μ lam : ℂ) (x y : Fin n → ℂ)
    (hx : ∀ i : Fin n, x i ≠ 0 → d i = μ) (hy : ∀ j : Fin n, y j ≠ 0 → d j = μ)
    (hBy : B.mulVec y = 0) :
    quadR d B x y lam = 0 := by
  rw [quadR_of_comm_support d B μ lam x y hx hy, hermForm_eq_dotProduct, hBy]
  simp

private lemma pole_set_finite {n : ℕ} (d : Fin n → ℂ) :
    {lam : ℂ | ¬ ∀ i : Fin n, lam ≠ d i ∧ lam ≠ -(starRingEnd ℂ (d i))}.Finite := by
  let S : Set ℂ := Set.range d ∪ Set.range (fun i => -(starRingEnd ℂ (d i)))
  have hfin : S.Finite := (Set.finite_range d).union (Set.finite_range _)
  refine hfin.subset fun lam hlam => ?_
  push Not at hlam
  obtain ⟨i, hi⟩ := hlam
  by_cases h1 : lam = d i
  · exact Or.inl ⟨i, h1.symm⟩
  · exact Or.inr ⟨i, (hi h1).symm⟩

private lemma exists_reg_point {n : ℕ} (d : Fin n → ℂ) (μ : ℂ) :
    ∃ lam : ℂ, (∀ i : Fin n, lam ≠ d i ∧ lam ≠ -(starRingEnd ℂ (d i))) ∧
      lam ≠ μ ∧ lam ≠ -(starRingEnd ℂ μ) := by
  have hfin : ({lam : ℂ | ¬ ∀ i : Fin n, lam ≠ d i ∧ lam ≠ -(starRingEnd ℂ (d i))} ∪
      {μ, -(starRingEnd ℂ μ)}).Finite :=
    (pole_set_finite d).union (Set.toFinite _)
  have hne : (Set.univ \ ({lam : ℂ | ¬ ∀ i : Fin n, lam ≠ d i ∧ lam ≠ -(starRingEnd ℂ (d i))} ∪
      {μ, -(starRingEnd ℂ μ)})).Nonempty :=
    (Set.infinite_univ.sdiff hfin).nonempty
  obtain ⟨lam, _, hnot⟩ := hne
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hnot
  exact ⟨lam, hnot.1, hnot.2.1, hnot.2.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_463808_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Weinstein-Aronszajn formulas for N and the affine line N_t
    intro n d B u v t lam hreg
    refine ⟨?_, weinstein_line d B u v t lam hreg⟩
    have h1 := weinstein_line d B u v 1 lam hreg
    simpa using h1
  · -- Part 2: Hermitian reflection identities for N, M, and H
    intro n d B C lam hB
    refine ⟨charpoly_conj_neg_conj d B C hB lam, ?_⟩
    have h := charpoly_conj_neg_conj d B (((2 : ℂ)⁻¹) • (C + C.conjTranspose)) hB lam
    have hsym : blockM d B (((2 : ℂ)⁻¹) • (C + C.conjTranspose)) = blockH d B C := by
      unfold blockM blockH blockN
      congr 1
      ext i j
      simp [Matrix.conjTranspose_apply, add_comm]; ring
    simpa only [blockH, hsym] using h
  · -- Part 3: Complete characterization of charpoly N = charpoly H and affine line invariance
    intro n d B u v hB
    dsimp only
    let C := Matrix.vecMulVec u (star v)
    have hiff1 : (blockN d B C).charpoly = (blockH d B C).charpoly ↔
        (∀ lam : ℂ, (∀ i : Fin n, lam ≠ d i ∧ lam ≠ -(starRingEnd ℂ (d i))) →
          quadR d B v u lam = quadR d B u v lam ∧
          (quadR d B v u lam) ^ 2 = quadR d B u u lam * quadR d B v v lam) := by
      constructor
      · intro hcp lam hreg
        have hdiff_eval : ∀ z : ℂ, (∀ i : Fin n, z ≠ d i ∧ z ≠ -(starRingEnd ℂ (d i))) →
            2 * (quadR d B v u z - quadR d B u v z) =
              quadR d B u u z * quadR d B v v z - quadR d B v u z * quadR d B u v z := by
          intro z hz
          have hN := weinstein_line d B u v 1 z hz
          have hH := weinstein_line d B u v (2 : ℂ)⁻¹ z hz
          dsimp only at hN hH
          have hHeq : (2 : ℂ)⁻¹ • Matrix.vecMulVec u (star v) + (1 - (2 : ℂ)⁻¹) • (Matrix.vecMulVec u (star v)).conjTranspose =
              (2 : ℂ)⁻¹ • (C + C.conjTranspose) := by
            rw [show (1 : ℂ) - (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num, smul_add]
          simp only [one_smul, sub_self, zero_smul, add_zero, one_mul, zero_mul] at hN
          rw [hHeq] at hH
          have hev : (blockN d B C).charpoly.eval z = (blockH d B C).charpoly.eval z := by
            rw [hcp]
          change (blockN d B C).charpoly.eval z =
            (blockN d B ((2 : ℂ)⁻¹ • (C + C.conjTranspose))).charpoly.eval z at hev
          rw [hN, hH] at hev
          have hcan := mul_left_cancel₀ (diagChar_ne_zero d z hz) hev
          linear_combination -4 * hcan
        have hreg' : ∀ i : Fin n, -(starRingEnd ℂ lam) ≠ d i ∧
            -(starRingEnd ℂ lam) ≠ -(starRingEnd ℂ (d i)) := by
          intro i
          refine ⟨fun h => (hreg i).2 ?_, fun h => (hreg i).1 ?_⟩
          · have := congrArg (fun z : ℂ => -(starRingEnd ℂ z)) h
            simpa using this
          · have := congrArg (fun z : ℂ => -(starRingEnd ℂ z)) h
            simpa using this
        have h1 := hdiff_eval lam hreg
        have h2 := congrArg (starRingEnd ℂ) (hdiff_eval (-(starRingEnd ℂ lam)) hreg')
        simp only [map_mul, map_sub, map_ofNat, quadR_conj_neg_conj d B hB] at h2
        have hfg : quadR d B v u lam = quadR d B u v lam := by
          linear_combination (h1 - h2) / 4
        refine ⟨hfg, ?_⟩
        rw [hfg] at h1 ⊢
        linear_combination h1
      · intro hcond
        refine poly_eq_of_eq_off_finite (pole_set_finite d) fun lam hlam => ?_
        have hreg : ∀ i : Fin n, lam ≠ d i ∧ lam ≠ -(starRingEnd ℂ (d i)) := by
          simpa using hlam
        obtain ⟨hfg, hsq⟩ := hcond lam hreg
        have hN := weinstein_line d B u v 1 lam hreg
        have hH := weinstein_line d B u v (2 : ℂ)⁻¹ lam hreg
        dsimp only at hN hH
        have hHeq : (2 : ℂ)⁻¹ • Matrix.vecMulVec u (star v) + (1 - (2 : ℂ)⁻¹) • (Matrix.vecMulVec u (star v)).conjTranspose =
            (2 : ℂ)⁻¹ • (C + C.conjTranspose) := by
          rw [show (1 : ℂ) - (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num, smul_add]
        simp only [one_smul, sub_self, zero_smul, add_zero, one_mul, zero_mul] at hN
        rw [hHeq] at hH
        change (blockN d B C).charpoly.eval lam =
          (blockN d B ((2 : ℂ)⁻¹ • (C + C.conjTranspose))).charpoly.eval lam
        rw [hN, hH]
        congr 1
        rw [← hfg]
        linear_combination -hsq / 4
    have hNM_iff : (blockN d B C).charpoly = (blockM d B C).charpoly ↔
        (∀ lam : ℂ, (∀ i : Fin n, lam ≠ d i ∧ lam ≠ -(starRingEnd ℂ (d i))) →
          quadR d B v u lam = quadR d B u v lam) := by
      constructor
      · intro hNM lam hreg
        have hN := weinstein_line d B u v 1 lam hreg
        have hM := weinstein_line d B u v 0 lam hreg
        dsimp only at hN hM
        simp only [one_smul, sub_self, zero_smul, add_zero, zero_add, one_mul, zero_mul, sub_zero] at hN hM
        have hev : (blockN d B C).charpoly.eval lam = (blockM d B C).charpoly.eval lam := by
          rw [hNM]
        change (blockN d B C).charpoly.eval lam = (blockN d B C.conjTranspose).charpoly.eval lam at hev
        rw [hN, hM] at hev
        have hcan := mul_left_cancel₀ (diagChar_ne_zero d lam hreg) hev
        linear_combination -hcan
      · intro hfg
        refine poly_eq_of_eq_off_finite (pole_set_finite d) fun lam hlam => ?_
        have hreg : ∀ i : Fin n, lam ≠ d i ∧ lam ≠ -(starRingEnd ℂ (d i)) := by
          simpa using hlam
        have hN := weinstein_line d B u v 1 lam hreg
        have hM := weinstein_line d B u v 0 lam hreg
        dsimp only at hN hM
        simp only [one_smul, sub_self, zero_smul, add_zero, zero_add, one_mul, zero_mul, sub_zero] at hN hM
        change (blockN d B C).charpoly.eval lam = (blockN d B C.conjTranspose).charpoly.eval lam
        rw [hN, hM, hfg lam hreg]
    refine ⟨hiff1, ?_, ?_⟩
    · rw [hiff1, hNM_iff]
      constructor
      · intro h; exact ⟨fun lam hr => (h lam hr).1, fun lam hr => (h lam hr).2⟩
      · rintro ⟨h1, h2⟩ lam hr; exact ⟨h1 lam hr, h2 lam hr⟩
    · intro hcp t
      have hcond := hiff1.mp hcp
      refine poly_eq_of_eq_off_finite (pole_set_finite d) fun lam hlam => ?_
      have hreg : ∀ i : Fin n, lam ≠ d i ∧ lam ≠ -(starRingEnd ℂ (d i)) := by
        simpa using hlam
      obtain ⟨hfg, hsq⟩ := hcond lam hreg
      have hN := weinstein_line d B u v 1 lam hreg
      have hT := weinstein_line d B u v t lam hreg
      dsimp only at hN hT
      simp only [one_smul, sub_self, zero_smul, add_zero, one_mul, zero_mul] at hN
      rw [hN, hT]
      congr 1
      rw [← hfg]
      linear_combination t * (1 - t) * hsq
  · -- Part 4: Rank-one characterization for C given via C.rank = 1
    intro n d B C hB hrank _
    obtain ⟨u, v, _, _, hCeq⟩ := rank_one_eq_vecMulVec C hrank
    constructor
    · intro hcp
      refine ⟨u, v, hCeq, ?_⟩
      intro lam hreg
      have hdiff_eval : ∀ z : ℂ, (∀ i : Fin n, z ≠ d i ∧ z ≠ -(starRingEnd ℂ (d i))) →
          2 * (quadR d B v u z - quadR d B u v z) =
            quadR d B u u z * quadR d B v v z - quadR d B v u z * quadR d B u v z := by
        intro z hz
        have hN := weinstein_line d B u v 1 z hz
        have hH := weinstein_line d B u v (2 : ℂ)⁻¹ z hz
        dsimp only at hN hH
        have hHeq : (2 : ℂ)⁻¹ • Matrix.vecMulVec u (star v) +
            (1 - (2 : ℂ)⁻¹) • (Matrix.vecMulVec u (star v)).conjTranspose =
            (2 : ℂ)⁻¹ • (C + C.conjTranspose) := by
          rw [← hCeq, show (1 : ℂ) - (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num, smul_add]
        simp only [one_smul, sub_self, zero_smul, add_zero, one_mul, zero_mul, ← hCeq] at hN
        rw [hHeq] at hH
        have hev : (blockN d B C).charpoly.eval z = (blockH d B C).charpoly.eval z := by rw [hcp]
        change (blockN d B C).charpoly.eval z =
          (blockN d B ((2 : ℂ)⁻¹ • (C + C.conjTranspose))).charpoly.eval z at hev
        rw [hN, hH] at hev
        have hcan := mul_left_cancel₀ (diagChar_ne_zero d z hz) hev
        linear_combination -4 * hcan
      have hreg' : ∀ i : Fin n, -(starRingEnd ℂ lam) ≠ d i ∧
          -(starRingEnd ℂ lam) ≠ -(starRingEnd ℂ (d i)) := by
        intro i
        refine ⟨fun h => (hreg i).2 ?_, fun h => (hreg i).1 ?_⟩
        · have := congrArg (fun z : ℂ => -(starRingEnd ℂ z)) h; simpa using this
        · have := congrArg (fun z : ℂ => -(starRingEnd ℂ z)) h; simpa using this
      have h1 := hdiff_eval lam hreg
      have h2 := congrArg (starRingEnd ℂ) (hdiff_eval (-(starRingEnd ℂ lam)) hreg')
      simp only [map_mul, map_sub, map_ofNat, quadR_conj_neg_conj d B hB] at h2
      have hfg : quadR d B v u lam = quadR d B u v lam := by linear_combination (h1 - h2) / 4
      refine ⟨hfg, ?_⟩
      rw [hfg] at h1 ⊢; linear_combination h1
    · rintro ⟨u', v', hC', hcond⟩
      refine poly_eq_of_eq_off_finite (pole_set_finite d) fun lam hlam => ?_
      have hreg : ∀ i : Fin n, lam ≠ d i ∧ lam ≠ -(starRingEnd ℂ (d i)) := by simpa using hlam
      obtain ⟨hfg, hsq⟩ := hcond lam hreg
      have hN := weinstein_line d B u' v' 1 lam hreg
      have hH := weinstein_line d B u' v' (2 : ℂ)⁻¹ lam hreg
      dsimp only at hN hH
      have hHeq : (2 : ℂ)⁻¹ • Matrix.vecMulVec u' (star v') +
          (1 - (2 : ℂ)⁻¹) • (Matrix.vecMulVec u' (star v')).conjTranspose =
          (2 : ℂ)⁻¹ • (C + C.conjTranspose) := by
        rw [← hC', show (1 : ℂ) - (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num, smul_add]
      simp only [one_smul, sub_self, zero_smul, add_zero, one_mul, zero_mul, ← hC'] at hN
      rw [hHeq] at hH
      change (blockN d B C).charpoly.eval lam =
        (blockN d B ((2 : ℂ)⁻¹ • (C + C.conjTranspose))).charpoly.eval lam
      rw [hN, hH]; congr 1; rw [← hfg]; linear_combination -hsq / 4
  · -- Part 5: Commuting case A C = C A
    intro n d B u v hB hu hv C hcomm
    change diagonal d * Matrix.vecMulVec u (star v) = Matrix.vecMulVec u (star v) * diagonal d at hcomm
    obtain ⟨μ, hsupp_u, hsupp_v⟩ := comm_diag_support d u v hu hv hcomm
    have hq_vu : ∀ lam : ℂ,
        quadR d B v u lam = hermForm B v u / ((lam - μ) * (lam + starRingEnd ℂ μ)) :=
      fun lam => quadR_of_comm_support d B μ lam v u hsupp_v hsupp_u
    have hq_uv : ∀ lam : ℂ,
        quadR d B u v lam = hermForm B u v / ((lam - μ) * (lam + starRingEnd ℂ μ)) :=
      fun lam => quadR_of_comm_support d B μ lam u v hsupp_u hsupp_v
    have hq_uu : ∀ lam : ℂ,
        quadR d B u u lam = hermForm B u u / ((lam - μ) * (lam + starRingEnd ℂ μ)) :=
      fun lam => quadR_of_comm_support d B μ lam u u hsupp_u hsupp_u
    have hq_vv : ∀ lam : ℂ,
        quadR d B v v lam = hermForm B v v / ((lam - μ) * (lam + starRingEnd ℂ μ)) :=
      fun lam => quadR_of_comm_support d B μ lam v v hsupp_v hsupp_v
    have hreal_iff : hermForm B v u = hermForm B u v ↔ (hermForm B v u).im = 0 := by
      rw [← hermForm_conj_symm B hB v u]
      exact ⟨fun h => by
        have := congrArg Complex.im h
        simp at this; linarith,
        fun h => Complex.ext rfl (by simp [h])⟩
    have hsym_iff : (∀ lam : ℂ,
        starRingEnd ℂ ((blockN d B C).charpoly.eval (-(starRingEnd ℂ lam))) =
          (blockN d B C).charpoly.eval lam) ↔ (hermForm B v u).im = 0 := by
      constructor
      · intro hsym
        obtain ⟨lam, hreg, hμ1, hμ2⟩ := exists_reg_point d μ
        have hd_ne : (lam - μ) * (lam + starRingEnd ℂ μ) ≠ 0 :=
          mul_ne_zero (sub_ne_zero.mpr hμ1) (fun h => hμ2 (by linear_combination h))
        have hM_eq : (blockM d B C).charpoly.eval lam = (blockN d B C).charpoly.eval lam := by
          rw [← charpoly_conj_neg_conj d B C hB lam, hsym lam]
        have hN := weinstein_line d B u v 1 lam hreg
        have hM := weinstein_line d B u v 0 lam hreg
        dsimp only at hN hM
        simp only [one_smul, sub_self, zero_smul, add_zero, zero_add, one_mul, zero_mul, sub_zero] at hN hM
        change (blockN d B C.conjTranspose).charpoly.eval lam =
          (blockN d B C).charpoly.eval lam at hM_eq
        rw [hM, hN] at hM_eq
        have hcan := mul_left_cancel₀ (diagChar_ne_zero d lam hreg) hM_eq
        have hqeq : quadR d B v u lam = quadR d B u v lam := by linear_combination hcan
        rw [hq_vu, hq_uv] at hqeq
        exact hreal_iff.mp (div_left_inj' hd_ne |>.mp hqeq)
      · intro him lam
        rw [charpoly_conj_neg_conj d B C hB lam]
        have hfg : hermForm B v u = hermForm B u v := hreal_iff.mpr him
        have hcp : (blockN d B C).charpoly = (blockM d B C).charpoly := by
          refine poly_eq_of_eq_off_finite (pole_set_finite d) fun z hz => ?_
          have hreg : ∀ i : Fin n, z ≠ d i ∧ z ≠ -(starRingEnd ℂ (d i)) := by simpa using hz
          have hN := weinstein_line d B u v 1 z hreg
          have hM := weinstein_line d B u v 0 z hreg
          dsimp only at hN hM
          simp only [one_smul, sub_self, zero_smul, add_zero, zero_add, one_mul, zero_mul, sub_zero] at hN hM
          change (blockN d B C).charpoly.eval z = (blockN d B C.conjTranspose).charpoly.eval z
          rw [hN, hM, hq_vu, hq_uv, hfg]
        rw [hcp]
    have hH_iff : (blockN d B C).charpoly = (blockH d B C).charpoly ↔
        (hermForm B v u).im = 0 ∧
        (hermForm B v u) ^ 2 = hermForm B u u * hermForm B v v := by
      have hcond_eq :
          (∀ lam : ℂ, (∀ i : Fin n, lam ≠ d i ∧ lam ≠ -(starRingEnd ℂ (d i))) →
            quadR d B v u lam = quadR d B u v lam ∧
            (quadR d B v u lam) ^ 2 = quadR d B u u lam * quadR d B v v lam) ↔
          ((hermForm B v u).im = 0 ∧
            (hermForm B v u) ^ 2 = hermForm B u u * hermForm B v v) := by
        constructor
        · intro h
          obtain ⟨lam, hreg, hμ1, hμ2⟩ := exists_reg_point d μ
          have hd_ne : (lam - μ) * (lam + starRingEnd ℂ μ) ≠ 0 :=
            mul_ne_zero (sub_ne_zero.mpr hμ1) (fun h0 => hμ2 (by linear_combination h0))
          obtain ⟨h1, h2⟩ := h lam hreg
          rw [hq_vu, hq_uv] at h1
          rw [hq_vu, hq_uu, hq_vv] at h2
          refine ⟨hreal_iff.mp ((div_left_inj' hd_ne).mp h1), ?_⟩
          have hd2 : ((lam - μ) * (lam + starRingEnd ℂ μ)) ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
          rw [div_pow, div_mul_div_comm, ← sq] at h2
          exact (div_left_inj' hd2).mp h2
        · rintro ⟨him, hsq⟩ lam _
          rw [hq_vu, hq_uv, hq_uu, hq_vv, hreal_iff.mpr him]
          refine ⟨rfl, ?_⟩
          rw [div_pow, div_mul_div_comm, ← sq, ← hreal_iff.mpr him, hsq]
      rw [← hcond_eq]
      constructor
      · intro hcp lam hreg
        have hdiff_eval : ∀ z : ℂ, (∀ i : Fin n, z ≠ d i ∧ z ≠ -(starRingEnd ℂ (d i))) →
            2 * (quadR d B v u z - quadR d B u v z) =
              quadR d B u u z * quadR d B v v z - quadR d B v u z * quadR d B u v z := by
          intro z hz
          have hN := weinstein_line d B u v 1 z hz
          have hH := weinstein_line d B u v (2 : ℂ)⁻¹ z hz
          dsimp only at hN hH
          have hHeq : (2 : ℂ)⁻¹ • Matrix.vecMulVec u (star v) + (1 - (2 : ℂ)⁻¹) • (Matrix.vecMulVec u (star v)).conjTranspose =
              (2 : ℂ)⁻¹ • (C + C.conjTranspose) := by
            rw [show (1 : ℂ) - (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num, smul_add]
          simp only [one_smul, sub_self, zero_smul, add_zero, one_mul, zero_mul] at hN
          rw [hHeq] at hH
          have hev : (blockN d B C).charpoly.eval z = (blockH d B C).charpoly.eval z := by rw [hcp]
          change (blockN d B C).charpoly.eval z =
            (blockN d B ((2 : ℂ)⁻¹ • (C + C.conjTranspose))).charpoly.eval z at hev
          rw [hN, hH] at hev
          have hcan := mul_left_cancel₀ (diagChar_ne_zero d z hz) hev
          linear_combination -4 * hcan
        have hreg' : ∀ i : Fin n, -(starRingEnd ℂ lam) ≠ d i ∧
            -(starRingEnd ℂ lam) ≠ -(starRingEnd ℂ (d i)) := by
          intro i
          refine ⟨fun h => (hreg i).2 ?_, fun h => (hreg i).1 ?_⟩
          · have := congrArg (fun z : ℂ => -(starRingEnd ℂ z)) h; simpa using this
          · have := congrArg (fun z : ℂ => -(starRingEnd ℂ z)) h; simpa using this
        have h1 := hdiff_eval lam hreg
        have h2 := congrArg (starRingEnd ℂ) (hdiff_eval (-(starRingEnd ℂ lam)) hreg')
        simp only [map_mul, map_sub, map_ofNat, quadR_conj_neg_conj d B hB] at h2
        have hfg : quadR d B v u lam = quadR d B u v lam := by linear_combination (h1 - h2) / 4
        refine ⟨hfg, ?_⟩
        rw [hfg] at h1 ⊢; linear_combination h1
      · intro hcond
        refine poly_eq_of_eq_off_finite (pole_set_finite d) fun lam hlam => ?_
        have hreg : ∀ i : Fin n, lam ≠ d i ∧ lam ≠ -(starRingEnd ℂ (d i)) := by simpa using hlam
        obtain ⟨hfg, hsq⟩ := hcond lam hreg
        have hN := weinstein_line d B u v 1 lam hreg
        have hH := weinstein_line d B u v (2 : ℂ)⁻¹ lam hreg
        dsimp only at hN hH
        have hHeq : (2 : ℂ)⁻¹ • Matrix.vecMulVec u (star v) + (1 - (2 : ℂ)⁻¹) • (Matrix.vecMulVec u (star v)).conjTranspose =
            (2 : ℂ)⁻¹ • (C + C.conjTranspose) := by
          rw [show (1 : ℂ) - (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num, smul_add]
        simp only [one_smul, sub_self, zero_smul, add_zero, one_mul, zero_mul] at hN
        rw [hHeq] at hH
        change (blockN d B C).charpoly.eval lam =
          (blockN d B ((2 : ℂ)⁻¹ • (C + C.conjTranspose))).charpoly.eval lam
        rw [hN, hH]; congr 1; rw [← hfg]; linear_combination -hsq / 4
    refine ⟨hsym_iff, hH_iff, ?_, ?_⟩
    · intro hker
      rw [hH_iff]
      rcases hker with hBu | hBv
      · have hvu : hermForm B v u = 0 := by rw [hermForm_eq_dotProduct, hBu]; simp
        have huu : hermForm B u u = 0 := by rw [hermForm_eq_dotProduct, hBu]; simp
        simp [hvu, huu]
      · have huv : hermForm B u v = 0 := by rw [hermForm_eq_dotProduct, hBv]; simp
        have hvu : hermForm B v u = 0 := by
          rw [← hermForm_conj_symm B hB u v, huv, map_zero]
        have hvv : hermForm B v v = 0 := by rw [hermForm_eq_dotProduct, hBv]; simp
        simp [hvu, hvv]
    · intro hpd hnonherm hcp
      obtain ⟨him, hsq⟩ := hH_iff.mp hcp
      have hvv_pos : 0 < (hermForm B v v).re := by
        rw [hermForm_eq_dotProduct]
        exact hpd v hv
      have hvv_real : hermForm B v v = ((hermForm B v v).re : ℂ) := by
        apply Complex.ext
        · simp
        · have hc : starRingEnd ℂ (hermForm B v v) = hermForm B v v :=
            hermForm_conj_symm B hB v v
          have him_eq := congrArg Complex.im hc
          rw [Complex.conj_im] at him_eq
          rw [Complex.ofReal_im]; linarith
      have hvv_ne : hermForm B v v ≠ 0 := by
        rw [hvv_real]
        exact_mod_cast ne_of_gt hvv_pos
      let r : ℝ := (hermForm B v u).re / (hermForm B v v).re
      have hvu_real : hermForm B v u = ((hermForm B v u).re : ℂ) :=
        Complex.ext rfl (by simp [him])
      have huv_real : hermForm B u v = ((hermForm B v u).re : ℂ) := by
        rw [← hermForm_conj_symm B hB v u, hvu_real]; simp
      have hzero : star (u - (r : ℂ) • v) ⬝ᵥ B.mulVec (u - (r : ℂ) • v) = 0 := by
        rw [← hermForm_eq_dotProduct]
        have hexp : hermForm B (u - (r : ℂ) • v) (u - (r : ℂ) • v) =
            hermForm B u u - (r : ℂ) * hermForm B u v - (r : ℂ) * hermForm B v u +
              (r : ℂ) ^ 2 * hermForm B v v := by
          simp only [hermForm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
            Complex.conj_ofReal]
          have : ∀ i j : Fin n,
              (starRingEnd ℂ (u i) - (r : ℂ) * starRingEnd ℂ (v i)) * B i j *
                (u j - (r : ℂ) * v j) =
              starRingEnd ℂ (u i) * B i j * u j -
                (r : ℂ) * (starRingEnd ℂ (u i) * B i j * v j) -
                (r : ℂ) * (starRingEnd ℂ (v i) * B i j * u j) +
                (r : ℂ) ^ 2 * (starRingEnd ℂ (v i) * B i j * v j) := fun i j => by ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hexp]
        have hr_mul : (r : ℂ) * hermForm B v v = hermForm B v u := by
          rw [hvv_real, hvu_real]
          push_cast [r]
          field_simp [ne_of_gt hvv_pos]
        have h1 : hermForm B u u * hermForm B v v = (hermForm B v u) ^ 2 := hsq.symm
        have hdiv : hermForm B u u = (hermForm B v u) ^ 2 / hermForm B v v := by
          have := congrArg (fun z : ℂ => z / hermForm B v v) h1
          rwa [mul_div_cancel_right₀ _ hvv_ne] at this
        rw [hdiv, huv_real, ← hvu_real, ← hr_mul]
        field_simp [hvv_ne]
        ring
      have hur : u - (r : ℂ) • v = 0 := by
        by_contra hne
        have hpos := hpd (u - (r : ℂ) • v) hne
        rw [hzero] at hpos
        simp at hpos
      have hu_eq : u = (r : ℂ) • v := sub_eq_zero.mp hur
      apply hnonherm
      ext i j
      change starRingEnd ℂ (u j * star (v i)) = u i * star (v j)
      rw [hu_eq]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, RCLike.star_def,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
  · -- Part 6: Explicit n = 2 counterexample to A C = C A implying imaginary-axis symmetry
    let d : Fin 2 → ℂ := 0
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; -Complex.I, 0]
    let u : Fin 2 → ℂ := ![1, 0]
    let v : Fin 2 → ℂ := ![0, 1]
    let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec u (star v)
    let μ : ℂ := ((1 - Complex.I) / (Real.sqrt 2 : ℂ))
    refine ⟨d, B, C, μ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp only [B, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, Complex.star_def, map_neg, Complex.conj_I, neg_neg]
    · have hCeq : C = !![0, 1; 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp only [C, u, v, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, star_zero, star_one, mul_zero, zero_mul, mul_one]
      rw [hCeq]
      have hfr : Module.finrank ℂ (LinearMap.range (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ).mulVecLin) = 1 := by
        refine finrank_eq_one_iff'.mpr ⟨⟨![1, 0], ⟨![0, 1], by
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩⟩, ?_, ?_⟩
        · intro h; have := congrFun (congrArg Subtype.val h) 0; simp at this
        · rintro ⟨w, x, rfl⟩
          refine ⟨x 1, Subtype.ext ?_⟩
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simpa [Matrix.rank] using hfr
    · intro h
      have h01 : Cᴴ 0 1 = C 0 1 := congrArg (fun M => M 0 1) h
      rw [Matrix.conjTranspose_apply] at h01
      simp only [C, u, v, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_zero, star_one, mul_zero, mul_one, star_zero] at h01
      exact zero_ne_one h01
    · simp [d]
    · have hμ2 : μ ^ 2 = -Complex.I := by
        have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
          norm_cast; exact Real.sq_sqrt (by norm_num)
        have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
        dsimp only [μ]
        rw [div_pow, hsq]
        rw [show (1 - Complex.I) ^ 2 = -2 * Complex.I by rw [sq]; ring_nf; rw [Complex.I_sq]; ring]
        ring
      have hμ_ne : μ ≠ 0 := by
        intro h0; rw [h0] at hμ2; exact Complex.I_ne_zero (by simpa using hμ2.symm)
      have hreg : ∀ i : Fin 2, μ ≠ d i ∧ μ ≠ -(starRingEnd ℂ (d i)) := fun i => by
        simp [d, hμ_ne]
      have hcp := weinstein_line d B u v 1 μ hreg
      simp only [one_smul, sub_self, zero_smul, add_zero, one_mul, zero_mul] at hcp
      have hf : quadR d B v u μ = -Complex.I / μ ^ 2 := by
        simp only [quadR, d, B, u, v, Fin.sum_univ_two, Pi.zero_apply, map_zero, sub_zero,
          add_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_one, one_mul, mul_one, mul_zero, zero_div, zero_add]
        rw [pow_two]
      have hev : (blockN d B C).charpoly.eval μ = 0 := by
        rw [hcp, hf, hμ2]
        simp
      have hdet0 : (μ • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) - blockN d B C).det = 0 := by
        rw [← charpoly_eval_eq_det]; exact hev
      rw [spectrum.mem_iff]
      intro hu_spec
      have hdet_u := (Matrix.isUnit_iff_isUnit_det _).mp hu_spec
      have hdet_eq : (algebraMap ℂ (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) μ -
          blockN d B C).det = 0 := by
        simpa [Algebra.algebraMap_eq_smul_one] using hdet0
      exact hdet_u.ne_zero hdet_eq
    · have hμ2 : (-(starRingEnd ℂ μ)) ^ 2 = Complex.I := by
        have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
          norm_cast; exact Real.sq_sqrt (by norm_num)
        dsimp only [μ]
        simp only [map_div₀, map_sub, map_one, Complex.conj_I, Complex.conj_ofReal, sub_neg_eq_add]
        rw [neg_sq, div_pow, hsq]
        rw [show (1 + Complex.I) ^ 2 = 2 * Complex.I by rw [sq]; ring_nf; rw [Complex.I_sq]; ring]
        ring
      have hμ_ne : -(starRingEnd ℂ μ) ≠ 0 := by
        intro h0; rw [h0] at hμ2; exact Complex.I_ne_zero (by simpa using hμ2.symm)
      have hreg : ∀ i : Fin 2, -(starRingEnd ℂ μ) ≠ d i ∧
          -(starRingEnd ℂ μ) ≠ -(starRingEnd ℂ (d i)) := fun i => by
        simp [d, hμ_ne]
      have hcp := weinstein_line d B u v 1 (-(starRingEnd ℂ μ)) hreg
      simp only [one_smul, sub_self, zero_smul, add_zero, one_mul, zero_mul] at hcp
      have hf : quadR d B v u (-(starRingEnd ℂ μ)) = -Complex.I / (-(starRingEnd ℂ μ)) ^ 2 := by
        simp only [quadR, d, B, u, v, Fin.sum_univ_two, Pi.zero_apply, map_zero, sub_zero,
          add_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_one, one_mul, mul_one, mul_zero, zero_div, zero_add]
        rw [pow_two]
      have hdc : diagChar d (-(starRingEnd ℂ μ)) ≠ 0 := diagChar_ne_zero d _ hreg
      have hev_ne : (blockN d B C).charpoly.eval (-(starRingEnd ℂ μ)) ≠ 0 := by
        rw [hcp, hf, hμ2]
        have : -Complex.I / Complex.I = -1 := by field_simp [Complex.I_ne_zero]
        rw [this]
        exact mul_ne_zero hdc (by norm_num)
      rw [spectrum.mem_iff, not_not, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      have hdet_eq : (algebraMap ℂ (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (-(starRingEnd ℂ μ)) -
          blockN d B C).det = (blockN d B C).charpoly.eval (-(starRingEnd ℂ μ)) := by
        rw [charpoly_eval_eq_det]
        simp [Algebra.algebraMap_eq_smul_one]
      rw [hdet_eq]
      exact hev_ne
  · -- Part 7: Parent statement verbatim
    intro n d B C hB _ _ μ hμ
    rw [spectrum.mem_iff] at hμ ⊢
    intro hM
    apply hμ
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet0
    have hevN : (blockN d B C).charpoly.eval μ = 0 := by
      rw [charpoly_eval_eq_det]
      simpa [blockN, Algebra.algebraMap_eq_smul_one] using hdet0
    have hevM : (blockM d B C).charpoly.eval (-(starRingEnd ℂ μ)) = 0 := by
      rw [← charpoly_conj_neg_conj d B C hB (-(starRingEnd ℂ μ))]
      simp [hevN]
    have hdetM : (algebraMap ℂ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (-(starRingEnd ℂ μ)) -
        blockM d B C).det = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, ← charpoly_eval_eq_det]
      exact hevM
    have hMu := (Matrix.isUnit_iff_isUnit_det _).mp hM
    exact hMu.ne_zero hdetM
