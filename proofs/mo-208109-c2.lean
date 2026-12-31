import OMAStatements.S_mo_208109_c2

open Matrix hiding J
open MeasureTheory
open OMA.S_mo_208109_c2
open scoped RealInnerProductSpace

namespace OMA.DistanceProof

variable {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))

private lemma hermD : (D x).IsHermitian :=
  IsHermitian.ext fun i j => by simp [D, dist_comm (x j) (x i)]

private lemma hermH : (H x).IsHermitian := (hermD x).hadamard (hermD x)

private lemma H_apply (i j : Fin n) : H x i j = (D x i j) ^ 2 := by simp [H, sq]

private lemma psdOnes : (allOnes n).PosSemidef := by
  simpa [allOnes, Matrix.vecMulVec, star_trivial] using
    (Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin n => (1 : ℝ)))

private lemma symmVec {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian)
    (v : Fin n → ℝ) : v ᵥ* A = A *ᵥ v := by
  rw [← mulVec_transpose, (isHermitian_iff_isSymm.mp h).eq]

private lemma form_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosSemidef)
    (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
  simpa only [star_trivial] using h.dotProduct_mulVec_nonneg v

private lemma schurH (A : Matrix (Fin n) (Fin n) ℝ) :
    H x ⊙ A = diagonal (fun i => ‖x i‖ ^ 2) * A + A * diagonal (fun i => ‖x i‖ ^ 2)
      - (2 : ℝ) • (gram ℝ x ⊙ A) := by
  ext i j
  simp only [hadamard_apply, H_apply, D, of_apply, dist_eq_norm, norm_sub_sq_real,
    Matrix.sub_apply, Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul, gram_apply]
  ring

private lemma schurH_le {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.PosSemidef)
    {v : Fin n → ℝ} (hv : A *ᵥ v = 0) : v ⬝ᵥ ((H x ⊙ A) *ᵥ v) ≤ 0 := by
  have h := form_nonneg ((posSemidef_gram ℝ x).hadamard ha) v
  rw [schurH, sub_mulVec, add_mulVec, ← mulVec_mulVec, hv, mulVec_zero, zero_add,
    ← mulVec_mulVec, smul_mulVec, dotProduct_sub, dotProduct_mulVec, symmVec ha.1, hv,
    zero_dotProduct, dotProduct_smul, smul_eq_mul]
  linarith

private lemma dot_pos {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  simpa only [star_trivial] using (dotProduct_star_self_pos_iff.mpr hv)

private lemma shift_lower {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b : ℝ) (hb : ∀ i, b ≤ hA.eigenvalues i) : (A - b • (1 : Matrix _ _ ℝ)).PosSemidef := by
  refine posSemidef_iff_isHermitian_and_spectrum_nonneg.mpr
    ⟨hA.sub (isHermitian_one.smul (star_trivial _)), ?_⟩
  intro r hr
  have hm : r + b ∈ spectrum ℝ A := by
    rw [spectrum.mem_iff, map_add, Algebra.algebraMap_eq_smul_one (R := ℝ) b]
    rw [spectrum.mem_iff] at hr
    rwa [show algebraMap ℝ _ r + b • (1 : Matrix (Fin n) (Fin n) ℝ) - A =
      algebraMap ℝ _ r - (A - b • 1) by abel]
  rw [hA.spectrum_real_eq_range_eigenvalues] at hm
  obtain ⟨i, hi⟩ := hm
  change 0 ≤ r
  linarith [hb i]

private lemma shift_upper {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b : ℝ) (hb : ∀ i, hA.eigenvalues i ≤ b) : (b • (1 : Matrix _ _ ℝ) - A).PosSemidef := by
  refine posSemidef_iff_isHermitian_and_spectrum_nonneg.mpr
    ⟨(isHermitian_one.smul (star_trivial _)).sub hA, ?_⟩
  intro r hr
  have hm : b - r ∈ spectrum ℝ A := by
    rw [spectrum.mem_iff, map_sub, Algebra.algebraMap_eq_smul_one (R := ℝ) b]
    rw [spectrum.mem_iff] at hr
    rw [show b • (1 : Matrix (Fin n) (Fin n) ℝ) - algebraMap ℝ _ r - A =
      -(algebraMap ℝ _ r - (b • 1 - A)) by abel, IsUnit.neg_iff]
    exact hr
  rw [hA.spectrum_real_eq_range_eigenvalues] at hm
  obtain ⟨i, hi⟩ := hm
  change 0 ≤ r
  linarith [hb i]

private noncomputable def K (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => ((D x i j) ^ 2 + t ^ 2)⁻¹

private noncomputable def weight (r t : ℝ) := r ^ 2 / (r ^ 2 + t ^ 2)

private noncomputable def W (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => weight (D x i j) t

private lemma W_eq {t : ℝ} (ht : t ≠ 0) :
    W x t = allOnes n - t ^ 2 • K x t := by
  ext i j
  simp only [W, K, allOnes, of_apply, weight, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hp : 0 < (D x i j) ^ 2 + t ^ 2 := by positivity
  field_simp
  ring

/- 取 K 的最小特征值 b 和相应的特征向量 v。U = K - bI 半正定且 Uv = 0。
由于 H 的对角线为零，H ⊙ U = H ⊙ K = allOnes - t² K。
在 v 上计算二次型，便得到 b ≥ 0。 -/
private lemma psdK {t : ℝ} (ht : t ≠ 0) : (K x t).PosSemidef := by
  have hk : (K x t).IsHermitian :=
    IsHermitian.ext fun i j => by simp [K, D, dist_comm (x j) (x i)]
  rw [hk.posSemidef_iff_eigenvalues_nonneg]
  intro k
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ hk.eigenvalues
    ⟨k, Finset.mem_univ k⟩
  let b := hk.eigenvalues i
  let v := (hk.eigenvectorBasis i).ofLp
  have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (hk.eigenvectorBasis.orthonormal.ne_zero i)
  have he : K x t *ᵥ v = b • v := hk.mulVec_eigenvectorBasis i
  have hu := shift_lower hk b (fun j => hi j (Finset.mem_univ j))
  have hz : (K x t - b • (1 : Matrix _ _ ℝ)) *ᵥ v = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, he, sub_self]
  have hw : H x ⊙ (K x t - b • (1 : Matrix _ _ ℝ)) = W x t := by
    ext p q
    by_cases h : p = q
    · subst q
      simp [H, W, D, weight]
    · simp [H_apply, W, weight, K, h, div_eq_mul_inv]
  have hn := schurH_le x hu hz
  rw [hw, W_eq x ht, sub_mulVec, smul_mulVec, he, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul] at hn
  refine le_trans (b := b) ?_ (hi k (Finset.mem_univ k))
  change 0 ≤ b
  by_contra! hb
  have hneg := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht)
    (mul_neg_of_neg_of_pos hb (dot_pos hv))
  linarith [form_nonneg psdOnes v]

private lemma ones_vec (v : Fin n → ℝ) :
    allOnes n *ᵥ v = fun _ => ∑ i, v i := by
  ext i
  simp [mulVec, dotProduct, allOnes]

private lemma cndH {v : Fin n → ℝ} (hs : ∑ i, v i = 0) :
    v ⬝ᵥ (H x *ᵥ v) ≤ 0 := by
  have h := schurH_le x psdOnes (v := v) (by rw [ones_vec, hs]; rfl)
  rwa [show H x ⊙ allOnes n = H x by ext; simp [allOnes]] at h

private lemma cndW {v : Fin n → ℝ} (hs : ∑ i, v i = 0) {t : ℝ} (ht : t ≠ 0) :
    v ⬝ᵥ (W x t *ᵥ v) ≤ 0 := by
  rw [W_eq x ht, sub_mulVec, ones_vec, hs, smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  change v ⬝ᵥ (0 : Fin n → ℝ) - _ ≤ 0
  rw [dotProduct_zero, sub_nonpos]
  exact mul_nonneg (sq_nonneg _) (form_nonneg (psdK x ht) v)

/- 逐项积分把 H/(H+t²) 变为 πD。零距离也包括在内。 -/
private lemma weight_facts (r : ℝ) (hr : 0 ≤ r) :
    Continuous (weight r) ∧ Integrable (weight r) ∧ (∫ t, weight r t) = r * Real.pi := by
  by_cases h : r = 0
  · subst r
    simp [show weight 0 = 0 by ext; simp [weight]]
    exact continuous_zero
  have he : weight r = fun t => (1 + (t / r) ^ 2)⁻¹ := by
    ext t
    unfold weight
    rw [div_pow, ← div_self (pow_ne_zero 2 h), ← add_div, inv_div]
  rw [he]
  refine ⟨?_, integrable_inv_one_add_sq.comp_div h, ?_⟩
  · exact (continuous_const.add ((continuous_id.div_const r).pow 2)).inv₀
      (fun t => by change (1 : ℝ) + (t / r) ^ 2 ≠ 0; positivity)
  · have hs := Measure.integral_comp_div (F := ℝ) (fun y : ℝ => (1 + y ^ 2)⁻¹) r
    rw [abs_of_nonneg hr, integral_univ_inv_one_add_sq, smul_eq_mul] at hs
    exact hs

private lemma integrate_form (v : Fin n → ℝ) :
    Continuous (fun t => v ⬝ᵥ (W x t *ᵥ v)) ∧
    Integrable (fun t => v ⬝ᵥ (W x t *ᵥ v)) ∧
    (∫ t, v ⬝ᵥ (W x t *ᵥ v)) = (v ⬝ᵥ (D x *ᵥ v)) * Real.pi := by
  let f := fun (i j : Fin n) (t : ℝ) => v i * (weight (D x i j) t * v j)
  have hw (i j : Fin n) := weight_facts (D x i j) (dist_nonneg (x := x i) (y := x j))
  have hint (i j : Fin n) : Integrable (f i j) :=
    ((hw i j).2.1.mul_const (v j)).const_mul (v i)
  have hs (i : Fin n) : Integrable (fun t => ∑ j, f i j t) :=
    integrable_finsetSum _ (fun j _ => hint i j)
  have he (t : ℝ) : v ⬝ᵥ (W x t *ᵥ v) = ∑ i, ∑ j, f i j t := by
    simp only [dotProduct, mulVec, W, of_apply, Finset.mul_sum, f]
  simp_rw [he]
  refine ⟨continuous_finsetSum _ (fun i _ => continuous_finsetSum _ fun j _ => ?_),
    integrable_finsetSum _ (fun i _ => hs i), ?_⟩
  · exact continuous_const.mul ((hw i j).1.mul continuous_const)
  · rw [integral_finsetSum _ (fun i _ => hs i)]
    simp only [dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hint i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f, integral_const_mul, integral_mul_const, (hw i j).2.2]
    ring

private lemma W_zero (hx : Function.Injective x) : W x 0 = allOnes n - 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [W, D, weight, allOnes]
  · have hne := dist_ne_zero.mpr (hx.ne h)
    simp [W, D, weight, allOnes, h, hne]

private lemma negativeD {v : Fin n → ℝ} (hs : ∑ i, v i = 0) :
    v ⬝ᵥ (D x *ᵥ v) ≤ 0 ∧ (Function.Injective x → v ⬝ᵥ (D x *ᵥ v) = 0 → v = 0) := by
  obtain ⟨hc, hi, he⟩ := integrate_form x v
  have hn : (fun t => v ⬝ᵥ (W x t *ᵥ v)) ≤ᵐ[volume] 0 := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht
    exact cndW x hs ht
  constructor
  · have hl := integral_nonpos_of_ae hn
    rw [he] at hl
    exact nonpos_of_mul_nonpos_left hl Real.pi_pos
  · intro hx hz
    have hae := (integral_eq_iff_of_ae_le hi (integrable_zero _ _ _) hn).mp
      (by simp [he, hz])
    have hall := Measure.eq_of_ae_eq hae hc continuous_zero
    have h0 : v ⬝ᵥ (W x 0 *ᵥ v) = 0 := congrFun hall 0
    rw [W_zero x hx, sub_mulVec, ones_vec, hs, one_mulVec, dotProduct_sub,
      show (fun _ : Fin n => (0 : ℝ)) = 0 from rfl, dotProduct_zero, zero_sub,
      neg_eq_zero, dotProduct_self_eq_zero] at h0
    exact h0

private lemma hermJ : (J n).IsHermitian :=
  isHermitian_one.sub (psdOnes.1.smul (star_trivial _))

private lemma J_vec (v : Fin n → ℝ) (i : Fin n) :
    (J n *ᵥ v) i = v i - (n : ℝ)⁻¹ * ∑ j, v j := by
  rw [J, sub_mulVec, one_mulVec, smul_mulVec, ones_vec]
  rfl

private lemma J_sum (v : Fin n → ℝ) : ∑ i, (J n *ᵥ v) i = 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [J_vec, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp, one_mul, sub_self]

private lemma kerJ (v : Fin n → ℝ) : J n *ᵥ v = 0 ↔ ∃ c : ℝ, ∀ i, v i = c := by
  constructor
  · intro h
    refine ⟨(n : ℝ)⁻¹ * ∑ j, v j, fun i => sub_eq_zero.mp ?_⟩
    rw [← J_vec, h]
    rfl
  · rintro ⟨c, hc⟩
    ext i
    have hp : (n : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
    simp [J_vec, hc, ← mul_assoc, inv_mul_cancel₀ hp]

private lemma center_form (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ (centered A *ᵥ v) =
      (-(1 : ℝ) / 2) * ((J n *ᵥ v) ⬝ᵥ (A *ᵥ (J n *ᵥ v))) := by
  rw [centered, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_mulVec, symmVec hermJ]

private lemma centeredD_psd : (centered (D x)).PosSemidef := by
  have hh := isHermitian_conjTranspose_mul_mul (J n) (hermD x)
  rw [hermJ.eq] at hh
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hh.smul (star_trivial _)) ?_
  intro v
  rw [star_trivial, center_form]
  exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) (negativeD x (J_sum v)).1

private lemma centeredD_ker (hx : Function.Injective x) (v : Fin n → ℝ) :
    centered (D x) *ᵥ v = 0 ↔ ∃ c : ℝ, ∀ i, v i = c := by
  rw [← kerJ]
  constructor
  · intro h
    have he := center_form (D x) v
    rw [h, dotProduct_zero] at he
    exact (negativeD x (J_sum v)).2 hx (by linarith)
  · intro h
    rw [centered, smul_mulVec, ← mulVec_mulVec, h, mulVec_zero, smul_zero]

private lemma J_ones : J n * allOnes n = 0 := by
  rw [J, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  ext i j
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  simp [allOnes, Matrix.mul_apply, inv_mul_cancel₀ hp]

private lemma ones_J : allOnes n * J n = 0 := by
  have h := congrArg Matrix.conjTranspose (J_ones (n := n))
  rwa [conjTranspose_mul, hermJ.eq, psdOnes.1.eq, conjTranspose_zero] at h

private lemma centeredH_gram :
    centered (H x) = gram ℝ (fun i => x i - (n : ℝ)⁻¹ • ∑ j, x j) := by
  let y := fun i => x i - (n : ℝ)⁻¹ • ∑ j, x j
  have hy : ∑ i, y i = 0 := by
    by_cases hn : n = 0
    · subst n
      simp
    have hp : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hp, one_smul, sub_self]
  have hxy : H x = H y := by
    ext i j
    simp only [H_apply, D, of_apply, y, dist_sub_right]
  have hl : J n * gram ℝ y = gram ℝ y := by
    have hh : allOnes n * gram ℝ y = 0 := by
      ext i j
      simp [Matrix.mul_apply, allOnes, ← sum_inner, hy]
    rw [J, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hh, smul_zero, sub_zero]
  have hr : gram ℝ y * J n = gram ℝ y := by
    have hh := congrArg Matrix.conjTranspose hl
    rwa [conjTranspose_mul, hermJ.eq, (isHermitian_gram ℝ y).eq] at hh
  have he := schurH y (allOnes n)
  rw [show H y ⊙ allOnes n = H y by ext; simp [allOnes],
      show gram ℝ y ⊙ allOnes n = gram ℝ y by ext; simp [allOnes]] at he
  rw [hxy, centered, he, Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc (J n) (allOnes n),
    J_ones, Matrix.zero_mul, add_zero, Matrix.mul_smul, hl, Matrix.sub_mul,
    Matrix.mul_assoc (J n), Matrix.mul_assoc (diagonal _), ones_J, Matrix.mul_zero,
    Matrix.mul_zero, zero_sub, Matrix.smul_mul, hr, smul_neg, smul_smul]
  norm_num
  rfl

private lemma pos_eig {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (ht : A.trace = 0) (hne : A ≠ 0) : ∃ i, 0 < hA.eigenvalues i := by
  by_contra! hn
  apply hne
  apply hA.eigenvalues_eq_zero_iff.mp
  have hs : ∑ i, hA.eigenvalues i = 0 := by
    simpa using hA.trace_eq_sum_eigenvalues.symm.trans ht
  exact funext fun i => (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => hn k)).mp hs i
    (Finset.mem_univ i)

private lemma unit_dot (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    u.ofLp ⬝ᵥ u.ofLp = 1 := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hu, one_pow] using
    real_inner_self_eq_norm_sq u

/- 两个不同的正交特征向量的线性组合可以取成坐标和为零。
若其中一个特征值为正，则它对应的特征向量的坐标和非零。 -/
private lemma other_eigs {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hc : ∀ v : Fin n → ℝ, ∑ j, v j = 0 → v ⬝ᵥ (A *ᵥ v) ≤ 0)
    {i : Fin n} (hi : 0 < hA.eigenvalues i) (k : Fin n) (hk : k ≠ i) :
    hA.eigenvalues k ≤ 0 ∧
    ((∀ v : Fin n → ℝ, ∑ j, v j = 0 → v ⬝ᵥ (A *ᵥ v) = 0 → v = 0) →
      hA.eigenvalues k < 0) := by
  let u := (hA.eigenvectorBasis i).ofLp
  let w := (hA.eigenvectorBasis k).ofLp
  let a := ∑ j, u j
  let b := ∑ j, w j
  have hu : A *ᵥ u = hA.eigenvalues i • u := hA.mulVec_eigenvectorBasis i
  have hw : A *ᵥ w = hA.eigenvalues k • w := hA.mulVec_eigenvectorBasis k
  have huu : u ⬝ᵥ u = 1 := unit_dot _ (hA.eigenvectorBasis.orthonormal.norm_eq_one i)
  have hww : w ⬝ᵥ w = 1 := unit_dot _ (hA.eigenvectorBasis.orthonormal.norm_eq_one k)
  have huw : u ⬝ᵥ w = 0 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      hA.eigenvectorBasis.orthonormal.inner_eq_zero hk
  have hwu : w ⬝ᵥ u = 0 := (dotProduct_comm w u).trans huw
  have ha : a ≠ 0 := by
    intro ha
    have hn := hc u ha
    rw [hu, dotProduct_smul, huu, smul_eq_mul, mul_one] at hn
    exact hi.not_ge hn
  let v := a • w - b • u
  have hs : ∑ j, v j = 0 := by
    simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    change a * b - b * a = 0
    ring
  have hv : v ≠ 0 := by
    have h : v ⬝ᵥ w = a := by
      simp only [v, sub_dotProduct, smul_dotProduct, hww, huw, smul_eq_mul,
        mul_one, mul_zero, sub_zero]
    intro hv
    rw [hv, zero_dotProduct] at h
    exact ha h.symm
  have he : v ⬝ᵥ (A *ᵥ v) = a ^ 2 * hA.eigenvalues k + b ^ 2 * hA.eigenvalues i := by
    simp only [v, mulVec_sub, mulVec_smul, hw, hu, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, hww, huu, hwu, huw, smul_eq_mul]
    ring
  have hq := hc v hs
  have hb := mul_nonneg (sq_nonneg b) hi.le
  constructor
  · apply nonpos_of_mul_nonpos_right _ (sq_pos_of_ne_zero ha)
    linarith only [hq, hb, he]
  · intro h
    have hneg := lt_of_le_of_ne hq (fun h0 => hv (h v hs h0))
    apply neg_of_mul_neg_right _ (sq_nonneg a)
    linarith only [hneg, hb, he]

/- 对 D 的特征向量逐行应用 Cauchy–Schwarz，去掉对角线后每行只有 n-1 项。 -/
private lemma row_bound (v : Fin n → ℝ) (i : Fin n) :
    ((D x *ᵥ v) i) ^ 2 ≤ ((n : ℝ) - 1) * (H x *ᵥ (fun k => v k ^ 2)) i := by
  have he := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase i) (f := fun j => D x i j * v j)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Finset.sum_erase_eq_sub (Finset.mem_univ i),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub i.pos, Nat.cast_one] at he
  have hd : D x i i = 0 := dist_self (x i)
  simpa only [mulVec, dotProduct, hd, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, mul_pow, H_apply] using he

private lemma eig_bound (hD : (D x).IsHermitian) (hH : (H x).IsHermitian)
    (i j : Fin n) (hm : ∀ k, hH.eigenvalues k ≤ hH.eigenvalues j) :
    hD.eigenvalues i ^ 2 ≤ ((n : ℝ) - 1) * hH.eigenvalues j := by
  let u := (hD.eigenvectorBasis i).ofLp
  let w := fun k => u k ^ 2
  have hne : u ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (hD.eigenvectorBasis.orthonormal.ne_zero i)
  have hw : w ≠ 0 := by
    intro h
    exact hne (funext fun k => sq_eq_zero_iff.mp (congrFun h k))
  have hn : 0 ≤ w := fun k => sq_nonneg _
  have he : D x *ᵥ u = hD.eigenvalues i • u := hD.mulVec_eigenvectorBasis i
  have hr : hD.eigenvalues i ^ 2 • w ≤ ((n : ℝ) - 1) • (H x *ᵥ w) := by
    intro k
    have hb := row_bound x u k
    rw [he, Pi.smul_apply, smul_eq_mul, mul_pow] at hb
    exact hb
  have hd := dotProduct_le_dotProduct_of_nonneg_left hr hn
  rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hd
  have hu := form_nonneg (shift_upper hH _ hm) w
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sub_nonneg] at hu
  have hp : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast i.pos)
  apply le_of_mul_le_mul_right _ (dot_pos hw)
  rw [mul_assoc]
  exact hd.trans (mul_le_mul_of_nonneg_left hu hp)

end OMA.DistanceProof

open OMA.DistanceProof

theorem OMA.solution : type_of% @OMA.S_mo_208109_c2.main := by
  intro n d x
  have hg := centeredH_gram x
  have hD := hermD x
  have hH := hermH x
  refine ⟨hg, hg.symm ▸ posSemidef_gram ℝ _, centeredD_psd x, centeredD_ker x, hD, hH, ?_⟩
  rintro ⟨a, b, hab⟩
  have hd : D x a b ≠ 0 := dist_ne_zero.mpr hab
  have hh : H x a b ≠ 0 := by rw [H_apply]; exact pow_ne_zero _ hd
  have htD : (D x).trace = 0 := by simp [Matrix.trace, Matrix.diag, D]
  have htH : (H x).trace = 0 := by simp [Matrix.trace, Matrix.diag, H, D]
  obtain ⟨i, hi⟩ := pos_eig hD htD (fun h => hd (by rw [h]; rfl))
  obtain ⟨j, hj⟩ := pos_eig hH htH (fun h => hh (by rw [h]; rfl))
  have hd' := other_eigs hD (fun _ hs => (negativeD x hs).1) hi
  have hh' := other_eigs hH (fun _ hs => cndH x hs) hj
  refine ⟨i, j, hi, hj, fun k hk => (hd' k hk).1, fun k hk => (hh' k hk).1,
    fun hx k hk => (hd' k hk).2 (fun _ hs => (negativeD x hs).2 hx), ?_⟩
  apply eig_bound x hD hH i j
  intro k
  by_cases hk : k = j
  · exact le_of_eq (congrArg hH.eigenvalues hk)
  · exact (hh' k hk).1.trans hj.le
