import OMAStatements.S_mo_307574_c2

open scoped RealInnerProductSpace
open OMA.S_mo_307574_c2

namespace PolynomialPOD

noncomputable section
variable {n k s p : ℕ}

private def energy (A : Fin s → Col n) (v : Col n) : ℝ :=
  ∑ j, ⟪v, A j⟫ ^ 2

private lemma scatter_symm (A : Fin s → Col n) (u v : Col n) :
    ⟪scatter A u, v⟫ = ⟪u, scatter A v⟫ := by
  simp only [scatter, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm u, mul_comm]

private lemma energy_eq (A : Fin s → Col n) (u : Col n) :
    energy A u = ⟪u, scatter A u⟫ := by
  simp only [energy, scatter, inner_sum, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm u, sq]

private lemma leading_exists (h : k ≤ n) (A : Fin s → Col n) :
    ∃ U : Fin k → Col n, Leading A U := by
  let T : Col n →ₗ[ℝ] Col n :=
    { toFun := scatter A
      map_add' := by
        intro v z
        simp only [scatter, inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a v
        simp only [scatter, real_inner_smul_right, mul_smul, Finset.smul_sum,
          RingHom.id_apply] }
  have hT : T.IsSymmetric := scatter_symm A
  have hn : Module.finrank ℝ (Col n) = n := finrank_euclideanSpace_fin
  let b := hT.eigenvectorBasis hn
  let w := hT.eigenvalues hn
  have ev : ∀ i, scatter A (b i) = w i • b i := fun i =>
    hT.apply_eigenvectorBasis hn i
  refine ⟨fun i => b (Fin.castLE h i), h, b, w, hT.eigenvalues_antitone hn, ?_, ev, rfl⟩
  intro i
  have hi := energy_eq A (b i)
  rw [ev, real_inner_smul_right, b.inner_eq_one, mul_one] at hi
  rw [← hi]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma leading_orth {A : Fin s → Col n} {U : Fin k → Col n}
    (hu : Leading A U) : Orthonormal ℝ U := by
  obtain ⟨h, b, _, _, _, _, rfl⟩ := hu
  exact b.orthonormal.comp _ (Fin.castLE_injective h)

/- 以第 k+1 个权重为阈值。每个方向的贡献最多取满一份，所有份额之和为 k。 -/
private lemma top_bound (h : k < n) (w z : Fin n → ℝ) (hw : Antitone w)
    (hz : ∀ i, 0 ≤ z i) (hz' : ∀ i, z i ≤ 1) (hs : ∑ i, z i = k) :
    ∑ i, w i * z i ≤ ∑ i : Fin k, w (Fin.castLE h.le i) := by
  let r := w ⟨k, h⟩
  let a := fun i => max (w i - r) 0
  have ha : ∑ i, a i = ∑ i : Fin k, (w (Fin.castLE h.le i) - r) := by
    let I := Finset.univ.image (Fin.castLE h.le)
    have hI : ∑ i ∈ I, a i = ∑ i, a i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hk : k ≤ i.val := by
        by_contra! hlt
        exact hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩)
      exact max_eq_right (sub_nonpos.mpr (hw (show (⟨k, h⟩ : Fin n) ≤ i from hk)))
    rw [← hI, Finset.sum_image (Fin.castLE_injective h.le).injOn]
    apply Finset.sum_congr rfl
    intro i _
    exact max_eq_left (sub_nonneg.mpr (hw (show Fin.castLE h.le i ≤ ⟨k, h⟩ from i.isLt.le)))
  calc
    _ ≤ ∑ i, (a i + r * z i) := by
      apply Finset.sum_le_sum
      intro i _
      have h1 : (w i - r) * z i ≤ a i * z i :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hz i)
      have h2 := mul_le_mul_of_nonneg_left (hz' i) (show 0 ≤ a i from le_max_right _ _)
      linarith
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs, ha, Finset.sum_sub_distrib]
      simp [mul_comm]

private lemma captured (A : Fin s → Col n) (b : OrthonormalBasis (Fin n) ℝ (Col n))
    (w : Fin n → ℝ) (ev : ∀ i, scatter A (b i) = w i • b i)
    (v : Col n) : energy A v = ∑ i, w i * ⟪v, b i⟫ ^ 2 := by
  rw [energy_eq, ← b.sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [← scatter_symm, ev, real_inner_smul_left, real_inner_comm v (b i)]
  ring

private lemma energy_bound (h : k < n) {A : Fin s → Col n} {U V : Fin k → Col n}
    (hu : Leading A U) (hv : Orthonormal ℝ V) :
    ∑ l, energy A (V l) ≤ ∑ l, energy A (U l) := by
  obtain ⟨_, b, w, hw, _, ev, rfl⟩ := hu
  let z := fun i => ∑ l, ⟪V l, b i⟫ ^ 2
  have hz : ∀ i, 0 ≤ z i := fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz' : ∀ i, z i ≤ 1 := by
    intro i
    simpa [z, b.norm_eq_one] using hv.sum_inner_products_le (s := Finset.univ) (b i)
  have hs : ∑ i, z i = k := by
    unfold z
    rw [Finset.sum_comm]
    simp [b.sum_sq_inner_left, hv.norm_eq_one]
  calc
    _ = ∑ i, w i * z i := by
      simp only [captured A b w ev, z, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      convert top_bound h w z hw hz hz' hs using 1
      apply Finset.sum_congr rfl
      intro l _
      rw [energy_eq, ev, real_inner_smul_right, b.inner_eq_one, mul_one]

private lemma linear_loss {V : Fin k → Col n} (hv : Orthonormal ℝ V)
    (A : Fin s → Col n) (Y : Fin s → Code k) :
    loss A (linear V ∘ Y) = (∑ j, ‖A j‖ ^ 2) - (∑ l, energy A (V l)) +
      ∑ j, ∑ l, (Y j l - encode V (A j) l) ^ 2 := by
  unfold energy
  rw [Finset.sum_comm (f := fun l j => ⟪V l, A j⟫ ^ 2),
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_apply, norm_sub_sq_real, encode]
  have hnorm : ‖linear V (Y j)‖ ^ 2 = ∑ l, (Y j l) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold linear
    simp only [sum_inner, real_inner_smul_left, hv.inner_right_fintype, sq]
  rw [hnorm, real_inner_comm (linear V (Y j))]
  simp only [linear, sum_inner, real_inner_smul_left, Finset.mul_sum]
  rw [sub_add_eq_add_sub, sub_add_eq_add_sub]
  simp only [add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  ring

private lemma best_linear (h : k < n) {A : Fin s → Col n} {U : Fin k → Col n}
    (hu : Leading A U) (V : Fin k → Col n) (Y : Fin s → Code k) (hv : Orthonormal ℝ V) :
    loss A (linear U ∘ (encode U ∘ A)) ≤ loss A (linear V ∘ Y) := by
  rw [linear_loss (leading_orth hu), linear_loss hv]
  simp only [Function.comp_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, add_zero]
  exact le_add_of_le_of_nonneg (sub_le_sub_left (energy_bound h hu hv) _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)


/- 从样本空间中的 s 个核列得到解，允许列向量线性相关。 -/
private lemma solve_exists (p : ℕ) (X : Fin s → Code k) : ∃ C, Solve p X C := by
  let v : Fin s → Col s := fun i => WithLp.toLp 2 fun l => kernel p (X i) (X l)
  let e : Fin s → Col s := fun j =>
    WithLp.toLp 2 fun l => if l = j then (1 : ℝ) else 0
  let S := Submodule.span ℝ (Set.range v)
  have h : ∀ j, ∃ c : Fin s → ℝ, ∑ i, c i • v i = S.starProjection (e j) :=
    fun j => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (S.starProjection_apply_mem (e j))
  choose C hc using h
  refine ⟨C, ?_⟩
  intro j i
  have hi : v i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  have orth := Submodule.starProjection_inner_eq_zero (e j) (v i) hi
  rw [← hc, EuclideanSpace.inner_eq_star_dotProduct] at orth
  simpa only [dotProduct, Pi.star_apply, star_trivial, PiLp.sub_apply, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, v, e, WithLp.ofLp_toLp, weight] using orth

private lemma kernel_expand (p : ℕ) (x y : Code k) :
    kernel p x y = ∑ t : Term k p, feature t x * feature t y := by
  unfold kernel
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro d _
  rw [Fintype.sum_pow]
  simp only [feature, Finset.prod_mul_distrib]

private lemma tensor_eval (X : Fin s → Code k) (R : Fin s → Col n)
    (C : Fin s → Fin s → ℝ) (U : Fin k → Col n) (x : Code k) :
    decode U (tensor p X R C) x = linear U x + ∑ j, weight p X C j x • R j := by
  unfold decode tensor
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul]
  congr 1
  simp only [weight, kernel_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro t _
  ring

private lemma recover (A : Fin s → Col n) {U : Fin k → Col n} (hu : Orthonormal ℝ U)
    (C : Fin s → Fin s → ℝ) (x : Code k) :
    let X := encode U ∘ A
    let R := A - linear U ∘ X
    encode U (decode U (tensor p X R C) x) = x := by
  intro X R
  have hr : ∀ i j, ⟪U i, R j⟫ = 0 := by
    intro i j
    change ⟪U i, A j - linear U (encode U (A j))⟫ = 0
    rw [inner_sub_right, linear, hu.inner_right_fintype]
    exact sub_self _
  funext i
  rw [tensor_eval]
  simp only [encode, linear, inner_add_right, inner_sum, real_inner_smul_right, hr, mul_zero,
    Finset.sum_const_zero, add_zero, orthonormal_iff_ite.mp hu]
  simp

/- 核列与误差正交推出每个单项式与误差正交。这里利用特征矩的平方和。 -/
private lemma kernel_normal (X : Fin s → Code k) (r : Fin s → ℝ)
    (h : ∀ i, ∑ l, kernel p (X i) (X l) * r l = 0) (t : Term k p) :
    ∑ l, feature t (X l) * r l = 0 := by
  let m := fun u : Term k p => ∑ l, feature u (X l) * r l
  have he : ∀ i, ∑ u, feature u (X i) * m u = 0 := by
    intro i
    rw [← h i]
    simp only [m, kernel_expand, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have hz : ∑ u, (m u) ^ 2 = 0 := by
    calc
      _ = ∑ u, ∑ i, r i * (feature u (X i) * m u) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [sq]
        conv_lhs => lhs; unfold m
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, he, mul_zero, Finset.sum_const_zero]
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz t (Finset.mem_univ _))

private lemma normal {X : Fin s → Code k} {C : Fin s → Fin s → ℝ} (hc : Solve p X C)
    (R : Fin s → Col n) (t : Term k p) :
    ∑ l, feature t (X l) • (R l - ∑ j, weight p X C j (X l) • R j) = 0 := by
  have he : ∀ j, ∑ l, feature t (X l) * weight p X C j (X l) = feature t (X j) := by
    intro j
    have h := kernel_normal X (fun l => (if l = j then 1 else 0) - weight p X C j (X l))
      (hc j) t
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_eq_zero] at h
    exact h.symm
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  rw [sub_eq_zero, Finset.sum_comm (f := fun l j =>
    (feature t (X l) * weight p X C j (X l)) • R j)]
  simp only [← Finset.sum_smul, he]


private lemma loss_nonneg (A B : Fin s → Col n) : 0 ≤ loss A B :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma loss_zero {A B : Fin s → Col n} (h : loss A B = 0) : A = B := by
  funext j
  have hj : ‖A j - B j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h j (Finset.mem_univ _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hj))

private lemma split_loss (A P Q : Fin s → Col n)
    (h : ∑ j, ⟪A j - Q j, P j - Q j⟫ = 0) :
    loss A P = loss A Q + loss P Q := by
  calc
    _ = ∑ j, (‖A j - Q j‖ ^ 2 - 2 * ⟪A j - Q j, P j - Q j⟫ + ‖P j - Q j‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← norm_sub_sq_real, sub_sub_sub_cancel_right]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h, mul_zero, sub_zero]
      rfl

private lemma optimal {A : Fin s → Col n} {U : Fin k → Col n} {X : Fin s → Code k}
    {W : Term k p → Col n}
    (h : ∀ t : Term k p, ∑ j, feature t (X j) • (A j - decode U W (X j)) = 0)
    (B : Term k p → Col n) :
    loss A (decode U B ∘ X) = loss A (decode U W ∘ X) +
      loss (decode U B ∘ X) (decode U W ∘ X) := by
  apply split_loss
  have diff : ∀ x, decode U B x - decode U W x = ∑ t, feature t x • (B t - W t) := by
    intro x
    simp only [decode, add_sub_add_left_eq_sub, smul_sub, Finset.sum_sub_distrib]
  simp only [Function.comp_apply, diff, inner_sum, real_inner_smul_right]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  simpa only [sum_inner, real_inner_smul_left, inner_zero_left] using
    congrArg (fun v => ⟪v, B t - W t⟫) (h t)

private lemma fitted_normal (A : Fin s → Col n) (U : Fin k → Col n)
    {X : Fin s → Code k} {C : Fin s → Fin s → ℝ} (hc : Solve p X C) :
    ∀ t : Term k p, ∑ j, feature t (X j) •
      (A j - decode U (tensor p X (A - linear U ∘ X) C) (X j)) = 0 := by
  intro t
  simp only [tensor_eval, sub_add_eq_sub_sub]
  exact normal hc (A - linear U ∘ X) t

private lemma optimal_fit (A : Fin s → Col n) (U : Fin k → Col n)
    {X : Fin s → Code k} {C : Fin s → Fin s → ℝ} (hc : Solve p X C)
    (B : Term k p → Col n) :
    loss A (decode U (tensor p X (A - linear U ∘ X) C) ∘ X) ≤
      loss A (decode U B ∘ X) := by
  rw [optimal (fitted_normal A U hc) B]
  exact le_add_of_nonneg_right (loss_nonneg _ _)

private lemma decode_zero (U : Fin k → Col n) :
    decode U (0 : Term k p → Col n) = linear U := by
  funext x
  simp [decode]

private lemma fit_gain (A : Fin s → Col n) (U : Fin k → Col n)
    {X : Fin s → Code k} {C : Fin s → Fin s → ℝ} (hc : Solve p X C) :
    let L := linear U ∘ X
    let R := A - L
    let D := decode U (tensor p X R C)
    loss A L = loss A (D ∘ X) + loss L (D ∘ X) ∧
    (loss A (D ∘ X) < loss A L ↔ ∃ t : Term k p, ∑ j, feature t (X j) • R j ≠ 0) := by
  intro L R D
  have hn : ∀ t : Term k p, ∑ j, feature t (X j) • (A j - D (X j)) = 0 :=
    fitted_normal A U hc
  have he : loss A L = loss A (D ∘ X) + loss L (D ∘ X) := by
    have he' := optimal (fitted_normal A U hc) 0
    rw [decode_zero] at he'
    exact he'
  refine ⟨he, ?_, ?_⟩
  · intro hlt
    by_contra! hz
    have hzero : ∀ t : Term k p,
        ∑ j, feature t (X j) • (A j - decode U (0 : Term k p → Col n) (X j)) = 0 := by
      rw [decode_zero]
      exact hz
    have he' := optimal hzero (tensor p X R C)
    rw [decode_zero] at he'
    exact hlt.not_ge (he'.symm ▸ le_add_of_nonneg_right (loss_nonneg _ _))
  · rintro ⟨t, ht⟩
    by_contra! hle
    have hzero : loss L (D ∘ X) = 0 := by
      have hpos := loss_nonneg L (D ∘ X)
      linarith
    apply ht
    change ∑ j, feature t (X j) • (A j - L j) = 0
    rw [loss_zero hzero]
    exact hn t

private def quadratic (hp : 2 ≤ p) (a b : Fin k) : Term k p :=
  ⟨⟨0, by omega⟩, ![a, b]⟩

private lemma quadratic_eval (hp : 2 ≤ p) (a b : Fin k) (x : Code k) :
    feature (quadratic hp a b) x = x a * x b := by
  change (∏ i : Fin 2, x (![a, b] i)) = _
  simp [Fin.prod_univ_two]


private def axis : Fin 1 → Col 2 := fun _ => EuclideanSpace.basisFun (Fin 2) ℝ 0

private lemma parabola_leading : Leading parabola axis := by
  refine ⟨by decide, EuclideanSpace.basisFun (Fin 2) ℝ, ![8, 2], ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Fin.le_def]
  · intro i
    fin_cases i <;> norm_num
  · intro i
    simp only [scatter, EuclideanSpace.inner_basisFun_real, Fin.sum_univ_two]
    ext l
    fin_cases i <;> fin_cases l <;>
      norm_num [parabola, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  · funext i
    fin_cases i
    rfl

private lemma parabola_result (hp : 2 ≤ p) :
    let X := encode axis ∘ parabola
    let R := parabola - linear axis ∘ X
    (∀ C, Solve p X C → loss parabola (decode axis (tensor p X R C) ∘ X) = 0) ∧
    ∀ (V : Fin 1 → Col 2) (Y : Fin 2 → Code 1), Orthonormal ℝ V →
      0 < loss parabola (linear V ∘ Y) := by
  classical
  intro X R
  let v := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hr : ∀ j, parabola j - linear axis (X j) = v := by
    intro j
    simp only [linear, X, Function.comp_apply, encode, axis, EuclideanSpace.basisFun_inner,
      Fin.sum_univ_one]
    ext l
    fin_cases j <;> fin_cases l <;> norm_num [parabola, v, PiLp.single_apply]
  have hq : ∀ j, X j 0 * X j 0 = 4 := by
    intro j
    simp only [X, Function.comp_apply, encode, axis, EuclideanSpace.basisFun_inner]
    fin_cases j <;> norm_num [parabola]
  constructor
  · intro C hc
    let B : Term 1 p → Col 2 := fun t => if t = quadratic hp 0 0 then (1 / 4 : ℝ) • v else 0
    have hb : decode axis B ∘ X = parabola := by
      funext j
      simp only [Function.comp_apply, decode, B, smul_ite, smul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, quadratic_eval, hq, smul_smul]
      norm_num
      exact (eq_add_of_sub_eq' (hr j)).symm
    apply le_antisymm _ (loss_nonneg _ _)
    have hbest := optimal_fit parabola axis hc B
    rw [hb] at hbest
    simpa only [loss, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero] using hbest
  · intro V Y hv
    apply lt_of_lt_of_le _ (best_linear (by decide) parabola_leading V Y hv)
    change 0 < ∑ j, ‖parabola j - linear axis (X j)‖ ^ 2
    simp only [hr, v, OrthonormalBasis.norm_eq_one, Fin.sum_univ_two]
    norm_num

end
end PolynomialPOD

open PolynomialPOD

theorem OMA.solution : type_of% @OMA.S_mo_307574_c2.main := by
  constructor
  · intro n k s p h hp A
    refine ⟨leading_exists h.le A, ?_⟩
    intro U hu X L R
    have hlin := best_linear h hu
    refine ⟨hlin, solve_exists p X, ?_⟩
    intro C hc W D
    have horth := leading_orth hu
    have gain : loss A L = loss A (D ∘ X) + loss L (D ∘ X) ∧
        (loss A (D ∘ X) < loss A L ↔ ∃ t : Term k p, ∑ j, feature t (X j) • R j ≠ 0) :=
      fit_gain A U hc
    have hle : loss A (D ∘ X) ≤ loss A L :=
      gain.1.symm ▸ le_add_of_nonneg_right (loss_nonneg _ _)
    refine ⟨tensor_eval X R C U, recover A horth C, optimal_fit A U hc,
      fun V Y hv => hle.trans (hlin V Y hv), ⟨?_, ?_⟩, ?_⟩
    · intro hlt
      exact gain.2.mp (hlt U X horth)
    · intro hm V Y hv
      exact (gain.2.mpr hm).trans_le (hlin V Y hv)
    · intro a b hab
      apply gain.2.mpr
      refine ⟨quadratic hp a b, ?_⟩
      simpa only [quadratic_eval] using hab
  · intro p hp
    exact ⟨axis, parabola_leading, parabola_result hp⟩

