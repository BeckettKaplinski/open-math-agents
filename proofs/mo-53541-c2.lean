import OMAStatements.S_mo_53541_c2

open OMA.S_mo_53541_c2

namespace StratifiedRegression

private theorem sample_pos (g : Fin 3) : 0 < sampleSize g := by
  fin_cases g <;> norm_num [sampleSize]

private theorem ratio_pos (g : Fin 3) : 0 < ratio g := by
  fin_cases g <;> norm_num [ratio]

private theorem weight_pos (g : Fin 3) : 0 < weight g := by
  have hs := sample_pos g
  have hr := ratio_pos g
  unfold weight
  positivity

/- 在某组内交换排列的两个输入位置，得到整个抽样空间上的双射。
   所有位置的总和相同，而遍历全部位置恰好遍历该组总体。 -/
private theorem position_mean {N : ℕ} (g : Fin 3) (i : Fin (popSize N g))
    (f : Fin (popSize N g) → ℝ) :
    (∑ s : Draw N, f (s g i)) / Fintype.card (Draw N) =
      (∑ j, f j) / popSize N g := by
  have same (j : Fin (popSize N g)) :
      (∑ s : Draw N, f (s g i)) = ∑ s : Draw N, f (s g j) := by
    let τ : Draw N := Function.update (1 : Draw N) g (Equiv.swap i j)
    have ht : τ g i = j := by simp [τ]
    have e := Equiv.sum_comp (Equiv.mulRight τ) (fun s : Draw N => f (s g i))
    change (∑ s : Draw N, f (s g (τ g i))) = _ at e
    rw [ht] at e
    exact e.symm
  have hd : (Fintype.card (Draw N) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(1 : Draw N)⟩).ne'
  have hp : (popSize N g : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  rw [div_eq_div_iff hd hp, mul_comm, mul_comm (∑ j, f j)]
  calc
    _ = ∑ _j : Fin (popSize N g), ∑ s : Draw N, f (s g i) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ j, ∑ s : Draw N, f (s g j) := Finset.sum_congr rfl fun j _ => same j
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [Equiv.sum_comp]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {N p : ℕ}

private theorem mean_formula (h : ∀ g, sampleSize g ≤ popSize N g)
    (w : Fin 3 → ℝ) (x : Person N → Row p) (y : Person N → ℝ) (b : Fin p → ℝ) :
    expectedLoss h w x y b =
      ∑ g : Fin 3, (sampleSize g : ℝ) * (w g *
        ((∑ j : Fin (popSize N g), (y ⟨g, j⟩ - x ⟨g, j⟩ b) ^ 2) / popSize N g)) := by
  unfold expectedLoss loss
  rw [Finset.sum_comm, Fintype.sum_sigma, Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ => ?_
  let f : Fin (popSize N g) → ℝ := fun j => (y ⟨g, j⟩ - x ⟨g, j⟩ b) ^ 2
  rw [Finset.sum_div]
  calc
    _ = ∑ _i : Fin (sampleSize g), w g * ((∑ j, f j) / popSize N g) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (∑ s : Draw N, w g * f (s g (Fin.castLE (h g) i))) / _ = _
      rw [← Finset.mul_sum, mul_div_assoc, position_mean]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem unbiased (h : ∀ g, sampleSize g ≤ popSize N g)
    (x : Person N → Row p) (y : Person N → ℝ) (b : Fin p → ℝ) :
    expectedLoss h weight x y b = populationMSE x y b := by
  rw [mean_formula, populationMSE, Fintype.sum_sigma, Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hs : 0 < (sampleSize g : ℝ) := by exact_mod_cast sample_pos g
  have hr : 0 < (ratio g : ℝ) := by exact_mod_cast ratio_pos g
  have hc : (popSize N g : ℝ) = (ratio g : ℝ) * N := by
    exact Nat.cast_mul _ _
  rw [weight, hc]
  field_simp

private theorem necessary (h : ∀ g, sampleSize g ≤ popSize N g)
    (x : Person N → Row p) (w : Fin 3 → ℝ)
    (hw : ∀ y b, expectedLoss h w x y b = populationMSE x y b) : w = weight := by
  funext g
  let y : Person N → ℝ := fun j => if j.1 = g then 1 else 0
  have hp : (popSize N g : ℝ) ≠ 0 := by
    exact_mod_cast ((sample_pos g).trans_le (h g)).ne'
  have test (u : Fin 3 → ℝ) :
      expectedLoss h u x y 0 = (sampleSize g : ℝ) * u g := by
    rw [mean_formula, Finset.sum_eq_single g]
    · simp [y, hp]
    · intro a _ ha
      simp [y, ha]
    · simp
  have eq := (hw y 0).trans (unbiased h x y 0).symm
  rw [test, test] at eq
  exact mul_left_cancel₀ (by exact_mod_cast (sample_pos g).ne') eq

/- 将响应和预测同时乘以权重的平方根后，普通欧氏内积就是加权内积。 -/
private noncomputable def rescale : (Obs → ℝ) →ₗ[ℝ] EuclideanSpace ℝ Obs where
  toFun y := WithLp.toLp 2 (fun i => √(weight i.1) * y i)
  map_add' y z := by
    ext i
    exact mul_add (√(weight i.1)) (y i) (z i)
  map_smul' a y := by
    ext i
    exact mul_left_comm (√(weight i.1)) a (y i)

private theorem scaled_inner (u v : Obs → ℝ) :
    inner ℝ (rescale u) (rescale v) = ∑ i : Obs, weight i.1 * u i * v i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.inner_apply]
  change (√(weight i.1) * u i) * (√(weight i.1) * v i) = _
  calc
    _ = √(weight i.1) * √(weight i.1) * u i * v i := by ring
    _ = _ := by rw [Real.mul_self_sqrt (weight_pos i.1).le]

/- 投影到缩放后设计的像空间，再用该像上的线性右逆选系数。
   只需要到像空间的满射，无需假设设计满秩。 -/
private theorem linear_fit (x : Obs → Row p) :
    ∃ fit : (Obs → ℝ) →ₗ[ℝ] (Fin p → ℝ), ∀ y, normal x y (fit y) := by
  let X : (Fin p → ℝ) →ₗ[ℝ] (Obs → ℝ) := LinearMap.pi x
  let D := rescale.comp X
  obtain ⟨L, hL⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  let fit := L.comp (D.range.orthogonalProjectionOnto.toLinearMap.comp rescale)
  refine ⟨fit, ?_⟩
  intro y d
  have hf : D (fit y) = D.range.starProjection (rescale y) := by
    exact congrArg (fun v : D.range => (v : EuclideanSpace ℝ Obs))
      (LinearMap.congr_fun hL (D.range.orthogonalProjectionOnto (rescale y)))
  have ort := Submodule.starProjection_inner_eq_zero (K := D.range)
    (rescale y) (D d) ⟨d, rfl⟩
  rw [← hf] at ort
  change inner ℝ (rescale y - rescale (X (fit y))) (rescale (X d)) = 0 at ort
  rw [← map_sub, scaled_inner] at ort
  exact ort

variable {x : Obs → Row p} {y : Obs → ℝ} {a : Fin p → ℝ}

/- 正规方程使展开式中的交叉项为零。 -/
private theorem loss_gap (ha : normal x y a) (b : Fin p → ℝ) :
    loss weight x y b = loss weight x y a +
      ∑ i : Obs, weight i.1 * (x i b - x i a) ^ 2 := by
  conv_rhs =>
    rw [← sub_zero (_ + _), ← mul_zero (2 : ℝ), ← ha (b - a)]
  unfold loss
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub]
  ring

private theorem optimal (ha : normal x y a) (b : Fin p → ℝ) :
    loss weight x y a ≤ loss weight x y b := by
  rw [loss_gap ha b]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    mul_nonneg (weight_pos i.1).le (sq_nonneg _))

private theorem same_predictions (ha : normal x y a) {b : Fin p → ℝ}
    (hb : ∀ c, loss weight x y b ≤ loss weight x y c) (i : Obs) : x i b = x i a := by
  have he := (hb a).antisymm (optimal ha b)
  rw [loss_gap ha b, add_eq_left] at he
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (weight_pos j.1).le (sq_nonneg (x j b - x j a)))).mp he i (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hz).resolve_left (weight_pos i.1).ne'))

private theorem transfer_normal (ha : normal x y a) {b : Fin p → ℝ}
    (hb : ∀ i, x i b = x i a) : normal x y b := by
  intro d
  simp_rw [hb]
  exact ha d

end StratifiedRegression

open StratifiedRegression

theorem OMA.solution : type_of% @OMA.S_mo_53541_c2.main := by
  constructor
  · intro N h p x w
    refine ⟨necessary h x w, ?_⟩
    rintro rfl y b
    exact unbiased h x y b
  · intro p x
    obtain ⟨fit, hfit⟩ := linear_fit x
    refine ⟨fit, fun y => ⟨hfit y, ?_, ?_⟩⟩
    · intro b
      exact ⟨fun hb => transfer_normal (hfit y) (same_predictions (hfit y) hb), optimal⟩
    · intro b
      exact ⟨same_predictions (hfit y), fun hb => optimal (transfer_normal (hfit y) hb)⟩
