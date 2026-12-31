import OMAStatements.S_mo_54695_c2

open OMA.S_mo_54695_c2 Matrix Finset
open scoped RealInnerProductSpace

namespace PointPCA

variable {n p d k : ℕ}

private lemma dot (x y : Vec d) : ⟪x, y⟫ = ∑ t, x t * y t := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

private lemma blockTrace (X : Fin n → Fin p → Vec d) (j l : Fin p) :
    pointCov X j l = ∑ t, flatCov X (j, t) (l, t) := by
  simp only [pointCov, flatCov, dot, sum_div]
  rw [sum_comm]

private lemma coordinates (X : Fin n → Fin p → Vec d) (Q : Vec d ≃ₗᵢ[ℝ] Vec d) :
    let X' := fun i j => Q (X i j)
    pointCov X' = pointCov X ∧ ∀ a i, score X' a i = Q (score X a i) := by
  intro X'
  have hc (i : Fin n) (j : Fin p) : centered X' i j = Q (centered X i j) := by
    simp only [centered, X', map_sub, map_smul, map_sum]
  constructor
  · ext j l
    simp only [pointCov, hc, Q.inner_map_map]
  · intro a i
    simp only [score, hc, map_sum, map_smul]

private lemma symmetric (X : Fin n → Fin p → Vec d) :
    (pointCov X).toEuclideanLin.IsSymmetric := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
  unfold Matrix.IsHermitian
  ext j l
  rw [conjTranspose_apply, star_trivial]
  simp only [pointCov, real_inner_comm (centered X _ l) (centered X _ j)]

private lemma score_inner (X : Fin n → Fin p → Vec d) (a b : Vec p) :
    (∑ i, ⟪score X a i, score X b i⟫) / n =
      ⟪a, (pointCov X).toEuclideanLin b⟫ := by
  rw [dot a]
  change _ = ∑ j, a j * ((pointCov X *ᵥ b.ofLp) j)
  simp only [score, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    mulVec, dotProduct, pointCov, sum_div, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
  ring

private lemma variance_eq (X : Fin n → Fin p → Vec d) (a : Vec p) :
    variance X a = ⟪a, (pointCov X).toEuclideanLin a⟫ := by
  simpa only [variance, real_inner_self_eq_norm_sq] using score_inner X a a

private lemma all_variance (X : Fin n → Fin p → Vec d)
    (b : OrthonormalBasis (Fin p) ℝ (Vec p)) :
    (∑ r, variance X (b r)) = total X := by
  unfold variance total
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  let x : Vec p := WithLp.toLp 2 fun j => centered X i j t
  have h (r : Fin p) : score X (b r) i t = ⟪b r, x⟫ := by
    simp only [score, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, dot, x]
  simp_rw [h, b.sum_sq_inner_right]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, x]

private lemma example_flat :
    ∃ (X : Fin 2 → Fin 2 → Vec 2) (u : Fin 2 × Fin 2 → ℝ),
      pointCov X = 1 ∧ u ≠ 0 ∧ flatCov X *ᵥ u = (2 : ℝ) • u ∧
      ¬ ∃ a c : Fin 2 → ℝ, ∀ j t, u (j, t) = a j * c t := by
  let u := fun s : Fin 2 × Fin 2 => if s.1 = s.2 then (1 : ℝ) else 0
  let z := fun j : Fin 2 => (WithLp.toLp 2 fun t : Fin 2 => u (j, t) : Vec 2)
  let X := fun (i j : Fin 2) => if i = 0 then z j else -z j
  have hc (i j : Fin 2) : centered X i j = X i j := by
    simp [centered, Fin.sum_univ_two, X]
  refine ⟨X, u, ?_, ?_, ?_, ?_⟩
  · ext j l
    simp only [pointCov, hc, dot, Fin.sum_univ_two, one_apply]
    fin_cases j <;> fin_cases l <;> norm_num [X, z, u]
  · intro h
    have := congrFun h (0, 0)
    norm_num [u] at this
  · funext s
    obtain ⟨j, t⟩ := s
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, flatCov, hc, Fin.sum_univ_two,
      Pi.smul_apply, smul_eq_mul]
    fin_cases j <;> fin_cases t <;> norm_num [X, z, u]
  · rintro ⟨a, c, h⟩
    have he : u (0, 0) * u (1, 1) = u (0, 1) * u (1, 0) := by
      rw [h, h, h, h]
      ring
    norm_num [u] at he

/- 正交载荷的合成映射保持平方范数之和，分析映射是它的伴随。 -/
private lemma pairing (x : Fin p → Vec d) (w : Fin k → Vec p) (y : Fin k → Vec d) :
    (∑ j, ⟪x j, ∑ r, w r j • y r⟫) = ∑ r, ⟪∑ j, w r j • x j, y r⟫ := by
  simp only [inner_sum, sum_inner, real_inner_smul_right, real_inner_smul_left]
  rw [sum_comm]

private lemma synth_norm (w : Fin k → Vec p) (hw : Orthonormal ℝ w) (y : Fin k → Vec d) :
    (∑ j, ‖∑ r, w r j • y r‖ ^ 2) = ∑ r, ‖y r‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [pairing (fun j => ∑ r, w r j • y r) w y]
  refine sum_congr rfl fun r _ => ?_
  have h : (∑ j, w r j • ∑ l, w l j • y l) = y r := by
    simp only [Finset.smul_sum, smul_smul]
    rw [sum_comm]
    simp_rw [← Finset.sum_smul, ← dot, orthonormal_iff_ite.mp hw]
    simp
  rw [h]

private lemma loss_formula (X : Fin n → Fin p → Vec d) (w : Fin k → Vec p)
    (hw : Orthonormal ℝ w) (Y : Fin k → Fin n → Vec d) :
    loss X w Y = total X - (∑ r, variance X (w r)) +
      (∑ i, ∑ r, ‖score X (w r) i - Y r i‖ ^ 2) / n := by
  have hv : (∑ r, variance X (w r)) = (∑ i, ∑ r, ‖score X (w r) i‖ ^ 2) / n := by
    unfold variance
    rw [← sum_div, sum_comm]
  rw [hv, loss, total, ← sub_div, ← add_div, ← sum_sub_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum]
  rw [pairing (centered X i) w (fun r => Y r i), synth_norm w hw (fun r => Y r i)]
  unfold score
  ring

private lemma projection_loss (X : Fin n → Fin p → Vec d) (w : Fin k → Vec p)
    (hw : Orthonormal ℝ w) :
    loss X w (score X ∘ w) = total X - (∑ r, variance X (w r)) := by
  rw [loss_formula X w hw]
  simp

private lemma rayleigh (X : Fin n → Fin p → Vec d)
    (b : OrthonormalBasis (Fin p) ℝ (Vec p)) (v : Fin p → ℝ)
    (he : ∀ r, (pointCov X).toEuclideanLin (b r) = v r • b r) (a : Vec p) :
    variance X a = ∑ r, v r * ⟪a, b r⟫ ^ 2 := by
  rw [variance_eq, ← b.sum_inner_mul_inner]
  refine sum_congr rfl fun r _ => ?_
  rw [← symmetric X (b r) a, he, real_inner_smul_left, real_inner_comm (b r) a]
  ring

/- 将特征值减去截断位置的阈值。前 k 项非负，其余项非正。 -/
private lemma weights_le (hk : k ≤ p) (v m : Fin p → ℝ) (hv : Antitone v)
    (hv0 : ∀ i, 0 ≤ v i) (hm0 : ∀ i, 0 ≤ m i) (hm1 : ∀ i, m i ≤ 1)
    (hs : ∑ i, m i = (k : ℝ)) :
    (∑ i, v i * m i) ≤ ∑ r : Fin k, v (Fin.castLE hk r) := by
  have cut : ∃ c : ℝ, (∀ i : Fin p, i.val < k → c ≤ v i) ∧
      (∀ i : Fin p, k ≤ i.val → v i ≤ c) := by
    by_cases h : k < p
    · exact ⟨v ⟨k, h⟩, fun i hi => hv (Fin.le_iff_val_le_val.mpr hi.le),
        fun i hi => hv (Fin.le_iff_val_le_val.mpr hi)⟩
    · exact ⟨0, fun i _ => hv0 i, fun i hi => by omega⟩
  obtain ⟨c, hc, hc'⟩ := cut
  have hbound : (∑ i, (v i - c) * m i) ≤ ∑ r : Fin k, (v (Fin.castLE hk r) - c) := by
    calc
      _ ≤ ∑ i : Fin p, if i.val < k then v i - c else 0 := by
        refine sum_le_sum fun i _ => ?_
        split_ifs with hi
        · exact mul_le_of_le_one_right (sub_nonneg.mpr (hc i hi)) (hm1 i)
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hc' i (le_of_not_gt hi))) (hm0 i)
      _ = _ := by
        rw [← sum_filter]
        symm
        refine sum_bij (fun r _ => Fin.castLE hk r) ?_ ?_ ?_ ?_
        · exact fun r _ => mem_filter.mpr ⟨mem_univ _, r.isLt⟩
        · exact fun _ _ _ _ e => Fin.castLE_injective hk e
        · exact fun i hi => ⟨⟨i.val, (mem_filter.mp hi).2⟩, mem_univ _, rfl⟩
        · exact fun _ _ => rfl
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, hs, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hbound
  linarith

private lemma optimal (X : Fin n → Fin p → Vec d)
    (b : OrthonormalBasis (Fin p) ℝ (Vec p)) (v : Fin p → ℝ)
    (hv : Antitone v) (hv0 : ∀ r, 0 ≤ v r)
    (he : ∀ r, (pointCov X).toEuclideanLin (b r) = v r • b r)
    (hk : k ≤ p) (w : Fin k → Vec p) (hw : Orthonormal ℝ w) :
    (∑ r, variance X (w r)) ≤ ∑ r : Fin k, v (Fin.castLE hk r) := by
  let m := fun i : Fin p => ∑ r, ⟪w r, b i⟫ ^ 2
  have hm0 (i : Fin p) : 0 ≤ m i := sum_nonneg fun _ _ => sq_nonneg _
  have hm1 (i : Fin p) : m i ≤ 1 := by
    simpa [m] using hw.sum_inner_products_le (s := univ) (b i)
  have hs : ∑ i, m i = (k : ℝ) := by
    unfold m
    rw [sum_comm]
    simp [b.sum_sq_inner_left, hw.1]
  simp_rw [rayleigh X b v he]
  rw [sum_comm]
  simp_rw [← mul_sum]
  exact weights_le hk v m hv hv0 hm0 hm1 hs

end PointPCA

open PointPCA

theorem OMA.solution : type_of% @OMA.S_mo_54695_c2.main := by
  refine ⟨?_, example_flat⟩
  intro n p d _hn _hp _hd X
  refine ⟨blockTrace X, coordinates X, ?_⟩
  have hT := symmetric X
  let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  let v := hT.eigenvalues finrank_euclideanSpace_fin
  have hv : Antitone v := hT.eigenvalues_antitone finrank_euclideanSpace_fin
  have he (r : Fin p) : (pointCov X).toEuclideanLin (b r) = v r • b r := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      hT.apply_eigenvectorBasis finrank_euclideanSpace_fin r
  have hvar (r : Fin p) : variance X (b r) = v r := by
    rw [variance_eq, he, real_inner_smul_right, b.inner_eq_one, mul_one]
  have hv0 (r : Fin p) : 0 ≤ v r := by
    rw [← hvar, variance]
    positivity
  refine ⟨b, v, hv, hv0, he, hvar, ?_, ?_, ?_⟩
  · intro r s hrs
    rw [score_inner, he, real_inner_smul_right, b.inner_eq_zero hrs, mul_zero]
  · simpa only [hvar] using all_variance X b
  · intro k hk top
    have htop : Orthonormal ℝ top :=
      b.orthonormal.comp (Fin.castLE hk) (Fin.castLE_injective hk)
    have hl := projection_loss X top htop
    refine ⟨htop, hl, ?_⟩
    intro w hw
    have hmax : (∑ r, variance X (w r)) ≤ ∑ r, variance X (top r) := by
      simpa only [top, hvar] using optimal X b v hv hv0 he hk w hw
    refine ⟨hmax, fun Y => ?_⟩
    rw [hl, loss_formula X w hw Y]
    exact (sub_le_sub_left hmax _).trans (le_add_of_nonneg_right (by positivity))
