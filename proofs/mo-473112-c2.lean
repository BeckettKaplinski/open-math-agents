import OMAStatements.S_mo_473112_c2

/-!
# 色散点的维数上确界

上界和实值情形沿用 proofs/mo-473112.lean 的证明，源自 Pietro Majer 的分解。

下界的证明对每个 0 < s < 1 构造一个映射。取尺度 r，使 r^s ≥ 16r。
逐位编码将单位区间嵌入实线，逆映射为 s-Hölder 映射。取 m 份编码集的
乘积并在剩余坐标补零，所得集合 S 的 Hausdorff 维数至少为 ms。

令 t 为输入点到 S 的距离，将前 m 个坐标平移 g(t)。在第 k 个尺度，
第 k mod 2 个坐标的平移量取 r^k/2，落在编码值之差的空隙中。这样
g 可以 Lipschitz 延拓，且当 t 很小时，输出到 S 的投影像的距离至少为 t。
这给出 S 中每一点的色散估计。令 s 趋向 1 即得上确界。
-/

namespace OMA.P_mo_473112_c2

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal NNReal

private def D {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k l : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ y ∈ ball x (1 / (l + 1 : ℝ)), (1 / (k + 1 : ℝ)) * ‖y - x‖ ≤ ‖f y - f x‖}

private lemma dispersionPoints_subset_iUnion_D {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    OMA.S_mo_473112_c2.dispersionPoints f ⊆ ⋃ (k : ℕ) (l : ℕ), D f k l := by
  intro x hx
  have hpos : 0 < Filter.liminf (fun y => ‖f y - f x‖ / ‖y - x‖) (𝓝[≠] x) := hx
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) (𝓝[≠] x) (fun y => ‖f y - f x‖ / ‖y - x‖) :=
    isBoundedUnder_of ⟨0, fun y => div_nonneg (norm_nonneg (f y - f x)) (norm_nonneg (y - x))⟩
  have hev := Filter.eventually_lt_of_lt_liminf hk hbdd
  obtain ⟨δ, hδ, hball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt hδ
  refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨l, fun y hy => ?_⟩⟩
  rcases eq_or_ne y x with rfl | hyx
  · simp
  · have hyδ : y ∈ ball x δ := mem_ball.mpr ((mem_ball.mp hy).trans hl)
    have hlt := hball ⟨hyδ, hyx⟩
    have hn : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hyx
    exact ((lt_div_iff₀ hn).mp hlt).le

private lemma dimH_D_inter_ball_le {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k l : ℕ) (q : EuclideanSpace ℝ (Fin n)) :
    dimH (D f k l ∩ ball q (1 / (2 * (l + 1 : ℝ)))) ≤ (m : ENNReal) := by
  let S := ↥(D f k l ∩ ball q (1 / (2 * (l + 1 : ℝ))))
  let g : S → EuclideanSpace ℝ (Fin m) := fun x => f x.1
  have hg : AntilipschitzWith (k + 1 : NNReal) g := by
    rw [antilipschitzWith_iff_le_mul_dist]
    intro x y
    have hxq : dist x.1 q < 1 / (2 * (l + 1 : ℝ)) := mem_ball.mp x.2.2
    have hyq : dist y.1 q < 1 / (2 * (l + 1 : ℝ)) := mem_ball.mp y.2.2
    have hyx : y.1 ∈ ball x.1 (1 / (l + 1 : ℝ)) := by
      rw [mem_ball]
      calc dist y.1 x.1 ≤ dist y.1 q + dist q x.1 := dist_triangle y.1 q x.1
        _ = dist y.1 q + dist x.1 q := by rw [dist_comm q x.1]
        _ < 1 / (2 * (l + 1 : ℝ)) + 1 / (2 * (l + 1 : ℝ)) := add_lt_add hyq hxq
        _ = 1 / (l + 1 : ℝ) := by field_simp; ring
    have hD := x.2.1 y.1 hyx
    have hmul : ‖y.1 - x.1‖ ≤ ((k + 1 : NNReal) : ℝ) * ‖f y.1 - f x.1‖ := by
      have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      calc ‖y.1 - x.1‖ = (k + 1 : ℝ) * ((1 / (k + 1 : ℝ)) * ‖y.1 - x.1‖) := by
            field_simp
        _ ≤ (k + 1 : ℝ) * ‖f y.1 - f x.1‖ := mul_le_mul_of_nonneg_left hD hkpos.le
        _ = ((k + 1 : NNReal) : ℝ) * ‖f y.1 - f x.1‖ := by norm_cast
    calc dist x y = dist y.1 x.1 := by rw [Subtype.dist_eq, dist_comm]
      _ = ‖y.1 - x.1‖ := dist_eq_norm _ _
      _ ≤ ((k + 1 : NNReal) : ℝ) * ‖f y.1 - f x.1‖ := hmul
      _ = ((k + 1 : NNReal) : ℝ) * ‖f x.1 - f y.1‖ := by rw [norm_sub_rev]
      _ = ((k + 1 : NNReal) : ℝ) * dist (g x) (g y) := by rw [← dist_eq_norm]
  calc dimH (D f k l ∩ ball q (1 / (2 * (l + 1 : ℝ))))
      = dimH ((Subtype.val : S → EuclideanSpace ℝ (Fin n)) '' univ) := by
        rw [Subtype.coe_image_univ]
    _ = dimH (univ : Set S) := isometry_subtype_coe.dimH_image univ
    _ ≤ dimH (g '' univ) := hg.le_dimH_image univ
    _ ≤ dimH (univ : Set (EuclideanSpace ℝ (Fin m))) := dimH_mono (subset_univ _)
    _ = (m : ENNReal) := by rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]

private lemma dimH_dispersionPoints_le {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    dimH (OMA.S_mo_473112_c2.dispersionPoints f) ≤ (m : ENNReal) := by
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n))
  have : Countable Q := hQc.to_subtype
  have hsub : OMA.S_mo_473112_c2.dispersionPoints f ⊆
      ⋃ (k : ℕ) (l : ℕ) (q : Q), (D f k l ∩ ball q.1 (1 / (2 * (l + 1 : ℝ)))) := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (dispersionPoints_subset_iUnion_D f hx)
    obtain ⟨l, hxD⟩ := mem_iUnion.mp hk
    obtain ⟨q, hqQ, hqx⟩ := hQd.exists_dist_lt x (by positivity : (0 : ℝ) < 1 / (2 * (l + 1 : ℝ)))
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨⟨q, hqQ⟩, hxD, mem_ball.mpr hqx⟩⟩⟩
  refine (dimH_mono hsub).trans ?_
  simp only [dimH_iUnion]
  exact iSup_le fun k => iSup_le fun l => iSup_le fun q => dimH_D_inter_ball_le f k l q.1

private lemma countable_of_pairwise_dist {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℝ} (hr : 0 < r) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist x y) :
    S.Countable := by
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n))
  have : Countable Q := hQc.to_subtype
  choose φ hφQ hφd using fun (x : S) => hQd.exists_dist_lt x.1 (half_pos hr)
  let ψ : S → Q := fun x => ⟨φ x, hφQ x⟩
  have hinj : Function.Injective ψ := by
    intro x y hxy
    by_contra hne
    have hxy' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have h1 := hsep x.1 x.2 y.1 y.2 hxy'
    have hφeq : φ x = φ y := congrArg Subtype.val hxy
    have h2 : dist x.1 y.1 < r := by
      calc dist x.1 y.1 ≤ dist x.1 (φ x) + dist (φ x) y.1 := dist_triangle _ _ _
        _ = dist x.1 (φ x) + dist y.1 (φ y) := by rw [hφeq, dist_comm (φ y) y.1]
        _ < r / 2 + r / 2 := add_lt_add (hφd x) (hφd y)
        _ = r := add_halves r
    linarith
  exact hinj.countable

private lemma norm_fin1 {v : EuclideanSpace ℝ (Fin 1)} : ‖v‖ = |v.ofLp 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma countable_D_of_one {n : ℕ} (hn : 2 ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1)) (hf : Continuous f) (k l : ℕ) :
    (D f k l).Countable := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (f x).ofLp 0
  have hφ : Continuous φ := (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp hf
  let r : ℝ := 1 / (l + 1 : ℝ)
  have hr : 0 < r := by positivity
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n)
  let Dmin : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ y ∈ ball x r \ {x}, φ x < φ y}
  let Dmax : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ y ∈ ball x r \ {x}, φ y < φ x}
  have hsub : D f k l ⊆ Dmin ∪ Dmax := by
    intro x hx
    have hnz : ∀ y ∈ ball x r \ {x}, φ y - φ x ≠ 0 := by
      intro y hy heq
      have hD := hx y hy.1
      have h1 : ‖f y - f x‖ = 0 := by
        rw [norm_fin1, PiLp.sub_apply]
        simp [φ, heq]
      rw [h1] at hD
      have hkpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      have hyx : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hy.2
      linarith [mul_pos hkpos hyx]
    let S := sphere x (r / 2)
    have hSsub : S ⊆ ball x r \ {x} := fun z hz => by
      have hdz : dist z x = r / 2 := mem_sphere.mp hz
      refine ⟨mem_ball.mpr (by linarith), fun h => ?_⟩
      subst h
      rw [dist_self] at hdz
      linarith
    have hSconn := isConnected_sphere hrank x (half_pos hr).le
    have himg : IsPreconnected ((fun w => φ w - φ x) '' S) :=
      hSconn.isPreconnected.image _ (hφ.sub continuous_const).continuousOn
    have himgsub : (fun w => φ w - φ x) '' S ⊆ Iio 0 ∪ Ioi 0 := by
      rintro _ ⟨w, hw, rfl⟩
      exact lt_or_gt_of_ne (hnz w (hSsub hw))
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
      Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ =>
        absurd ((mem_Ioi.mp h2).trans (mem_Iio.mp h1)) (lt_irrefl 0)
    have hcases := himg.subset_or_subset isOpen_Iio isOpen_Ioi hdisj himgsub
    have hrad : ∀ y ∈ ball x r \ {x}, ∀ z ∈ S,
        (0 < φ y - φ x ↔ 0 < φ z - φ x) := by
      intro y hy z hz
      let s : ℝ := ‖y - x‖
      have hspos : 0 < s := norm_sub_pos_iff.mpr hy.2
      have hslt : s < r := by simpa [s, dist_eq_norm] using mem_ball.mp hy.1
      let γ : ℝ → EuclideanSpace ℝ (Fin n) :=
        fun t => x + ((1 - t) + t * (r / (2 * s))) • (y - x)
      have hγcont : Continuous γ :=
        continuous_const.add (((continuous_const.sub continuous_id).add
          (continuous_id.mul continuous_const)).smul continuous_const)
      have hγmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball x r \ {x} := by
        intro t ht
        have hcpos : 0 < (1 - t) + t * (r / (2 * s)) := by
          rcases eq_or_lt_of_le ht.1 with rfl | htpos
          · norm_num
          · have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
            have h2 : 0 < t * (r / (2 * s)) := mul_pos htpos (div_pos hr (by positivity))
            linarith
        have hnorm : ‖γ t - x‖ = ((1 - t) + t * (r / (2 * s))) * s := by
          rw [show γ t - x = ((1 - t) + t * (r / (2 * s))) • (y - x) from add_sub_cancel_left _ _,
            norm_smul, Real.norm_of_nonneg hcpos.le]
        have hnormlt : ‖γ t - x‖ < r := by
          rw [hnorm]
          calc ((1 - t) + t * (r / (2 * s))) * s
              = (1 - t) * s + t * (r / 2) := by field_simp
            _ < (1 - t) * r + t * r := by
                have h1 : (1 - t) * s ≤ (1 - t) * r :=
                  mul_le_mul_of_nonneg_left hslt.le (sub_nonneg.mpr ht.2)
                rcases eq_or_lt_of_le ht.1 with rfl | htpos
                · linarith
                · have h2 : t * (r / 2) < t * r := by nlinarith
                  linarith
            _ = r := by ring
        have hnormpos : 0 < ‖γ t - x‖ := by rw [hnorm]; exact mul_pos hcpos hspos
        exact ⟨mem_ball.mpr (by rwa [dist_eq_norm]), fun h => by
          rw [h, sub_self, norm_zero] at hnormpos; exact lt_irrefl 0 hnormpos⟩
      have hγimg : IsPreconnected ((fun t => φ (γ t) - φ x) '' Icc 0 1) :=
        isPreconnected_Icc.image _ ((hφ.comp hγcont).sub continuous_const).continuousOn
      have hγsub : (fun t => φ (γ t) - φ x) '' Icc 0 1 ⊆ Iio 0 ∪ Ioi 0 := by
        rintro _ ⟨t, ht, rfl⟩
        exact lt_or_gt_of_ne (hnz (γ t) (hγmem t ht))
      have hγ1 : γ 1 ∈ S := by
        rw [mem_sphere, dist_eq_norm, show γ 1 - x = (r / (2 * s)) • (y - x) by simp [γ],
          norm_smul, Real.norm_of_nonneg (div_pos hr (by positivity)).le]
        change (r / (2 * s)) * s = r / 2
        field_simp
      have h01 : 0 < φ (γ 0) - φ x ↔ 0 < φ (γ 1) - φ x := by
        rcases hγimg.subset_or_subset isOpen_Iio isOpen_Ioi hdisj hγsub with hI | hI
        · have h0 : φ (γ 0) - φ x < 0 := hI ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
          have h1 : φ (γ 1) - φ x < 0 := hI ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
          exact ⟨fun h => absurd (h.trans h0) (lt_irrefl 0), fun h => absurd (h.trans h1) (lt_irrefl 0)⟩
        · have h0 : 0 < φ (γ 0) - φ x := hI ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
          have h1 : 0 < φ (γ 1) - φ x := hI ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
          exact ⟨fun _ => h1, fun _ => h0⟩
      have hγ0 : γ 0 = y := by simp [γ]
      rw [hγ0] at h01
      rcases hcases with hI | hI
      · have ha : φ (γ 1) - φ x < 0 := hI ⟨γ 1, hγ1, rfl⟩
        have hb : φ z - φ x < 0 := hI ⟨z, hz, rfl⟩
        rw [h01]
        exact ⟨fun h => absurd (h.trans ha) (lt_irrefl 0), fun h => absurd (h.trans hb) (lt_irrefl 0)⟩
      · have ha : 0 < φ (γ 1) - φ x := hI ⟨γ 1, hγ1, rfl⟩
        have hb : 0 < φ z - φ x := hI ⟨z, hz, rfl⟩
        rw [h01]
        exact ⟨fun _ => hb, fun _ => ha⟩
    obtain ⟨z₀, hz₀⟩ := hSconn.nonempty
    rcases lt_or_gt_of_ne (hnz z₀ (hSsub hz₀)) with hlt | hgt
    · right
      intro y hy
      have hny : ¬ 0 < φ y - φ x := by
        rw [hrad y hy z₀ hz₀]
        linarith
      have hne := hnz y hy
      exact sub_lt_zero.mp ((lt_or_gt_of_ne hne).resolve_right hny)
    · left
      intro y hy
      have hpy : 0 < φ y - φ x := (hrad y hy z₀ hz₀).mpr hgt
      linarith
  have hc1 : Dmin.Countable := countable_of_pairwise_dist hr fun x hx y hy hxy => by
    by_contra hlt
    push Not at hlt
    have h1 := hx y ⟨mem_ball.mpr (by rwa [dist_comm]), hxy.symm⟩
    have h2 := hy x ⟨mem_ball.mpr hlt, hxy⟩
    linarith
  have hc2 : Dmax.Countable := countable_of_pairwise_dist hr fun x hx y hy hxy => by
    by_contra hlt
    push Not at hlt
    have h1 := hx y ⟨mem_ball.mpr (by rwa [dist_comm]), hxy.symm⟩
    have h2 := hy x ⟨mem_ball.mpr hlt, hxy⟩
    linarith
  exact (hc1.union hc2).mono hsub

noncomputable section

private abbrev I := ↥(Icc (0 : ℝ) 1)
private abbrev V (m : ℕ) := Fin m → ℝ
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/- q 是原区间的缩放比，r 是编码的缩放比。取 r 足够小，使 q = r^s
且 q ≥ 16r。这样相同首位对应的区间比不同首位间的空隙小得多。 -/
private structure Scale where
  s : ℝ≥0
  hs : 0 < s
  r : ℝ
  hr : 0 < r
  q : ℝ
  hq : 0 < q
  hq1 : q < 1
  eq : q = r ^ (s : ℝ)
  sep : 16 * r ≤ q

namespace Scale

private lemma make (s : ℝ≥0) (hs : 0 < s) (hs1 : s < 1) : ∃ a : Scale, a.s = s := by
  have ht : 0 < 1 - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hs1)
  let r : ℝ := (1 / 16 : ℝ) ^ (1 - (s : ℝ))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr ht)
  have hq := Real.rpow_pos_of_pos hr (s : ℝ)
  refine ⟨⟨s, hs, r, hr, r ^ (s : ℝ), hq,
    Real.rpow_lt_one hr.le hr1 (NNReal.coe_pos.mpr hs), rfl, ?_⟩, rfl⟩
  have h : r ^ (1 - (s : ℝ)) = 1 / 16 := Real.rpow_inv_rpow (by norm_num) ht.ne'
  rw [Real.rpow_sub hr, Real.rpow_one, div_eq_iff hq.ne'] at h
  linarith

variable (a : Scale)

private lemma small : a.r < 1 / 2 := by linarith [a.sep, a.hq1]

private def digit (x : I) : ℤ := ⌊x.val / a.q⌋
private def step (x : I) : I :=
  ⟨Int.fract (x.val / a.q), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

private lemma decompose (x : I) : x.val = a.q * ((a.digit x : ℝ) + (a.step x).val) := by
  unfold digit step
  dsimp only
  rw [Int.floor_add_fract, mul_div_cancel₀ _ a.hq.ne']

private def term (x : I) (k : ℕ) : ℝ :=
  a.r ^ k * (2 * (a.digit (a.step^[k] x) : ℝ))

private def code (x : I) : ℝ := ∑' k, a.term x k

private lemma term_bounds (x : I) (k : ℕ) :
    0 ≤ a.term x k ∧ a.term x k ≤ a.r ^ k * (2 * (1 / a.q)) := by
  have hr := a.hr
  let z := a.step^[k] x
  have hd : 0 ≤ (a.digit z : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr (div_nonneg z.property.1 a.hq.le)
  have hu : (a.digit z : ℝ) ≤ 1 / a.q :=
    (Int.floor_le _).trans (div_le_div_of_nonneg_right z.property.2 a.hq.le)
  exact ⟨mul_nonneg (pow_nonneg hr.le _) (by linarith),
    mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr.le _)⟩

private lemma sum_major : Summable (fun k : ℕ => a.r ^ k * (2 * (1 / a.q))) :=
  (summable_geometric_of_lt_one a.hr.le (by linarith [a.small])).mul_right _

private lemma summable_term (x : I) : Summable (a.term x) :=
  Summable.of_nonneg_of_le (fun k => (a.term_bounds x k).1)
    (fun k => (a.term_bounds x k).2) a.sum_major

private lemma code_bounds (x : I) : 0 ≤ a.code x ∧ a.code x ≤ 4 / a.q := by
  refine ⟨tsum_nonneg fun k => (a.term_bounds x k).1, ?_⟩
  have h := (a.summable_term x).tsum_le_tsum (fun k => (a.term_bounds x k).2) a.sum_major
  rw [tsum_mul_right, tsum_geometric_of_lt_one a.hr.le (by linarith [a.small])] at h
  have hq := a.hq
  have ht : 0 < 1 - a.r := by linarith [a.small]
  apply h.trans
  field_simp
  linarith [a.small]

private lemma code_rec (x : I) :
    a.code x = 2 * (a.digit x : ℝ) + a.r * a.code (a.step x) := by
  unfold code
  rw [(a.summable_term x).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp [term]
  · apply tsum_congr
    intro k
    simp only [term, Function.iterate_succ_apply, pow_succ]
    ring

private lemma tail_bound (x : I) : a.r * a.code x ≤ 1 / 4 := by
  apply (mul_le_mul_of_nonneg_left (a.code_bounds x).2 a.hr.le).trans
  rw [← mul_div_assoc, div_le_iff₀ a.hq]
  linarith [a.sep]

private lemma close_digit {x y : I} (h : dist (a.code x) (a.code y) < 1) :
    a.digit x = a.digit y := by
  rw [Real.dist_eq, abs_lt] at h
  have hx := a.code_rec x
  have hy := a.code_rec y
  have he : |(a.digit x : ℝ) - a.digit y| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [a.tail_bound (a.step x), a.tail_bound (a.step y),
      mul_nonneg a.hr.le (a.code_bounds (a.step x)).1,
      mul_nonneg a.hr.le (a.code_bounds (a.step y)).1]
  have hi : |a.digit x - a.digit y| < 1 := by exact_mod_cast he
  rw [abs_lt] at hi
  omega

private lemma same_digit {x y : I} (h : a.digit x = a.digit y) :
    dist x.val y.val = a.q * dist (a.step x).val (a.step y).val ∧
    dist (a.code x) (a.code y) = a.r * dist (a.code (a.step x)) (a.code (a.step y)) := by
  constructor
  · rw [a.decompose x, a.decompose y, h, Real.dist_eq, Real.dist_eq, ← mul_sub,
      add_sub_add_left_eq_sub, abs_mul, abs_of_pos a.hq]
  · rw [a.code_rec x, a.code_rec y, h, Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub,
      ← mul_sub, abs_mul, abs_of_pos a.hr]

private lemma gap (k : ℕ) (x y : I)
    (h : dist (a.code x) (a.code y) < a.r ^ k) :
    dist (a.code x) (a.code y) ≤ a.r ^ k / 4 := by
  induction k generalizing x y with
  | zero =>
    rw [pow_zero] at h ⊢
    have he := a.close_digit h
    rw [a.code_rec x, a.code_rec y, he, Real.dist_eq, add_sub_add_left_eq_sub]
    rw [abs_le]
    constructor <;> linarith [a.tail_bound (a.step x), a.tail_bound (a.step y),
      mul_nonneg a.hr.le (a.code_bounds (a.step x)).1,
      mul_nonneg a.hr.le (a.code_bounds (a.step y)).1]
  | succ k ih =>
    have hd := a.close_digit (h.trans_le (pow_le_one₀ a.hr.le (by linarith [a.small])))
    rw [(a.same_digit hd).2, pow_succ'] at h ⊢
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (ih _ _ ((mul_lt_mul_iff_right₀ a.hr).mp h)) a.hr.le

private lemma decode (x y : I) :
    dist x.val y.val ≤ dist (a.code x) (a.code y) ^ (a.s : ℝ) := by
  rcases (dist_nonneg (x := x.val) (y := y.val)).eq_or_lt with h|h
  · rw [← h]
    positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h a.hq1
  clear h
  induction k generalizing x y with
  | zero =>
    rw [pow_zero, Real.dist_eq, lt_abs] at hk
    rcases hk with h|h <;> linarith [x.property.1, x.property.2, y.property.1, y.property.2]
  | succ k ih =>
    by_cases hc : dist (a.code x) (a.code y) < 1
    · obtain ⟨h₁,h₂⟩ := a.same_digit (a.close_digit hc)
      rw [pow_succ', h₁] at hk
      rw [h₁, h₂, Real.mul_rpow a.hr.le dist_nonneg, ← a.eq]
      exact mul_le_mul_of_nonneg_left (ih _ _ ((mul_lt_mul_iff_right₀ a.hq).mp hk)) a.hq.le
    · apply le_trans _ (Real.one_le_rpow (not_lt.mp hc) a.s.coe_nonneg)
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [x.property.1, x.property.2, y.property.1, y.property.2]

/- 在 r^(k+1) ≤ 16t ≤ r^k 时，指定第 k mod 2 个坐标的平移量为 r^k/2。
同一坐标的两个指定区间之间至少隔了一个完整尺度，所以可以 Lipschitz 延拓。 -/
private def window (i : ℕ) (t z : ℝ) : Prop :=
  (t = 0 ∧ z = 0) ∨ ∃ k : ℕ, k % 2 = i ∧ a.r ^ (k+1) ≤ 16*t ∧
    16*t ≤ a.r ^ k ∧ z = a.r ^ k / 2

private def K : ℝ≥0 := ⟨16 / a.r, div_nonneg (by norm_num) a.hr.le⟩

private lemma window_nonneg {i : ℕ} {t z : ℝ} (h : a.window i t z) : 0 ≤ z := by
  rcases h with ⟨_,rfl⟩ | ⟨k,_,_,_,rfl⟩
  · exact le_rfl
  · exact half_pos (pow_pos a.hr k) |>.le

private lemma window_sub {i : ℕ} {t u z w : ℝ} (h : a.window i t z) (h' : a.window i u w) :
    z - w ≤ (a.K : ℝ) * dist t u := by
  have hw := a.window_nonneg h'
  by_cases hzw : z ≤ w
  · exact (sub_nonpos.mpr hzw).trans (mul_nonneg a.K.coe_nonneg dist_nonneg)
  rcases h with ⟨_, rfl⟩ | ⟨k,hk,ht,_,rfl⟩
  · exact (hzw hw).elim
  have hu : 16 * u ≤ a.r ^ (k+2) := by
    rcases h' with ⟨rfl, _⟩ | ⟨j,hj,_,hu,rfl⟩
    · rw [mul_zero]
      exact pow_nonneg a.hr.le _
    have hlt : k < j := by
      by_contra! hle
      exact hzw (div_le_div_of_nonneg_right
        (pow_le_pow_of_le_one a.hr.le (by linarith [a.small]) hle) (by norm_num))
    exact hu.trans (pow_le_pow_of_le_one a.hr.le (by linarith [a.small]) (by omega))
  have hhalf : a.r ^ (k+2) ≤ a.r ^ (k+1) * (1 / 2) := by
    rw [pow_succ a.r (k+1)]
    exact mul_le_mul_of_nonneg_left a.small.le (pow_nonneg a.hr.le _)
  apply (sub_le_self _ hw).trans
  change a.r ^ k / 2 ≤ 16 / a.r * dist t u
  rw [div_mul_eq_mul_div, le_div_iff₀ a.hr, Real.dist_eq]
  rw [pow_succ a.r k] at ht hhalf
  linarith [le_abs_self (t-u)]

private lemma extend (i : ℕ) :
    ∃ g : ℝ → ℝ, LipschitzWith a.K g ∧ ∀ t z, a.window i t z → g t = z := by
  classical
  let S := {t | ∃ z, a.window i t z}
  let f : ℝ → ℝ := fun t => if h : t ∈ S then Classical.choose h else 0
  have hf (t : ℝ) (ht : t ∈ S) : a.window i t (f t) := by
    simp only [f, dif_pos ht]
    exact Classical.choose_spec ht
  have hL : LipschitzOnWith a.K f S := by
    refine LipschitzOnWith.of_dist_le_mul fun t ht u hu => ?_
    rw [Real.dist_eq, abs_le]
    have h := a.window_sub (hf u hu) (hf t ht)
    rw [dist_comm u t] at h
    exact ⟨by linarith, a.window_sub (hf t ht) (hf u hu)⟩
  obtain ⟨g,hg,hfg⟩ := hL.extend_real
  refine ⟨g,hg,fun t z hz => ?_⟩
  have ht : t ∈ S := ⟨z, hz⟩
  rw [← hfg ht]
  have h₁ := a.window_sub (hf t ht) hz
  have h₂ := a.window_sub hz (hf t ht)
  rw [dist_self, mul_zero] at h₁ h₂
  linarith

private lemma shift {m : ℕ} (hm : 2 ≤ m) :
    ∃ g : ℝ → V m, LipschitzWith a.K g ∧ g 0 = 0 ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 / 16 → ∃ i : Fin m, ∃ k : ℕ,
      16 * t ≤ a.r ^ k ∧ g t i = a.r ^ k / 2 := by
  choose f hf hf' using a.extend
  let g : ℝ → V m := fun t i => f i.val t
  refine ⟨g, LipschitzWith.of_dist_le_mul fun t u => ?_, ?_, ?_⟩
  · exact (dist_pi_le_iff (mul_nonneg a.K.coe_nonneg dist_nonneg)).mpr
      fun i => (hf i.val).dist_le_mul t u
  · funext i
    exact hf' i.val 0 0 (.inl ⟨rfl,rfl⟩)
  · intro t ht ht'
    obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near_of_lt_one
      (show 0 < 16 * t by positivity) (by linarith) a.hr (by linarith [a.small])
    exact ⟨⟨k % 2, by omega⟩, k, hk', hf' _ _ _ (.inr ⟨k,rfl,hk.le,hk',rfl⟩)⟩

/- 取乘积空间，前 m 个坐标独立编码，其余坐标固定为零。 -/
private def embed {m : ℕ} (d : ℕ) (x : Fin m → I) : V m × V d :=
  (fun i => a.code (x i), 0)

private def dust (m d : ℕ) := Set.range (a.embed (m := m) d)

private lemma dust_dim (m d : ℕ) :
    (m : ℝ≥0∞) * a.s ≤ dimH (a.dust m d) := by
  classical
  let f := a.embed (m := m) d
  have hn : Nonempty (Fin m → I) := ⟨fun _ => ⟨0, le_rfl, zero_le_one⟩⟩
  let g : V m × V d → V m := fun p i => (Function.invFun f p i).val
  have hg (x : Fin m → I) (i : Fin m) : g (f x) i = (x i).val := by
    have h := Function.invFun_eq (f := f) (show ∃ y, f y = f x from ⟨x,rfl⟩)
    have he : a.code (Function.invFun f (f x) i) = a.code (x i) :=
      congrArg (fun p : V m × V d => p.1 i) h
    have hi := a.decode (Function.invFun f (f x) i) (x i)
    rw [he, dist_self, Real.zero_rpow (NNReal.coe_pos.mpr a.hs).ne'] at hi
    exact dist_le_zero.mp hi
  have hh : HolderOnWith 1 a.s g (a.dust m d) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    change edist (g (f x)) (g (f y)) ≤ (↑(1 : ℝ≥0) : ℝ≥0∞) * edist (f x) (f y) ^ (a.s : ℝ)
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg a.s.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
    rw [hg, hg]
    apply (a.decode (x i) (y i)).trans
    apply Real.rpow_le_rpow dist_nonneg _ a.s.coe_nonneg
    rw [Prod.dist_eq]
    exact (dist_le_pi_dist (f x).1 (f y).1 i).trans (le_max_left _ _)
  let c : V m := fun _ => 1 / 2
  have hsub : ball c (1 / 2) ⊆ g '' (a.dust m d) := by
    intro v hv
    have hmem (i : Fin m) : v i ∈ Icc (0 : ℝ) 1 := by
      have hi := (dist_le_pi_dist v c i).trans_lt (mem_ball.mp hv)
      rw [Real.dist_eq, abs_lt] at hi
      dsimp only [c] at hi
      constructor <;> linarith
    let x : Fin m → I := fun i => ⟨v i, hmem i⟩
    exact ⟨f x, ⟨x,rfl⟩, funext (hg x)⟩
  have hdim := (dimH_mono hsub).trans (hh.dimH_image_le a.hs)
  rw [Real.dimH_ball_pi_fin c (by norm_num)] at hdim
  exact (ENNReal.le_div_iff_mul_le (.inl (ENNReal.coe_ne_zero.mpr a.hs.ne'))
    (.inl ENNReal.coe_ne_top)).mp hdim

/- 平移后，任一编码点与原编码集的距离至少为 4t。 -/
private lemma avoid {m d : ℕ} {z p : V m × V d} (hz : z ∈ a.dust m d)
    (hp : p ∈ a.dust m d) {t : ℝ} {v : V m}
    (hv : ∃ i : Fin m, ∃ k : ℕ, 16 * t ≤ a.r ^ k ∧ v i = a.r ^ k / 2) :
    4 * t ≤ dist (z.1 + v) p.1 := by
  obtain ⟨x,rfl⟩ := hz
  obtain ⟨y,rfl⟩ := hp
  obtain ⟨i,k,ht,hi⟩ := hv
  refine le_trans ?_ (dist_le_pi_dist _ _ i)
  change 4 * t ≤ dist (a.code (x i) + v i) (a.code (y i))
  by_contra! h
  rw [hi, Real.dist_eq, abs_lt] at h
  have hlt : dist (a.code (x i)) (a.code (y i)) < a.r ^ k := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [pow_pos a.hr k]
  have hgap := a.gap k _ _ hlt
  rw [Real.dist_eq, abs_le] at hgap
  linarith

private lemma build {m : ℕ} (hm : 2 ≤ m) (d : ℕ) :
    ∃ (F : V m × V d → V m) (L : ℝ≥0), LipschitzWith L F ∧
      ∀ p ∈ a.dust m d, ∀ᶠ y in 𝓝 p, dist y p ≤ (L : ℝ) * dist (F y) (F p) := by
  obtain ⟨g,hg,hg0,hshift⟩ := a.shift hm
  let S := a.dust m d
  let F (y : V m × V d) := y.1 + g (infDist y S)
  have hfst : LipschitzWith 1 (Prod.fst : V m × V d → V m) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]
    exact le_max_left _ _
  refine ⟨F, 1 + a.K * 1, hfst.add (hg.comp (lipschitz_infDist_pt S)), ?_⟩
  intro p hp
  have hp' : p ∈ S := hp
  have hne : S.Nonempty := ⟨p,hp'⟩
  have hFp : F p = p.1 := by simp only [F, infDist_zero_of_mem hp', hg0, add_zero]
  filter_upwards [ball_mem_nhds p (by norm_num : (0 : ℝ) < 1 / 16)] with y hy
  let t := infDist y S
  have ht : 0 ≤ t := infDist_nonneg
  have ht1 : t ≤ 1 / 16 :=
    (infDist_le_dist_of_mem hp').trans (mem_ball.mp hy).le
  rw [hFp, mul_one, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
  have hbound : t ≤ dist (F y) p.1 := by
    by_contra! h
    have hpos : 0 < t := lt_of_le_of_lt dist_nonneg h
    obtain ⟨z,hz,hzy⟩ := (infDist_lt_iff hne).mp (show infDist y S < 2*t by change t < _; linarith)
    have ha := a.avoid hz hp (hshift t hpos ht1)
    have hb : dist (z.1 + g t) (F y) ≤ dist y z := by
      change dist (z.1 + g t) (y.1 + g t) ≤ _
      rw [dist_add_right, dist_comm y z, Prod.dist_eq]
      exact le_max_left _ _
    linarith [dist_triangle (z.1 + g t) (F y) p.1]
  have hK : 0 ≤ (a.K : ℝ) * dist (F y) p.1 := mul_nonneg a.K.coe_nonneg dist_nonneg
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · have hstep : dist y.1 (F y) ≤ (a.K : ℝ) * t := by
      have h := hg.dist_le_mul 0 t
      rw [hg0, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht] at h
      change dist y.1 (y.1 + g t) ≤ _
      simpa only [add_zero, dist_add_left] using
        (show dist (y.1 + 0) (y.1 + g t) ≤ (a.K : ℝ) * t by rwa [dist_add_left])
    have hle := mul_le_mul_of_nonneg_left hbound a.K.coe_nonneg
    linarith [dist_triangle y.1 (F y) p.1]
  · have hsnd : dist y.2 p.2 ≤ t := by
      apply (le_infDist hne).mpr
      rintro _ ⟨x,rfl⟩
      obtain ⟨w,rfl⟩ := hp
      rw [Prod.dist_eq]
      exact le_max_right _ _
    exact hsnd.trans (hbound.trans (le_add_of_nonneg_right hK))

end Scale

open OMA.S_mo_473112_c2

/- 在原题的欧氏范数下把局部距离估计转成穿孔邻域上的正下极限。 -/
private lemma mem_dispersion {m n : ℕ} (hn : 0 < n) {f : E n → E m}
    {K : ℝ≥0} (hf : LipschitzWith K f) {x : E n} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ y in 𝓝 x, dist y x ≤ C * dist (f y) (f x)) :
    x ∈ dispersionPoints f := by
  have : Nontrivial (E n) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
    exact hn
  let Q := fun y => ‖f y - f x‖ / ‖y - x‖
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] x) Q := by
    refine isBoundedUnder_of ⟨(K : ℝ), fun y => ?_⟩
    by_cases hxy : y = x
    · simp [Q,hxy]
    · apply (div_le_iff₀ (norm_sub_pos_iff.mpr hxy)).mpr
      simpa only [dist_eq_norm] using hf.dist_le_mul y x
  have hpos : 0 < C + 1 := by positivity
  change 0 < liminf Q (𝓝[≠] x)
  refine lt_of_lt_of_le (one_div_pos.mpr hpos) (le_liminf_of_le hb.isCoboundedUnder_ge ?_)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyx
  have hypos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hyx
  rw [dist_eq_norm, dist_eq_norm] at hy
  exact (div_le_div_iff₀ hpos hypos).mpr (by linarith [norm_nonneg (f y - f x)])

private lemma lower {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) (a : Scale) :
    ∃ (f : E n → E m) (K : ℝ≥0), LipschitzWith K f ∧
      (m : ℝ≥0∞) * a.s ≤ dimH (dispersionPoints f) := by
  let e : E n ≃L[ℝ] V m × V (n-m) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
    omega)
  let u : E m ≃L[ℝ] V m := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun])
  obtain ⟨F,L,hF,hlocal⟩ := a.build hm (n-m)
  let f : E n → E m := u.symm ∘ F ∘ e
  obtain ⟨K,hf⟩ : ∃ K, LipschitzWith K f :=
    ⟨_, u.symm.lipschitz.comp (hF.comp e.lipschitz)⟩
  obtain ⟨A,hA⟩ : ∃ A, LipschitzWith A e.symm := ⟨_, e.symm.lipschitz⟩
  obtain ⟨B,hB⟩ : ∃ B, LipschitzWith B u := ⟨_, u.lipschitz⟩
  refine ⟨f,K,hf, (a.dust_dim m (n-m)).trans ?_⟩
  rw [← e.dimH_preimage]
  apply dimH_mono
  intro x hx
  have ht : Tendsto e (𝓝 x) (𝓝 (e x)) := e.continuous.continuousAt
  apply mem_dispersion (by omega) hf (C := (A : ℝ) * (L * (B : ℝ))) (by positivity)
  filter_upwards [ht.eventually (hlocal (e x) hx)] with y hy
  have h₁ := hA.dist_le_mul (e y) (e x)
  rw [e.symm_apply_apply, e.symm_apply_apply] at h₁
  have h₂ := hB.dist_le_mul (f y) (f x)
  simp only [f, Function.comp_apply, u.apply_symm_apply] at h₂
  rw [mul_assoc, mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left
    (hy.trans (mul_le_mul_of_nonneg_left h₂ L.coe_nonneg)) A.coe_nonneg)

end
end OMA.P_mo_473112_c2

open OMA.S_mo_473112_c2 OMA.P_mo_473112_c2
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_473112_c2.main := by
  intro m n hmn
  split_ifs with hm
  · refine le_antisymm (iSup_le fun f => iSup_le fun _ => dimH_dispersionPoints_le f) ?_
    conv_lhs => rw [← mul_one (m : ℝ≥0∞)]
    apply ENNReal.mul_le_of_forall_lt
    intro b hb c hc
    lift c to ℝ≥0 using (hc.trans_le (by simp : (1 : ℝ≥0∞) ≤ ⊤)).ne
    by_cases hc0 : c = 0
    · simp [hc0]
    obtain ⟨a,ha⟩ := Scale.make c (pos_of_ne_zero hc0) (ENNReal.coe_lt_one_iff.mp hc)
    obtain ⟨f,K,hf,h⟩ := lower hm hmn a
    rw [ha] at h
    have hmul : b * (c : ℝ≥0∞) ≤ (m : ℝ≥0∞) * c := mul_le_mul_of_nonneg_right hb.le bot_le
    exact hmul.trans (h.trans
      (le_iSup_of_le f (le_iSup_of_le (show ∃ K, LipschitzWith K f from ⟨K,hf⟩) le_rfl)))
  · refine le_antisymm ?_ bot_le
    refine iSup_le fun f => iSup_le fun ⟨K,hK⟩ => ?_
    have hcase : m = 0 ∨ m = 1 := by omega
    rcases hcase with rfl | rfl
    · simpa using dimH_dispersionPoints_le f
    · have hcount : (dispersionPoints f).Countable := by
        refine Set.Countable.mono (dispersionPoints_subset_iUnion_D f) ?_
        exact Set.countable_iUnion fun k => Set.countable_iUnion fun l =>
          countable_D_of_one (by omega) f hK.continuous k l
      exact hcount.dimH_zero.le
