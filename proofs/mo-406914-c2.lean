import OMAStatements.S_mo_406914_c2

open Set Metric Filter Topology
open OMA.S_mo_406914_c2

namespace DiskConfigurations
noncomputable section

private lemma mark_mem {x y : ℂ} (hx : x ∈ ball (0 : ℂ) 1) (hy : y ∈ ball (0 : ℂ) 1)
    {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) : mark x y n i ∈ ball (0 : ℂ) 1 := by
  have ht : (i : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < n)).2 (by exact_mod_cast hi)⟩
  have h := (convex_ball (0 : ℂ) 1).add_smul_sub_mem hx hy ht
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast] at h
  convert h using 1
  unfold mark stepVec
  ring

private lemma last_mark (x y : ℂ) {n : ℕ} (hn : 0 < n) : mark x y n n = y := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold mark stepVec
  field_simp
  ring

private lemma mark_diff (x y : ℂ) (n i : ℕ) :
    mark x y n (i + 1) - mark x y n i = stepVec x y n := by
  simp only [mark, Nat.cast_add, Nat.cast_one]
  ring

private lemma step_size (x y : ℂ) (n : ℕ) :
    ‖stepVec x y n‖ = dist x y / n := by
  rw [stepVec, norm_div, Complex.norm_natCast, dist_comm, dist_eq_norm]

/- 正向证明。用全纯原函数的增量估计每条小边的误差。 -/
private lemma local_error {f g : ℂ → ℂ} {r ε : ℝ}
    (hg : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt g (f z) z)
    (hu : ∀ a ∈ closedBall (0 : ℂ) 1, ∀ b ∈ closedBall (0 : ℂ) 1, dist a b < r → dist (f a) (f b) < ε)
    {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) (hab : ‖b - a‖ < r) :
    ‖(b - a) * f a - (g b - g a)‖ ≤ ε * ‖b - a‖ := by
  let U := (ball (0 : ℂ) 1) ∩ ball a r
  have hU : Convex ℝ U := (convex_ball _ _).inter (convex_ball _ _)
  have hder : ∀ w ∈ U, HasDerivWithinAt (fun z => g z - z * f a) (f w - f a) U w := by
    intro w hw
    have h := (hg w hw.1).sub ((hasDerivAt_id' w).mul_const (f a))
    rw [one_mul] at h
    exact h.hasDerivWithinAt
  have hbound : ∀ w ∈ U, ‖f w - f a‖ ≤ ε := by
    intro w hw
    rw [← dist_eq_norm]
    exact (hu w (ball_subset_closedBall hw.1) a (ball_subset_closedBall ha) hw.2).le
  have h := hU.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (show a ∈ U from ⟨ha, mem_ball_self ((norm_nonneg _).trans_lt hab)⟩)
    (show b ∈ U from ⟨hb, by rwa [mem_ball, dist_eq_norm]⟩)
  rw [show (b - a) * f a - (g b - g a) = -((g b - b * f a) - (g a - a * f a)) by ring,
    norm_neg]
  exact h

private lemma edge_error {f g p : ℂ → ℂ} {r ε : ℝ} {S : Finset ℂ} {N : ℕ}
    (hg : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt g (f z) z)
    (hu : ∀ a ∈ closedBall (0 : ℂ) 1, ∀ b ∈ closedBall (0 : ℂ) 1, dist a b < r → dist (f a) (f b) < ε)
    (hp : ∀ x ∈ S, p x = f x) {x y : ℂ} (hx : x ∈ ball (0 : ℂ) 1) (hy : y ∈ ball (0 : ℂ) 1)
    {n : ℕ} (hs : sampled S r N x y n) :
    ‖edgeVec p x y n - (g y - g x)‖ ≤ ε * dist x y := by
  obtain ⟨hn, -, hstep, hmem⟩ := hs
  let u := mark x y n
  have tel : ∑ i ∈ Finset.range n, (g (u (i + 1)) - g (u i)) = g y - g x := by
    rw [Finset.sum_range_sub (fun i => g (u i)), show u n = y from last_mark x y hn,
      show u 0 = x by simp [u, mark]]
  rw [edgeVec, ← tel, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range n, ε * ‖stepVec x y n‖ := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [hp _ (hmem i hi'.le)]
      have h := local_error hg hu (mark_mem hx hy hn hi'.le)
        (mark_mem hx hy hn (Nat.succ_le_of_lt hi')) (by rwa [mark_diff])
      rw [mark_diff] at h
      exact h
    _ = ε * dist x y := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, step_size]
      have hnr : (n : ℝ) ≠ 0 := by positivity
      field_simp

private theorem necessary {K : Set ℂ} {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall (0 : ℂ) 1))
    (hd : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hK : f '' (closedBall (0 : ℂ) 1) = K) : admitsConfigurations K := by
  classical
  obtain ⟨g, hg⟩ := hd.isExactOn_ball
  have hu := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hc)
  choose! δ hδ hmod using hu
  refine ⟨δ, hδ, ?_⟩
  intro S hS E N
  let p := Finsupp.indicator S (fun x _ => f x)
  have hp : ∀ x ∈ S, p x = f x := fun _ hx => Finsupp.indicator_of_mem hx _
  refine ⟨p, Finsupp.support_indicator_subset _ _, ?_, ?_⟩
  · intro x hx
    rw [hp x hx, ← hK]
    exact mem_image_of_mem _ (hS hx)
  intro ε _ hε
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [hp x hx, hp y hy]
    exact (hmod ε hε x (hS hx) y (hS hy) hxy).le
  · intro T hT hnet w hw
    rw [← hK] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    obtain ⟨t, ht, hat⟩ := hnet a ha
    refine ⟨t, ht, ?_⟩
    rw [hp t (hT ht)]
    exact (hmod ε hε a ha t (hS (hT ht)) hat).le
  · intro x hx y hy z hz l m n hl hm hn
    have h₁ := edge_error hg (hmod ε hε) hp hx hy hl
    have h₂ := edge_error hg (hmod ε hε) hp hy hz hm
    have h₃ := edge_error hg (hmod ε hε) hp hx hz hn
    unfold balanced
    rw [show edgeVec p x y l + edgeVec p y z m - edgeVec p x z n =
      (edgeVec p x y l - (g y - g x)) + (edgeVec p y z m - (g z - g y)) -
        (edgeVec p x z n - (g z - g x)) by abel, mul_add, mul_add]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

/- 有限测试的解不必相容。把测试按点集、精度集和等分数上界同时加细，
在乘积紧空间中取聚点。每个固定测试只给出闭条件。 -/
private lemma test_mono {K : Set ℂ} {S T : Finset ℂ} {p : ℂ → ℂ}
    {r ε : ℝ} {M N : ℕ} (hST : S ⊆ T) (hMN : M ≤ N)
    (h : test K T p r ε N) : test K S p r ε M := by
  have liftSide : ∀ {x y : ℂ} {n : ℕ}, sampled S r M x y n → sampled T r N x y n :=
    fun {_ _ _} a => ⟨a.1, a.2.1.trans hMN, a.2.2.1, fun i hi => hST (a.2.2.2 i hi)⟩
  exact ⟨fun x hx y hy => h.1 x (hST hx) y (hST hy),
    fun U hU => h.2.1 U (hU.trans hST),
    fun x hx y hy z hz l m n a b c =>
      h.2.2 x hx y hy z hz l m n (liftSide a) (liftSide b) (liftSide c)⟩

private lemma closed_balance (ε : ℝ) (x y z : ℂ) (l m n : ℕ) :
    IsClosed {p : ℂ → ℂ | balanced p ε x y z l m n} := by
  unfold balanced edgeVec
  apply isClosed_le _ continuous_const
  fun_prop

private lemma retain_test {ι : Type} {L : Filter ι} {v : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hf : MapClusterPt f L v) {K : Set ℂ} {S : Finset ℂ} {r ε : ℝ} {N : ℕ}
    (ht : ∀ᶠ i in L, test K S (v i) r ε N) : test K S f r ε N := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hc : IsClosed {p : ℂ → ℂ | dist (p x) (p y) ≤ ε} :=
      isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const
    exact hc.mem_of_mapClusterPt hf (ht.mono fun _ h => h.1 x hx y hy hxy)
  · intro T hT hnet w hw
    have hc : IsClosed (⋃ t ∈ T, {p : ℂ → ℂ | dist w (p t) ≤ ε}) :=
      isClosed_biUnion_finset fun t _ =>
        isClosed_le (continuous_const.dist (continuous_apply t)) continuous_const
    have hmem := hc.mem_of_mapClusterPt hf (by
      filter_upwards [ht] with i hi
      simpa only [mem_iUnion, mem_ofPred_eq, exists_prop] using hi.2.1 T hT hnet w hw)
    simpa only [mem_iUnion, mem_ofPred_eq, exists_prop] using hmem
  · intro x hx y hy z hz l m n a b c
    exact (closed_balance ε x y z l m n).mem_of_mapClusterPt hf
      (ht.mono fun _ h => h.2.2 x hx y hy z hz l m n a b c)

private def AllTests (K : Set ℂ) (δ : ℝ → ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ S : Finset ℂ, (↑S : Set ℂ) ⊆ closedBall (0 : ℂ) 1 → ∀ ε > 0, ∀ N : ℕ, test K S f (δ ε) ε N

private theorem simultaneous {K : Set ℂ} (hK : IsCompact K) (h : admitsConfigurations K) :
    ∃ (δ : ℝ → ℝ) (f : ℂ → ℂ), (∀ ε > 0, 0 < δ ε) ∧ MapsTo f (closedBall (0 : ℂ) 1) K ∧ AllTests K δ f := by
  classical
  obtain ⟨δ, hδ, ht⟩ := h
  let J := Finset ℂ × Finset ℝ × ℕ
  let S : J → Finset ℂ := fun j => j.1.filter (· ∈ closedBall (0 : ℂ) 1)
  have hS (j : J) : (↑(S j) : Set ℂ) ⊆ closedBall (0 : ℂ) 1 := fun _ hx => (Finset.mem_filter.mp hx).2
  choose p hp hk htest using fun j : J => ht (S j) (hS j) j.2.1 j.2.2
  let v : J → ℂ → ℂ := fun j => p j
  have hc : IsCompact {g : ℂ → ℂ | ∀ x, g x ∈ insert (0 : ℂ) K} :=
    isCompact_pi_infinite fun _ => hK.insert 0
  have hv : ∀ j : J, ∀ x, v j x ∈ insert (0 : ℂ) K := by
    intro j x
    by_cases hx : p j x = 0
    · exact Or.inl hx
    exact Or.inr (hk j x (hp j (Finsupp.mem_support_iff.mpr hx)))
  obtain ⟨f, -, hf⟩ := hc.exists_mapClusterPt_of_frequently
    (f := v) (l := atTop) (Eventually.frequently (Eventually.of_forall hv))
  refine ⟨δ, f, hδ, ?_, ?_⟩
  · intro x hx
    apply (hK.isClosed.preimage (continuous_apply x : Continuous fun g : ℂ → ℂ => g x)).mem_of_mapClusterPt hf
    filter_upwards [eventually_ge_atTop (({x}, ∅, 0) : J)] with j hj
    exact hk j x (Finset.mem_filter.mpr ⟨hj.1 (Finset.mem_singleton_self x), hx⟩)
  · intro A hA ε hε N
    apply retain_test hf
    filter_upwards [eventually_ge_atTop ((A, {ε}, N) : J)] with j hj
    have hsub : A ⊆ S j := fun _ hx => Finset.mem_filter.mpr ⟨hj.1 hx, hA hx⟩
    exact test_mono hsub hj.2.2 (htest j ε (hj.2.1 (Finset.mem_singleton_self ε)) hε)

private lemma continuity_and_range {K : Set ℂ} {δ : ℝ → ℝ} {f : ℂ → ℂ}
    (hδ : ∀ ε > 0, 0 < δ ε) (hm : MapsTo f (closedBall (0 : ℂ) 1) K) (ht : AllTests K δ f) :
    ContinuousOn f (closedBall (0 : ℂ) 1) ∧ f '' (closedBall (0 : ℂ) 1) = K := by
  classical
  have hc : ContinuousOn f (closedBall (0 : ℂ) 1) := by
    apply UniformContinuousOn.continuousOn
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    refine ⟨δ (ε / 2), hδ _ (half_pos hε), ?_⟩
    intro x hx y hy hxy
    have hs : (↑({x, y} : Finset ℂ) : Set ℂ) ⊆ closedBall (0 : ℂ) 1 := by
      intro t ht'
      rcases Finset.mem_insert.mp ht' with rfl | hty
      · exact hx
      · rw [Finset.mem_singleton.mp hty]
        exact hy
    exact ((ht _ hs _ (half_pos hε) 1).1 x (by simp) y (by simp) hxy).trans_lt (half_lt_self hε)
  refine ⟨hc, Subset.antisymm hm.image_subset ?_⟩
  intro w hw
  rw [← ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hc).isClosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨T, hT, hfin, hcov⟩ := (isCompact_closedBall (0 : ℂ) 1).finite_cover_balls
    (hδ _ (half_pos hε))
  have hsub : (↑hfin.toFinset : Set ℂ) ⊆ closedBall (0 : ℂ) 1 := by simpa using hT
  have hnet : ∀ a ∈ closedBall (0 : ℂ) 1, ∃ t ∈ hfin.toFinset, dist a t < δ (ε / 2) := by
    intro a ha
    simpa only [mem_iUnion, mem_ball, exists_prop, Set.Finite.mem_toFinset] using hcov ha
  obtain ⟨t, htT, hwt⟩ := (ht _ hsub _ (half_pos hε) 1).2.1 _ (Finset.Subset.refl _) hnet w hw
  exact ⟨f t, mem_image_of_mem _ (hsub htT), hwt.trans_lt (half_lt_self hε)⟩

/- 从有限测试得到任意内接三角形的向量估计。 -/
private def TriangleLaw (f : ℂ → ℂ) (δ : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∀ x ∈ ball (0 : ℂ) 1, ∀ y ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1, ∀ l m n : ℕ,
    0 < l → 0 < m → 0 < n →
    ‖stepVec x y l‖ < δ ε → ‖stepVec y z m‖ < δ ε → ‖stepVec x z n‖ < δ ε →
    balanced f ε x y z l m n

private def marks (x y : ℂ) (n : ℕ) : Finset ℂ :=
  (Finset.range (n+1)).image (mark x y n)

private lemma marks_in {x y : ℂ} (hx : x ∈ ball (0 : ℂ) 1) (hy : y ∈ ball (0 : ℂ) 1)
    {n : ℕ} (hn : 0 < n) : (↑(marks x y n) : Set ℂ) ⊆ closedBall (0 : ℂ) 1 := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  exact ball_subset_closedBall (mark_mem hx hy hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

private lemma sample_of_subset {S : Finset ℂ} {x y : ℂ} {n N : ℕ} {r : ℝ}
    (hn : 0 < n) (hN : n ≤ N) (hr : ‖stepVec x y n‖ < r)
    (hs : marks x y n ⊆ S) : sampled S r N x y n :=
  ⟨hn, hN, hr, fun i hi =>
    hs (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi), rfl⟩)⟩

private lemma triangle_law {K : Set ℂ} {δ : ℝ → ℝ} {f : ℂ → ℂ}
    (ht : AllTests K δ f) : TriangleLaw f δ := by
  classical
  intro ε hε x hx y hy z hz l m n hl hm hn h₁ h₂ h₃
  let S := marks x y l ∪ marks y z m ∪ marks x z n
  have hs : (↑S : Set ℂ) ⊆ closedBall (0 : ℂ) 1 := by
    simp only [S, Finset.coe_union]
    exact union_subset (union_subset (marks_in hx hy hl) (marks_in hy hz hm)) (marks_in hx hz hn)
  refine (ht S hs ε hε (l+m+n)).2.2 x hx y hy z hz l m n
    (sample_of_subset hl (by omega) h₁ ?_) (sample_of_subset hm (by omega) h₂ ?_)
    (sample_of_subset hn (by omega) h₃ ?_)
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  · exact Finset.subset_union_right

private lemma fine_eventually (x y : ℂ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ‖stepVec x y n‖ < r := by
  simp only [step_size]
  exact (eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat (dist x y)).eventually (gt_mem_nhds hr))

private lemma short_dist {x y : ℂ} (hx : x ∈ ball (0 : ℂ) 1) (hy : y ∈ ball (0 : ℂ) 1) : dist x y ≤ 2 := by
  have hx' := mem_ball.mp hx
  have hy' := mem_ball.mp hy
  linarith [dist_triangle_right x y (0 : ℂ)]

private lemma edge_same (f : ℂ → ℂ) (x : ℂ) (n : ℕ) : edgeVec f x x n = 0 := by
  simp [edgeVec, stepVec]

private lemma edge_one (f : ℂ → ℂ) (x y : ℂ) : edgeVec f x y 1 = (y - x) * f x := by
  simp [edgeVec, mark, stepVec]

/- 退化三角形比较同一条边的两种等分。取极限得到与等分无关的向量。 -/
private def increment (f : ℂ → ℂ) (x y : ℂ) : ℂ := limUnder atTop (edgeVec f x y)

private lemma tendsto_edge {f : ℂ → ℂ} {δ : ℝ → ℝ} (hδ : ∀ ε > 0, 0 < δ ε)
    (ht : TriangleLaw f δ) {x y : ℂ} (hx : x ∈ ball (0 : ℂ) 1) (hy : y ∈ ball (0 : ℂ) 1) :
    Tendsto (edgeVec f x y) atTop (𝓝 (increment f x y)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have he : 0 < ε / 5 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (fine_eventually x y (hδ _ he))
  refine ⟨N, ?_⟩
  intro m hm n hn
  have h := ht _ he x hx y hy y hy m 1 n (hN _ hm).1 one_pos (hN _ hn).1
    (hN _ hm).2 (by simpa [stepVec] using hδ _ he) (hN _ hn).2
  simp only [balanced, edge_same, add_zero, dist_self] at h
  rw [dist_eq_norm]
  exact h.trans_lt (by nlinarith [short_dist hx hy])

private lemma increment_add {f : ℂ → ℂ} {δ : ℝ → ℝ} (hδ : ∀ ε > 0, 0 < δ ε)
    (ht : TriangleLaw f δ) {x y z : ℂ} (hx : x ∈ ball (0 : ℂ) 1) (hy : y ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    increment f x y + increment f y z = increment f x z := by
  have hlim := ((tendsto_edge hδ ht hx hy).add (tendsto_edge hδ ht hy hz)).sub
    (tendsto_edge hδ ht hx hz)
  apply eq_of_forall_dist_le
  intro ε hε
  rw [dist_eq_norm]
  have he : 0 < ε / 6 := by positivity
  apply le_of_tendsto hlim.norm
  filter_upwards [fine_eventually x y (hδ _ he), fine_eventually y z (hδ _ he),
    fine_eventually x z (hδ _ he)] with i hi hj hk
  have h := ht _ he x hx y hy z hz i i i hi.1 hj.1 hk.1 hi.2 hj.2 hk.2
  unfold balanced at h
  have hper : dist x y + dist y z + dist x z ≤ 6 := by
    linarith [short_dist hx hy, short_dist hy hz, short_dist hx hz]
  exact h.trans ((mul_le_mul_of_nonneg_left hper he.le).trans (by linarith))

/- 把整条短边与它的任意细分作比较，从而控制一阶余项。 -/
private lemma linear_estimate {f : ℂ → ℂ} {δ : ℝ → ℝ} (hδ : ∀ ε > 0, 0 < δ ε)
    (ht : TriangleLaw f δ) {x y : ℂ} (hx : x ∈ ball (0 : ℂ) 1) (hy : y ∈ ball (0 : ℂ) 1)
    {ε : ℝ} (hε : 0 < ε) (hd : dist y x < δ (ε / 2)) :
    ‖increment f x y - (y - x) * f x‖ ≤ ε * ‖y - x‖ := by
  have he := half_pos hε
  have hone : ‖stepVec x y 1‖ < δ (ε / 2) := by simpa [stepVec, dist_eq_norm] using hd
  rw [← edge_one f x y]
  apply le_of_tendsto ((tendsto_edge hδ ht hx hy).sub_const (edgeVec f x y 1)).norm
  filter_upwards [fine_eventually x y (hδ _ he)] with n hn
  have h := ht _ he x hx y hy y hy n 1 1 hn.1 one_pos one_pos hn.2
    (by simpa [stepVec] using hδ _ he) hone
  simp only [balanced, edge_same, add_zero, dist_self, dist_comm x y, dist_eq_norm] at h
  exact h.trans (by linarith)

private theorem holomorphic {f : ℂ → ℂ} {δ : ℝ → ℝ} (hδ : ∀ ε > 0, 0 < δ ε)
    (ht : TriangleLaw f δ) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := by
  apply Complex.IsExactOn.differentiableOn isOpen_ball
  refine ⟨increment f 0, ?_⟩
  intro x hx
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [isOpen_ball.mem_nhds hx, ball_mem_nhds x (hδ _ (half_pos hε))] with y hy hd
  have h := increment_add hδ ht (mem_ball_self one_pos) hx hy
  change ‖increment f 0 y - increment f 0 x - (y - x) * f x‖ ≤ ε * ‖y - x‖
  rw [← h, add_sub_cancel_left]
  exact linear_estimate hδ ht hx hy hε hd

end
end DiskConfigurations

open DiskConfigurations

theorem OMA.solution : type_of% @OMA.S_mo_406914_c2.main := by
  intro K hK
  constructor
  · rintro ⟨f, hc, hd, him⟩
    exact necessary hc hd him
  · intro h
    obtain ⟨δ, f, hδ, hm, ht⟩ := simultaneous hK h
    obtain ⟨hc, him⟩ := continuity_and_range hδ hm ht
    exact ⟨f, hc, holomorphic hδ (triangle_law ht), him⟩
