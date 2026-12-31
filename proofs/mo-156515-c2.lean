import OMAStatements.S_mo_156515_c2

open OMA.S_mo_156515_c2 Filter Topology

namespace InverseFlow

variable {v m : ℕ} {G : Network v m} {F : ℝ → ℝ} {w z : VectorR m}

/- 直接沿被查询边送一个单位给出可行点。 -/
private def direct (e : Fin m) : VectorR m := fun i => if i = e then 1 else 0

private lemma direct_flow (G : Network v m) (e : Fin m) : UnitFlow G e (direct e) := by
  intro u
  simp [direct, ite_mul]

private lemma feasible (G : Network v m) (F : ℝ → ℝ) (w : VectorR m) (e : Fin m) :
    (energy F w '' {x | UnitFlow G e x}).Nonempty :=
  ⟨_, direct e, direct_flow G e, rfl⟩

private lemma energy_nn (hF : ∀ x, 0 ≤ F x) (hw : Positive w) (x : VectorR m) :
    0 ≤ energy F w x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (hF _)

private lemma cost_nn (hF : ∀ x, 0 ≤ F x) (hw : Positive w) (G : Network v m)
    (e : Fin m) : 0 ≤ costs G F w e := by
  apply le_csInf (feasible G F w e)
  rintro _ ⟨x, _, rfl⟩
  exact energy_nn hF hw x

private lemma cost_le (hF : ∀ x, 0 ≤ F x) (hw : Positive w)
    {e : Fin m} {x : VectorR m} (hx : UnitFlow G e x) :
    costs G F w e ≤ energy F w x := by
  unfold costs
  refine csInf_le ?_ ⟨x, hx, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  exact energy_nn hF hw y

/- 由每个可行流的线性费用比较两个权重向量，不需要选择最优流。 -/
private lemma compare_cost (hF : ∀ x, 0 ≤ F x) (hw : Positive w)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (h : ∀ i, a * w i ≤ b * z i)
    (G : Network v m) (e : Fin m) : a * costs G F w e ≤ b * costs G F z e := by
  rw [mul_comm b, ← div_le_iff₀ hb]
  apply le_csInf (feasible G F z e)
  rintro _ ⟨x, hx, rfl⟩
  rw [div_le_iff₀ hb, mul_comm _ b]
  refine (mul_le_mul_of_nonneg_left (cost_le hF hw hx) ha).trans ?_
  unfold energy
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h i) (hF _)

/- 正权开集上，最小费用是线性泛函族的下确界，因而是连续的凹函数。 -/
private lemma cost_cont (hF : ∀ x, 0 ≤ F x) (hw : Positive w)
    (G : Network v m) (e : Fin m) : ContinuousAt (fun y => costs G F y e) w := by
  have ho : IsOpen {y : VectorR m | Positive y} := by
    have he : {y : VectorR m | Positive y} = ⋂ i, {y : VectorR m | 0 < y i} := by
      ext y
      simp [Positive]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hc : ConcaveOn ℝ {y : VectorR m | Positive y} (fun y => costs G F y e) := by
    constructor
    · intro x hx y hy a b ha hb hab i
      change 0 < a * x i + b * y i
      have hx' := hx i
      have hy' := hy i
      rcases ha.eq_or_lt with ha' | ha'
      · have : 0 < b := by linarith
        exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx'.le) (mul_pos this hy')
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx') (mul_nonneg hb hy'.le)
    · intro x hx y hy a b ha hb _
      apply le_csInf (feasible G F _ e)
      rintro _ ⟨f, hf, rfl⟩
      refine (add_le_add (mul_le_mul_of_nonneg_left (cost_le hF hx hf) ha)
        (mul_le_mul_of_nonneg_left (cost_le hF hy hf) hb)).trans ?_
      simp only [energy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib, add_mul, mul_assoc, le_refl]
  exact (hc.continuousOn ho).continuousAt (ho.mem_nhds hw)

private lemma power_nn (k x : ℝ) : 0 ≤ power k x := Real.rpow_nonneg (abs_nonneg x) k

/- 利用直接流的费用给出紧盒子。盒子外的流不可能改进直接流。 -/
private lemma attained (G : Network v m) {k : ℝ} (hk : 1 < k)
    (hw : Positive w) (e : Fin m) :
    ∃ x, UnitFlow G e x ∧ energy (power k) w x = costs G (power k) w e := by
  let E := energy (power k) w
  let R : VectorR m := fun i => 1 + E (direct e) / w i
  have bound (x : VectorR m) (h : E x ≤ E (direct e)) : x ∈ Set.Icc (-R) R := by
    have hE := energy_nn (power_nn k) hw (direct e)
    have hR (i : Fin m) : |x i| ≤ R i := by
      have hi := hw i
      have h0 : 0 ≤ E (direct e) / w i := div_nonneg hE hi.le
      dsimp [R]
      rcases le_total |x i| 1 with h1 | h1
      · exact h1.trans (le_add_of_nonneg_right h0)
      have hs : w i * power k (x i) ≤ E x :=
        Finset.single_le_sum (f := fun j => w j * power k (x j))
          (fun j _ => mul_nonneg (hw j).le (power_nn k _)) (Finset.mem_univ i)
      have hh : power k (x i) ≤ E (direct e) / w i :=
        (le_div_iff₀ hi).2 (by rw [mul_comm]; exact hs.trans h)
      exact (Real.self_le_rpow_of_one_le h1 hk.le).trans
        (hh.trans (le_add_of_nonneg_left zero_le_one))
    exact ⟨fun i => (abs_le.mp (hR i)).1, fun i => (abs_le.mp (hR i)).2⟩
  have hcl : IsClosed {x | UnitFlow G e x} := by
    simp only [UnitFlow, Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_eq (by fun_prop) continuous_const
  have hc : Continuous E := by
    have hk' : 0 ≤ k := by linarith
    unfold E energy power
    fun_prop
  obtain ⟨x, ⟨_, hx⟩, hmin⟩ := (isCompact_Icc.inter_right hcl).exists_isMinOn
    ⟨direct e, bound _ le_rfl, direct_flow G e⟩ hc.continuousOn
  refine ⟨x, hx, le_antisymm ?_ (cost_le (power_nn k) hw hx)⟩
  apply le_csInf (feasible G _ _ e)
  rintro _ ⟨y, hy, rfl⟩
  rcases le_total (E y) (E (direct e)) with h | h
  · exact hmin ⟨bound _ h, hy⟩
  · exact (hmin ⟨bound _ le_rfl, direct_flow G e⟩).trans h

variable {C : VectorR m} {sq : Bool} {n : ℕ} {W : ℕ → VectorR m}

private lemma res_nn (sq : Bool) (x : ℝ) : 0 ≤ edgeError sq x := by
  cases sq <;> simp [edgeError, sq_nonneg]

private lemma loss_nn (G : Network v m) (F : ℝ → ℝ) (C : VectorR m) (sq : Bool)
    (w : VectorR m) : 0 ≤ loss G F C sq w :=
  Finset.sum_nonneg fun _ _ => res_nn _ _

private lemma loss_zero : loss G F C sq w = 0 ↔ costs G F w = C := by
  unfold loss
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => res_nn _ _)]
  cases sq <;> simp [edgeError, funext_iff, sub_eq_zero]

private lemma pen_nn (hw : Positive w) : 0 ≤ penalty w :=
  Finset.sum_nonneg fun i _ => add_nonneg (hw i).le (inv_nonneg.mpr (hw i).le)

private lemma grid_positive (n : ℕ) (q : Grid m n) : Positive (decode n q) := by
  intro i
  unfold decode
  positivity

private lemma search (L : VectorR m → ℝ) (n : ℕ) :
    Fintype.card (Grid m n) = ((n + 1) ^ 2) ^ m ∧ ∃ w, Estimate L n w := by
  refine ⟨by simp [Grid], ?_⟩
  have h : (Finset.univ : Finset (Grid m n)).Nonempty :=
    ⟨fun _ => ⟨0, by positivity⟩, Finset.mem_univ _⟩
  obtain ⟨q, _, hq⟩ := Finset.univ.exists_min_image (fun q : Grid m n =>
    score L n (decode n q)) h
  exact ⟨decode n q, ⟨q, rfl⟩, fun r => hq r (Finset.mem_univ _)⟩

/- 向上取整。只需知道比较对象落在网格范围内，无需给未知真值预设上界。 -/
private lemma round_grid (hw : Positive w) (hn : ∀ i, w i < (n : ℝ) + 1) :
    ∃ q : Grid m n, ∀ i, w i ≤ decode n q i ∧
      ((n : ℝ) + 1) * decode n q i ≤ ((n : ℝ) + 1) * w i + 1 := by
  let N : ℝ := n + 1
  have hN : 0 < N := by unfold N; positivity
  have hp (i : Fin m) := mul_nonneg (hw i).le hN.le
  have hlt (i : Fin m) : ⌊w i * N⌋₊ < (n + 1) ^ 2 := by
    rw [Nat.floor_lt (hp i)]
    push_cast
    exact (mul_lt_mul_of_pos_right (hn i) hN).trans_eq (sq N).symm
  refine ⟨fun i => ⟨_, hlt i⟩, fun i => ?_⟩
  change w i ≤ (↑⌊w i * N⌋₊ + 1 : ℝ) / N ∧
    N * ((↑⌊w i * N⌋₊ + 1 : ℝ) / N) ≤ N * w i + 1
  rw [le_div_iff₀ hN, mul_div_cancel₀ _ hN.ne', mul_comm N (w i)]
  exact ⟨(Nat.lt_floor_add_one _).le, add_le_add_left (Nat.floor_le (hp i)) _⟩

private def allowance (sq : Bool) (D x : ℝ) : ℝ :=
  if sq then D * (2 * |x| + D) else D

private lemma residual_bound (sq : Bool) {N d D : ℝ} (hN : 1 ≤ N)
    (hd : 0 ≤ d) (hD : N * d ≤ D) (x : ℝ) :
    N * edgeError sq (x + d) ≤ N * edgeError sq x + allowance sq D x := by
  have hN' := zero_le_one.trans hN
  have hdD : d ≤ D := (le_mul_of_one_le_left hd hN).trans hD
  have hD' := hd.trans hdD
  cases sq
  · simp only [edgeError, allowance, Bool.false_eq_true, if_false]
    have h := abs_add_le x d
    rw [abs_of_nonneg hd] at h
    nlinarith only [mul_le_mul_of_nonneg_left h hN', hD]
  · simp only [edgeError, allowance, if_true]
    have hb : 2 * x + d ≤ 2 * |x| + D := by linarith [le_abs_self x]
    have ht := mul_le_mul_of_nonneg_left hb (mul_nonneg hN' hd)
    have ht' := mul_le_mul_of_nonneg_right hD
      (show 0 ≤ 2 * |x| + D by positivity)
    linarith only [ht.trans ht']

/- 当 N 大于比较对象的各坐标时，取整引起的每个费用增量至多为
B * cost / N，其中 B 是各坐标倒数的上界。 -/
private lemma score_bound (hF : ∀ x, 0 ≤ F x) (hw : Positive w)
    {B : ℝ} (hB : 0 < B) (hi : ∀ i, (w i)⁻¹ ≤ B)
    (hn : ∀ i, w i < (n : ℝ) + 1) (hbest : Estimate (loss G F C sq) n z) :
    score (loss G F C sq) n z ≤ (n + 1 : ℝ) * loss G F C sq w +
      ((∑ i, (w i + 1 + (w i)⁻¹)) +
       ∑ e, allowance sq (B * costs G F w e) (costs G F w e - C e)) := by
  obtain ⟨q, hq⟩ := round_grid hw hn
  let y := decode n q
  let N : ℝ := n + 1
  have hN : 1 ≤ N := by unfold N; simp
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have hy : Positive y := grid_positive n q
  have h1 (i : Fin m) : w i ≤ y i := (hq i).1
  have h2 (i : Fin m) : N * y i ≤ N * w i + 1 := (hq i).2
  have h3 (i : Fin m) : N * y i ≤ (N + B) * w i := by
    rw [add_mul N B]
    have ht : 1 ≤ B * w i := by
      rw [← div_le_iff₀ (hw i), one_div]
      exact hi i
    exact (h2 i).trans (by gcongr)
  have hpen : penalty y ≤ ∑ i, (w i + 1 + (w i)⁻¹) := by
    refine Finset.sum_le_sum fun i _ => add_le_add ?_ ((inv_le_inv₀ (hy i) (hw i)).2 (h1 i))
    apply le_of_mul_le_mul_left _ hN'
    rw [mul_add, mul_one]
    exact (h2 i).trans (by gcongr)
  have hsum : N * loss G F C sq y ≤ N * loss G F C sq w +
      ∑ e, allowance sq (B * costs G F w e) (costs G F w e - C e) := by
    unfold loss
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have hle : costs G F w e ≤ costs G F y e := by
      simpa using compare_cost hF hw (a := 1) (b := 1) zero_le_one zero_lt_one
        (z := y) (by simpa using h1) G e
    have hstep : N * (costs G F y e - costs G F w e) ≤ B * costs G F w e := by
      linarith only [compare_cost hF hy hN'.le (add_pos hN' hB) h3 G e]
    rw [show costs G F y e - C e =
      (costs G F w e - C e) + (costs G F y e - costs G F w e) by ring]
    exact residual_bound sq hN (sub_nonneg.mpr hle) hstep _
  refine (hbest.2 q).trans ?_
  change N * loss G F C sq y + penalty y ≤ N * loss G F C sq w + _
  linarith only [hsum, hpen]

private lemma direct_bound (hF : ∀ x, 0 ≤ F x) (hw : Positive w)
    {B : ℝ} (hB : 0 < B) (hi : ∀ i, w i ≤ B) (G : Network v m) (e : Fin m) :
    costs G F w e ≤ B * (F 1 + (m : ℝ) * F 0) := by
  refine (cost_le hF hw (direct_flow G e)).trans ?_
  calc
    energy F w (direct e) ≤ ∑ i : Fin m, ((if i = e then B * F 1 else 0) + B * F 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : i = e
      · simp only [direct, h, if_true]
        exact (mul_le_mul_of_nonneg_right (hi e) (hF 1)).trans
          (le_add_of_nonneg_right (mul_nonneg hB.le (hF 0)))
      · simp only [direct, if_neg h, zero_add]
        exact mul_le_mul_of_nonneg_right (hi i) (hF 0)
    _ = _ := by simp [Finset.sum_add_distrib]; ring

private lemma estimates_pos {L : VectorR m → ℝ} (hW : ∀ n, Estimate L n (W n))
    (n : ℕ) : Positive (W n) := by
  obtain ⟨q, hq⟩ := (hW n).1
  rw [hq]
  exact grid_positive n q

private lemma finite_error (hF : ∀ x, 0 ≤ F x)
    (hW : ∀ n, Estimate (loss G F C sq) n (W n))
    (B : ℝ) (n : ℕ) (hB : 0 < B) (hn : B < (n : ℝ) + 1)
    (w : VectorR m) (hw : Positive w) (hb : ∀ i, w i ≤ B ∧ (w i)⁻¹ ≤ B) :
    loss G F C sq (W n) ≤ loss G F C sq w + errorBudget F C B / (n + 1 : ℝ) := by
  let M := B * (F 1 + (m : ℝ) * F 0)
  let D := B * M
  have hM : 0 ≤ M := mul_nonneg hB.le
    (add_nonneg (hF 1) (mul_nonneg (Nat.cast_nonneg _) (hF 0)))
  have hD : 0 ≤ D := mul_nonneg hB.le hM
  have ha (e : Fin m) :
      allowance sq (B * costs G F w e) (costs G F w e - C e) ≤
        D * (1 + 2 * (M + |C e|) + D) := by
    have hc := cost_nn hF hw G e
    have ht : costs G F w e ≤ M := direct_bound hF hw hB (fun i => (hb i).1) G e
    have hu : B * costs G F w e ≤ D := mul_le_mul_of_nonneg_left ht hB.le
    have hv : |costs G F w e - C e| ≤ M + |C e| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hc]
      exact add_le_add ht le_rfl
    cases sq
    · exact hu.trans (le_mul_of_one_le_right hD (by linarith [abs_nonneg (C e)]))
    · apply mul_le_mul hu _ (by positivity) hD
      linarith only [hu, hv]
  have hk : (∑ i, (w i + 1 + (w i)⁻¹)) +
      (∑ e, allowance sq (B * costs G F w e) (costs G F w e - C e)) ≤ errorBudget F C B := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ =>
      add_le_add (add_le_add (add_le_add (hb i).1 le_rfl) (hb i).2) (ha i)
  have hh := score_bound hF hw hB (fun i => (hb i).2)
    (fun i => (hb i).1.trans_lt hn) (hW n)
  rw [← sub_le_iff_le_add', le_div_iff₀ (hB.trans hn)]
  unfold score at hh
  linarith only [hh, hk, pen_nn (estimates_pos hW n)]

private lemma stages : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

private lemma eventual_bound (hF : ∀ x, 0 ≤ F x) (hw : Positive w)
    (hW : ∀ n, Estimate (loss G F C sq) n (W n)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      score (loss G F C sq) n (W n) ≤ (n + 1 : ℝ) * loss G F C sq w + K := by
  obtain ⟨A, hA⟩ := Finite.exists_le w
  obtain ⟨B, hB⟩ := Finite.exists_le fun i => (w i)⁻¹
  have hb : 0 < max 1 B := zero_lt_one.trans_le (le_max_left _ _)
  have hi (i : Fin m) : (w i)⁻¹ ≤ max 1 B := (hB i).trans (le_max_right _ _)
  let K := (∑ i, (w i + 1 + (w i)⁻¹)) +
    ∑ e, allowance sq (max 1 B * costs G F w e) (costs G F w e - C e)
  refine ⟨max 1 K, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [stages.eventually (eventually_gt_atTop A)] with n hn
  exact (score_bound hF hw hb hi (fun i => (hA i).trans_lt hn) (hW n)).trans
    (add_le_add le_rfl (le_max_right _ _))

private lemma near_best (hF : ∀ x, 0 ≤ F x)
    (hW : ∀ n, Estimate (loss G F C sq) n (W n)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z, Positive z → loss G F C sq (W n) < loss G F C sq z + ε := by
  let S := loss G F C sq '' {y | Positive y}
  have hne : S.Nonempty := ⟨_, fun _ => 1, fun _ => zero_lt_one, rfl⟩
  have hlow : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact loss_nn _ _ _ _ _
  obtain ⟨_, ⟨y, hy, rfl⟩, hclose⟩ :=
    exists_lt_of_csInf_lt hne (show sInf S < sInf S + ε / 2 by linarith)
  obtain ⟨K, _, hK⟩ := eventual_bound hF hy hW
  have hlim : Tendsto (fun n : ℕ => K / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop stages
  filter_upwards [hK, hlim.eventually_lt_const (half_pos hε)] with n hn hsmall
  intro z hz
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hdiff : loss G F C sq (W n) - loss G F C sq y ≤ K / (n + 1 : ℝ) := by
    rw [le_div_iff₀ hN]
    unfold score at hn
    linarith only [hn, pen_nn (estimates_pos hW n)]
  have hlow' : sInf S ≤ loss G F C sq z := csInf_le hlow ⟨z, hz, rfl⟩
  linarith only [hdiff, hsmall, hclose, hlow']

private lemma loss_limit (G : Network v m) (C : VectorR m) (sq : Bool)
    (hF : ∀ x, 0 ≤ F x) (hw : Positive w) (ht : Tendsto W atTop (𝓝 w)) :
    Tendsto (fun n => loss G F C sq (W n)) atTop (𝓝 (loss G F C sq w)) := by
  unfold loss
  apply tendsto_finsetSum
  intro e _
  have hcost : Tendsto (fun n => costs G F (W n) e - C e) atTop (𝓝 (costs G F w e - C e)) :=
    ((cost_cont hF hw G e).tendsto.comp ht).sub tendsto_const_nhds
  cases sq
  · exact hcost.abs
  · exact hcost.pow 2

private lemma in_box {K : ℝ} (hw : Positive w) (h : penalty w ≤ K) :
    w ∈ Set.Icc (fun _ => K⁻¹) (fun _ => K) := by
  have hcoord (i : Fin m) : w i + (w i)⁻¹ ≤ K :=
    (Finset.single_le_sum (f := fun j => w j + (w j)⁻¹)
      (fun j _ => add_nonneg (hw j).le (inv_nonneg.mpr (hw j).le))
      (Finset.mem_univ i)).trans h
  exact ⟨fun i => inv_le_of_inv_le₀ (hw i)
    ((le_add_of_nonneg_left (hw i).le).trans (hcoord i)),
    fun i => (le_add_of_nonneg_right (inv_nonneg.mpr (hw i).le)).trans (hcoord i)⟩

/- 最优解存在时，比较其得分给出与轮数无关的惩罚上界。 -/
private lemma best_subseq (hF : ∀ x, 0 ≤ F x)
    (hW : ∀ n, Estimate (loss G F C sq) n (W n))
    (hex : ∃ w, BestFit (loss G F C sq) w) (s : ℕ → ℕ) (hs : StrictMono s) :
    ∃ (t : ℕ → ℕ) (z : VectorR m), StrictMono t ∧ BestFit (loss G F C sq) z ∧
      Tendsto (W ∘ s ∘ t) atTop (𝓝 z) := by
  obtain ⟨w, hw, he⟩ := hex
  obtain ⟨K, hK, hb⟩ := eventual_bound hF hw hW
  have hbox : ∀ᶠ n in atTop, W n ∈ Set.Icc (fun _ => K⁻¹) (fun _ => K) := by
    filter_upwards [hb] with n hn
    refine in_box (estimates_pos hW n) ?_
    have hcomp := mul_le_mul_of_nonneg_left (he (W n) (estimates_pos hW n))
      (show (0 : ℝ) ≤ n + 1 by positivity)
    unfold score at hn
    linarith only [hcomp, hn]
  obtain ⟨z, hz, t, ht, hlim⟩ := isCompact_Icc.tendsto_subseq' (x := W ∘ s)
    (hs.tendsto_atTop.eventually hbox).frequently
  have hp : Positive z := fun i => (inv_pos.mpr hK).trans_le (hz.1 i)
  refine ⟨t, z, ht, ⟨hp, ?_⟩, hlim⟩
  intro y hy
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hlim' := loss_limit G C sq hF hp hlim
  have hevent := (hs.comp ht).tendsto_atTop.eventually (near_best hF hW (ε / 2) (half_pos hε))
  have hle : loss G F C sq z ≤ loss G F C sq y + ε / 2 :=
    le_of_tendsto hlim' (hevent.mono fun _ hn => (hn y hy).le)
  linarith

private lemma exact_subseq (hF : ∀ x, 0 ≤ F x)
    (hW : ∀ n, Estimate (loss G F C sq) n (W n))
    (hex : ∃ w, Positive w ∧ costs G F w = C) (s : ℕ → ℕ) (hs : StrictMono s) :
    ∃ (t : ℕ → ℕ) (z : VectorR m), StrictMono t ∧ Positive z ∧ costs G F z = C ∧
      Tendsto (W ∘ s ∘ t) atTop (𝓝 z) := by
  obtain ⟨w, hw, he⟩ := hex
  have hzero : loss G F C sq w = 0 := loss_zero.mpr he
  have hmin : BestFit (loss G F C sq) w :=
    ⟨hw, fun _ _ => hzero.le.trans (loss_nn _ _ _ _ _)⟩
  obtain ⟨t, z, ht, ⟨hz, hb⟩, hlim⟩ := best_subseq hF hW ⟨w, hmin⟩ s hs
  exact ⟨t, z, ht, hz, (loss_zero (sq := sq)).mp
    (le_antisymm ((hb w hw).trans hzero.le) (loss_nn _ _ _ _ _)), hlim⟩

private lemma estimation (G : Network v m) (hF : ∀ x, 0 ≤ F x) : Estimation G F := by
  intro C sq
  refine ⟨search _, ?_⟩
  intro W hW
  refine ⟨estimates_pos hW, finite_error hF hW, near_best hF hW,
    best_subseq hF hW, exact_subseq hF hW, ?_⟩
  intro w hw he hu
  by_contra h
  obtain ⟨U, hU, hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  obtain ⟨s, hs, hbad⟩ := extraction_of_frequently_atTop hf
  obtain ⟨t, z, _, hz, hc, ht⟩ := exact_subseq hF hW ⟨w, hw, he⟩ s hs
  rw [hu z hz hc] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (eventually_mem_set.mpr hU)).exists
  exact hbad (t n) hn

/- 以下仅为全称算法的反例。沿三角形同向定向，可行流是直接流加任意环流。 -/
private def triangle : Network 3 3 := ![(0, 1), (1, 2), (2, 0)]

private lemma tri_simple : Simple triangle := by
  constructor
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

private def around (e : Fin 3) (t : ℝ) : VectorR 3 := fun i => direct e i + t

private lemma around_flow (e : Fin 3) (t : ℝ) : UnitFlow triangle e (around e t) := by
  intro u
  simp only [around, add_mul, Finset.sum_add_distrib, direct_flow triangle e u]
  apply add_eq_left.mpr
  rw [← Finset.mul_sum]
  have hc : (∑ i, incidence triangle i u) = 0 := by
    let δ := fun i : Fin 3 => if i = u then (1 : ℝ) else 0
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change δ 0 - δ 1 + (δ 1 - δ 2 + (δ 2 - δ 0)) = 0
    ring
  rw [hc, mul_zero]

private lemma all_flows {e : Fin 3} {x : VectorR 3} (hx : UnitFlow triangle e x) :
    ∃ t, x = around e t := by
  have h (u : Fin 3) : ∑ i, (x i - direct e i) * incidence triangle i u = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, hx u, direct_flow triangle e u, sub_self]
  have h1 := h 1
  have h2 := h 2
  norm_num [Fin.sum_univ_succ, incidence, triangle, Fin.ext_iff] at h1 h2
  refine ⟨x 0 - direct e 0, ?_⟩
  funext i
  unfold around
  fin_cases i <;> norm_num <;> linarith!

private lemma cycle_energy (w : VectorR 3) (e : Fin 3) (t : ℝ) :
    energy (power 2) w (around e t) = (∑ i, w i) * t ^ 2 + w e * (2 * t + 1) := by
  calc
    _ = ∑ i, (w i * t ^ 2 + if i = e then w i * (2 * t + 1) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i = e <;> simp [power, sq_abs, around, direct, h]
      ring
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_mul]

private lemma tri_cost {w : VectorR 3} (hw : Positive w) (e : Fin 3) :
    costs triangle (power 2) w e =
      w e * ((w 0 + w 1 + w 2) - w e) / (w 0 + w 1 + w 2) := by
  let S := w 0 + w 1 + w 2
  have hS : 0 < S := add_pos (add_pos (hw 0) (hw 1)) (hw 2)
  have hsum : (∑ i, w i) = S := by simp [Fin.sum_univ_succ, S, add_assoc]
  have expand (t : ℝ) : energy (power 2) w (around e t) =
      w e * (S - w e) / S + S * (t + w e / S) ^ 2 := by
    rw [cycle_energy, hsum]
    field_simp
    ring
  apply le_antisymm
  · refine (cost_le (power_nn 2) hw (around_flow e (-(w e / S)))).trans ?_
    rw [expand, neg_add_cancel]
    simp [S]
  · apply le_csInf (feasible triangle _ _ e)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, rfl⟩ := all_flows hx
    rw [expand]
    exact le_add_of_nonneg_right (mul_nonneg hS.le (sq_nonneg _))

private def data : VectorR 3 := ![1, 1, 2]

/- 任意有限正权下前两项与第三项之差为 2ab/(a+b+c)，严格为正。 -/
private lemma no_exact {w : VectorR 3} (hw : Positive w) :
    costs triangle (power 2) w ≠ data := by
  have hS : 0 < w 0 + w 1 + w 2 := add_pos (add_pos (hw 0) (hw 1)) (hw 2)
  have gap : costs triangle (power 2) w 0 + costs triangle (power 2) w 1 -
      costs triangle (power 2) w 2 = 2 * w 0 * w 1 / (w 0 + w 1 + w 2) := by
    rw [tri_cost hw, tri_cost hw, tri_cost hw]
    ring
  have ht : 0 < 2 * w 0 * w 1 / (w 0 + w 1 + w 2) :=
    div_pos (mul_pos (mul_pos (by norm_num) (hw 0)) (hw 1)) hS
  intro he
  rw [← gap, he] at ht
  change (0 : ℝ) < 1 + 1 - 2 at ht
  norm_num at ht

private noncomputable def family (n : ℕ) : VectorR 3 := ![1, 1, (n : ℝ) + 1]

private lemma family_pos (n : ℕ) : Positive (family n) := by
  intro i
  fin_cases i <;> simp [family]
  positivity

/- 绝对值费用下，直接路径与绕行路径中较便宜的一条给出最优流。
这部分解释一般凸费用的不可辨识性，不用于幂费用的反例。 -/
private lemma linear_cost {w : VectorR 3} (hw : Positive w) (e : Fin 3) :
    costs triangle abs w e = min (w e) ((∑ i, w i) - w e) := by
  let b := (∑ i, w i) - w e
  have expand (t : ℝ) : energy abs w (around e t) = w e * |1 + t| + b * |t| := by
    calc
      _ = ∑ i, (w i * |t| + if i = e then w i * (|1 + t| - |t|) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i = e <;> simp [around, direct, h]
        ring
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.sum_mul, b]; ring
  apply le_antisymm
  · apply le_min
    · simpa [expand] using cost_le abs_nonneg hw (around_flow e 0)
    · simpa [expand, b] using cost_le abs_nonneg hw (around_flow e (-1))
  · apply le_csInf (feasible triangle abs w e)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, rfl⟩ := all_flows hx
    rw [expand]
    have hb : 0 ≤ b := sub_nonneg.mpr
      (Finset.single_le_sum (f := w) (fun i _ => (hw i).le) (Finset.mem_univ e))
    have ha : (1 : ℝ) ≤ |1 + t| + |t| := by
      linarith only [le_abs_self (1 + t), neg_le_abs t]
    calc
      min (w e) b ≤ min (w e) b * (|1 + t| + |t|) :=
        le_mul_of_one_le_right (le_min (hw e).le hb) ha
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))

private lemma ambiguous : ∃ a b, Positive a ∧ Positive b ∧ a ≠ b ∧
    costs triangle abs a = data ∧ costs triangle abs b = data := by
  refine ⟨family 2, family 3, family_pos _, family_pos _, ?_, ?_, ?_⟩
  · intro h
    have he := congrFun h 2
    change (2 : ℕ) + (1 : ℝ) = (3 : ℕ) + (1 : ℝ) at he
    norm_num at he
  all_goals
    funext e
    rw [linear_cost (family_pos _)]
    have hsum (n : ℕ) : (∑ i, family n i) = 1 + (1 + ((n : ℝ) + 1)) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      rfl
    rw [hsum]
    fin_cases e <;> norm_num [family, data]

private lemma data_limit (e : Fin 3) :
    Tendsto (fun n => costs triangle (power 2) (family n) e - data e) atTop (𝓝 0) := by
  let d : VectorR 3 := ![-1, -1, -4]
  have h (n : ℕ) : costs triangle (power 2) (family n) e - data e =
      d e / ((n : ℝ) + 3) := by
    rw [tri_cost (family_pos n), show family n 2 = (n : ℝ) + 1 from rfl]
    fin_cases e <;> norm_num [family, data, d] <;> field_simp <;> ring
  simp_rw [h]
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ (3 : ℝ) tendsto_natCast_atTop_atTop)

private lemma family_limit (sq : Bool) :
    Tendsto (fun n => loss triangle (power 2) data sq (family n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => loss triangle (power 2) data sq (family n))
      atTop (𝓝 (∑ _e : Fin 3, (0 : ℝ))) := by
    unfold loss
    apply tendsto_finsetSum
    intro e _
    cases sq
    · simpa [edgeError] using (data_limit e).abs
    · simpa [edgeError] using (data_limit e).pow 2
  simpa using h

private lemma improve (sq : Bool) (w : VectorR 3) (hw : Positive w) (ε : ℝ) (hε : 0 < ε) :
    ∃ u, Positive u ∧ loss triangle (power 2) data sq u < ε ∧
      loss triangle (power 2) data sq u < loss triangle (power 2) data sq w := by
  have hl : 0 < loss triangle (power 2) data sq w :=
    lt_of_le_of_ne (loss_nn _ _ _ _ _) fun he => no_exact hw (loss_zero.mp he.symm)
  obtain ⟨n, hn⟩ := ((family_limit sq).eventually_lt_const (lt_min hε hl)).exists
  exact ⟨family n, family_pos n, lt_min_iff.mp hn⟩

end InverseFlow

open InverseFlow

theorem OMA.solution : type_of% @OMA.S_mo_156515_c2.main := by
  refine ⟨fun _ _ G _ _ hF => estimation G hF, ?_, ?_⟩
  · intro v m G k hk
    exact ⟨estimation G (power_nn k), fun _ hw e => attained G hk hw e⟩
  · refine ⟨3, 3, triangle, data, tri_simple, ?_, ambiguous, improve⟩
    intro e
    fin_cases e <;> norm_num [data]
