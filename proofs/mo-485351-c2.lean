import OMAStatements.S_mo_485351_c2

open OMA.S_mo_485351_c2 Finset Real Filter Topology
noncomputable section
namespace Canonical

variable {m n : ℕ}

private lemma atom {A : Type} {f : A → ℝ} {a : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hs : HasSum f a) (i : A) : f i ≤ a := by
  exact (hs.summable.le_tsum i (fun j _ => hf j)).trans_eq hs.tsum_eq

private lemma tensor {E : Type} [Fintype E] (f : E → ℕ → ℝ) (z : E → ℝ)
    (hf : ∀ e k, 0 ≤ f e k) (hs : ∀ e, HasSum (f e) (z e)) :
    HasSum (fun g : E → ℕ => ∏ e, f e (g e)) (∏ e, z e) := by
  classical
  apply hasSum_of_isLUB_of_nonneg _ (fun g => prod_nonneg fun e _ => hf e _)
  constructor
  · rintro _ ⟨s, rfl⟩
    let t : E → Finset ℕ := fun e => s.image fun g => g e
    have sub : s ⊆ Fintype.piFinset t := by
      intro g hg
      exact Fintype.mem_piFinset.mpr fun e => mem_image_of_mem _ hg
    refine (sum_le_sum_of_subset_of_nonneg sub
      (fun g _ _ => prod_nonneg fun e _ => hf e (g e))).trans ?_
    rw [← prod_univ_sum]
    exact prod_le_prod (fun e _ => sum_nonneg fun i _ => hf e i) fun e _ =>
      ((hs e).summable.sum_le_tsum _ (fun k _ => hf e k)).trans_eq (hs e).tsum_eq
  · intro b hb
    have ht := tendsto_finsetProd (f := fun e (s : Finset ℕ) => ∑ k ∈ s, f e k)
      (a := z) (x := atTop) univ (fun e _ => hs e)
    apply le_of_tendsto ht
    filter_upwards with s
    rw [prod_univ_sum (fun _ : E => s) f]
    exact hb ⟨_, rfl⟩

private lemma tensor_one {E : Type} [Fintype E] (f : E → ℕ → ℝ)
    (hf : ∀ e k, 0 ≤ f e k) (hs : ∀ e, HasSum (f e) 1)
    (i : E) (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k) {z : ℝ}
    (hz : HasSum (fun k => f i k * u k) z) :
    HasSum (fun g : E → ℕ => (∏ e, f e (g e)) * u (g i)) z := by
  classical
  have h := tensor (fun e k => f e k * (if i = e then u k else 1))
    (fun e => if i = e then z else 1)
    (fun e k => mul_nonneg (hf e k) (by split <;> [exact hu k; exact zero_le_one]))
    (by
      intro e
      by_cases he : i = e
      · subst e
        simpa using hz
      · simpa [he] using hs e)
  simpa only [prod_mul_distrib, prod_ite_eq, mem_univ, if_true] using h

private lemma link_bounds (k : ℕ) : link k ∈ Set.Icc (0 : ℝ) 1 ∧ link k ≤ k := by
  cases k with
  | zero => norm_num [link]
  | succ k => simp [link, Nat.cast_add, Nat.cast_one]

private def good (p t : ℝ) : Prop := p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ t ∧ (p = 0 → t = 0)
private def ratio (p t : ℝ) := t / (p + t)

private lemma ratio_props {p t : ℝ} (h : good p t) :
    ratio p t ∈ Set.Ico (0 : ℝ) 1 ∧ p * ratio p t / (1 - ratio p t) = t := by
  obtain ⟨⟨hp, _⟩, ht, hz⟩ := h
  rcases hp.eq_or_lt with he | he
  · subst p
    simp [ratio, hz rfl]
  have hs : 0 < p + t := by linarith
  have hr : ratio p t < 1 := (div_lt_one hs).mpr (by linarith)
  refine ⟨⟨div_nonneg ht hs.le, hr⟩, (div_eq_iff (sub_pos.mpr hr).ne').mpr ?_⟩
  unfold ratio
  field_simp
  ring

private lemma edge_sums {p t : ℝ} (h : good p t) :
    let f := edgeMass p (ratio p t)
    (∀ k, 0 ≤ f k) ∧ HasSum f 1 ∧ HasSum (fun k => f k * link k) p ∧
      HasSum (fun k => f k * (k : ℝ)) (p + t) := by
  obtain ⟨⟨hr, hr'⟩, he⟩ := ratio_props h
  let r := ratio p t
  have h1 : 0 < 1 - r := sub_pos.mpr hr'
  have h0 : 0 ≤ p := h.1.1
  have hg : HasSum (fun k : ℕ => p * (1-r) * r^k) p := by
    have hh := (hasSum_geometric_of_lt_one hr hr').mul_left (p * (1-r))
    rwa [mul_assoc, mul_inv_cancel₀ h1.ne', mul_one] at hh
  have hw : HasSum (fun k : ℕ => p * (1-r) * r^k * (k : ℝ)) t := by
    have hn : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr]; exact hr'
    have hh := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (p * (1-r))
    have heq : p * (1-r) * (r / (1-r)^2) = t := by
      calc
        _ = p * r / (1-r) := by field_simp
        _ = t := he
    rw [heq] at hh
    exact hh.congr_fun fun k => by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_|k)
    · exact sub_nonneg.mpr h.1.2
    · exact mul_nonneg (mul_nonneg h0 h1.le) (pow_nonneg hr _)
  · apply (hasSum_nat_add_iff' 1).mp
    simpa [edgeMass, r] using hg
  · apply (hasSum_nat_add_iff' 1).mp
    simpa [edgeMass, link, r] using hg
  · apply (hasSum_nat_add_iff' 1).mp
    simp only [sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
    exact (hg.add hw).congr_fun fun k => by
      simp only [edgeMass, Nat.cast_add, Nat.cast_one, r]
      ring

private def draw (x : Moments m n) :=
  sample (fun e => (x e).1) (fun e => ratio (x e).1 (x e).2)

private lemma draw_spec {x : Moments m n} (hx : ∀ e, good (x e).1 (x e).2) :
    law (draw x) ∧ realizes (draw x) x := by
  let f := fun e => edgeMass (x e).1 (ratio (x e).1 (x e).2)
  have hf : ∀ e k, 0 ≤ f e k := fun e => (edge_sums (hx e)).1
  have hs : ∀ e, HasSum (f e) 1 := fun e => (edge_sums (hx e)).2.1
  refine ⟨⟨fun g => prod_nonneg fun e _ => hf e (g e), ?_⟩, fun e => ⟨?_, ?_⟩⟩
  · have ht := tensor f (fun _ => 1) hf hs
    rw [prod_const_one] at ht
    exact ht
  · exact tensor_one f hf hs e link (fun k => (link_bounds k).1.1) (edge_sums (hx e)).2.2.1
  · exact tensor_one f hf hs e (fun k => k) (fun k => Nat.cast_nonneg _) (edge_sums (hx e)).2.2.2


private lemma excess {Q : Network m n → ℝ} {x : Moments m n}
    (hx : realizes Q x) (e : Edge m n) :
    HasSum (fun g => Q g * ((g e : ℝ) - link (g e))) (x e).2 := by
  simpa only [mul_sub, add_sub_cancel_left] using (hx e).2.sub (hx e).1

private lemma legal {Q : Network m n → ℝ} {x : Moments m n}
    (hq : law Q) (hx : realizes Q x) (e : Edge m n) : good (x e).1 (x e).2 := by
  have hn : ∀ g, 0 ≤ Q g * link (g e) :=
    fun g => mul_nonneg (hq.1 g) (link_bounds _).1.1
  refine ⟨⟨(hx e).1.nonneg hn, hasSum_le (fun g => ?_) (hx e).1 hq.2⟩,
    (excess hx e).nonneg (fun g => mul_nonneg (hq.1 g) (sub_nonneg.mpr (link_bounds _).2)), ?_⟩
  · exact mul_le_of_le_one_right (hq.1 g) (link_bounds _).1.2
  · intro hz
    apply (excess hx e).unique
    apply hasSum_zero.congr_fun
    intro g
    by_cases hg : g e = 0
    · simp [hg, link]
    · have hl := atom hn (hx e).1 g
      simp only [link, if_neg hg, mul_one, hz] at hl
      rw [le_antisymm hl (hq.1 g), zero_mul]

private lemma supported {Q : Network m n → ℝ} {x : Moments m n}
    (hq : law Q) (hx : realizes Q x) {g : Network m n} (hg : 0 < Q g) (e : Edge m n) :
    0 < edgeMass (x e).1 (ratio (x e).1 (x e).2) (g e) := by
  have h := legal hq hx e
  have hr := (ratio_props h).1
  cases he : g e with
  | zero =>
    have hs := hq.2.sub (hx e).1
    have hl := atom (fun b => sub_nonneg.mpr
      (mul_le_of_le_one_right (hq.1 b) (link_bounds (b e)).1.2)) hs g
    simp only [he, link, if_true, mul_zero, sub_zero] at hl
    exact hg.trans_le hl
  | succ k =>
    have hl := atom (fun b => mul_nonneg (hq.1 b) (link_bounds (b e)).1.1) (hx e).1 g
    simp only [he, link, Nat.succ_ne_zero, if_false, mul_one] at hl
    have hp := hg.trans_le hl
    apply mul_pos (mul_pos hp (sub_pos.mpr hr.2))
    by_cases hk : k = 0
    · simp [hk]
    have ht := atom (fun b => mul_nonneg (hq.1 b)
      (sub_nonneg.mpr (link_bounds (b e)).2)) (excess hx e) g
    simp only [he, link, Nat.succ_ne_zero, if_false, Nat.cast_succ, add_sub_cancel_right] at ht
    have ht' := (mul_pos hg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))).trans_le ht
    exact pow_pos (div_pos ht' (add_pos hp ht')) _

private def extraH (p t : ℝ) := negMulLog p + negMulLog t - negMulLog (p + t)
private def edgeH (p t : ℝ) := negMulLog p + negMulLog (1 - p) + extraH p t
private def score (x : Moments m n) := ∑ e, edgeH (x e).1 (x e).2

private lemma edgeH_eq {p t : ℝ} (h : good p t) :
    edgeH p t = -(1-p) * log (1-p) - p * (log p + log (1-ratio p t)) -
      t * log (ratio p t) := by
  unfold edgeH extraH
  rcases h.1.1.eq_or_lt with hp | hp
  · simp [← hp, h.2.2 hp.symm, ratio]
  have hs := add_pos_of_pos_of_nonneg hp h.2.1
  have he : 1 - ratio p t = p / (p+t) := by
    unfold ratio
    field_simp
    ring
  rw [he, log_div hp.ne' hs.ne']
  rcases h.2.1.eq_or_lt with ht | ht
  · simp only [← ht, negMulLog_def, add_zero, zero_mul]
    ring
  · rw [ratio, log_div ht.ne' hs.ne']
    simp only [negMulLog_def]
    ring

private lemma log_edge {p r : ℝ} {k : ℕ} (h : 0 < edgeMass p r k) :
    log (edgeMass p r k) =
      (1 - link k) * log (1-p) + link k * (log p + log (1-r)) +
        ((k : ℝ) - link k) * log r := by
  cases k with
  | zero => simp [edgeMass, link]
  | succ k =>
    rw [edgeMass] at h ⊢
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp h.ne'
    obtain ⟨hc, hd⟩ := mul_ne_zero_iff.mp ha
    rw [log_mul ha hb, log_mul hc hd, log_pow]
    simp [link]

private lemma cross {Q : Network m n → ℝ} {x : Moments m n}
    (hq : law Q) (hx : realizes Q x) :
    HasSum (fun g => -Q g * log (draw x g)) (score x) := by
  let c := fun e (g : Network m n) =>
    -Q g * log (edgeMass (x e).1 (ratio (x e).1 (x e).2) (g e))
  have hs : ∀ e, HasSum (c e) (edgeH (x e).1 (x e).2) := by
    intro e
    let p := (x e).1
    let r := ratio p (x e).2
    rw [edgeH_eq (legal hq hx e)]
    have ha := ((hq.2.sub (hx e).1).neg.mul_right (log (1 - p)))
    have hb := ((hx e).1.mul_right (log p + log (1-r)))
    have hc := (excess hx e).mul_right (log r)
    apply ((ha.sub hb).sub hc).congr_fun
    intro g
    dsimp only [c, p, r]
    rcases (hq.1 g).eq_or_lt with hg | hg
    · simp [← hg]
    rw [log_edge (supported hq hx hg e)]
    ring
  apply (hasSum_sum (s := univ) (f := c) (a := fun e => edgeH (x e).1 (x e).2)
    (fun e _ => hs e)).congr_fun
  intro g
  dsimp only [draw, sample, c]
  rcases (hq.1 g).eq_or_lt with hg | hg
  · simp [← hg]
  rw [log_prod (fun e _ => (supported hq hx hg e).ne'), mul_sum]

private lemma gibbs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b) :
    negMulLog a ≤ -a * log b + (b - a) := by
  rcases ha.eq_or_lt with he | he
  · simpa [← he] using hb
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hab he) he)) ha
  rw [log_div (hab he).ne' he.ne', mul_sub a (b / a), mul_div_cancel₀ _ he.ne'] at hh
  rw [negMulLog_def]
  linarith

private lemma entropy_le {Q : Network m n → ℝ} {x : Moments m n}
    (hq : law Q) (hx : realizes Q x) :
    ∃ K, HasSum (fun g => negMulLog (Q g)) K ∧ K ≤ score x := by
  have hd := (draw_spec (legal hq hx)).1
  have hs := (cross hq hx).add (hd.2.sub hq.2)
  rw [sub_self, add_zero] at hs
  have hl : ∀ g, negMulLog (Q g) ≤ -Q g * log (draw x g) + (draw x g - Q g) :=
    fun g => gibbs (hq.1 g) (hd.1 g) (fun hg => prod_pos fun e _ => supported hq hx hg e)
  have hsum : Summable (fun g => negMulLog (Q g)) :=
    Summable.of_nonneg_of_le (fun g => negMulLog_nonneg (hq.1 g) (atom hq.1 hq.2 g)) hl hs.summable
  exact ⟨_, hsum.hasSum, hasSum_le hl hsum.hasSum hs⟩


/- 将单边熵写成存在指示变量的熵加上几何尾部的贡献。
   下面用同一个 Gibbs 不等式证明尾部贡献的凹性，允许零坐标。 -/
private lemma scaled_bound {a s x z : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hx : 0 ≤ x) (hz : 0 < z) (h : 0 < a → 0 < s ∧ 0 < x) :
    negMulLog a ≤ -a * (log s + log x - log z) + (s*x/z - a) := by
  rcases ha.eq_or_lt with he | he
  · simpa [← he] using div_nonneg (mul_nonneg hs hx) hz.le
  obtain ⟨hs', hx'⟩ := h he
  have h' := mul_pos hs' hx'
  have hg := gibbs ha (div_nonneg h'.le hz.le) (fun _ => div_pos h' hz)
  rwa [log_div h'.ne' hz.ne', log_mul hs'.ne' hx'.ne'] at hg

private lemma extra_bound {p t x y : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hpx : 0 < p → 0 < x) (hty : 0 < t → 0 < y) :
    extraH p t ≤ -p * (log x - log (x+y)) - t * (log y - log (x+y)) := by
  rcases (add_nonneg hx hy).eq_or_lt with hz | hz
  · have hp0 : p = 0 := by by_contra hh; linarith [hpx (lt_of_le_of_ne hp (Ne.symm hh))]
    have ht0 : t = 0 := by by_contra hh; linarith [hty (lt_of_le_of_ne ht (Ne.symm hh))]
    simp [hp0, ht0, extraH]
  have ha := scaled_bound hp (add_nonneg hp ht) hx hz
    (fun h => ⟨add_pos_of_pos_of_nonneg h ht, hpx h⟩)
  have hb := scaled_bound ht (add_nonneg hp ht) hy hz
    (fun h => ⟨add_pos_of_nonneg_of_pos hp h, hty h⟩)
  have hc : (p+t)*x/(x+y) + (p+t)*y/(x+y) = p+t := by
    rw [← add_div, ← mul_add, mul_div_cancel_right₀ _ hz.ne']
  unfold extraH
  rw [show negMulLog (p+t) = -(p+t) * log (p+t) by rfl]
  linarith

private lemma extra_mix {p t q u a b : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hq : 0 ≤ q) (hu : 0 ≤ u) (ha : 0 < a) (hb : 0 < b) :
    a * extraH p t + b * extraH q u ≤ extraH (a*p+b*q) (a*t+b*u) := by
  have hx := add_nonneg (mul_nonneg ha.le hp) (mul_nonneg hb.le hq)
  have hy := add_nonneg (mul_nonneg ha.le ht) (mul_nonneg hb.le hu)
  have h1 := extra_bound hp ht hx hy
    (fun h => add_pos_of_pos_of_nonneg (mul_pos ha h) (mul_nonneg hb.le hq))
    (fun h => add_pos_of_pos_of_nonneg (mul_pos ha h) (mul_nonneg hb.le hu))
  have h2 := extra_bound hq hu hx hy
    (fun h => add_pos_of_nonneg_of_pos (mul_nonneg ha.le hp) (mul_pos hb h))
    (fun h => add_pos_of_nonneg_of_pos (mul_nonneg ha.le ht) (mul_pos hb h))
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 ha.le)
    (mul_le_mul_of_nonneg_left h2 hb.le)).trans_eq ?_
  simp only [extraH, negMulLog_def]
  ring

private lemma nml_mix {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    a * negMulLog p + b * negMulLog q ≤ negMulLog (a*p + b*q) :=
  concaveOn_negMulLog.2 hp hq ha.le hb.le hab

private lemma edge_mix {p t q u a b : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    a * edgeH p t + b * edgeH q u + (if p = 0 then q * negMulLog b else 0) ≤
      edgeH (a*p+b*q) (a*t+b*u) := by
  have he := extra_mix hp.1 ht hq.1 hu ha hb
  have hc := nml_mix (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2) ha hb hab
  rw [show a*(1-p) + b*(1-q) = 1-(a*p+b*q) by linarith] at hc
  have hd : a * negMulLog p + b * negMulLog q + (if p = 0 then q * negMulLog b else 0)
      ≤ negMulLog (a*p+b*q) := by
    split
    · next h => simp [h, negMulLog_mul, add_comm]
    · simpa only [add_zero] using nml_mix hp.1 hq.1 ha hb hab
  unfold edgeH
  linarith

private lemma small_mix (d : ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ b*d < q*negMulLog b := by
  let c := |d/q| + 1
  have hc : 0 < c := by unfold c; positivity
  have hd : d / q < c := (le_abs_self _).trans_lt (lt_add_one _)
  have he := (div_lt_iff₀ hq).mp hd
  refine ⟨exp (-c), exp_pos _, exp_lt_one_iff.mpr (neg_neg_of_pos hc), ?_⟩
  simp only [negMulLog_def, log_exp]
  linarith [mul_lt_mul_of_pos_left he (exp_pos (-c))]


/- 暂时允许概率为零的边带有正的超额期望，以得到紧集。
   若所有可行矩阵都禁止一条边，则仍将其超额期望固定为零。 -/
private def possible (w : Network m n) (e : Edge m n) : Prop :=
  ∃ x : Moments m n, margins w x ∧ (∀ i, good (x i).1 (x i).2) ∧ 0 < (x e).1

private def region (w : Network m n) : Set (Moments m n) :=
  {x | margins w x ∧ (∀ e, (x e).1 ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ (x e).2) ∧
    ∀ e, ¬ possible w e → (x e).2 = 0}

private lemma in_region {w : Network m n} {x : Moments m n} (hm : margins w x)
    (hx : ∀ e, good (x e).1 (x e).2) : x ∈ region w := by
  refine ⟨hm, fun e => ⟨(hx e).1, (hx e).2.1⟩, fun e h => (hx e).2.2 ?_⟩
  exact le_antisymm (not_lt.mp fun he => h ⟨x, hm, hx, he⟩) (hx e).1.1

private lemma region_nonempty (w : Network m n) : (region w).Nonempty := by
  refine ⟨fun e => (link (w e), (w e : ℝ) - link (w e)), in_region ?_ ?_⟩
  · intro v
    simp
  · intro e
    refine ⟨(link_bounds _).1, sub_nonneg.mpr (link_bounds _).2, ?_⟩
    cases w e <;> simp [link]

private lemma region_closed (w : Network m n) : IsClosed (region w) := by
  unfold region margins
  simp only [Set.ofPred_and, Set.ofPred_forall, Set.mem_Icc]
  refine IsClosed.inter (isClosed_iInter fun v => IsClosed.inter ?_ ?_)
    (IsClosed.inter (isClosed_iInter fun e => IsClosed.inter (IsClosed.inter ?_ ?_) ?_)
      (isClosed_iInter fun e => isClosed_iInter fun _ => ?_))
  all_goals first | exact isClosed_eq (by fun_prop) (by fun_prop)
                  | exact isClosed_le (by fun_prop) (by fun_prop)

private lemma region_compact (w : Network m n) : IsCompact (region w) := by
  let top : Moments m n := fun e => (1, ∑ i ∈ star (Sum.inl e.1 : Fin m ⊕ Fin n), (w i : ℝ))
  apply (isCompact_Icc (a := (0 : Moments m n)) (b := top)).of_isClosed_subset (region_closed w)
  intro x hx
  refine ⟨fun e => ⟨(hx.2.1 e).1.1, (hx.2.1 e).2⟩, fun e => ⟨(hx.2.1 e).1.2, ?_⟩⟩
  let v : Fin m ⊕ Fin n := Sum.inl e.1
  change (x e).2 ≤ ∑ i ∈ star v, (w i : ℝ)
  rw [← (hx.1 v).2]
  exact (le_add_of_nonneg_left (hx.2.1 e).1.1).trans
    (single_le_sum (f := fun i => (x i).1 + (x i).2)
      (fun i _ => add_nonneg (hx.2.1 i).1.1 (hx.2.1 i).2) (by simp [v, OMA.S_mo_485351_c2.star]))

private def mix (x y : Moments m n) (a b : ℝ) : Moments m n :=
  fun e => (a*(x e).1 + b*(y e).1, a*(x e).2 + b*(y e).2)

private lemma mix_mem {w : Network m n} {x y : Moments m n}
    (hx : x ∈ region w) (hy : y ∈ region w) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) : mix x y a b ∈ region w := by
  refine ⟨fun v => ⟨?_, ?_⟩, fun e => ⟨⟨?_, ?_⟩, ?_⟩, fun e he => ?_⟩
  · simp only [mix, sum_add_distrib, ← mul_sum, (hx.1 v).1, (hy.1 v).1, ← add_mul, hab, one_mul]
  · have eq (i : Edge m n) :
        (mix x y a b i).1 + (mix x y a b i).2 =
        a*((x i).1+(x i).2) + b*((y i).1+(y i).2) := by simp only [mix]; ring
    simp_rw [eq]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, (hx.1 v).2, (hy.1 v).2, ← add_mul, hab, one_mul]
  · exact add_nonneg (mul_nonneg ha.le (hx.2.1 e).1.1) (mul_nonneg hb.le (hy.2.1 e).1.1)
  · exact (add_le_add (mul_le_of_le_one_right ha.le (hx.2.1 e).1.2)
      (mul_le_of_le_one_right hb.le (hy.2.1 e).1.2)).trans_eq hab
  · exact add_nonneg (mul_nonneg ha.le (hx.2.1 e).2) (mul_nonneg hb.le (hy.2.1 e).2)
  · simp [mix, hx.2.2 e he, hy.2.2 e he]


private lemma score_mix {w : Network m n} {x y : Moments m n}
    (hx : x ∈ region w) (hy : y ∈ region w) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (e : Edge m n) (he : (x e).1 = 0) :
    a * score x + b * score y + (y e).1 * negMulLog b ≤ score (mix x y a b) := by
  let gain := fun i => if (x i).1 = 0 then (y i).1 * negMulLog b else 0
  have hgain : ∀ i, 0 ≤ gain i := by
    intro i
    unfold gain
    split
    · exact mul_nonneg (hy.2.1 i).1.1 (negMulLog_nonneg hb.le (by linarith))
    · exact le_rfl
  have hl : (y e).1 * negMulLog b ≤ ∑ i, gain i := by
    simpa only [gain, he, if_true] using
      (single_le_sum (f := gain) (fun i _ => hgain i) (mem_univ e))
  refine (add_le_add (le_refl _) hl).trans ?_
  unfold score
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun i _ => edge_mix (hx.2.1 i).1 (hx.2.1 i).2
    (hy.2.1 i).1 (hy.2.1 i).2 ha hb hab

/- 在极大点，每条可能出现的边都有正概率。若有例外，向一个使该边
   出现的可行矩阵移动一小步，单是这条边的熵增益就足以超过线性损失。 -/
private lemma optimum (w : Network m n) :
    ∃ x : Moments m n, margins w x ∧ (∀ e, good (x e).1 (x e).2) ∧
      ∀ y, margins w y → (∀ e, good (y e).1 (y e).2) → score y ≤ score x := by
  have hc : Continuous (score (m := m) (n := n)) := by
    unfold score edgeH extraH
    fun_prop
  obtain ⟨x, hx, hmax⟩ := (region_compact w).exists_isMaxOn
    (region_nonempty w) hc.continuousOn
  refine ⟨x, hx.1, fun e => ⟨(hx.2.1 e).1, (hx.2.1 e).2, ?_⟩,
    fun y hm hy => hmax (in_region hm hy)⟩
  intro he
  apply hx.2.2 e
  rintro ⟨y, hm, hg, hpos⟩
  have hy := in_region hm hg
  obtain ⟨b, hb, hb', hlt⟩ := small_mix (score x - score y) hpos
  have ha := sub_pos.mpr hb'
  have hab : 1-b+b = 1 := sub_add_cancel _ _
  have hle : (1-b) * score x + b * score y + (y e).1 * negMulLog b ≤ score x :=
    (score_mix hx hy ha hb hab e he).trans (hmax (mix_mem hx hy ha hb hab))
  linarith

end Canonical

open Canonical

theorem OMA.solution : type_of% @OMA.S_mo_485351_c2.main := by
  intro m n w
  obtain ⟨x, hm, hx, hmax⟩ := optimum w
  obtain ⟨hd, hr⟩ := draw_spec hx
  refine ⟨fun e => (x e).1, fun e => ratio (x e).1 (x e).2, score x,
    fun e => ⟨(hx e).1, (ratio_props (hx e)).1⟩, hd, ⟨x, hm, hr⟩, ?_, ?_⟩
  · exact cross hd hr
  · rintro Q hq ⟨y, hym, hy⟩
    obtain ⟨K, hK, hle⟩ := entropy_le hq hy
    exact ⟨K, hK, hle.trans (hmax y hym (legal hq hy))⟩

end
