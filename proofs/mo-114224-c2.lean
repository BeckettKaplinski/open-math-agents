import OMAStatements.S_mo_114224_c2

open MeasureTheory Filter
open scoped Topology
open OMA.S_mo_114224_c2

noncomputable section
namespace CovarianceShrinkage

private def Q (d b t : ℝ) := t ^ 2 * d - (2 * t) * b

private lemma clip_mem (d b : ℝ) : clipRatio d b ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clipRatio
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · rename_i hb
    split
    · exact ⟨zero_le_one, le_rfl⟩
    · rename_i hd
      have h : 0 < d := lt_trans (not_le.mp hb) (not_le.mp hd)
      exact ⟨div_nonneg (le_of_not_ge hb) h.le, (div_le_one h).mpr (le_of_not_ge hd)⟩

private lemma minimum {d b t : ℝ} (_hd : 0 ≤ d) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    d * (t - clipRatio d b) ^ 2 ≤ Q d b t - Q d b (clipRatio d b) := by
  have aux : 0 ≤ (d * clipRatio d b - b) * (t - clipRatio d b) := by
    unfold clipRatio
    split
    · rename_i hb
      exact mul_nonneg (by linarith) (by linarith [ht.1])
    · rename_i hb
      split
      · rename_i h
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [ht.2])
      · rename_i h
        have hne : d ≠ 0 := by linarith
        rw [mul_div_cancel₀ _ hne, sub_self, zero_mul]
  unfold Q
  linarith only [aux]

variable {p n : ℕ}

private lemma pairing_nonneg (A : Mat p) : 0 ≤ pairing A A := by
  exact div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)

private lemma expansion (A B R : Mat p) (t : ℝ) :
    loss A B R t = loss A B R 0 +
      Q (pairing (A - B) (A - B)) (pairing A (A - B) - pairing R (A - B)) t := by
  simp only [loss, pairing, blend, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Q, ← sub_div, ← mul_div_assoc, ← add_div]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma abs_sub_unit {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : |x - y| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private lemma sq_unit {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg x, by nlinarith [hx.1, hx.2]⟩

private lemma contrast_bound (d g D b t r : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    |(Q d g t - Q d g r) - (Q D b t - Q D b r)| ≤ |d - D| + 2 * |g - b| := by
  rw [show (Q d g t - Q d g r) - (Q D b t - Q D b r) =
    (t ^ 2 - r ^ 2) * (d - D) - 2 * ((t - r) * (g - b)) by unfold Q; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  gcongr
  · exact mul_le_of_le_one_left (abs_nonneg _) (abs_sub_unit (sq_unit ht) (sq_unit hr))
  · exact mul_le_of_le_one_left (abs_nonneg _) (abs_sub_unit ht hr)

/- 先逐点比较三个二次式，分别对应可观测准则、总体风险和实际损失。 -/
private lemma comparison (d g h D G H : ℝ) (hd : 0 ≤ d) (hD : 0 ≤ D) :
    let t := clipRatio d g
    let r := clipRatio D (G - H)
    let e := |d - D| + 2 * (|g - G| + |H|) + 2 * |h|
    |Q d (g - h) t - Q d (g - h) r| ≤ e ∧ D * (t - r) ^ 2 ≤ e := by
  intro t r e
  have ht := clip_mem d g
  have hr := clip_mem D (G - H)
  have h₁ : 0 ≤ Q d g r - Q d g t :=
    (mul_nonneg hd (sq_nonneg _)).trans (minimum hd hr)
  have h₂ : D * (t - r) ^ 2 ≤ Q D (G - H) t - Q D (G - H) r := minimum hD ht
  have h₃ := (abs_le.mp (contrast_bound d g D (G - H) t r ht hr)).1
  have h₄ := abs_le.mp (contrast_bound d g d (g - h) t r ht hr)
  rw [sub_self, abs_zero, zero_add, sub_sub_cancel] at h₄
  have h₅ : |g - (G - H)| ≤ |g - G| + |H| := by
    rw [← sub_add]
    exact abs_add_le _ _
  have h₆ := mul_nonneg hD (sq_nonneg (t - r))
  dsimp only [e]
  constructor
  · apply abs_le.mpr
    constructor
    · linarith only [h₂, h₃, h₄.2, h₅, h₆]
    · linarith only [h₁, h₄.1, abs_nonneg (d - D), abs_nonneg (g - G), abs_nonneg H]
  · linarith only [h₁, h₂, h₃, h₅, abs_nonneg h]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s : Study Ω}

private lemma measurable_estimate (hd : Integrable s.gap μ) (hg : Integrable s.score μ) :
    AEStronglyMeasurable s.estimate μ := by
  have hm : Measurable (fun x : ℝ × ℝ => clipRatio x.1 x.2) := by
    unfold clipRatio
    exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const
      (Measurable.ite (measurableSet_le measurable_fst measurable_snd) measurable_const
        (measurable_snd.div measurable_fst))
  exact (hm.comp_aemeasurable (hd.aemeasurable.prodMk hg.aemeasurable)).aestronglyMeasurable

private lemma risk_const (hs : s.valid μ) (t : ℝ) :
    s.risk μ (fun _ => t) = (∫ ω, s.base ω ∂μ) +
      Q (∫ ω, s.gap ω ∂μ) ((∫ ω, s.score ω ∂μ) - (∫ ω, s.proj ω ∂μ)) t := by
  obtain ⟨_, _, _, _, _, _, _, _, h₀, hd, hg, hh⟩ := hs
  unfold Study.risk
  simp_rw [expansion _ _ _ t]
  change (∫ ω, s.base ω + (t ^ 2 * s.gap ω - 2 * t * (s.score ω - s.proj ω)) ∂μ) = _
  have hb : Integrable (fun ω => s.score ω - s.proj ω) μ := hg.sub hh
  have hq : Integrable (fun ω => t ^ 2 * s.gap ω - 2 * t * (s.score ω - s.proj ω)) μ :=
    (hd.const_mul _).sub (hb.const_mul _)
  rw [integral_add h₀ hq,
    integral_sub (hd.const_mul _) (hb.const_mul _), integral_const_mul,
    integral_const_mul, integral_sub hg hh]
  rfl

private lemma loss_integrable (hs : s.valid μ) (w : Ω → ℝ)
    (hw : AEStronglyMeasurable w μ) (hb : ∀ ω, w ω ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω => loss (s.A ω) (s.B ω) s.R (w ω)) μ := by
  obtain ⟨_, _, _, _, _, _, _, _, h₀, hd, hg, hh⟩ := hs
  simp_rw [expansion _ _ _ (w _)]
  have hw₂ : ∀ᵐ ω ∂μ, ‖w ω ^ 2‖ ≤ (1 : ℝ) := Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (sq_unit (hb ω)).2
  have htw : ∀ᵐ ω ∂μ, ‖2 * w ω‖ ≤ (2 : ℝ) := Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hb ω).1] : 0 ≤ 2 * w ω)]
    linarith [(hb ω).2]
  exact h₀.add ((hd.bdd_mul (hw.pow 2) hw₂).sub
    ((hg.sub hh).bdd_mul (aestronglyMeasurable_const.mul hw) htw))

private def error (s : Study Ω) (μ : Measure Ω) (ω : Ω) : ℝ :=
  |s.gap ω - ∫ x, s.gap x ∂μ| +
    2 * (|s.score ω - ∫ x, s.score x ∂μ| + |∫ x, s.proj x ∂μ|) + 2 * |s.proj ω|

variable [IsProbabilityMeasure μ]

private lemma error_bound (hs : s.valid μ) :
    Integrable (error s μ) μ ∧ (∫ ω, error s μ ω ∂μ) ≤ bound s μ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hd, hg, hh⟩ := hs
  have hi : Integrable (fun ω => |s.gap ω - ∫ x, s.gap x ∂μ|) μ :=
    (hd.sub (integrable_const _)).abs
  have hj : Integrable (fun ω => |s.score ω - ∫ x, s.score x ∂μ|) μ :=
    (hg.sub (integrable_const _)).abs
  have hk : Integrable (fun ω => |s.score ω - ∫ x, s.score x ∂μ| + |∫ x, s.proj x ∂μ|) μ :=
    hj.add (integrable_const _)
  have hl : Integrable (fun ω => |s.gap ω - ∫ x, s.gap x ∂μ| +
      2 * (|s.score ω - ∫ x, s.score x ∂μ| + |∫ x, s.proj x ∂μ|)) μ :=
    hi.add (hk.const_mul _)
  refine ⟨hl.add (hh.abs.const_mul _), ?_⟩
  unfold error bound deviation
  rw [integral_add hl (hh.abs.const_mul _), integral_add hi (hk.const_mul _),
    integral_const_mul, integral_add hj (integrable_const _), integral_const,
    probReal_univ, one_smul, integral_const_mul]
  linarith only [abs_integral_le_integral_abs (μ := μ) (f := s.proj)]

private lemma avg_gap_nonneg (s : Study Ω) (μ : Measure Ω) :
    0 ≤ ∫ ω, s.gap ω ∂μ :=
  integral_nonneg fun _ => pairing_nonneg _

private lemma finite_bounds (hs : s.valid μ) :
    |s.risk μ s.estimate - s.risk μ (fun _ => s.oracle μ)| ≤ bound s μ ∧
    (∫ ω, s.gap ω ∂μ) * (∫ ω, (s.estimate ω - s.oracle μ) ^ 2 ∂μ) ≤ bound s μ := by
  obtain ⟨he, heb⟩ := error_bound hs
  have hm : AEStronglyMeasurable s.estimate μ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hd, hg, _⟩ := hs
    exact measurable_estimate hd hg
  have hb : ∀ ω, s.estimate ω ∈ Set.Icc (0 : ℝ) 1 := fun ω => clip_mem _ _
  have ho : s.oracle μ ∈ Set.Icc (0 : ℝ) 1 := clip_mem _ _
  have hc (ω : Ω) := comparison (s.gap ω) (s.score ω) (s.proj ω)
    (∫ x, s.gap x ∂μ) (∫ x, s.score x ∂μ) (∫ x, s.proj x ∂μ)
    (pairing_nonneg _) (avg_gap_nonneg s μ)
  constructor
  · have ht := loss_integrable hs _ hm hb
    have hr := loss_integrable hs (fun _ => s.oracle μ) aestronglyMeasurable_const (fun _ => ho)
    unfold Study.risk
    rw [← integral_sub ht hr]
    refine abs_integral_le_integral_abs.trans (le_trans ?_ heb)
    apply integral_mono (show Integrable (fun ω =>
      |loss (s.A ω) (s.B ω) s.R (s.estimate ω) -
        loss (s.A ω) (s.B ω) s.R (s.oracle μ)|) μ from (ht.sub hr).abs) he
    intro ω
    dsimp only
    rw [expansion _ _ _ (s.estimate ω), expansion _ _ _ (s.oracle μ), add_sub_add_left_eq_sub]
    exact (hc ω).1
  · have hi : Integrable (fun ω => (s.estimate ω - s.oracle μ) ^ 2) μ := by
      refine (integrable_const (1 : ℝ)).mono'
        ((hm.sub aestronglyMeasurable_const).pow 2) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff_abs_le_one _).mpr (abs_sub_unit (hb ω) ho)
    rw [← integral_const_mul]
    exact (integral_mono (hi.const_mul _) he fun ω => (hc ω).2).trans heb

private lemma oracle_result : oracleInequality := by
  intro Ω inst μ prob s hs
  have hvalid := hs
  obtain ⟨_, _, _, _, _, _, _, hpsd, _, hd, hg, _⟩ := hvalid
  refine ⟨clip_mem _ _, ?_, measurable_estimate hd hg, ?_, finite_bounds hs⟩
  · intro t ht
    rw [risk_const hs, risk_const hs]
    have h := avg_gap_nonneg s μ
    exact add_le_add_right (sub_nonneg.mp
      ((mul_nonneg h (sq_nonneg _)).trans (minimum h ht))) _
  · intro ω
    have hw : s.estimate ω ∈ Set.Icc (0 : ℝ) 1 := clip_mem _ _
    exact ⟨hw, ((hpsd ω).1.smul (sub_nonneg.mpr hw.2)).add ((hpsd ω).2.smul hw.1)⟩

private lemma positive_result : consistentCombination := by
  intro Ω inst μ prob s hs _ _ _ hd hg hh
  have hb : Tendsto (fun k => bound (s k) (μ k)) atTop (𝓝 0) := by
    simpa only [bound, add_zero, mul_zero] using
      (hd.add (hg.const_mul (2 : ℝ))).add (hh.const_mul (4 : ℝ))
  constructor
  · apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => abs_nonneg _) (fun k => (finite_bounds (hs k)).1)
  · rintro ⟨c, hc, hc'⟩
    have hz : Tendsto (fun k => bound (s k) (μ k) / c) atTop (𝓝 0) := by
      simpa only [zero_div] using hb.div_const c
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    filter_upwards [hc'] with k hk
    rw [le_div_iff₀ hc, mul_comm]
    exact (mul_le_mul_of_nonneg_right hk (integral_nonneg fun _ => sq_nonneg _)).trans
      (finite_bounds (hs k)).2

/- 反例。每个向量的坐标相同。第一个比特标记稀有事件，第二个比特给出对称符号。 -/
private def flat (p : ℕ) (u : ℝ) : Mat p := Matrix.of fun _ _ => u

private lemma flat_psd (p : ℕ) {u : ℝ} (hu : 0 ≤ u) : (flat p u).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · show Matrix.conjTranspose (flat p u) = flat p u
    ext i j
    simp [flat]
  · intro x
    simp only [dotProduct, Matrix.mulVec, flat, Matrix.of_apply, Pi.star_apply, star_trivial,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [mul_left_comm]
    exact mul_nonneg hu (mul_self_nonneg _)

private def mass (q : ℝ) (a : Atom) := (if a.1 then q else 1 - q) / 2

private def draw (p : ℕ) (u v : ℝ) (a : Atom) : Vec p :=
  fun _ => if a.2 then Real.sqrt (if a.1 then v else u) else -Real.sqrt (if a.1 then v else u)

private def world (p : ℕ) (q a b c d r : ℝ) : Model p where
  mass := mass q
  left := draw p a b
  right := draw p c d
  R := flat p r

private lemma mass_nonneg {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (a : Atom) :
    0 ≤ mass q a := by
  unfold mass
  split
  · exact div_nonneg hq.1 (by norm_num)
  · exact div_nonneg (sub_nonneg.mpr hq.2) (by norm_num)

private lemma draw_center (q u v : ℝ) (i : Fin p) :
    (∑ a, mass q a * draw p u v a i) = 0 := by
  rw [Fintype.sum_prod_type]
  simp [mass, draw]

private lemma draw_product {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a : Atom) (i j : Fin p) :
    draw p u v a i * draw p u v a j = if a.1 then v else u := by
  simp only [draw]
  split
  · rw [← sq, Real.sq_sqrt]
    split <;> assumption
  · rw [neg_mul_neg, ← sq, Real.sq_sqrt]
    split <;> assumption

private lemma draw_cov (q : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (i j : Fin p) :
    (∑ a, mass q a * (draw p u v a i * draw p u v a j)) = (1 - q) * u + q * v := by
  simp_rw [draw_product hu hv]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, mass, if_true, Bool.false_eq_true, if_false]
  ring

private lemma world_valid (p : ℕ) {q a b c d r : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hr : 0 ≤ r) (h₁ : (1 - q) * a + q * b = r)
    (h₂ : (1 - q) * c + q * d = r) : (world p q a b c d r).valid := by
  refine ⟨mass_nonneg hq, ?_, flat_psd p hr, fun i => ⟨draw_center q a b i, draw_center q c d i⟩,
    fun i j => ⟨(draw_cov q ha hb i j).trans h₁, (draw_cov q hc hd i j).trans h₂⟩⟩
  change (∑ x, mass q x) = 1
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, mass, if_true, Bool.false_eq_true, if_false]
  ring

private lemma sample_eq {u v : ℝ} (hn : 0 < n) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (x : Fin n → Atom) (hx : ∀ i, (x i).1 = false ∨ v = u) :
    sampleCov (draw p u v ∘ x) = flat p u := by
  ext i j
  change (∑ k, draw p u v (x k) i * draw p u v (x k) j) / n = u
  have h (k : Fin n) : draw p u v (x k) i * draw p u v (x k) j = u := by
    rw [draw_product hu hv]
    rcases hx k with h | h <;> simp [h]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)]

private lemma flat_loss (hp : 0 < p) (u v r t : ℝ) :
    loss (flat p u) (flat p v) (flat p r) t =
      (p : ℝ) * ((1 - t) * u + t * v - r) ^ 2 := by
  simp only [loss, pairing, blend, flat, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (by positivity : (p : ℝ) ≠ 0), sq]

private lemma left_exact {q u v : ℝ} (hp : 0 < p) (hu : 0 ≤ u) :
    (world p q u u v 0 u).risk (fun _ _ => 0) = 0 := by
  unfold Model.risk Model.expect
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  have hx : sampleCov (draw p u u ∘ x) = flat p u :=
    sample_eq (by omega) hu hu x fun _ => Or.inr rfl
  simp [world, hx, loss, blend, pairing]

private lemma right_exact {q u v z : ℝ} (hp : 0 < p) (hv : 0 ≤ v) :
    (world p q u z v v v).risk (fun _ _ => 1) = 0 := by
  unfold Model.risk Model.expect
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  have hy : sampleCov (draw p v v ∘ y) = flat p v :=
    sample_eq hp hv hv y fun _ => Or.inr rfl
  simp [world, hy, loss, blend, pairing]

private def ordinary (q : ℝ) (a : Atom) := if a.1 then 0 else mass q a

private lemma ordinary_mass (n : ℕ) (q : ℝ) :
    (∑ x : Fin n → Atom, ∏ i, ordinary q (x i)) = (1 - q) ^ n := by
  have h : (∑ a, ordinary q a) = 1 - q := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ordinary, mass, if_true, Bool.false_eq_true, if_false]
    ring
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Atom) (fun _ => ordinary q)]
  simp [h]

private lemma ordinary_zero {x : Fin n → Atom} (q : ℝ) (hx : ¬∀ i, (x i).1 = false) :
    (∏ i, ordinary q (x i)) = 0 := by
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ordinary, hi])

private lemma ordinary_eq {x : Fin n → Atom} (q : ℝ) (hx : ∀ i, (x i).1 = false) :
    (∏ i, ordinary q (x i)) = ∏ i, mass q (x i) := by
  apply Finset.prod_congr rfl
  intro i _
  simp [ordinary, hx i]

/- 两个实验中所有样本都未发生稀有事件时，原始数据逐项相同。 -/
private lemma common_bound {q u v z : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hchance : (1 : ℝ) / 2 ≤ (1 - q) ^ (2 * p + p))
    (f g : Rule p) (hf : ∀ x y, 0 ≤ f x y) (hg : ∀ x y, 0 ≤ g x y)
    (hc : ∀ (x : Fin (2 * p) → Atom) (y : Fin p → Atom),
      (∀ i, (x i).1 = false) → (∀ i, (y i).1 = false) →
      1 / 2 ≤ f (draw p u u ∘ x) (draw p v 0 ∘ y) +
        g (draw p u u ∘ x) (draw p v 0 ∘ y)) :
    1 / 4 ≤ (world p q u u v 0 u).expect f + (world p q u z v v v).expect g := by
  have hs : (∑ x : Fin (2 * p) → Atom, ∑ y : Fin p → Atom,
      ((∏ i, ordinary q (x i)) * (∏ j, ordinary q (y j))) * (1 / 2)) =
      (1 - q) ^ (2 * p + p) * (1 / 2) := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ordinary_mass, pow_add]
    rw [← Finset.sum_mul, ordinary_mass]
  refine le_trans (b := (1 - q) ^ (2 * p + p) * (1 / 2)) (by linarith) ?_
  rw [← hs]
  unfold Model.expect
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  simp only [world, ← mul_add]
  have hmass : 0 ≤ (∏ i, mass q (x i)) * (∏ j, mass q (y j)) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => mass_nonneg hq _)
      (Finset.prod_nonneg fun _ _ => mass_nonneg hq _)
  by_cases hx : ∀ i, (x i).1 = false
  · by_cases hy : ∀ i, (y i).1 = false
    · have he₁ : draw p u z ∘ x = draw p u u ∘ x := by
        funext i j
        simp [draw, hx i]
      have he₂ : draw p v v ∘ y = draw p v 0 ∘ y := by
        funext i j
        simp [draw, hy i]
      rw [ordinary_eq q hx, ordinary_eq q hy, he₁, he₂]
      exact mul_le_mul_of_nonneg_left (hc x y hx hy) hmass
    · rw [ordinary_zero q hy, mul_zero, zero_mul]
      exact mul_nonneg hmass (add_nonneg (hf _ _) (hg _ _))
  · rw [ordinary_zero q hx, zero_mul, zero_mul]
    exact mul_nonneg hmass (add_nonneg (hf _ _) (hg _ _))

private lemma two_squares (t : ℝ) : (1 : ℝ) / 2 ≤ (t - 0) ^ 2 + (t - 1) ^ 2 := by
  nlinarith [sq_nonneg (t - 1 / 2)]

private lemma separation {u v t : ℝ} (hp : 0 < p) (hv : v = u + 1) :
    1 / 2 ≤ loss (flat p u) (flat p v) (flat p u) t +
      loss (flat p u) (flat p v) (flat p v) t := by
  rw [flat_loss hp, flat_loss hp, ← mul_add, hv,
    show (1 - t) * u + t * (u + 1) - u = t - 0 by ring,
    show (1 - t) * u + t * (u + 1) - (u + 1) = t - 1 by ring]
  exact (two_squares t).trans (le_mul_of_one_le_left
    (by positivity) (by exact_mod_cast hp : (1 : ℝ) ≤ p))

private lemma negative_result : obstruction := by
  intro p hp
  let v : ℝ := 6 * p
  let u : ℝ := v - 1
  let z : ℝ := 2 * v - 1
  let q : ℝ := v⁻¹
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hv : 1 ≤ v := by unfold v; linarith
  have hv0 : 0 < v := by linarith
  have hu : 0 ≤ u := sub_nonneg.mpr hv
  have hz : 0 ≤ z := by unfold z; linarith
  have hq : q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr hv0.le, inv_le_one_of_one_le₀ hv⟩
  have hqv : q * v = 1 := inv_mul_cancel₀ hv0.ne'
  have hchance : (1 : ℝ) / 2 ≤ (1 - q) ^ (2 * p + p) := by
    rw [sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow (by linarith [hq.2] : -2 ≤ -q) _)
    push_cast
    unfold v at hqv
    linarith
  refine ⟨world p q u u v 0 u, world p q u z v v v, ?_, ?_,
    left_exact hp hu, right_exact hp hv0.le, ?_⟩
  · exact world_valid p hq hu hu hv0.le le_rfl hu (by ring)
      (by unfold u; linarith)
  · exact world_valid p hq hu hz hv0.le hv0.le hv0.le
      (by unfold u z; linarith) (by ring)
  · intro w
    constructor
    · exact common_bound hq hchance _ _ (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
        fun _ _ _ _ => two_squares _
    · refine common_bound hq hchance _ _ (fun _ _ => pairing_nonneg _)
        (fun _ _ => pairing_nonneg _) ?_
      intro x y hx hy
      dsimp only [world]
      rw [sample_eq (by omega : 0 < 2 * p) hu hu x (fun i => Or.inl (hx i)),
        sample_eq hp hv0.le le_rfl y (fun j => Or.inl (hy j))]
      exact separation hp (by unfold u; ring)

end CovarianceShrinkage
end

theorem OMA.solution : type_of% @OMA.S_mo_114224_c2.main :=
  ⟨CovarianceShrinkage.oracle_result, CovarianceShrinkage.positive_result,
    CovarianceShrinkage.negative_result⟩
