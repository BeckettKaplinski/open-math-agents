import OMAStatements.S_mo_452863_c2

open MeasureTheory Set OMA.S_mo_452863_c2

namespace ExpectationGap

variable {X : Type} [MeasurableSpace X]

/-- 对有限测度的一个分量应用 Jensen。零质量的分量也包括在内。 -/
private lemma piece (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (m : ℝ)
    (φ : ℝ → ℝ) (hc : ConvexOn ℝ univ φ) (hf : Integrable f μ)
    (hi : Integrable (fun x => φ (f x - m)) μ) :
    μ.real univ * φ (average μ f - m) ≤ ∫ x, φ (f x - m) ∂μ := by
  by_cases hμ : μ = 0
  · subst μ
    simp
  let : NeZero μ := ⟨hμ⟩
  have hav : (⨍ x, f x - m ∂μ) = average μ f - m := by
    rw [average_eq, average_eq, integral_sub hf (integrable_const _), integral_const,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ measureReal_univ_ne_zero]
  have hf' : Integrable (fun x => f x - m) μ := hf.sub (integrable_const m)
  have hj := hc.map_average_le (hc.continuousOn isOpen_univ) isClosed_univ
    (Filter.Eventually.of_forall fun x => mem_univ (f x - m)) hf' hi
  rw [hav] at hj
  have h := mul_le_mul_of_nonneg_left hj (measureReal_nonneg (μ := μ) (s := univ))
  rw [← smul_eq_mul, ← smul_eq_mul, measure_smul_average] at h
  exact h

private def Dominates (P : Measure X) (f : X → ℝ) (d a : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → Integrable (fun x => φ (centered P f x)) P →
    cost d a φ ≤ ∫ x, φ (centered P f x) ∂P

/-- 固定公共部分 R，余下部分的均值与 R 的均值之差给出同一个参数 a，
对所有可积的凸损失同时有效。 -/
private lemma splitLaw (P R : Measure X) [IsProbabilityMeasure P] [IsFiniteMeasure R]
    (hR : R ≤ P) (f : X → ℝ) (hf : Integrable f P)
    (d : ℝ) (hd : d = 1 - R.real univ) :
    ∃ a : ℝ, (∫ x, f x ∂P) = average R f + d * a ∧ Dominates P f d a := by
  let S := P - R
  have hsum : R + S = P := (add_comm _ _).trans (Measure.sub_add_cancel_of_le hR)
  have hs : S ≤ P := Measure.sub_le
  have hr : R.real univ = 1 - d := by linarith
  have hS : S.real univ = d := by
    have h : (R + S).real univ = 1 := by rw [hsum, probReal_univ]
    rw [measureReal_add_apply] at h
    linarith
  have parts (g : X → ℝ) (hg : Integrable g P) :
      (∫ x, g x ∂P) = (∫ x, g x ∂ R) + ∫ x, g x ∂S := by
    rw [← integral_add_measure (hg.mono_measure hR) (hg.mono_measure hs), hsum]
  let a := average S f - average R f
  have hm : (∫ x, f x ∂P) = average R f + d * a := by
    rw [parts f hf, ← measure_smul_average R f, ← measure_smul_average S f,
      smul_eq_mul, smul_eq_mul, hr, hS]
    dsimp [a]
    ring
  refine ⟨a, hm, ?_⟩
  intro φ hc hi
  have h₁ := piece R f (∫ x, f x ∂P) φ hc (hf.mono_measure hR) (hi.mono_measure hR)
  have h₂ := piece S f (∫ x, f x ∂P) φ hc (hf.mono_measure hs) (hi.mono_measure hs)
  have e₁ : average R f - (∫ x, f x ∂P) = -(d * a) := by rw [hm]; ring
  have e₂ : average S f - (∫ x, f x ∂P) = (1 - d) * a := by
    rw [hm]
    dsimp [a]
    ring
  rw [hr, e₁] at h₁
  rw [hS, e₂] at h₂
  rw [parts _ hi]
  exact add_le_add h₁ h₂

private lemma reducePair (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : X → ℝ) (hp : Integrable f P) (hq : Integrable f Q) (d : ℝ) (hd : tv P Q = d) :
    0 ≤ d ∧ 0 ≤ 1 - d ∧ ∃ a b : ℝ, gap P Q f = d * |a - b| ∧
      Dominates P f d a ∧ Dominates Q f d b := by
  let R := P ⊓ Q
  have rp : R ≤ P := inf_le_left
  have rq : R ≤ Q := inf_le_right
  let : IsFiniteMeasure R := isFiniteMeasure_of_le P rp
  have he : d = 1 - R.real univ := hd.symm
  have hr : R.real univ ≤ 1 := by
    have : R.real univ ≤ P.real univ := ENNReal.toReal_mono (measure_ne_top _ _) (rp univ)
    rwa [probReal_univ (μ := P)] at this
  have hd₀ : 0 ≤ d := he ▸ sub_nonneg.mpr hr
  have hd₁ : 0 ≤ 1 - d := by linarith [measureReal_nonneg (μ := R) (s := univ)]
  obtain ⟨a, ha, hpa⟩ := splitLaw P R rp f hp d he
  obtain ⟨b, hb, hqb⟩ := splitLaw Q R rq f hq d he
  refine ⟨hd₀, hd₁, a, b, ?_, hpa, hqb⟩
  rw [gap, ha, hb, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hd₀]

private lemma absBound {P : Measure X} [IsProbabilityMeasure P] {f : X → ℝ} {d a : ℝ}
    (h : Dominates P f d a) (hf : Integrable f P) (hd : 0 ≤ d) (hr : 0 ≤ 1 - d) :
    2 * (1 - d) * (d * |a|) ≤ ∫ x, |centered P f x| ∂P := by
  have hc : ConvexOn ℝ univ (fun t : ℝ => |t|) := convexOn_univ_norm
  have hi : Integrable (centered P f) P := hf.sub (integrable_const _)
  refine le_trans ?_ (h _ hc hi.abs)
  simp only [cost, abs_neg, abs_mul, abs_of_nonneg hd, abs_of_nonneg hr]
  exact le_of_eq (by ring)

private lemma sdBound {P : Measure X} {f : X → ℝ} {d a : ℝ}
    (h : Dominates P f d a) (hi : Integrable (fun x => (centered P f x) ^ 2) P)
    (hd : 0 ≤ d) (hr : 0 ≤ 1 - d) :
    Real.sqrt (1 - d) * (d * |a|) ≤
      Real.sqrt d * Real.sqrt (∫ x, (centered P f x) ^ 2 ∂P) := by
  have hc : ConvexOn ℝ univ (fun t : ℝ => t ^ 2) := Even.convexOn_pow even_two
  have hvar : (1 - d) * (d * a ^ 2) ≤ ∫ x, (centered P f x) ^ 2 ∂P := by
    refine le_trans ?_ (h _ hc hi)
    unfold cost
    exact le_of_eq (by ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvar) (Real.sqrt_nonneg d))
  rw [Real.sqrt_mul hr, Real.sqrt_mul hd, Real.sqrt_sq_eq_abs]
  calc
    _ = Real.sqrt (1 - d) * ((Real.sqrt d * Real.sqrt d) * |a|) := by
      rw [Real.mul_self_sqrt hd]
    _ ≤ _ := le_of_eq (by ring)

private lemma transfer {a b d L A B : ℝ} (hd : 0 ≤ d) (hl : 0 ≤ L)
    (ha : L * (d * |a|) ≤ A) (hb : L * (d * |b|) ≤ B) :
    L * (d * |a - b|) ≤ A + B := by
  have h : |a - b| ≤ |a| + |b| := by simpa [sub_eq_add_neg] using abs_add_le a (-b)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hd) hl)
  rw [mul_add, mul_add]
  exact add_le_add ha hb

section Atoms

private noncomputable def law (d : ℝ) (x y : X) : Measure X :=
  ENNReal.ofReal (1 - d) • Measure.dirac x + ENNReal.ofReal d • Measure.dirac y

private lemma lawProb {d : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ 1 - d) (x y : X) :
    IsProbabilityMeasure (law d x y) := by
  constructor
  simp only [law, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hr hd, sub_add_cancel, ENNReal.ofReal_one]

variable [MeasurableSingletonClass X]

private lemma lawInt (d : ℝ) (x y : X) (g : X → ℝ) : Integrable g (law d x y) := by
  apply Integrable.add_measure
  · exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

private lemma lawMean {d : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ 1 - d) (x y : X) (g : X → ℝ) :
    (∫ z, g z ∂law d x y) = (1 - d) * g x + d * g y := by
  have hi := lawInt d x y g
  unfold law at hi ⊢
  rw [integral_add_measure hi.left_of_add_measure hi.right_of_add_measure,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal hd, smul_eq_mul, smul_eq_mul]

/-- 两个余下的原子位置不同，公共原子的质量就是全部重叠质量。
允许其中一个余下的原子与公共原子重合。 -/
private lemma lawTV {d : ℝ} (hr : 0 ≤ 1 - d) (x y z : X) (hne : y ≠ z) :
    tv (law d x y) (law d x z) = d := by
  have hm : (law d x y ⊓ law d x z) univ = ENNReal.ofReal (1 - d) := by
    apply le_antisymm
    · rw [Measure.inf_apply MeasurableSet.univ]
      refine sInf_le ⟨{y}ᶜ, ?_⟩
      by_cases hx : x = y
      · subst x
        simp [law, hne.symm]
      · simp [law, hx, hne.symm]
    · have h : ENNReal.ofReal (1 - d) • Measure.dirac x ≤ law d x y ⊓ law d x z :=
        le_inf (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl)
      simpa using h univ
  rw [tv, measureReal_def, hm, ENNReal.toReal_ofReal hr, sub_sub_cancel]

private lemma lawMeets {d a : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ 1 - d)
    (x y : X) (f : X → ℝ) (hy : f y = f x + a)
    {B : Set (Penalty × ℝ)} (ha : feasible d a B) : meets (law d x y) f B := by
  intro φ c hc
  refine ⟨lawInt _ _ _ _, le_trans (le_of_eq ?_) (ha φ c hc)⟩
  have hx' : centered (law d x y) f x = -(d * a) := by
    rw [centered, lawMean hd hr, hy]
    ring
  have hy' : centered (law d x y) f y = (1 - d) * a := by
    rw [centered, lawMean hd hr, hy]
    ring
  rw [lawMean hd hr, hx', hy', cost]

end Atoms

private lemma toFeasible {P : Measure X} {f : X → ℝ} {d a : ℝ} {B : Set (Penalty × ℝ)}
    (ha : Dominates P f d a) (hb : meets P f B) : feasible d a B := by
  intro φ c hc
  obtain ⟨hi, hle⟩ := hb φ c hc
  exact (ha φ.val φ.property hi).trans hle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 从一个严格上升的线段向外延长，再用介值定理取到任意更高的函数值。 -/
private lemma upperRay (f : E → ℝ) (hf : Continuous f) (hc : ConvexOn ℝ univ f)
    (hn : ∃ x y, f x < f y) : ∃ m : ℝ, ∀ t : ℝ, m ≤ t → ∃ z, f z = t := by
  obtain ⟨x, y, hxy⟩ := hn
  refine ⟨f y, ?_⟩
  intro t ht
  have hp := sub_pos.mpr (hxy.trans_le ht)
  let c := (f y - f x) / (t - f x)
  have hc₀ : 0 < c := div_pos (sub_pos.mpr hxy) hp
  have hc₁ : c ≤ 1 := (div_le_one hp).mpr (by linarith)
  let z := c⁻¹ • (y - (1 - c) • x)
  have he : (1 - c) • x + c • z = y := by
    dsimp [z]
    rw [smul_inv_smul₀ hc₀.ne', add_sub_cancel]
  have hj := hc.2 (mem_univ x) (mem_univ z) (sub_nonneg.mpr hc₁) hc₀.le
    (sub_add_cancel 1 c)
  rw [he, smul_eq_mul, smul_eq_mul] at hj
  have htz : t ≤ f z := by
    have hct : c * (t - f x) = f y - f x := div_mul_cancel₀ _ hp.ne'
    apply le_of_mul_le_mul_left _ hc₀
    linarith
  exact intermediate_value_univ y z hf ⟨ht, htz⟩

variable [MeasurableSpace E] [MeasurableSingletonClass E]

/-- 将标量优化中的每一对不同参数实现为给定函数上的两条概率测度。 -/
private lemma realize (f : E → ℝ) (hf : Continuous f) (hc : ConvexOn ℝ univ f)
    (hn : ∃ x y, f x < f y) {d : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ 1 - d)
    {B C : Set (Penalty × ℝ)} {a b : ℝ} (hne : a ≠ b)
    (ha : feasible d a B) (hb : feasible d b C) :
    ∃ P Q : Measure E, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      tv P Q = d ∧ Integrable f P ∧ Integrable f Q ∧ meets P f B ∧ meets Q f C ∧
      gap P Q f = d * |a - b| := by
  obtain ⟨m, hm⟩ := upperRay f hf hc hn
  obtain ⟨x, hx⟩ := hm (m + |a| + |b|) (by linarith [abs_nonneg a, abs_nonneg b])
  obtain ⟨y, hy⟩ := hm (f x + a) (by linarith [neg_le_abs a, abs_nonneg b])
  obtain ⟨z, hz⟩ := hm (f x + b) (by linarith [neg_le_abs b, abs_nonneg a])
  have hyz : y ≠ z := by
    intro he
    apply hne
    rw [he] at hy
    linarith
  refine ⟨law d x y, law d x z, lawProb hd hr _ _, lawProb hd hr _ _, lawTV hr _ _ _ hyz,
    lawInt _ _ _ _, lawInt _ _ _ _, lawMeets hd hr x y f hy ha, lawMeets hd hr x z f hz hb, ?_⟩
  have e : (∫ w, f w ∂law d x y) - (∫ w, f w ∂law d x z) = d * (a - b) := by
    rw [lawMean hd hr, lawMean hd hr, hy, hz]
    ring
  rw [gap, e, abs_mul, abs_of_nonneg hd]

end ExpectationGap

open ExpectationGap

theorem OMA.solution : type_of% @OMA.S_mo_452863_c2.main := by
  constructor
  · intro X _ P Q _ _ f hp hq
    obtain ⟨hd, hr, a, b, hg, ha, hb⟩ := reducePair P Q f hp hq _ rfl
    dsimp only
    rw [hg]
    constructor
    · exact transfer hd (mul_nonneg (by norm_num) hr)
        (absBound ha hp hd hr) (absBound hb hq hd hr)
    · intro hi hj
      rw [mul_add]
      exact transfer hd (Real.sqrt_nonneg _) (sdBound ha hi hd hr) (sdBound hb hj hd hr)
  · intro E _ _ _ _ f hf hc hn d hd hd₁
    have hr := sub_nonneg.mpr hd₁
    constructor
    · intro B C K hk
      constructor
      · intro h a b ha hb
        by_cases hab : a = b
        · simpa [hab] using hk
        obtain ⟨P, Q, hP, hQ, he, hp, hq, hB, hC, hg⟩ :=
          realize f hf.continuous hc hn hd hr hab ha hb
        rw [← hg]
        exact h P Q he hp hq hB hC
      · intro h P Q _ _ he hp hq hB hC
        obtain ⟨_, _, a, b, hg, ha, hb⟩ := reducePair P Q f hp hq d he
        rw [hg]
        exact h a b (toFeasible ha hB) (toFeasible hb hC)
    · intro hd' K
      let a := (|K| + 1) / d
      have ha : 0 < a := by unfold a; positivity
      have free (t : ℝ) : feasible d t ∅ := by simp [feasible]
      obtain ⟨P, Q, hP, hQ, he, hp, hq, _, _, hg⟩ :=
        realize f hf.continuous hc hn hd hr ha.ne' (free a) (free 0)
      refine ⟨P, Q, hP, hQ, he, hp, hq, ?_⟩
      rw [hg, sub_zero, abs_of_pos ha, show d * a = |K| + 1 from mul_div_cancel₀ _ hd'.ne']
      linarith [le_abs_self K]
