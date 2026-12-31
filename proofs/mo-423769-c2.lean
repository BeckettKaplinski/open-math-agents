import OMAStatements.S_mo_423769_c2

open scoped BigOperators ComplexConjugate ENNReal NNReal
open MeasureTheory Filter Topology

namespace OMA.P_mo_423769_c2

open OMA.S_mo_423769_c2

/-! ### Module 1: `L^p(𝕋)` duality `(L^p)* ≃L[ℂ] L^q` for `1 < p, q < ∞` -/

lemma measurePreserving_neg_circle :
    MeasurePreserving (fun t : AddCircle (1 : ℝ) => -t) circleMeasure circleMeasure :=
  Measure.measurePreserving_neg circleMeasure

lemma real_holder_pair {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    p.HolderConjugate q :=
  Real.holderConjugate_iff.mpr ⟨hp, by simpa [one_div] using hpq⟩

lemma lintegral_mul_enorm_le {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f g : AddCircle (1 : ℝ) → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) circleMeasure)
    (hg : MemLp g (ENNReal.ofReal q) circleMeasure) :
    (∫⁻ t, ‖f t‖ₑ * ‖g t‖ₑ ∂circleMeasure) ≤
      eLpNorm f (ENNReal.ofReal p) circleMeasure * eLpNorm g (ENNReal.ofReal q) circleMeasure := by
  have hreal := real_holder_pair hp hq hpq
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq circleMeasure hreal
    hf.aestronglyMeasurable.enorm hg.aestronglyMeasurable.enorm
  have heq_f : eLpNorm f (ENNReal.ofReal p) circleMeasure =
      (∫⁻ t, ‖f t‖ₑ ^ p ∂circleMeasure) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top]
    simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)]
  have heq_g : eLpNorm g (ENNReal.ofReal q) circleMeasure =
      (∫⁻ t, ‖g t‖ₑ ^ q ∂circleMeasure) ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top]
    simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ q)]
  rw [heq_f, heq_g]; exact h2

lemma integrable_mul_of_memLp {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f g : AddCircle (1 : ℝ) → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) circleMeasure)
    (hg : MemLp g (ENNReal.ofReal q) circleMeasure) :
    Integrable (fun t => f t * g t) circleMeasure := by
  refine ⟨hf.aestronglyMeasurable.mul hg.aestronglyMeasurable, ?_⟩
  change ∫⁻ t, ‖f t * g t‖ₑ ∂circleMeasure < ∞
  have heq : (∫⁻ t, ‖f t * g t‖ₑ ∂circleMeasure) = ∫⁻ t, ‖f t‖ₑ * ‖g t‖ₑ ∂circleMeasure :=
    lintegral_congr fun t => enorm_mul (f t) (g t)
  rw [heq]
  exact lt_of_le_of_lt (lintegral_mul_enorm_le hp hq hpq hf hg)
    (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top)

lemma norm_integral_mul_le {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f g : AddCircle (1 : ℝ) → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) circleMeasure)
    (hg : MemLp g (ENNReal.ofReal q) circleMeasure) :
    ‖∫ t, f t * g t ∂circleMeasure‖ ≤
      (eLpNorm f (ENNReal.ofReal p) circleMeasure).toReal *
        (eLpNorm g (ENNReal.ofReal q) circleMeasure).toReal := by
  have h1 : ‖∫ t, f t * g t ∂circleMeasure‖ ≤ ∫ t, ‖f t‖ * ‖g t‖ ∂circleMeasure := by
    refine le_trans (norm_integral_le_integral_norm _) ?_
    exact le_of_eq (integral_congr_ae (ae_of_all _ fun t => norm_mul _ _))
  have h3 := lintegral_mul_enorm_le hp hq hpq hf hg
  have hint_norm : Integrable (fun t => ‖f t‖ * ‖g t‖) circleMeasure := by
    simpa [norm_mul] using (integrable_mul_of_memLp hp hq hpq hf hg).norm
  have h4 : ∫ t, ‖f t‖ * ‖g t‖ ∂circleMeasure =
      (∫⁻ t, ‖f t‖ₑ * ‖g t‖ₑ ∂circleMeasure).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => by positivity) hint_norm.aestronglyMeasurable]
    congr 1; refine lintegral_congr fun t => ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  refine le_trans h1 ?_
  rw [h4, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) h3

lemma memLp_comp_neg {q : ℝ} {g : AddCircle (1 : ℝ) → ℂ}
    (hg : MemLp g (ENNReal.ofReal q) circleMeasure) :
    MemLp (fun t => g (-t)) (ENNReal.ofReal q) circleMeasure :=
  hg.comp_measurePreserving measurePreserving_neg_circle

lemma eLpNorm_comp_neg {q : ℝ} {g : AddCircle (1 : ℝ) → ℂ}
    (hg : AEStronglyMeasurable g circleMeasure) :
    eLpNorm (fun t => g (-t)) (ENNReal.ofReal q) circleMeasure =
      eLpNorm g (ENNReal.ofReal q) circleMeasure :=
  eLpNorm_comp_measurePreserving hg measurePreserving_neg_circle

/-- The Cauchy pairing `L^q →L[ℂ] (L^p)*` sending `g ↦ (f ↦ ∫ f(t) g(-t) dt)`. -/
noncomputable def cauchyPairLp (p q : ℝ) (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
    letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
    Lp ℂ (ENNReal.ofReal q) circleMeasure →L[ℂ]
      StrongDual ℂ (Lp ℂ (ENNReal.ofReal p) circleMeasure) :=
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
  LinearMap.mkContinuous₂
    { toFun := fun g =>
        { toFun := fun f =>
            ∫ t, (f : AddCircle (1 : ℝ) → ℂ) t * (g : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure
          map_add' := fun f1 f2 => by
            have h1 := integrable_mul_of_memLp hp hq hpq (Lp.memLp f1) (memLp_comp_neg (Lp.memLp g))
            have h2 := integrable_mul_of_memLp hp hq hpq (Lp.memLp f2) (memLp_comp_neg (Lp.memLp g))
            have hae : (fun t => ((f1 + f2 : Lp ℂ _ circleMeasure) : AddCircle (1 : ℝ) → ℂ) t *
                (g : AddCircle (1 : ℝ) → ℂ) (-t)) =ᵐ[circleMeasure]
                (fun t => (f1 : AddCircle (1 : ℝ) → ℂ) t * (g : AddCircle (1 : ℝ) → ℂ) (-t) +
                  (f2 : AddCircle (1 : ℝ) → ℂ) t * (g : AddCircle (1 : ℝ) → ℂ) (-t)) := by
              filter_upwards [Lp.coeFn_add f1 f2] with t ht
              rw [ht, Pi.add_apply, add_mul]
            rw [integral_congr_ae hae, integral_add h1 h2]
          map_smul' := fun c f => by
            have hae : (fun t => ((c • f : Lp ℂ _ circleMeasure) : AddCircle (1 : ℝ) → ℂ) t *
                (g : AddCircle (1 : ℝ) → ℂ) (-t)) =ᵐ[circleMeasure]
                (fun t => c * ((f : AddCircle (1 : ℝ) → ℂ) t * (g : AddCircle (1 : ℝ) → ℂ) (-t))) := by
              filter_upwards [Lp.coeFn_smul c f] with t ht
              rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]
            rw [integral_congr_ae hae, integral_const_mul]; rfl }
      map_add' := fun g1 g2 => by
        ext f
        have h1 := integrable_mul_of_memLp hp hq hpq (Lp.memLp f) (memLp_comp_neg (Lp.memLp g1))
        have h2 := integrable_mul_of_memLp hp hq hpq (Lp.memLp f) (memLp_comp_neg (Lp.memLp g2))
        have hneg : ((g1 + g2 : Lp ℂ _ circleMeasure) : AddCircle (1 : ℝ) → ℂ) ∘ Neg.neg =ᵐ[circleMeasure]
            ((g1 : AddCircle (1 : ℝ) → ℂ) + (g2 : AddCircle (1 : ℝ) → ℂ)) ∘ Neg.neg :=
          measurePreserving_neg_circle.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add g1 g2)
        have hae : (fun t => (f : AddCircle (1 : ℝ) → ℂ) t *
            ((g1 + g2 : Lp ℂ _ circleMeasure) : AddCircle (1 : ℝ) → ℂ) (-t)) =ᵐ[circleMeasure]
            (fun t => (f : AddCircle (1 : ℝ) → ℂ) t * (g1 : AddCircle (1 : ℝ) → ℂ) (-t) +
              (f : AddCircle (1 : ℝ) → ℂ) t * (g2 : AddCircle (1 : ℝ) → ℂ) (-t)) := by
          filter_upwards [hneg] with t ht
          dsimp only [Function.comp_apply, Pi.add_apply] at ht
          rw [ht, mul_add]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [integral_congr_ae hae, integral_add h1 h2]
      map_smul' := fun c g => by
        ext f
        have hneg : ((c • g : Lp ℂ _ circleMeasure) : AddCircle (1 : ℝ) → ℂ) ∘ Neg.neg =ᵐ[circleMeasure]
            (c • (g : AddCircle (1 : ℝ) → ℂ)) ∘ Neg.neg :=
          measurePreserving_neg_circle.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c g)
        have hae : (fun t => (f : AddCircle (1 : ℝ) → ℂ) t *
            ((c • g : Lp ℂ _ circleMeasure) : AddCircle (1 : ℝ) → ℂ) (-t)) =ᵐ[circleMeasure]
            (fun t => c * ((f : AddCircle (1 : ℝ) → ℂ) t * (g : AddCircle (1 : ℝ) → ℂ) (-t))) := by
          filter_upwards [hneg] with t ht
          dsimp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at ht
          rw [ht]; ring
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [integral_congr_ae hae, integral_const_mul] }
    1
    (fun g f => by
      have hb := norm_integral_mul_le hp hq hpq (Lp.memLp f) (memLp_comp_neg (Lp.memLp g))
      rw [eLpNorm_comp_neg (Lp.aestronglyMeasurable g)] at hb
      simpa [Lp.norm_def, one_mul, mul_comm] using hb)

lemma norm_cauchyPairLp_le {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
    letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
    ‖cauchyPairLp p q hp hq hpq‖ ≤ 1 := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
  exact LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- Surjectivity and norm bound of `cauchyPairLp`: Riesz representation for `(L^p(𝕋))*`. -/
lemma lp_dual_repr {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
    letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
    ∀ φ : StrongDual ℂ (Lp ℂ (ENNReal.ofReal p) circleMeasure),
      ∃ g : Lp ℂ (ENNReal.ofReal q) circleMeasure,
        ‖g‖ ≤ ‖φ‖ ∧ cauchyPairLp p q hp hq hpq g = φ := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
  classical
  intro φ
  set pE : ℝ≥0∞ := ENNReal.ofReal p
  set qE : ℝ≥0∞ := ENNReal.ofReal q
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hpE_ne_zero : pE ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hpE_ne_top : pE ≠ ∞ := ENNReal.ofReal_ne_top
  have hqE_ne_zero : qE ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hqE_ne_top : qE ≠ ∞ := ENNReal.ofReal_ne_top
  let ind (s : Set (AddCircle (1 : ℝ))) : Lp ℂ pE circleMeasure :=
    if hs : MeasurableSet s then
      indicatorConstLp pE hs (measure_ne_top circleMeasure s) (1 : ℂ)
    else 0
  have hind_norm : ∀ (s : Set (AddCircle (1 : ℝ))) (hs : MeasurableSet s),
      ‖ind s‖ = (circleMeasure s).toReal ^ (1 / p) := fun s hs => by
    simp only [ind, dif_pos hs]
    rw [norm_indicatorConstLp hpE_ne_zero hpE_ne_top]
    simp [pE, ENNReal.toReal_ofReal hp_pos.le, Measure.real]
  have hind_empty : ind ∅ = 0 := by
    simp only [ind, dif_pos MeasurableSet.empty]
    exact indicatorConstLp_empty
  have hind_union_fin : ∀ (f : ℕ → Set (AddCircle (1 : ℝ))) (hf : ∀ i, MeasurableSet (f i))
      (hd : Pairwise (Function.onFun Disjoint f)) (N : ℕ),
      ind (⋃ i ∈ Finset.range N, f i) = ∑ i ∈ Finset.range N, ind (f i) := by
    intro f hf hd N
    induction N with
    | zero => simp [hind_empty]
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hdisj : Disjoint (⋃ i ∈ Finset.range N, f i) (f N) :=
        Set.disjoint_iUnion_left.mpr fun i => Set.disjoint_iUnion_left.mpr fun hi =>
          hd (by have := Finset.mem_range.mp hi; omega)
      have hm1 : MeasurableSet (⋃ i ∈ Finset.range N, f i) :=
        Finset.measurableSet_biUnion _ (fun i _ => hf i)
      have hm2 : MeasurableSet (f N) := hf N
      have hset : (⋃ i ∈ Finset.range (N + 1), f i) = (⋃ i ∈ Finset.range N, f i) ∪ f N := by
        ext x; simp [Finset.mem_range, le_iff_lt_or_eq, or_comm]
      rw [hset]
      simp only [ind, dif_pos (hm1.union hm2), dif_pos hm1, dif_pos hm2]
      apply Lp.ext
      have hc12 : ((indicatorConstLp pE (hm1.union hm2) (measure_ne_top circleMeasure _) (1 : ℂ) :
          Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
          ((⋃ i ∈ Finset.range N, f i) ∪ f N).indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
      have hc1 : ((indicatorConstLp pE hm1 (measure_ne_top circleMeasure _) (1 : ℂ) :
          Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
          (⋃ i ∈ Finset.range N, f i).indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
      have hc2 : ((indicatorConstLp pE hm2 (measure_ne_top circleMeasure _) (1 : ℂ) :
          Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
          (f N).indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
      filter_upwards [hc12, hc1, hc2,
        Lp.coeFn_add (indicatorConstLp pE hm1 (measure_ne_top _ _) (1 : ℂ))
          (indicatorConstLp pE hm2 (measure_ne_top _ _) (1 : ℂ))] with x h12 h1 h2 ha
      rw [h12, ha, Pi.add_apply, h1, h2]
      by_cases hx1 : x ∈ ⋃ i ∈ Finset.range N, f i
      · have hnot : x ∉ f N := Set.disjoint_left.mp hdisj hx1
        rw [Set.indicator_of_mem (show x ∈ (⋃ i ∈ Finset.range N, f i) ∪ f N from Or.inl hx1),
          Set.indicator_of_mem hx1, Set.indicator_of_notMem hnot, add_zero]
      · by_cases hx2 : x ∈ f N
        · rw [Set.indicator_of_mem (show x ∈ (⋃ i ∈ Finset.range N, f i) ∪ f N from Or.inr hx2),
            Set.indicator_of_notMem hx1, Set.indicator_of_mem hx2, zero_add]
        · rw [Set.indicator_of_notMem (show x ∉ (⋃ i ∈ Finset.range N, f i) ∪ f N from fun h => h.elim hx1 hx2),
            Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2, add_zero]
  have hsum_norm_fin : ∀ (f : ℕ → Set (AddCircle (1 : ℝ))) (hf : ∀ i, MeasurableSet (f i))
      (hd : Pairwise (Function.onFun Disjoint f)) (F : Finset ℕ),
      ∑ i ∈ F, ‖φ (ind (f i))‖ ≤ ‖φ‖ := by
    intro f hf hd F
    let c (i : ℕ) : ℂ := if φ (ind (f i)) = 0 then 0 else conj (φ (ind (f i))) / (‖φ (ind (f i))‖ : ℂ)
    have hc_norm : ∀ i, ‖c i‖ ≤ 1 := fun i => by
      dsimp only [c]; split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (norm_pos_iff.mpr h0), div_self (norm_ne_zero_iff.mpr h0)]
    have hc_mul : ∀ i, c i * φ (ind (f i)) = (‖φ (ind (f i))‖ : ℂ) := fun i => by
      dsimp only [c]; split_ifs with h0
      · simp [h0]
      · rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff (by exact_mod_cast norm_ne_zero_iff.mpr h0)]
        push_cast; ring
    have hsum_eq : (∑ i ∈ F, ‖φ (ind (f i))‖ : ℝ) = (φ (∑ i ∈ F, c i • ind (f i))).re := by
      have : φ (∑ i ∈ F, c i • ind (f i)) = ((∑ i ∈ F, ‖φ (ind (f i))‖ : ℝ) : ℂ) := by
        rw [map_sum]; push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, hc_mul]
      rw [this, Complex.ofReal_re]
    have hLp_le : ‖∑ i ∈ F, c i • ind (f i)‖ ≤ 1 := by
      have hae_bd : ∀ᵐ x ∂circleMeasure,
          ‖((∑ i ∈ F, c i • ind (f i) : Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ) x‖ ≤ 1 := by
        have hsum_ae : ((∑ i ∈ F, c i • ind (f i) : Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
            fun x => ∑ i ∈ F, c i * ((ind (f i) : AddCircle (1 : ℝ) → ℂ) x) := by
          clear hsum_eq hc_mul
          induction F using Finset.cons_induction with
          | empty =>
            filter_upwards [Lp.coeFn_zero ℂ pE circleMeasure] with x hx
            simpa using hx
          | cons a s ha ih =>
            filter_upwards [Lp.coeFn_add (c a • ind (f a)) (∑ i ∈ s, c i • ind (f i)),
              Lp.coeFn_smul (c a) (ind (f a)), ih] with x hadd hsm hih
            simp only [Finset.sum_cons, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hih]
        have hind_ae : ∀ᵐ x ∂circleMeasure, ∀ i ∈ (F : Set ℕ),
            (ind (f i) : AddCircle (1 : ℝ) → ℂ) x = (f i).indicator (fun _ => (1 : ℂ)) x := by
          rw [ae_ball_iff F.countable_toSet]
          intro i _
          simp only [ind, dif_pos (hf i)]
          exact indicatorConstLp_coeFn
        filter_upwards [hsum_ae, hind_ae] with x hxs hxi
        rw [hxs]
        by_cases hx : ∃ i ∈ F, x ∈ f i
        · obtain ⟨i0, hi0, hxi0⟩ := hx
          rw [Finset.sum_eq_single i0]
          · rw [hxi i0 hi0, Set.indicator_of_mem hxi0, mul_one]; exact hc_norm i0
          · intro j hj hji
            have hxj : x ∉ f j := Set.disjoint_left.mp (hd hji.symm) hxi0
            rw [hxi j hj, Set.indicator_of_notMem hxj, mul_zero]
          · intro h; exact (h hi0).elim
        · push_neg at hx
          have : ∑ i ∈ F, c i * (ind (f i) : AddCircle (1 : ℝ) → ℂ) x = 0 :=
            Finset.sum_eq_zero fun i hi => by
              rw [hxi i hi, Set.indicator_of_notMem (hx i hi), mul_zero]
          simp [this]
      rw [Lp.norm_def]
      have hle : eLpNorm ((∑ i ∈ F, c i • ind (f i) : Lp ℂ pE circleMeasure) :
          AddCircle (1 : ℝ) → ℂ) pE circleMeasure ≤ 1 := by
        calc eLpNorm _ pE circleMeasure
            ≤ eLpNorm (fun _ : AddCircle (1 : ℝ) => (1 : ℝ)) pE circleMeasure :=
              eLpNorm_mono_ae (by filter_upwards [hae_bd] with x hx; simpa using hx)
          _ = 1 := by
              have hne : circleMeasure ≠ 0 := by
                intro h; have := congrArg (fun m : Measure _ => m Set.univ) h; simp at this
              rw [eLpNorm_const (1 : ℝ) hpE_ne_zero hne]
              simp
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
    calc ∑ i ∈ F, ‖φ (ind (f i))‖
        = (φ (∑ i ∈ F, c i • ind (f i))).re := hsum_eq
      _ ≤ ‖φ (∑ i ∈ F, c i • ind (f i))‖ := Complex.re_le_norm _
      _ ≤ ‖φ‖ * ‖∑ i ∈ F, c i • ind (f i)‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hLp_le (norm_nonneg _)
      _ = ‖φ‖ := mul_one _
  -- Define the complex measure ν(s) = φ(1_s)
  let ν : ComplexMeasure (AddCircle (1 : ℝ)) :=
    { measureOf' := fun s => φ (ind s)
      empty' := by rw [hind_empty, map_zero]
      not_measurable' := fun s hs => by simp [ind, dif_neg hs]
      m_iUnion' := fun f hf hd => by
        have hU : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
        have htend_ind : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, ind (f i))
            atTop (𝓝 (ind (⋃ i, f i))) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          have hnorm_eq : ∀ N : ℕ, ‖(∑ i ∈ Finset.range N, ind (f i)) - ind (⋃ i, f i)‖ =
              (circleMeasure ((⋃ i, f i) \ ⋃ i ∈ Finset.range N, f i)).toReal ^ (1 / p) := by
            intro N
            rw [← hind_union_fin f hf hd N, norm_sub_rev]
            have hmN : MeasurableSet (⋃ i ∈ Finset.range N, f i) :=
              Finset.measurableSet_biUnion _ (fun i _ => hf i)
            have hsub_eq : ind (⋃ i, f i) - ind (⋃ i ∈ Finset.range N, f i) =
                ind ((⋃ i, f i) \ ⋃ i ∈ Finset.range N, f i) := by
              simp only [ind, dif_pos hU, dif_pos hmN, dif_pos (hU.diff hmN)]
              apply Lp.ext
              have hc1 : ((indicatorConstLp pE (hU.diff hmN) (measure_ne_top circleMeasure _) (1 : ℂ) :
                  Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
                  ((⋃ i, f i) \ ⋃ i ∈ Finset.range N, f i).indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
              have hc2 : ((indicatorConstLp pE hU (measure_ne_top circleMeasure _) (1 : ℂ) :
                  Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
                  (⋃ i, f i).indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
              have hc3 : ((indicatorConstLp pE hmN (measure_ne_top circleMeasure _) (1 : ℂ) :
                  Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
                  (⋃ i ∈ Finset.range N, f i).indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
              filter_upwards [hc1, hc2, hc3,
                Lp.coeFn_sub (indicatorConstLp pE hU (measure_ne_top _ _) (1 : ℂ))
                  (indicatorConstLp pE hmN (measure_ne_top _ _) (1 : ℂ))] with x h1 h2 h3 hs
              rw [h1, hs, Pi.sub_apply, h2, h3]
              by_cases hxN : x ∈ ⋃ i ∈ Finset.range N, f i
              · have hxU : x ∈ ⋃ i, f i := by
                  rcases Set.mem_iUnion₂.mp hxN with ⟨i, _, hi⟩
                  exact Set.mem_iUnion.mpr ⟨i, hi⟩
                rw [Set.indicator_of_mem hxU, Set.indicator_of_mem hxN,
                  Set.indicator_of_notMem (fun h => h.2 hxN), sub_self]
              · by_cases hxU : x ∈ ⋃ i, f i
                · rw [Set.indicator_of_mem hxU, Set.indicator_of_notMem hxN,
                    Set.indicator_of_mem (show x ∈ (⋃ i, f i) \ ⋃ i ∈ Finset.range N, f i from ⟨hxU, hxN⟩), sub_zero]
                · rw [Set.indicator_of_notMem hxU, Set.indicator_of_notMem hxN,
                    Set.indicator_of_notMem (fun h => hxU h.1), sub_self]
            rw [hsub_eq, hind_norm _ (hU.diff hmN)]
          simp_rw [hnorm_eq]
          have htail : Tendsto (fun N : ℕ => circleMeasure ((⋃ i, f i) \ ⋃ i ∈ Finset.range N, f i))
              atTop (𝓝 0) := by
            have hanti : Antitone (fun N : ℕ => (⋃ i, f i) \ ⋃ i ∈ Finset.range N, f i) := by
              intro m n hmn x hx
              refine ⟨hx.1, fun hxn => hx.2 ?_⟩
              rcases Set.mem_iUnion₂.mp hxn with ⟨i, hi, hxi⟩
              exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), hxi⟩
            have hinter : (⋂ N : ℕ, (⋃ i, f i) \ ⋃ i ∈ Finset.range N, f i) = ∅ := by
              ext x; simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range,
                Set.mem_empty_iff_false, iff_false]
              intro h
              obtain ⟨i, hi⟩ := (h 0).1
              exact (h (i + 1)).2 ⟨i, Nat.lt_succ_self i, hi⟩
            have hmeas := tendsto_measure_iInter_atTop
              (fun N => (hU.diff (Finset.measurableSet_biUnion _ (fun i _ => hf i))).nullMeasurableSet)
              hanti ⟨0, measure_ne_top circleMeasure _⟩
            rwa [hinter, measure_empty] at hmeas
          have htoReal : Tendsto (fun N : ℕ => (circleMeasure ((⋃ i, f i) \ ⋃ i ∈ Finset.range N, f i)).toReal)
              atTop (𝓝 0) := by
            have := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htail
            exact this
          have hrpow : Tendsto (fun N : ℕ => ((circleMeasure ((⋃ i, f i) \ ⋃ i ∈ Finset.range N, f i)).toReal) ^ (1 / p))
              atTop (𝓝 ((0 : ℝ) ^ (1 / p))) :=
            (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).continuousAt.tendsto.comp htoReal
          rwa [Real.zero_rpow (by positivity : (1 / p : ℝ) ≠ 0)] at hrpow
        have hcomp : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, φ (ind (f i)))
            atTop (𝓝 (φ (ind (⋃ i, f i)))) := by
          have := (φ.continuous.tendsto _).comp htend_ind
          simpa only [Function.comp_def, map_sum] using this
        have hsumm : Summable (fun i => φ (ind (f i))) :=
          Summable.of_norm (summable_of_sum_le (fun _ => norm_nonneg _) (hsum_norm_fin f hf hd))
        have htend_tsum := hsumm.hasSum.tendsto_sum_nat
        have hEq : (∑' i, φ (ind (f i))) = φ (ind (⋃ i, f i)) := tendsto_nhds_unique htend_tsum hcomp
        rw [← hEq]; exact hsumm.hasSum }
  -- ν ≪ᵥ circleMeasure
  have hAC : ν ≪ᵥ circleMeasure.toENNRealVectorMeasure := by
    intro s hs
    by_cases hm : MeasurableSet s
    · change φ (ind s) = 0
      have h0 : ind s = 0 := by
        rw [← norm_eq_zero, hind_norm s hm, show circleMeasure s = 0 by rwa [Measure.toENNRealVectorMeasure_apply_measurable hm] at hs]
        rw [ENNReal.toReal_zero, Real.zero_rpow (by positivity : (1 / p : ℝ) ≠ 0)]
      rw [h0, map_zero]
    · exact ν.not_measurable' hm
  -- Apply ComplexMeasure.rnDeriv
  let h : AddCircle (1 : ℝ) → ℂ := ν.rnDeriv circleMeasure
  have hh_int : Integrable h circleMeasure := ν.integrable_rnDeriv circleMeasure
  have hh_meas : Measurable h := by
    have hre : Measurable (fun x => ν.re.rnDeriv circleMeasure x) := SignedMeasure.measurable_rnDeriv _ _
    have him : Measurable (fun x => ν.im.rnDeriv circleMeasure x) := SignedMeasure.measurable_rnDeriv _ _
    have heq : h = fun x => ((ν.re.rnDeriv circleMeasure x : ℝ) : ℂ) +
        ((ν.im.rnDeriv circleMeasure x : ℝ) : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp [h, ComplexMeasure.rnDeriv]
    rw [heq]
    exact (Complex.continuous_ofReal.measurable.comp hre).add
      ((Complex.continuous_ofReal.measurable.comp him).mul measurable_const)
  have hmeas_sing_zero : ∀ (μ1 : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure μ1],
      μ1 ≪ circleMeasure → μ1.singularPart circleMeasure = 0 := by
    intro μ1 _ hμ1
    obtain ⟨A, hAm, hA1, hA2⟩ := μ1.mutuallySingular_singularPart circleMeasure
    ext s hs
    have hsplit : s = (s ∩ A) ∪ (s ∩ Aᶜ) := by
      ext x; by_cases hx : x ∈ A <;> simp [hx]
    have hdisj : Disjoint (s ∩ A) (s ∩ Aᶜ) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    rw [hsplit, measure_union hdisj (hs.inter hAm.compl)]
    have h1 : μ1.singularPart circleMeasure (s ∩ A) = 0 :=
      measure_mono_null Set.inter_subset_right hA1
    have h2 : μ1.singularPart circleMeasure (s ∩ Aᶜ) = 0 :=
      le_antisymm (le_trans (Measure.singularPart_le _ _ _) (hμ1 (measure_mono_null Set.inter_subset_right hA2)).le) (by simp)
    simp [h1, h2]
  have hsing_part_zero : ∀ (sm : SignedMeasure (AddCircle (1 : ℝ))),
      sm ≪ᵥ circleMeasure.toENNRealVectorMeasure → sm.singularPart circleMeasure = 0 := by
    intro sm hsm_ac
    obtain ⟨P, hPm, hPpos, hPneg, hpos_eq, hneg_eq⟩ := sm.toJordanDecomposition_spec
    have hpos_ac : sm.toJordanDecomposition.posPart ≪ circleMeasure :=
      Measure.AbsolutelyContinuous.mk fun s hm hs => by
        rw [hpos_eq, sm.toMeasureOfZeroLE_apply hPpos hPm hm]
        have hz : circleMeasure.toENNRealVectorMeasure (P ∩ s) = 0 := by
          rw [Measure.toENNRealVectorMeasure_apply_measurable (hPm.inter hm)]
          exact measure_mono_null Set.inter_subset_right hs
        simp [hsm_ac hz]
    have hneg_ac : sm.toJordanDecomposition.negPart ≪ circleMeasure :=
      Measure.AbsolutelyContinuous.mk fun s hm hs => by
        rw [hneg_eq, sm.toMeasureOfLEZero_apply hPneg hPm.compl hm]
        have hz : circleMeasure.toENNRealVectorMeasure (Pᶜ ∩ s) = 0 := by
          rw [Measure.toENNRealVectorMeasure_apply_measurable (hPm.compl.inter hm)]
          exact measure_mono_null Set.inter_subset_right hs
        simp [hsm_ac hz]
    ext s hs
    change (sm.toJordanDecomposition.posPart.singularPart circleMeasure).toSignedMeasure s -
      (sm.toJordanDecomposition.negPart.singularPart circleMeasure).toSignedMeasure s = 0
    rw [Measure.toSignedMeasure_apply_measurable hs, Measure.toSignedMeasure_apply_measurable hs,
      hmeas_sing_zero _ hpos_ac, hmeas_sing_zero _ hneg_ac]
    simp
  have hre_ac : ν.re ≪ᵥ circleMeasure.toENNRealVectorMeasure := fun s hs => by
    change (ν s).re = 0; rw [hAC hs]; simp
  have him_ac : ν.im ≪ᵥ circleMeasure.toENNRealVectorMeasure := fun s hs => by
    change (ν s).im = 0; rw [hAC hs]; simp
  have hsing_zero : ν.singularPart circleMeasure = 0 := by
    ext s hs
    change ((ν.re.singularPart circleMeasure).toComplexMeasure (ν.im.singularPart circleMeasure)) s = 0
    rw [hsing_part_zero ν.re hre_ac, hsing_part_zero ν.im him_ac,
      SignedMeasure.toComplexMeasure_apply]
    exact Complex.ext rfl rfl
  haveI : ν.HaveLebesgueDecomposition circleMeasure := ⟨inferInstance, inferInstance⟩
  have hν_eq : ∀ s : Set (AddCircle (1 : ℝ)), MeasurableSet s →
      φ (ind s) = ∫ t in s, h t ∂circleMeasure := fun s hs => by
    have hdecomp : ν.singularPart circleMeasure + circleMeasure.withDensityᵥ h = ν :=
      ν.singularPart_add_withDensity_rnDeriv_eq
    rw [hsing_zero, zero_add] at hdecomp
    have := congrArg (fun m : ComplexMeasure _ => m s) hdecomp
    change (circleMeasure.withDensityᵥ h) s = ν s at this
    rw [withDensityᵥ_apply hh_int hs] at this
    exact this.symm
  -- Show φ(f) = ∫ f * h for every bounded measurable f (using simple functions!)
  have hphi_bdd : ∀ (f : AddCircle (1 : ℝ) → ℂ), AEStronglyMeasurable f circleMeasure →
      (∃ M : ℝ, ∀ᵐ t ∂circleMeasure, ‖f t‖ ≤ M) →
      ∀ (hf_lp : MemLp f pE circleMeasure),
        φ (hf_lp.toLp f) = ∫ t, f t * h t ∂circleMeasure := by
    intro f hfm ⟨M, hM⟩ hf_lp
    -- First prove for SimpleFunc
    have hsf : ∀ s : SimpleFunc (AddCircle (1 : ℝ)) ℂ,
        φ ((SimpleFunc.memLp_of_isFiniteMeasure s pE circleMeasure).toLp s) =
          ∫ t, s t * h t ∂circleMeasure := by
      intro s
      refine SimpleFunc.induction ?_ ?_ s
      · intro c A hA
        have hLp : (SimpleFunc.memLp_of_isFiniteMeasure (SimpleFunc.piecewise A hA (SimpleFunc.const _ c) (SimpleFunc.const _ (0 : ℂ))) pE circleMeasure).toLp _ =
            c • ind A := by
          apply Lp.ext
          simp only [ind, dif_pos hA]
          have hci : ((indicatorConstLp pE hA (measure_ne_top circleMeasure _) (1 : ℂ) :
              Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
              A.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
          filter_upwards [MemLp.coeFn_toLp (SimpleFunc.memLp_of_isFiniteMeasure (SimpleFunc.piecewise A hA (SimpleFunc.const _ c) (SimpleFunc.const _ (0 : ℂ))) pE circleMeasure),
            Lp.coeFn_smul c (indicatorConstLp pE hA (measure_ne_top circleMeasure _) (1 : ℂ)),
            hci] with t ht1 ht2 ht3
          rw [ht1, ht2, Pi.smul_apply, smul_eq_mul, ht3]
          by_cases hta : t ∈ A <;> simp [hta]
        have h1 : φ (c • ind A) = c * ∫ t in A, h t ∂circleMeasure := by
          rw [map_smul, smul_eq_mul, hν_eq A hA]
        have h2 : (∫ t, (SimpleFunc.piecewise A hA (SimpleFunc.const _ c) (SimpleFunc.const _ (0 : ℂ))) t * h t ∂circleMeasure) =
            c * ∫ t in A, h t ∂circleMeasure := by
          rw [← integral_indicator hA, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun t => by by_cases ht : t ∈ A <;> simp [ht])
        change φ ((SimpleFunc.memLp_of_isFiniteMeasure (SimpleFunc.piecewise A hA (SimpleFunc.const _ c) (SimpleFunc.const _ (0 : ℂ))) pE circleMeasure).toLp _) = _
        rw [hLp, h1, ← h2]
      · intro s1 s2 hdisj ih1 ih2
        have hLp : (SimpleFunc.memLp_of_isFiniteMeasure (s1 + s2) pE circleMeasure).toLp _ =
            (SimpleFunc.memLp_of_isFiniteMeasure s1 pE circleMeasure).toLp s1 +
            (SimpleFunc.memLp_of_isFiniteMeasure s2 pE circleMeasure).toLp s2 := by
          apply Lp.ext
          filter_upwards [MemLp.coeFn_toLp (SimpleFunc.memLp_of_isFiniteMeasure (s1 + s2) pE circleMeasure),
            Lp.coeFn_add ((SimpleFunc.memLp_of_isFiniteMeasure s1 pE circleMeasure).toLp s1)
              ((SimpleFunc.memLp_of_isFiniteMeasure s2 pE circleMeasure).toLp s2),
            MemLp.coeFn_toLp (SimpleFunc.memLp_of_isFiniteMeasure s1 pE circleMeasure),
            MemLp.coeFn_toLp (SimpleFunc.memLp_of_isFiniteMeasure s2 pE circleMeasure)]
            with t h12 ha h1 h2
          exact h12.trans (by rw [SimpleFunc.add_apply, ← h1, ← h2, ← Pi.add_apply, ← ha])
        have hi1 : Integrable (fun t => s1 t * h t) circleMeasure := by
          let C1 : ℝ := s1.range.sup' ⟨s1 0, s1.mem_range_self 0⟩ (fun c => ‖c‖)
          refine (hh_int.norm.const_mul C1).mono'
            (s1.aestronglyMeasurable.mul hh_int.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (Finset.le_sup' (fun c : ℂ => ‖c‖) (s1.mem_range_self t)) (norm_nonneg _)
        have hi2 : Integrable (fun t => s2 t * h t) circleMeasure := by
          let C2 : ℝ := s2.range.sup' ⟨s2 0, s2.mem_range_self 0⟩ (fun c => ‖c‖)
          refine (hh_int.norm.const_mul C2).mono'
            (s2.aestronglyMeasurable.mul hh_int.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (Finset.le_sup' (fun c : ℂ => ‖c‖) (s2.mem_range_self t)) (norm_nonneg _)
        rw [hLp, map_add, ih1, ih2, ← integral_add hi1 hi2]
        exact integral_congr_ae (ae_of_all _ fun t => by simp [add_mul])
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) hM.exists.choose_spec
    let f' (t : AddCircle (1 : ℝ)) : ℂ := if ‖hfm.mk f t‖ ≤ M then hfm.mk f t else 0
    have hf'_meas : Measurable f' :=
      Measurable.ite (measurableSet_le hfm.measurable_mk.norm measurable_const) hfm.measurable_mk measurable_const
    have hf'_bdd : ∀ t, ‖f' t‖ ≤ M := fun t => by
      dsimp only [f']; split_ifs with h1
      · exact h1
      · simpa using hM0
    have hf'_ae : f' =ᵐ[circleMeasure] f := by
      filter_upwards [hfm.ae_eq_mk, hM] with t ht hMt
      dsimp only [f']
      rw [← ht]
      simp [hMt]
    let s : ℕ → SimpleFunc (AddCircle (1 : ℝ)) ℂ :=
      SimpleFunc.approxOn f' hf'_meas Set.univ 0 (Set.mem_univ 0)
    have hs_tend : ∀ t, Tendsto (fun n => s n t) atTop (𝓝 (f' t)) := fun t =>
      SimpleFunc.tendsto_approxOn hf'_meas (Set.mem_univ 0) (by simp)
    have hs_bdd : ∀ n t, ‖s n t‖ ≤ 2 * M := fun n t => by
      have h1 := SimpleFunc.norm_approxOn_zero_le hf'_meas (Set.mem_univ 0) t n
      linarith [hf'_bdd t]
    have hs_lp_tend : Tendsto (fun n => (SimpleFunc.memLp_of_isFiniteMeasure (s n) pE circleMeasure).toLp (s n))
        atTop (𝓝 (hf_lp.toLp f)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hpow : Tendsto (fun n => ∫ t, ‖s n t - f' t‖ ^ p ∂circleMeasure) atTop (𝓝 0) := by
        have := tendsto_integral_of_dominated_convergence (fun _ => (3 * M) ^ p)
          (fun n => (Real.continuous_rpow_const hp_pos.le).comp_aestronglyMeasurable
            ((s n).aestronglyMeasurable.sub hf'_meas.aestronglyMeasurable).norm)
          (integrable_const (μ := circleMeasure) ((3 * M) ^ p))
          (fun n => ae_of_all _ fun t => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
            refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
            calc ‖s n t - f' t‖ ≤ ‖s n t‖ + ‖f' t‖ := norm_sub_le _ _
              _ ≤ 2 * M + M := add_le_add (hs_bdd n t) (hf'_bdd t)
              _ = 3 * M := by ring)
          (ae_of_all _ fun t => by
            have := ((hs_tend t).sub_const (f' t)).norm
            have h0 : ‖f' t - f' t‖ = 0 := by simp
            rw [h0] at this
            have ht' : Tendsto (fun n => ‖s n t - f' t‖ ^ p) atTop (𝓝 ((0 : ℝ) ^ p)) :=
              (Real.continuous_rpow_const hp_pos.le).continuousAt.tendsto.comp this
            rwa [Real.zero_rpow hp_pos.ne'] at ht')
        simpa using this
      have hnorm_eq : ∀ n, ‖(SimpleFunc.memLp_of_isFiniteMeasure (s n) pE circleMeasure).toLp (s n) - hf_lp.toLp f‖ =
          (∫ t, ‖s n t - f' t‖ ^ p ∂circleMeasure) ^ (1 / p) := fun n => by
        rw [Lp.norm_def]
        have hae : ((((SimpleFunc.memLp_of_isFiniteMeasure (s n) pE circleMeasure).toLp (s n) - hf_lp.toLp f :
            Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ)) =ᵐ[circleMeasure]
            fun t => s n t - f' t := by
          filter_upwards [Lp.coeFn_sub ((SimpleFunc.memLp_of_isFiniteMeasure (s n) pE circleMeasure).toLp (s n)) (hf_lp.toLp f),
            MemLp.coeFn_toLp (SimpleFunc.memLp_of_isFiniteMeasure (s n) pE circleMeasure),
            MemLp.coeFn_toLp hf_lp, hf'_ae]
            with t hsub h1 h2 h3
          rw [hsub, Pi.sub_apply, h1, h2, h3]
        rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal hpE_ne_zero hpE_ne_top]
        simp only [pE, ENNReal.toReal_ofReal hp_pos.le, one_div]
        have hint : Integrable (fun t => ‖s n t - f' t‖ ^ p) circleMeasure :=
          (integrable_const ((3 * M) ^ p)).mono'
            ((Real.continuous_rpow_const hp_pos.le).comp_aestronglyMeasurable
              ((s n).aestronglyMeasurable.sub hf'_meas.aestronglyMeasurable).norm)
            (ae_of_all _ fun t => by
              rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
              refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
              calc ‖s n t - f' t‖ ≤ ‖s n t‖ + ‖f' t‖ := norm_sub_le _ _
                _ ≤ 2 * M + M := add_le_add (hs_bdd n t) (hf'_bdd t)
                _ = 3 * M := by ring)
        have hl : (∫⁻ t, ‖s n t - f' t‖ₑ ^ p ∂circleMeasure) =
            ENNReal.ofReal (∫ t, ‖s n t - f' t‖ ^ p ∂circleMeasure) := by
          rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) p)
            hint.aestronglyMeasurable, ENNReal.ofReal_toReal]
          · refine lintegral_congr fun t => ?_
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
          · exact ne_top_of_le_ne_top (by
              calc ∫⁻ _, ENNReal.ofReal ((3 * M) ^ p) ∂circleMeasure
                  = ENNReal.ofReal ((3 * M) ^ p) * circleMeasure Set.univ := by simp
                _ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
              (lintegral_mono fun t => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
                (by calc ‖s n t - f' t‖ ≤ ‖s n t‖ + ‖f' t‖ := norm_sub_le _ _
                      _ ≤ 2 * M + M := add_le_add (hs_bdd n t) (hf'_bdd t)
                      _ = 3 * M := by ring) hp_pos.le))
        rw [hl, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) p) (by positivity)]
        exact ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) p) _)
      simp_rw [hnorm_eq]
      have ht' : Tendsto (fun n => (∫ t, ‖s n t - f' t‖ ^ p ∂circleMeasure) ^ (1 / p))
          atTop (𝓝 ((0 : ℝ) ^ (1 / p))) :=
        (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).continuousAt.tendsto.comp hpow
      rwa [Real.zero_rpow (by positivity : (1 / p : ℝ) ≠ 0)] at ht'
    have hL : Tendsto (fun n => φ ((SimpleFunc.memLp_of_isFiniteMeasure (s n) pE circleMeasure).toLp (s n)))
        atTop (𝓝 (φ (hf_lp.toLp f))) := (φ.continuous.tendsto _).comp hs_lp_tend
    have hR : Tendsto (fun n => ∫ t, s n t * h t ∂circleMeasure)
        atTop (𝓝 (∫ t, f t * h t ∂circleMeasure)) := by
      have ht := tendsto_integral_of_dominated_convergence (fun t => 2 * M * ‖h t‖)
        (fun n => (s n).aestronglyMeasurable.mul hh_int.aestronglyMeasurable)
        (hh_int.norm.const_mul (2 * M))
        (fun n => ae_of_all _ fun t => by
          change ‖s n t * h t‖ ≤ _; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hs_bdd n t) (norm_nonneg _))
        (ae_of_all _ fun t => (hs_tend t).mul_const (h t))
      have heq : ∫ t, f' t * h t ∂circleMeasure = ∫ t, f t * h t ∂circleMeasure :=
        integral_congr_ae (by filter_upwards [hf'_ae] with t ht; rw [ht])
      rwa [heq] at ht
    have hEq : (fun n => φ ((SimpleFunc.memLp_of_isFiniteMeasure (s n) pE circleMeasure).toLp (s n))) =
        fun n => ∫ t, s n t * h t ∂circleMeasure := funext fun n => hsf (s n)
    rw [hEq] at hL
    exact tendsto_nhds_unique hL hR
  -- Show h ∈ MemLp qE with ‖h‖_q ≤ ‖φ‖ via truncation + MCT
  have hh_mem : MemLp h qE circleMeasure ∧ (eLpNorm h qE circleMeasure).toReal ≤ ‖φ‖ := by
    let I (N : ℕ) : ℝ := ∫ t in {t | ‖h t‖ ≤ (N : ℝ)}, ‖h t‖ ^ q ∂circleMeasure
    have hI_le : ∀ N : ℕ, I N ^ (1 / q) ≤ ‖φ‖ := fun N => by
      let A := {t : AddCircle (1 : ℝ) | ‖h t‖ ≤ (N : ℝ)}
      have hAm : MeasurableSet A := measurableSet_le hh_meas.norm measurable_const
      let u (t : AddCircle (1 : ℝ)) : ℂ :=
        if ‖h t‖ ≤ (N : ℝ) ∧ h t ≠ 0 then
          ((‖h t‖ ^ (q - 2) : ℝ) : ℂ) * conj (h t)
        else 0
      have hu_norm : ∀ t, ‖u t‖ = if ‖h t‖ ≤ (N : ℝ) then ‖h t‖ ^ (q - 1) else 0 := fun t => by
        dsimp only [u]; split_ifs with h1 h2
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            Complex.norm_conj, ← Real.rpow_add_one (norm_ne_zero_iff.mpr h1.2)]
          congr 1; ring
        · exfalso; exact h2 h1.1
        · have hz : h t = 0 := by tauto
          simp [hz, Real.zero_rpow (by linarith : q - 1 ≠ 0)]
        · simp
      have hu_bdd : ∀ t, ‖u t‖ ≤ (N : ℝ) ^ (q - 1) := fun t => by
        rw [hu_norm]; split_ifs with h1
        · exact Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith)
        · positivity
      have hu_meas : AEStronglyMeasurable u circleMeasure := by
        have h1m : Measurable (fun t => ((‖h t‖ ^ (q - 2) : ℝ) : ℂ) * conj (h t)) :=
          (Complex.continuous_ofReal.measurable.comp (hh_meas.norm.pow_const (q - 2))).mul
            (Complex.continuous_conj.measurable.comp hh_meas)
        have hSet : MeasurableSet {t : AddCircle (1 : ℝ) | ‖h t‖ ≤ (N : ℝ) ∧ h t ≠ 0} :=
          hAm.inter (measurableSet_eq_fun hh_meas measurable_const).compl
        have hEq : u = ({t | ‖h t‖ ≤ (N : ℝ) ∧ h t ≠ 0}).indicator (fun t => ((‖h t‖ ^ (q - 2) : ℝ) : ℂ) * conj (h t)) := by
          ext t; by_cases ht : ‖h t‖ ≤ (N : ℝ) ∧ h t ≠ 0 <;> simp [u, ht]
        rw [hEq]; exact (h1m.indicator hSet).aestronglyMeasurable
      have hu_lp : MemLp u pE circleMeasure :=
        MemLp.of_bound hu_meas ((N : ℝ) ^ (q - 1)) (ae_of_all _ hu_bdd)
      have hu_mul : ∀ t, u t * h t = ((if ‖h t‖ ≤ (N : ℝ) then ‖h t‖ ^ q else 0 : ℝ) : ℂ) := fun t => by
        dsimp only [u]; split_ifs with h1 h2
        · rw [mul_assoc, Complex.conj_mul']
          norm_cast
          rw [← Real.rpow_natCast ‖h t‖ 2, ← Real.rpow_add (norm_pos_iff.mpr h1.2)]
          congr 1; push_cast; ring
        · exfalso; exact h2 h1.1
        · have hz : h t = 0 := by tauto
          simp [hz, Real.zero_rpow hq_pos.ne']
        · simp
      have hphi_u : φ (hu_lp.toLp u) = (I N : ℂ) := by
        rw [hphi_bdd u hu_meas ⟨(N : ℝ) ^ (q - 1), ae_of_all _ hu_bdd⟩ hu_lp]
        simp_rw [hu_mul]
        rw [integral_complex_ofReal]
        congr 1
        dsimp only [I]
        rw [← integral_indicator hAm]
        exact integral_congr_ae (ae_of_all _ fun t => by by_cases ht : ‖h t‖ ≤ (N : ℝ) <;> simp [A, ht])
      have hu_norm_eq : ‖hu_lp.toLp u‖ = I N ^ (1 / p) := by
        rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _),
          eLpNorm_eq_lintegral_rpow_enorm_toReal hpE_ne_zero hpE_ne_top]
        simp only [pE, ENNReal.toReal_ofReal hp_pos.le, one_div]
        have hqp : (q - 1) * p = q := by
          have : 1 / p + 1 / q = 1 := hpq
          field_simp at this ⊢; linarith
        have hint_pow : (∫⁻ t, ‖u t‖ₑ ^ p ∂circleMeasure) = ENNReal.ofReal (I N) := by
          have hI_nonneg : 0 ≤ I N := setIntegral_nonneg hAm (fun t _ => Real.rpow_nonneg (norm_nonneg _) q)
          have hI_int : Integrable (fun t => if ‖h t‖ ≤ (N : ℝ) then ‖h t‖ ^ q else 0) circleMeasure := by
            refine (integrable_const ((N : ℝ) ^ q)).mono' ?_ (ae_of_all _ fun t => by
              split_ifs with h1
              · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
                exact Real.rpow_le_rpow (norm_nonneg _) h1 hq_pos.le
              · simp; positivity)
            have hEq : (fun t => if ‖h t‖ ≤ (N : ℝ) then ‖h t‖ ^ q else 0) = A.indicator (fun t => ‖h t‖ ^ q) := by
              ext t; by_cases ht : ‖h t‖ ≤ (N : ℝ) <;> simp [A, ht]
            rw [hEq]; exact ((hh_meas.norm.pow_const q).indicator hAm).aestronglyMeasurable
          rw [show I N = ∫ t, (if ‖h t‖ ≤ (N : ℝ) then ‖h t‖ ^ q else 0) ∂circleMeasure by
            dsimp only [I]; rw [← integral_indicator hAm]
            exact integral_congr_ae (ae_of_all _ fun t => by by_cases ht : ‖h t‖ ≤ (N : ℝ) <;> simp [A, ht])]
          rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => by split_ifs <;> positivity) hI_int.aestronglyMeasurable,
            ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by
              calc ∫⁻ t, ENNReal.ofReal ((N : ℝ) ^ q) ∂circleMeasure
                  = ENNReal.ofReal ((N : ℝ) ^ q) * circleMeasure Set.univ := by simp
                _ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
              (lintegral_mono fun t => ENNReal.ofReal_le_ofReal (by
                split_ifs with h1
                · exact Real.rpow_le_rpow (norm_nonneg _) h1 hq_pos.le
                · positivity)))]
          refine lintegral_congr fun t => ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, hu_norm]
          split_ifs
          · rw [← Real.rpow_mul (norm_nonneg _), hqp]
          · simp [Real.zero_rpow hp_pos.ne']
        rw [hint_pow, ENNReal.ofReal_rpow_of_nonneg
          (setIntegral_nonneg hAm (fun t _ => Real.rpow_nonneg (norm_nonneg _) q)) (by positivity)]
        exact ENNReal.toReal_ofReal (Real.rpow_nonneg
          (setIntegral_nonneg hAm (fun t _ => Real.rpow_nonneg (norm_nonneg _) q)) _)
      have hI_nn : 0 ≤ I N := setIntegral_nonneg hAm (fun t _ => Real.rpow_nonneg (norm_nonneg _) q)
      have hbound : I N ≤ ‖φ‖ * I N ^ (1 / p) := by
        calc I N = ‖(I N : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hI_nn]
          _ = ‖φ (hu_lp.toLp u)‖ := by rw [hphi_u]
          _ ≤ ‖φ‖ * ‖hu_lp.toLp u‖ := φ.le_opNorm _
          _ = ‖φ‖ * I N ^ (1 / p) := by rw [hu_norm_eq]
      by_cases h0 : I N = 0
      · rw [h0, Real.zero_rpow (by positivity)]; exact norm_nonneg _
      · have hpos : 0 < I N := lt_of_le_of_ne hI_nn (Ne.symm h0)
        have hmul : I N ^ (1 / q) * I N ^ (1 / p) = I N := by
          rw [← Real.rpow_add hpos, add_comm, hpq, Real.rpow_one]
        exact le_of_mul_le_mul_right (by linarith) (Real.rpow_pos_of_pos hpos (1 / p))
    have hlint_le : (∫⁻ t, ‖h t‖ₑ ^ q ∂circleMeasure) ≤ ENNReal.ofReal (‖φ‖ ^ q) := by
      let F (N : ℕ) (t : AddCircle (1 : ℝ)) : ℝ≥0∞ :=
        if ‖h t‖ ≤ (N : ℝ) then ‖h t‖ₑ ^ q else 0
      have hmono : Monotone F := fun m n hmn t => by
        dsimp only [F]; split_ifs with h1 h2
        · exact le_rfl
        · exfalso; exact h2 (le_trans h1 (by exact_mod_cast hmn))
        · simp
        · exact le_rfl
      have hsup : ∀ t, (⨆ N : ℕ, F N t) = ‖h t‖ₑ ^ q := fun t => by
        refine le_antisymm (iSup_le fun N => by dsimp only [F]; split_ifs <;> simp) ?_
        obtain ⟨N, hN⟩ := exists_nat_ge ‖h t‖
        exact le_iSup_of_le N (by simp [F, hN])
      have hF_meas : ∀ N, AEMeasurable (F N) circleMeasure := fun N => by
        have hAm : MeasurableSet {t : AddCircle (1 : ℝ) | ‖h t‖ ≤ (N : ℝ)} :=
          measurableSet_le hh_meas.norm measurable_const
        have hEq : F N = ({t | ‖h t‖ ≤ (N : ℝ)}).indicator (fun t => ‖h t‖ₑ ^ q) := by
          ext t; by_cases ht : ‖h t‖ ≤ (N : ℝ) <;> simp [F, ht]
        rw [hEq]
        exact (hh_int.aestronglyMeasurable.enorm.pow_const q).indicator hAm
      have hFN_le : ∀ N, (∫⁻ t, F N t ∂circleMeasure) ≤ ENNReal.ofReal (‖φ‖ ^ q) := fun N => by
        have hAm : MeasurableSet {t : AddCircle (1 : ℝ) | ‖h t‖ ≤ (N : ℝ)} :=
          measurableSet_le hh_meas.norm measurable_const
        have hI_nn : 0 ≤ I N := setIntegral_nonneg hAm (fun _ _ => Real.rpow_nonneg (norm_nonneg _) q)
        have hI_q : I N ≤ ‖φ‖ ^ q := by
          calc I N = (I N ^ (1 / q)) ^ q := by
                rw [← Real.rpow_mul hI_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
            _ ≤ ‖φ‖ ^ q := Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _) (hI_le N) hq_pos.le
        have hEq : (∫⁻ t, F N t ∂circleMeasure) = ENNReal.ofReal (I N) := by
          dsimp only [I]
          rw [← integral_indicator hAm,
            integral_eq_lintegral_of_nonneg_ae
              (ae_of_all _ fun t => by by_cases ht : ‖h t‖ ≤ (N : ℝ) <;> simp [ht]; positivity)
              ((hh_meas.norm.pow_const q).indicator hAm).aestronglyMeasurable,
            ENNReal.ofReal_toReal]
          · refine lintegral_congr fun t => ?_
            by_cases ht : ‖h t‖ ≤ (N : ℝ)
            · dsimp only [F]; rw [if_pos ht, Set.indicator_of_mem (show t ∈ {x | ‖h x‖ ≤ (N : ℝ)} from ht), ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
            · dsimp only [F]; rw [if_neg ht, Set.indicator_of_notMem (show t ∉ {x | ‖h x‖ ≤ (N : ℝ)} from ht)]; simp
          · exact ne_top_of_le_ne_top (by
              calc ∫⁻ _, ENNReal.ofReal ((N : ℝ) ^ q) ∂circleMeasure
                  = ENNReal.ofReal ((N : ℝ) ^ q) * circleMeasure Set.univ := by simp
                _ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
              (lintegral_mono fun t => by
                by_cases ht : ‖h t‖ ≤ (N : ℝ)
                · rw [Set.indicator_of_mem (show t ∈ {x | ‖h x‖ ≤ (N : ℝ)} from ht)]
                  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ht hq_pos.le)
                · rw [Set.indicator_of_notMem (show t ∉ {x | ‖h x‖ ≤ (N : ℝ)} from ht)]; simp)
        rw [hEq]; exact ENNReal.ofReal_le_ofReal hI_q
      calc ∫⁻ t, ‖h t‖ₑ ^ q ∂circleMeasure
          = ∫⁻ t, (⨆ N : ℕ, F N t) ∂circleMeasure := lintegral_congr (fun t => (hsup t).symm)
        _ = ⨆ N : ℕ, ∫⁻ t, F N t ∂circleMeasure := lintegral_iSup' hF_meas (ae_of_all _ fun t m n hmn => hmono hmn t)
        _ ≤ ENNReal.ofReal (‖φ‖ ^ q) := iSup_le hFN_le
    have hnorm_le : eLpNorm h qE circleMeasure ≤ ENNReal.ofReal ‖φ‖ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hqE_ne_zero hqE_ne_top]
      simp only [qE, ENNReal.toReal_ofReal hq_pos.le]
      calc (∫⁻ t, ‖h t‖ₑ ^ q ∂circleMeasure) ^ (1 / q)
          ≤ (ENNReal.ofReal (‖φ‖ ^ q)) ^ (1 / q) := ENNReal.rpow_le_rpow hlint_le (by positivity)
        _ = ENNReal.ofReal ((‖φ‖ ^ q) ^ (1 / q)) :=
            (ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q) (by positivity))
        _ = ENNReal.ofReal ‖φ‖ := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    refine ⟨⟨hh_int.aestronglyMeasurable, lt_of_le_of_lt hnorm_le ENNReal.ofReal_lt_top⟩, ?_⟩
    simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm_le
  -- Package g(t) = h(-t) in L^q
  let gFun : AddCircle (1 : ℝ) → ℂ := fun t => h (-t)
  have hg_mem : MemLp gFun qE circleMeasure := memLp_comp_neg hh_mem.1
  refine ⟨hg_mem.toLp gFun, ?_, ?_⟩
  · rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _), eLpNorm_comp_neg hh_int.aestronglyMeasurable]
    exact hh_mem.2
  · ext f
    have hpair_eq : ∀ u : Lp ℂ pE circleMeasure,
        cauchyPairLp p q hp hq hpq (hg_mem.toLp gFun) u =
          ∫ t, (u : AddCircle (1 : ℝ) → ℂ) t * h t ∂circleMeasure := fun u => by
      change ∫ t, (u : AddCircle (1 : ℝ) → ℂ) t *
        ((hg_mem.toLp gFun : Lp ℂ qE circleMeasure) : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure = _
      have hneg := measurePreserving_neg_circle.quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp hg_mem)
      refine integral_congr_ae ?_
      filter_upwards [hneg] with t ht
      dsimp only [Function.comp_apply, gFun] at ht
      rw [ht, neg_neg]
    rw [hpair_eq]
    -- Truncate f by ‖f t‖ ≤ N and pass to limit via DCT!
    let fN (N : ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
      if ‖(f : AddCircle (1 : ℝ) → ℂ) t‖ ≤ (N : ℝ) then (f : AddCircle (1 : ℝ) → ℂ) t else 0
    have hfN_meas : ∀ N, AEStronglyMeasurable (fN N) circleMeasure := fun N => by
      have hmk := (Lp.aestronglyMeasurable f)
      have hEq : fN N =ᵐ[circleMeasure] ({t | ‖hmk.mk f t‖ ≤ (N : ℝ)}).indicator (hmk.mk f) := by
        filter_upwards [hmk.ae_eq_mk] with t ht
        by_cases h1 : ‖hmk.mk f t‖ ≤ (N : ℝ) <;> simp [fN, ht, h1]
      exact (hmk.measurable_mk.indicator (measurableSet_le hmk.measurable_mk.norm measurable_const)).aestronglyMeasurable.congr hEq.symm
    have hfN_bdd : ∀ N, ∀ᵐ t ∂circleMeasure, ‖fN N t‖ ≤ (N : ℝ) := fun N =>
      ae_of_all _ fun t => by dsimp only [fN]; split_ifs with h1 <;> [exact h1; simp]
    have hfN_lp : ∀ N, MemLp (fN N) pE circleMeasure := fun N =>
      MemLp.of_bound (hfN_meas N) (N : ℝ) (hfN_bdd N)
    have hfN_tend_lp : Tendsto (fun N => (hfN_lp N).toLp (fN N)) atTop (𝓝 f) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hpow : Tendsto (fun N => ∫ t, ‖fN N t - (f : AddCircle (1 : ℝ) → ℂ) t‖ ^ p ∂circleMeasure)
          atTop (𝓝 0) := by
        have hf_int_p : Integrable (fun t => ‖(f : AddCircle (1 : ℝ) → ℂ) t‖ ^ p) circleMeasure :=
          (Lp.memLp f).integrable_norm_rpow hpE_ne_zero hpE_ne_top |> fun h => by
            simpa [pE, ENNReal.toReal_ofReal hp_pos.le] using h
        have := tendsto_integral_of_dominated_convergence (fun t => ‖(f : AddCircle (1 : ℝ) → ℂ) t‖ ^ p)
          (fun N => (Real.continuous_rpow_const hp_pos.le).comp_aestronglyMeasurable
            ((hfN_meas N).sub (Lp.aestronglyMeasurable f)).norm)
          hf_int_p
          (fun N => ae_of_all _ fun t => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
            by_cases h1 : ‖(f : AddCircle (1 : ℝ) → ℂ) t‖ ≤ (N : ℝ)
            · simp [fN, h1, Real.zero_rpow hp_pos.ne']; positivity
            · simp [fN, h1])
          (ae_of_all _ fun t => (tendsto_const_nhds (x := (0 : ℝ))).congr' (by
            obtain ⟨N0, hN0⟩ := exists_nat_ge ‖(f : AddCircle (1 : ℝ) → ℂ) t‖
            filter_upwards [eventually_ge_atTop N0] with N hN
            have : ‖(f : AddCircle (1 : ℝ) → ℂ) t‖ ≤ (N : ℝ) := le_trans hN0 (by exact_mod_cast hN)
            simp [fN, this, Real.zero_rpow hp_pos.ne']))
        simpa using this
      have hnorm_eq : ∀ N, ‖(hfN_lp N).toLp (fN N) - f‖ =
          (∫ t, ‖fN N t - (f : AddCircle (1 : ℝ) → ℂ) t‖ ^ p ∂circleMeasure) ^ (1 / p) := fun N => by
        rw [Lp.norm_def]
        have hae : ((((hfN_lp N).toLp (fN N) - f : Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ)) =ᵐ[circleMeasure]
            fun t => fN N t - (f : AddCircle (1 : ℝ) → ℂ) t := by
          filter_upwards [Lp.coeFn_sub ((hfN_lp N).toLp (fN N)) f, MemLp.coeFn_toLp (hfN_lp N)] with t hsub h1
          rw [hsub, Pi.sub_apply, h1]
        rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal hpE_ne_zero hpE_ne_top]
        simp only [pE, ENNReal.toReal_ofReal hp_pos.le, one_div]
        have hmem_sub : MemLp (fun t => fN N t - (f : AddCircle (1 : ℝ) → ℂ) t) pE circleMeasure :=
          (hfN_lp N).sub (Lp.memLp f)
        have hint : Integrable (fun t => ‖fN N t - (f : AddCircle (1 : ℝ) → ℂ) t‖ ^ p) circleMeasure := by
          simpa [pE, ENNReal.toReal_ofReal hp_pos.le] using
            hmem_sub.integrable_norm_rpow hpE_ne_zero hpE_ne_top
        have hl : (∫⁻ t, ‖fN N t - (f : AddCircle (1 : ℝ) → ℂ) t‖ₑ ^ p ∂circleMeasure) =
            ENNReal.ofReal (∫ t, ‖fN N t - (f : AddCircle (1 : ℝ) → ℂ) t‖ ^ p ∂circleMeasure) := by
          rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) p)
            hint.aestronglyMeasurable, ENNReal.ofReal_toReal]
          · refine lintegral_congr fun t => ?_
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
          · have hfin := hmem_sub.eLpNorm_ne_top
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpE_ne_zero hpE_ne_top] at hfin
            simp only [pE, ENNReal.toReal_ofReal hp_pos.le] at hfin
            intro htop
            apply hfin
            have : (∫⁻ t, ENNReal.ofReal (‖fN N t - (f : AddCircle (1 : ℝ) → ℂ) t‖ ^ p) ∂circleMeasure) =
                ∫⁻ t, ‖fN N t - (f : AddCircle (1 : ℝ) → ℂ) t‖ₑ ^ p ∂circleMeasure :=
              lintegral_congr fun t => by rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
            rw [← this, htop, ENNReal.top_rpow_of_pos (by positivity)]
        rw [hl, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) p) (by positivity)]
        exact ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) p) _)
      simp_rw [hnorm_eq]
      have ht' : Tendsto (fun N => (∫ t, ‖fN N t - (f : AddCircle (1 : ℝ) → ℂ) t‖ ^ p ∂circleMeasure) ^ (1 / p))
          atTop (𝓝 ((0 : ℝ) ^ (1 / p))) :=
        (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).continuousAt.tendsto.comp hpow
      rwa [Real.zero_rpow (by positivity : (1 / p : ℝ) ≠ 0)] at ht'
    have hL : Tendsto (fun N => φ ((hfN_lp N).toLp (fN N))) atTop (𝓝 (φ f)) :=
      (φ.continuous.tendsto f).comp hfN_tend_lp
    have hR : Tendsto (fun N => ∫ t, fN N t * h t ∂circleMeasure)
        atTop (𝓝 (∫ t, (f : AddCircle (1 : ℝ) → ℂ) t * h t ∂circleMeasure)) := by
      have hdom : Integrable (fun t => ‖(f : AddCircle (1 : ℝ) → ℂ) t * h t‖) circleMeasure :=
        (integrable_mul_of_memLp hp hq hpq (Lp.memLp f) hh_mem.1).norm
      exact tendsto_integral_of_dominated_convergence (fun t => ‖(f : AddCircle (1 : ℝ) → ℂ) t * h t‖)
        (fun N => (hfN_meas N).mul hh_int.aestronglyMeasurable)
        hdom
        (fun N => ae_of_all _ fun t => by
          dsimp only [fN]; split_ifs
          · exact le_rfl
          · simp; positivity)
        (ae_of_all _ fun t => tendsto_const_nhds.congr' (by
          obtain ⟨N0, hN0⟩ := exists_nat_ge ‖(f : AddCircle (1 : ℝ) → ℂ) t‖
          filter_upwards [eventually_ge_atTop N0] with N hN
          have : ‖(f : AddCircle (1 : ℝ) → ℂ) t‖ ≤ (N : ℝ) := le_trans hN0 (by exact_mod_cast hN)
          simp [fN, this]))
    have hEq : (fun N => φ ((hfN_lp N).toLp (fN N))) =
        fun N => ∫ t, fN N t * h t ∂circleMeasure :=
      funext fun N => hphi_bdd (fN N) (hfN_meas N) ⟨(N : ℝ), hfN_bdd N⟩ (hfN_lp N)
    rw [hEq] at hL
    exact tendsto_nhds_unique hR hL

end OMA.P_mo_423769_c2

namespace MRiesz423769

open MeasureTheory Real Filter Topology

noncomputable def sharpConst (p : ℝ) : ℝ :=
  1 / Real.cos (Real.pi / (2 * (p / (p - 1))))

def IsBoundedDiskHol (a : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ a (Metric.ball 0 1) ∧
    a 0 = 0 ∧
    ∃ M : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖a z‖ ≤ M

def HasRadialBoundary (a : ℂ → ℂ) (b : ℝ → ℂ) : Prop :=
  ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))),
    Tendsto (fun r : ℝ => a ((r : ℂ) * Complex.exp (Complex.I * t)))
      (𝓝[<] (1 : ℝ)) (𝓝 (b t))

noncomputable def circleLp (p : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..(2 * Real.pi), |f t| ^ p) ^ (1 / p)


/-! # Proof of mo-255268-c2

We prove the sharp constant `C_p = 1 / cos(π / (2p')) = 1 / sin(π / (2p))` for `p > 2` in the
Riesz inequality `‖a‖_p ≤ C_p ‖Re a‖_p` for bounded holomorphic functions on the open unit
disk with `a(0) = 0`:

1. **Upper bound.** We use the `π`-periodic `C¹`, piecewise-`C²` Essén–Verbitsky angular
   majorant `h(θ) = cot(π/(2p)) cos(p arcsin(cos θ))` for `|cos θ| ≤ sin(π/p)` and
   `-cot(π/(2p))` otherwise, which satisfies `1 - (C_p |cos θ|)^p ≤ h(θ)` and has
   nonpositive distributional operator `h'' + p² h ≤ 0`. Averaging `h` over `[θ - ε, θ + ε]`
   yields a `π`-periodic `C²` function `h_ε` satisfying `h_ε'' + p² h_ε ≤ 0` everywhere and
   converging uniformly to `h` as `ε → 0⁺`. Then `F_ε(z) = ‖z‖^p h_ε(arg z)` is `C²` on `ℂ`
   with `ΔF_ε ≤ 0` and `F_ε(0) = 0`, so `v = F_ε ∘ a` satisfies `Δv ≤ 0` on the unit disk.
   Differentiating `Φ(r) = ∫₀^{2π} v(r e^{it}) dt` in polar coordinates gives `Φ(r) ≤ Φ(0) = 0`
   for all `r ∈ (0, 1)`. Letting `ε → 0⁺` yields the radial inequality, and dominated
   convergence as `r → 1⁻` yields the boundary inequality for any a.e. radial limit `b`.
2. **Sharpness.** For `r ∈ (0, 1)`, the function `a_r(z) = i (((1 + rz)/(1 - rz))^{1/p} - 1)`
   is holomorphic on a neighborhood of the closed unit disk with `a_r(0) = 0`, satisfies
   `|Re a_r(e^{it})|^p ≤ sin(π/(2p))^p |(1 + r e^{it})/(1 - r e^{it})|`, and has
   `∫₀^{2π} |(1 + r e^{it})/(1 - r e^{it})| dt → +∞` as `r → 1⁻`, forcing `C ≥ C_p`.
3. **Parent `p = 4` conjunct.** Computed directly via `cos⁴ t = (3 + 4 cos 2t + cos 4t)/8`.
-/

namespace Mo255268Proof

open MeasureTheory Real Filter Topology
open scoped Real

/-! ### Part 1: Constants and trigonometric identities -/

private noncomputable def alpha (p : ℝ) : ℝ := π / (2 * p)

private noncomputable def cotAlpha (p : ℝ) : ℝ := cos (alpha p) / sin (alpha p)

private lemma alpha_pos {p : ℝ} (hp : 2 < p) : 0 < alpha p := by
  unfold alpha; positivity

private lemma alpha_lt_pi_div_four {p : ℝ} (hp : 2 < p) : alpha p < π / 4 := by
  unfold alpha
  have hpi : 0 < π := pi_pos
  have : 4 < 2 * p := by linarith
  exact div_lt_div_of_pos_left hpi (by positivity) this

private lemma sin_alpha_pos {p : ℝ} (hp : 2 < p) : 0 < sin (alpha p) :=
  sin_pos_of_pos_of_lt_pi (alpha_pos hp) (by linarith [alpha_lt_pi_div_four hp, pi_pos])

private lemma cos_alpha_pos {p : ℝ} (hp : 2 < p) : 0 < cos (alpha p) :=
  cos_pos_of_mem_Ioo ⟨by linarith [alpha_pos hp, pi_pos],
    by linarith [alpha_lt_pi_div_four hp, pi_pos]⟩

private lemma cotAlpha_pos {p : ℝ} (hp : 2 < p) : 0 < cotAlpha p :=
  div_pos (cos_alpha_pos hp) (sin_alpha_pos hp)

private lemma pi_div_p_pos {p : ℝ} (hp : 2 < p) : 0 < π / p := by positivity

private lemma pi_div_p_lt_pi_div_two {p : ℝ} (hp : 2 < p) : π / p < π / 2 :=
  div_lt_div_of_pos_left pi_pos (by positivity) hp

private lemma sin_pi_div_p_pos {p : ℝ} (hp : 2 < p) : 0 < sin (π / p) :=
  sin_pos_of_pos_of_lt_pi (pi_div_p_pos hp) (by linarith [pi_div_p_lt_pi_div_two hp, pi_pos])

private lemma sin_pi_div_p_lt_one {p : ℝ} (hp : 2 < p) : sin (π / p) < 1 := by
  have := sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [pi_div_p_pos hp, pi_pos] : -(π / 2) ≤ π / p)
    le_rfl (pi_div_p_lt_pi_div_two hp)
  simpa [sin_pi_div_two] using this

private lemma sharpConst_eq_inv_sin {p : ℝ} (hp : 2 < p) :
    sharpConst p = 1 / sin (alpha p) := by
  unfold sharpConst alpha
  have h1 : p - 1 ≠ 0 := by linarith
  have h2 : p ≠ 0 := by linarith
  have harg : π / (2 * (p / (p - 1))) = π / 2 - π / (2 * p) := by
    field_simp [h1, h2]
  rw [harg, cos_pi_div_two_sub]

lemma sharpConst_pos {p : ℝ} (hp : 2 < p) : 0 < sharpConst p := by
  rw [sharpConst_eq_inv_sin hp]
  exact div_pos one_pos (sin_alpha_pos hp)

/-! ### Part 2: The angular majorant `h` and its pointwise inequality -/

private noncomputable def h (p θ : ℝ) : ℝ :=
  if |cos θ| ≤ sin (π / p) then
    cotAlpha p * cos (p * arcsin (cos θ))
  else
    -cotAlpha p

private noncomputable def hpFn (p θ : ℝ) : ℝ :=
  if |cos θ| ≤ sin (π / p) then
    p * cotAlpha p * sin (p * arcsin (cos θ)) * (if 0 ≤ sin θ then 1 else -1)
  else
    0

private lemma h_periodic (p θ : ℝ) : h p (θ + π) = h p θ := by
  unfold h
  simp only [cos_add_pi, abs_neg, arcsin_neg, mul_neg, cos_neg]

private lemma hpFn_periodic {p : ℝ} (hp : 2 < p) (θ : ℝ) : hpFn p (θ + π) = hpFn p θ := by
  unfold hpFn
  simp only [cos_add_pi, sin_add_pi, abs_neg, arcsin_neg, mul_neg, sin_neg]
  by_cases h1 : |cos θ| ≤ sin (π / p)
  · simp only [if_pos h1]
    by_cases hs : 0 < sin θ
    · rw [if_neg (by linarith), if_pos hs.le]; ring
    · by_cases hs0 : sin θ = 0
      · have hcos1 : |cos θ| = 1 := by
          have := sin_sq_add_cos_sq θ
          rw [hs0] at this; nlinarith [sq_abs (cos θ), abs_nonneg (cos θ)]
        linarith [sin_pi_div_p_lt_one hp]
      · have hsn : sin θ < 0 := lt_of_le_of_ne (not_lt.mp hs) hs0
        rw [if_pos (by linarith), if_neg (not_le_of_gt hsn)]; ring
  · simp only [if_neg h1]

private lemma hpFn_bound {p : ℝ} (hp : 2 < p) (θ : ℝ) : |hpFn p θ| ≤ p * cotAlpha p := by
  unfold hpFn
  have hpc : 0 ≤ p * cotAlpha p := mul_nonneg (by linarith) (cotAlpha_pos hp).le
  split_ifs
  · rw [abs_mul, abs_mul, abs_of_nonneg hpc, abs_one, mul_one]
    exact mul_le_of_le_one_right hpc (abs_sin_le_one _)
  · rw [abs_mul, abs_mul, abs_of_nonneg hpc, abs_neg, abs_one, mul_one]
    exact mul_le_of_le_one_right hpc (abs_sin_le_one _)
  · rw [abs_zero]; exact hpc

private lemma h_bound {p : ℝ} (hp : 2 < p) (θ : ℝ) : |h p θ| ≤ cotAlpha p := by
  unfold h
  have hc : 0 ≤ cotAlpha p := (cotAlpha_pos hp).le
  split_ifs
  · rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc (abs_cos_le_one _)
  · simp [abs_of_nonneg hc]

private lemma sin_arcsin_abs_cos_eq {p : ℝ} (hp : 2 < p) (θ : ℝ) :
    h p θ = if arcsin |cos θ| ≤ π / p then cotAlpha p * cos (p * arcsin |cos θ|)
            else -cotAlpha p := by
  unfold h
  have hpi : π / p ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [pi_div_p_pos hp, pi_pos], (pi_div_p_lt_pi_div_two hp).le⟩
  have hiff : |cos θ| ≤ sin (π / p) ↔ arcsin |cos θ| ≤ π / p := by
    constructor
    · intro hle
      calc arcsin |cos θ| ≤ arcsin (sin (π / p)) := arcsin_le_arcsin hle
        _ = π / p := arcsin_sin hpi.1 hpi.2
    · intro hle
      have hc : |cos θ| ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [abs_nonneg (cos θ)], abs_cos_le_one θ⟩
      calc |cos θ| = sin (arcsin |cos θ|) := (sin_arcsin hc.1 hc.2).symm
        _ ≤ sin (π / p) := sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [arcsin_nonneg.mpr (abs_nonneg (cos θ)), pi_pos])
            (pi_div_p_lt_pi_div_two hp).le hle
  simp only [hiff]
  by_cases hc : 0 ≤ cos θ
  · rw [abs_of_nonneg hc]
  · push Not at hc
    rw [abs_of_neg hc, arcsin_neg, mul_neg, cos_neg]

private lemma x_mul_cot_strictAntiOn :
    StrictAntiOn (fun x : ℝ => x * (cos x / sin x)) (Set.Ioo 0 π) := by
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) π,
      HasDerivAt (fun x : ℝ => x * (cos x / sin x))
        ((sin x * cos x - x) / (sin x) ^ 2) x := by
    intro x hx
    have hsin : sin x ≠ 0 := (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
    have h1 : HasDerivAt (fun x : ℝ => cos x / sin x) (-1 / (sin x) ^ 2) x := by
      refine ((hasDerivAt_cos x).div (hasDerivAt_sin x) hsin).congr_deriv ?_
      have hsq : sin x ^ 2 + cos x ^ 2 = 1 := sin_sq_add_cos_sq x
      congr 1; nlinarith [hsq]
    refine ((hasDerivAt_id x).mul h1).congr_deriv ?_
    simp only [id_eq]
    field_simp [hsin]
    ring
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 π)
  · exact (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hd x hx).deriv]
    have hsin2 : 0 < (sin x) ^ 2 := sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hx.1 hx.2)
    have hnum : sin x * cos x - x < 0 := by
      have hlt : sin (2 * x) < 2 * x := sin_lt (by linarith [hx.1])
      rw [sin_two_mul] at hlt; linarith
    exact div_neg_of_neg_of_pos hnum hsin2

private lemma g_nonneg_on {p : ℝ} (hp : 2 < p) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ π / p) :
    0 ≤ cotAlpha p * cos (p * v) + (sin v / sin (alpha p)) ^ p - 1 := by
  set α := alpha p
  set g : ℝ → ℝ := fun u => cotAlpha p * cos (p * u) + (sin u / sin α) ^ p - 1
  have hα0 : 0 < α := alpha_pos hp
  have hα1 : α < π / p := by
    unfold α alpha; have := pi_pos; have hpos : 0 < p := by linarith
    rw [div_lt_div_iff₀ (by positivity) hpos]; nlinarith
  have hsinα : 0 < sin α := sin_alpha_pos hp
  have hcosα : 0 < cos α := cos_alpha_pos hp
  have hga : g α = 0 := by
    have hsinα' : sin (π / (2 * p)) ≠ 0 := by simpa [α, alpha] using hsinα.ne'
    simp only [g, α, alpha]
    have hpa : p * (π / (2 * p)) = π / 2 := by field_simp [show p ≠ 0 by linarith]
    rw [hpa, cos_pi_div_two, mul_zero, zero_add, div_self hsinα', one_rpow, sub_self]
  -- Derivative of g on (0, π / p)
  have hgd : ∀ u ∈ Set.Ioo 0 (π / p),
      HasDerivAt g
        ((p / sin α) * ((sin u / sin α) ^ (p - 1) * cos u - cos α * sin (p * u))) u := by
    intro u hu
    have hsu : 0 < sin u := sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, pi_div_p_lt_pi_div_two hp, pi_pos])
    have hd1 : HasDerivAt (fun u => cotAlpha p * cos (p * u))
        (cotAlpha p * (-sin (p * u) * p)) u := by
      have hlin : HasDerivAt (fun u : ℝ => p * u) p u := by
        simpa using (hasDerivAt_id u).const_mul p
      exact ((hasDerivAt_cos (p * u)).comp u hlin).const_mul _
    have hd2 : HasDerivAt (fun u => (sin u / sin α) ^ p)
        (cos u / sin α * p * (sin u / sin α) ^ (p - 1)) u := by
      have hlin : HasDerivAt (fun u : ℝ => sin u / sin α) (cos u / sin α) u :=
        (hasDerivAt_sin u).div_const (sin α)
      exact hlin.rpow_const (p := p) (Or.inl (div_pos hsu hsinα).ne')
    refine ((hd1.add hd2).sub_const 1).congr_deriv ?_
    have hcot : cotAlpha p = cos α / sin α := rfl
    rw [hcot]
    ring
  -- Log-ratio q(u) = (p-1) log(sin u) + log(cos u) - log(sin(p u)) is strictly increasing on (0, π/p)
  set q : ℝ → ℝ := fun u => (p - 1) * log (sin u) + log (cos u) - log (sin (p * u))
  have hqd : ∀ u ∈ Set.Ioo 0 (π / p),
      HasDerivAt q ((p - 2) * (cos u / sin u) +
        (2 * (cos (2 * u) / sin (2 * u)) - p * (cos (p * u) / sin (p * u)))) u := by
    intro u hu
    have hu_pi2 : u < π / 2 := lt_trans hu.2 (pi_div_p_lt_pi_div_two hp)
    have hsu : 0 < sin u := sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu_pi2, pi_pos])
    have hcu : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith [hu.1, pi_pos], hu_pi2⟩
    have hpu_lt : p * u < π := by
      have := mul_lt_mul_of_pos_left hu.2 (by linarith : 0 < p)
      rwa [mul_div_cancel₀ _ (by linarith : p ≠ 0)] at this
    have hspu : 0 < sin (p * u) := sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hu.1) hpu_lt
    have hs2u : 0 < sin (2 * u) := sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu_pi2])
    have h1 : HasDerivAt (fun u => (p - 1) * log (sin u)) ((p - 1) * (cos u / sin u)) u :=
      ((hasDerivAt_sin u).log hsu.ne').const_mul _
    have h2 : HasDerivAt (fun u => log (cos u)) (-sin u / cos u) u :=
      (hasDerivAt_cos u).log hcu.ne'
    have h3 : HasDerivAt (fun u => log (sin (p * u))) (cos (p * u) * p / sin (p * u)) u := by
      have hlin : HasDerivAt (fun u : ℝ => p * u) p u := by
        simpa using (hasDerivAt_id u).const_mul p
      exact (((hasDerivAt_sin (p * u)).comp u hlin).log hspu.ne')
    refine ((h1.add h2).sub h3).congr_deriv ?_
    have hcot2 : cos u / sin u - sin u / cos u = 2 * (cos (2 * u) / sin (2 * u)) := by
      rw [sin_two_mul, cos_two_mul]
      have hsq : cos u ^ 2 - sin u ^ 2 = 2 * cos u ^ 2 - 1 := by linarith [sin_sq_add_cos_sq u]
      rw [← hsq]
      field_simp [hsu.ne', hcu.ne']
    calc (p - 1) * (cos u / sin u) + -sin u / cos u - cos (p * u) * p / sin (p * u)
        = (p - 2) * (cos u / sin u) + (cos u / sin u - sin u / cos u) - p * (cos (p * u) / sin (p * u)) := by ring
      _ = (p - 2) * (cos u / sin u) + (2 * (cos (2 * u) / sin (2 * u)) - p * (cos (p * u) / sin (p * u))) := by
          rw [hcot2]; ring
  have hq_mono : StrictMonoOn q (Set.Ioo 0 (π / p)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (π / p))
    · exact fun u hu => (hqd u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ioo] at hu
      rw [(hqd u hu).deriv]
      have hu_pi2 : u < π / 2 := lt_trans hu.2 (pi_div_p_lt_pi_div_two hp)
      have hsu : 0 < sin u := sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu_pi2, pi_pos])
      have hcu : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith [hu.1, pi_pos], hu_pi2⟩
      have hpu_lt : p * u < π := by
        have := mul_lt_mul_of_pos_left hu.2 (by linarith : 0 < p)
        rwa [mul_div_cancel₀ _ (by linarith : p ≠ 0)] at this
      have h2u_lt_pu : 2 * u < p * u := by nlinarith [hu.1]
      have hcot_cmp := x_mul_cot_strictAntiOn
        ⟨by linarith [hu.1], lt_trans h2u_lt_pu hpu_lt⟩
        ⟨mul_pos (by linarith) hu.1, hpu_lt⟩ h2u_lt_pu
      have hterm2 : 0 < 2 * (cos (2 * u) / sin (2 * u)) - p * (cos (p * u) / sin (p * u)) := by
        have h1 : (p * u) * (cos (p * u) / sin (p * u)) < (2 * u) * (cos (2 * u) / sin (2 * u)) := hcot_cmp
        have h2 : p * (cos (p * u) / sin (p * u)) < 2 * (cos (2 * u) / sin (2 * u)) := by
          nlinarith [hu.1]
        linarith
      have hterm1 : 0 < (p - 2) * (cos u / sin u) :=
        mul_pos (by linarith) (div_pos hcu hsu)
      linarith
  have hsign : ∀ u ∈ Set.Ioo 0 (π / p),
      (u < α → (sin u / sin α) ^ (p - 1) * cos u - cos α * sin (p * u) < 0) ∧
      (α < u → 0 < (sin u / sin α) ^ (p - 1) * cos u - cos α * sin (p * u)) := by
    intro u hu
    have hu_pi2 : u < π / 2 := lt_trans hu.2 (pi_div_p_lt_pi_div_two hp)
    have hsu : 0 < sin u := sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu_pi2, pi_pos])
    have hcu : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith [hu.1, pi_pos], hu_pi2⟩
    have hpu_lt : p * u < π := by
      have := mul_lt_mul_of_pos_left hu.2 (by linarith : 0 < p)
      rwa [mul_div_cancel₀ _ (by linarith : p ≠ 0)] at this
    have hspu : 0 < sin (p * u) := sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hu.1) hpu_lt
    have hexp_q : ∀ w ∈ Set.Ioo 0 (π / p),
        exp (q w) = (sin w) ^ (p - 1) * cos w / sin (p * w) := by
      intro w hw
      have hw_pi2 : w < π / 2 := lt_trans hw.2 (pi_div_p_lt_pi_div_two hp)
      have hsw : 0 < sin w := sin_pos_of_pos_of_lt_pi hw.1 (by linarith [hw_pi2, pi_pos])
      have hcw : 0 < cos w := cos_pos_of_mem_Ioo ⟨by linarith [hw.1, pi_pos], hw_pi2⟩
      have hpw_lt : p * w < π := by
        have := mul_lt_mul_of_pos_left hw.2 (by linarith : 0 < p)
        rwa [mul_div_cancel₀ _ (by linarith : p ≠ 0)] at this
      have hspw : 0 < sin (p * w) := sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hw.1) hpw_lt
      simp only [q, exp_sub, exp_add, exp_log hcw, exp_log hspw]
      rw [mul_comm (p - 1), ← rpow_def_of_pos hsw]
    have hqa : exp (q α) = (sin α) ^ (p - 1) * cos α := by
      rw [hexp_q α ⟨hα0, hα1⟩]
      have hpa : p * α = π / 2 := by unfold α alpha; field_simp [show p ≠ 0 by linarith]
      rw [hpa, sin_pi_div_two, div_one]
    have hqu := hexp_q u hu
    have hdiv_rpow : (sin u / sin α) ^ (p - 1) = (sin u) ^ (p - 1) / (sin α) ^ (p - 1) :=
      div_rpow hsu.le hsinα.le (p - 1)
    have hpos_sa : 0 < (sin α) ^ (p - 1) := rpow_pos_of_pos hsinα (p - 1)
    constructor
    · intro hlt
      have h1 : exp (q u) < exp (q α) := exp_lt_exp.mpr (hq_mono hu ⟨hα0, hα1⟩ hlt)
      rw [hqu, hqa, div_lt_iff₀ hspu] at h1
      rw [hdiv_rpow, sub_lt_zero]
      have h2 := div_lt_iff₀ hpos_sa |>.mpr (show (sin u) ^ (p - 1) * cos u < cos α * sin (p * u) * (sin α) ^ (p - 1) by nlinarith)
      rwa [div_mul_eq_mul_div]
    · intro hgt
      have h1 : exp (q α) < exp (q u) := exp_lt_exp.mpr (hq_mono ⟨hα0, hα1⟩ hu hgt)
      rw [hqu, hqa, lt_div_iff₀ hspu] at h1
      rw [hdiv_rpow, sub_pos]
      have h2 := lt_div_iff₀ hpos_sa |>.mpr (show cos α * sin (p * u) * (sin α) ^ (p - 1) < (sin u) ^ (p - 1) * cos u by nlinarith)
      rwa [div_mul_eq_mul_div]
  have hg_cont : ContinuousOn g (Set.Icc 0 (π / p)) := by
    apply Continuous.continuousOn
    refine ((((continuous_cos.comp (continuous_const.mul continuous_id)).const_mul _).add ?_).sub
      continuous_const)
    exact (continuous_sin.div_const _).rpow_const (fun _ => Or.inr (by linarith))
  have hfactor : 0 < p / sin α := div_pos (by linarith) hsinα
  rcases le_or_gt v α with hva | hav
  · have hanti : AntitoneOn g (Set.Icc 0 α) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 α)
      · exact hg_cont.mono (Set.Icc_subset_Icc_right hα1.le)
      · intro u hu; rw [interior_Icc] at hu
        exact (hgd u ⟨hu.1, lt_trans hu.2 hα1⟩).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        rw [(hgd u ⟨hu.1, lt_trans hu.2 hα1⟩).deriv]
        exact (mul_neg_of_pos_of_neg hfactor ((hsign u ⟨hu.1, lt_trans hu.2 hα1⟩).1 hu.2)).le
    have := hanti ⟨hv0, hva⟩ ⟨hα0.le, le_rfl⟩ hva
    linarith [hga]
  · have hmono : MonotoneOn g (Set.Icc α (π / p)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc α (π / p))
      · exact hg_cont.mono (Set.Icc_subset_Icc_left hα0.le)
      · intro u hu; rw [interior_Icc] at hu
        exact (hgd u ⟨lt_trans hα0 hu.1, hu.2⟩).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        rw [(hgd u ⟨lt_trans hα0 hu.1, hu.2⟩).deriv]
        exact (mul_pos hfactor ((hsign u ⟨lt_trans hα0 hu.1, hu.2⟩).2 hu.1)).le
    have := hmono ⟨le_rfl, hα1.le⟩ ⟨hav.le, hv1⟩ hav.le
    linarith [hga]

private lemma majorant_le_h {p : ℝ} (hp : 2 < p) (θ : ℝ) :
    1 - (sharpConst p * |cos θ|) ^ p ≤ h p θ := by
  rw [sharpConst_eq_inv_sin hp, sin_arcsin_abs_cos_eq hp θ]
  set v := arcsin |cos θ|
  have hv0 : 0 ≤ v := arcsin_nonneg.mpr (abs_nonneg _)
  have hv_pi2 : v ≤ π / 2 := arcsin_le_pi_div_two _
  have hsv : sin v = |cos θ| :=
    sin_arcsin (by linarith [abs_nonneg (cos θ)]) (abs_cos_le_one θ)
  rw [← hsv, one_div_mul_eq_div]
  split_ifs with hv1
  · linarith [g_nonneg_on hp hv0 hv1]
  · push Not at hv1
    have hend := g_nonneg_on hp (pi_div_p_pos hp).le le_rfl
    have hpp : p * (π / p) = π := mul_div_cancel₀ _ (by linarith)
    rw [hpp, cos_pi, mul_neg_one] at hend
    have hsin_le : sin (π / p) ≤ sin v :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_div_p_pos hp, pi_pos]) hv_pi2 hv1.le
    have hpow_le : (sin (π / p) / sin (alpha p)) ^ p ≤ (sin v / sin (alpha p)) ^ p :=
      rpow_le_rpow (div_nonneg (sin_pi_div_p_pos hp).le (sin_alpha_pos hp).le)
        (div_le_div_of_nonneg_right hsin_le (sin_alpha_pos hp).le) (by linarith)
    linarith

/-! ### Part 3: Regularity of `h`, `hpFn`, and averaged `C²` smoothing `hEps` -/

private lemma hasDerivAt_h {p : ℝ} (hp : 2 < p) (θ : ℝ) :
    HasDerivAt (h p) (hpFn p θ) θ := by
  set f1 : ℝ → ℝ := fun x => cotAlpha p * cos (p * arcsin (cos x))
  have hcos_lt_one_of_le : ∀ {x : ℝ}, |cos x| ≤ sin (π / p) → |cos x| < 1 := fun hx =>
    lt_of_le_of_lt hx (sin_pi_div_p_lt_one hp)
  have hf1_deriv : ∀ {x : ℝ}, |cos x| < 1 →
      HasDerivAt f1 (p * cotAlpha p * sin (p * arcsin (cos x)) *
        (if 0 ≤ sin x then 1 else -1)) x := by
    intro x hx
    have hsq : 1 - (cos x) ^ 2 = (sin x) ^ 2 := by linarith [sin_sq_add_cos_sq x]
    have hsin_ne : sin x ≠ 0 := by
      intro h0; rw [h0] at hsq; have : |cos x| = 1 := by
        nlinarith [sq_abs (cos x), abs_nonneg (cos x)]
      linarith
    have h1 : HasDerivAt (fun x => arcsin (cos x))
        ((√(1 - (cos x) ^ 2))⁻¹ * (-sin x)) x := by
      have ha := (hasDerivAt_arcsin (by linarith [neg_abs_le (cos x), hx])
        (by linarith [le_abs_self (cos x), hx])).comp x (hasDerivAt_cos x)
      exact ha.congr_deriv (by rw [one_div])
    have h2 : HasDerivAt (fun x => cos (p * arcsin (cos x)))
        (-sin (p * arcsin (cos x)) * (p * ((√(1 - (cos x) ^ 2))⁻¹ * (-sin x)))) x :=
      (hasDerivAt_cos _).comp x (h1.const_mul p)
    refine (h2.const_mul (cotAlpha p)).congr_deriv ?_
    rw [hsq, sqrt_sq_eq_abs]
    by_cases hs : 0 ≤ sin x
    · rw [if_pos hs, abs_of_nonneg hs]; field_simp [hsin_ne]
    · push Not at hs
      rw [if_neg (not_le_of_gt hs), abs_of_neg hs]; field_simp [hsin_ne]
  by_cases hlt : |cos θ| < sin (π / p)
  · have hopen : ∀ᶠ x in 𝓝 θ, |cos x| < sin (π / p) :=
      (isOpen_lt (continuous_abs.comp continuous_cos) continuous_const).mem_nhds hlt
    have heq : h p =ᶠ[𝓝 θ] f1 := hopen.mono (fun x hx => by unfold h; rw [if_pos hx.le])
    have hd := hf1_deriv (lt_trans hlt (sin_pi_div_p_lt_one hp))
    have hval : hpFn p θ = p * cotAlpha p * sin (p * arcsin (cos θ)) *
        (if 0 ≤ sin θ then 1 else -1) := by unfold hpFn; rw [if_pos hlt.le]
    rw [hval]; exact hd.congr_of_eventuallyEq heq
  · push Not at hlt
    by_cases hgt : sin (π / p) < |cos θ|
    · have hopen : ∀ᶠ x in 𝓝 θ, sin (π / p) < |cos x| :=
        (isOpen_lt continuous_const (continuous_abs.comp continuous_cos)).mem_nhds hgt
      have heq : h p =ᶠ[𝓝 θ] fun _ => -cotAlpha p :=
        hopen.mono (fun x hx => by unfold h; rw [if_neg (not_le_of_gt hx)])
      have hval : hpFn p θ = 0 := by unfold hpFn; rw [if_neg (not_le_of_gt hgt)]
      rw [hval]; exact (hasDerivAt_const θ (-cotAlpha p)).congr_of_eventuallyEq heq
    · have heq_b : |cos θ| = sin (π / p) := le_antisymm (not_lt.mp hgt) hlt
      have hsin_pa : sin (p * arcsin (cos θ)) = 0 := by
        have hpi_mem : π / p ∈ Set.Icc (-(π / 2)) (π / 2) :=
          ⟨by linarith [pi_div_p_pos hp, pi_pos], (pi_div_p_lt_pi_div_two hp).le⟩
        rcases eq_or_eq_neg_of_abs_eq heq_b with hc | hc
        · rw [hc, arcsin_sin hpi_mem.1 hpi_mem.2, mul_div_cancel₀ _ (by linarith), sin_pi]
        · rw [hc, arcsin_neg, arcsin_sin hpi_mem.1 hpi_mem.2, mul_neg,
            mul_div_cancel₀ _ (by linarith), sin_neg, sin_pi, neg_zero]
      have hcos_pa : cos (p * arcsin (cos θ)) = -1 := by
        have hpi_mem : π / p ∈ Set.Icc (-(π / 2)) (π / 2) :=
          ⟨by linarith [pi_div_p_pos hp, pi_pos], (pi_div_p_lt_pi_div_two hp).le⟩
        rcases eq_or_eq_neg_of_abs_eq heq_b with hc | hc
        · rw [hc, arcsin_sin hpi_mem.1 hpi_mem.2, mul_div_cancel₀ _ (by linarith), cos_pi]
        · rw [hc, arcsin_neg, arcsin_sin hpi_mem.1 hpi_mem.2, mul_neg,
            mul_div_cancel₀ _ (by linarith), cos_neg, cos_pi]
      have hval : hpFn p θ = 0 := by unfold hpFn; rw [if_pos heq_b.le, hsin_pa]; ring
      have hf1d : HasDerivAt f1 0 θ := by
        have := hf1_deriv (hcos_lt_one_of_le heq_b.le)
        rwa [hsin_pa, mul_zero, zero_mul] at this
      have hhθ : h p θ = -cotAlpha p := by unfold h; rw [if_pos heq_b.le, hcos_pa]; ring
      have hf1θ : f1 θ = -cotAlpha p := by simp [f1, hcos_pa]
      rw [hval, hasDerivAt_iff_isLittleO]
      rw [hasDerivAt_iff_isLittleO] at hf1d
      exact (Asymptotics.isLittleO_iff.mpr fun c hc => by
        filter_upwards [Asymptotics.isLittleO_iff.mp hf1d hc] with x hx
        simp only [hhθ] at hx ⊢
        unfold h
        split_ifs
        · simpa [f1, hf1θ] using hx
        · simp only [sub_self, smul_zero, norm_zero]; exact mul_nonneg hc.le (norm_nonneg (x - θ)))

private lemma continuous_hpFn {p : ℝ} (hp : 2 < p) : Continuous (hpFn p) := by
  rw [continuous_iff_continuousAt]
  intro θ
  by_cases hlt : |cos θ| < sin (π / p)
  · have hsin_ne : sin θ ≠ 0 := by
      intro h0; have := sin_sq_add_cos_sq θ; rw [h0] at this
      have : |cos θ| = 1 := by nlinarith [sq_abs (cos θ), abs_nonneg (cos θ)]
      linarith [sin_pi_div_p_lt_one hp]
    have hopen : ∀ᶠ x in 𝓝 θ, |cos x| < sin (π / p) ∧
        (if 0 ≤ sin x then (1 : ℝ) else -1) = (if 0 ≤ sin θ then 1 else -1) := by
      have h1 := (isOpen_lt (continuous_abs.comp continuous_cos) continuous_const).mem_nhds hlt
      rcases lt_or_gt_of_ne hsin_ne with hs | hs
      · have h2 := (isOpen_lt continuous_sin continuous_const).mem_nhds hs
        filter_upwards [h1, h2] with x hx1 hx2
        exact ⟨hx1, by rw [if_neg (not_le_of_gt hx2), if_neg (not_le_of_gt hs)]⟩
      · have h2 := (isOpen_lt continuous_const continuous_sin).mem_nhds hs
        filter_upwards [h1, h2] with x hx1 hx2
        exact ⟨hx1, by rw [if_pos hx2.le, if_pos hs.le]⟩
    have hc_fn : Continuous (fun x => p * cotAlpha p * sin (p * arcsin (cos x)) *
        (if 0 ≤ sin θ then (1 : ℝ) else -1)) :=
      ((continuous_sin.comp (continuous_const.mul (continuous_arcsin.comp continuous_cos))).const_mul _).mul continuous_const
    exact hc_fn.continuousAt.congr (hopen.mono fun x ⟨hx1, hx2⟩ => by
      unfold hpFn; rw [if_pos hx1.le, hx2])
  · push Not at hlt
    by_cases hgt : sin (π / p) < |cos θ|
    · have hopen := (isOpen_lt continuous_const (continuous_abs.comp continuous_cos)).mem_nhds hgt
      exact continuousAt_const.congr (Filter.Eventually.mono hopen fun x hx => by
        unfold hpFn; rw [if_neg (not_le_of_gt (show sin (π / p) < |cos x| from hx))])
    · have heq_b : |cos θ| = sin (π / p) := le_antisymm (not_lt.mp hgt) hlt
      have hsin_pa : sin (p * arcsin (cos θ)) = 0 := by
        have hpi_mem : π / p ∈ Set.Icc (-(π / 2)) (π / 2) :=
          ⟨by linarith [pi_div_p_pos hp, pi_pos], (pi_div_p_lt_pi_div_two hp).le⟩
        rcases eq_or_eq_neg_of_abs_eq heq_b with hc | hc
        · rw [hc, arcsin_sin hpi_mem.1 hpi_mem.2, mul_div_cancel₀ _ (by linarith), sin_pi]
        · rw [hc, arcsin_neg, arcsin_sin hpi_mem.1 hpi_mem.2, mul_neg,
            mul_div_cancel₀ _ (by linarith), sin_neg, sin_pi, neg_zero]
      have hval : hpFn p θ = 0 := by unfold hpFn; rw [if_pos heq_b.le, hsin_pa]; ring
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hc0 : Continuous (fun x => |p * cotAlpha p * sin (p * arcsin (cos x))|) :=
        continuous_abs.comp ((continuous_sin.comp
          (continuous_const.mul (continuous_arcsin.comp continuous_cos))).const_mul _)
      have h0 : |p * cotAlpha p * sin (p * arcsin (cos θ))| = 0 := by rw [hsin_pa]; simp
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp hc0.continuousAt ε hε
      refine ⟨δ, hδ, fun x hx => ?_⟩
      have hx' := hδ_spec hx
      rw [h0, Real.dist_eq, sub_zero, abs_abs] at hx'
      rw [hval, Real.dist_eq, sub_zero]
      unfold hpFn
      split_ifs
      · simpa [abs_mul] using hx'
      · simpa [abs_mul] using hx'
      · rw [abs_zero]; exact hε

private lemma continuous_h {p : ℝ} (hp : 2 < p) : Continuous (h p) :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_h hp θ).continuousAt

/-- `F(θ) = h'(θ) + p² ∫₀^θ h(s) ds` is antitone on `ℝ`. -/
private noncomputable def F_antitone_aux (p θ : ℝ) : ℝ :=
  hpFn p θ + p ^ 2 * ∫ s in (0 : ℝ)..θ, h p s

private lemma F_aux_add_pi {p : ℝ} (hp : 2 < p) (θ : ℝ) :
    F_antitone_aux p (θ + π) - F_antitone_aux p θ =
      p ^ 2 * ∫ s in (0 : ℝ)..π, h p s := by
  unfold F_antitone_aux
  rw [hpFn_periodic hp θ]
  have hc := continuous_h hp
  have h1 : (∫ s in (0 : ℝ)..(θ + π), h p s) - ∫ s in (0 : ℝ)..θ, h p s =
      ∫ s in θ..(θ + π), h p s := by
    have := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 θ) (hc.intervalIntegrable (μ := volume) θ (θ + π))
    linarith
  have h2 : ∫ s in θ..(θ + π), h p s = ∫ s in (0 : ℝ)..π, h p s := by
    have := Function.Periodic.intervalIntegral_add_eq (h_periodic p) θ 0
    simpa [zero_add] using this
  rw [← h2, ← h1]; ring

private lemma F_aux_antitoneOn_Icc {p : ℝ} (hp : 2 < p) :
    AntitoneOn (F_antitone_aux p) (Set.Icc 0 π) := by
  set t1 := π / 2 - π / p
  set t2 := π / 2 + π / p
  have ht1_pos : 0 < t1 := by unfold t1; linarith [pi_div_p_lt_pi_div_two hp]
  have ht1_lt_t2 : t1 < t2 := by unfold t1 t2; linarith [pi_div_p_pos hp]
  have ht2_lt_pi : t2 < π := by unfold t2; linarith [pi_div_p_lt_pi_div_two hp]
  have hc_h := continuous_h hp
  have hc_F : Continuous (F_antitone_aux p) := by
    unfold F_antitone_aux
    refine (continuous_hpFn hp).add (continuous_const.mul ?_)
    exact intervalIntegral.continuous_primitive (fun a b => hc_h.intervalIntegrable a b) 0
  have hI_deriv : ∀ x : ℝ, HasDerivAt (fun θ => p ^ 2 * ∫ s in (0 : ℝ)..θ, h p s)
      (p ^ 2 * h p x) x := fun x =>
    (intervalIntegral.integral_hasDerivAt_right (hc_h.intervalIntegrable 0 x)
      (hc_h.stronglyMeasurableAtFilter volume (𝓝 x)) hc_h.continuousAt).const_mul _
  have hsin_t1 : sin (π / p) = cos t1 := by
    unfold t1; rw [cos_pi_div_two_sub]
  have hcos_gt : ∀ x, (x ∈ Set.Ioo 0 t1 ∨ x ∈ Set.Ioo t2 π) → sin (π / p) < |cos x| := by
    intro x hx
    have ht1_eq : t1 = π / 2 - π / p := rfl
    have ht2_eq : t2 = π / 2 + π / p := rfl
    rcases hx with ⟨h0, h1⟩ | ⟨h2, hpi⟩
    · rw [abs_of_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_div_p_pos hp, ht1_eq]⟩), hsin_t1]
      exact cos_lt_cos_of_nonneg_of_le_pi h0.le (by linarith [pi_div_p_pos hp, ht1_eq]) h1
    · have hcn : cos x < 0 := cos_neg_of_pi_div_two_lt_of_lt
        (by linarith [pi_div_p_pos hp, ht2_eq]) (by linarith [pi_pos])
      rw [abs_of_neg hcn, ← cos_pi_sub, hsin_t1]
      exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_div_p_pos hp, ht1_eq])
        (by linarith [ht1_eq, ht2_eq])
  have hcos_lt : ∀ x ∈ Set.Ioo t1 t2, |cos x| < sin (π / p) := by
    intro x ⟨h1, h2⟩
    have ht1_eq : t1 = π / 2 - π / p := rfl
    have ht2_eq : t2 = π / 2 + π / p := rfl
    have h1' : π / 2 - x < π / p := by linarith
    have h2' : -(π / p) < π / 2 - x := by linarith
    have habs : |π / 2 - x| < π / p := abs_lt.mpr ⟨h2', h1'⟩
    have hcos_eq : cos x = sin (π / 2 - x) := (sin_pi_div_two_sub x).symm
    rw [hcos_eq, show |sin (π / 2 - x)| = sin |π / 2 - x| from
      abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_div_p_lt_pi_div_two hp, habs])]
    exact sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [pi_div_p_lt_pi_div_two hp, abs_nonneg (π / 2 - x)])
      (pi_div_p_lt_pi_div_two hp).le habs
  have hanti1 : AntitoneOn (F_antitone_aux p) (Set.Icc 0 t1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t1) hc_F.continuousOn
    · intro x hx; rw [interior_Icc] at hx
      have hopen := (isOpen_lt continuous_const (continuous_abs.comp continuous_cos)).mem_nhds
        (hcos_gt x (Or.inl hx))
      have hd_hp : HasDerivAt (hpFn p) 0 x :=
        (hasDerivAt_const x 0).congr_of_eventuallyEq
          (Filter.Eventually.mono hopen fun y hy => by unfold hpFn; rw [if_neg (not_le_of_gt (show sin (π / p) < |cos y| from hy))])
      exact (hd_hp.add (hI_deriv x)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hgt := hcos_gt x (Or.inl hx)
      have hopen := (isOpen_lt continuous_const (continuous_abs.comp continuous_cos)).mem_nhds hgt
      have hd_hp : HasDerivAt (hpFn p) 0 x :=
        (hasDerivAt_const x 0).congr_of_eventuallyEq
          (Filter.Eventually.mono hopen fun y hy => by unfold hpFn; rw [if_neg (not_le_of_gt (show sin (π / p) < |cos y| from hy))])
      have hderiv : deriv (F_antitone_aux p) x = 0 + p ^ 2 * h p x := (hd_hp.add (hI_deriv x)).deriv
      rw [hderiv, zero_add]
      unfold h; rw [if_neg (not_le_of_gt hgt)]
      have := cotAlpha_pos hp; nlinarith
  have hanti2 : AntitoneOn (F_antitone_aux p) (Set.Icc t1 t2) := by
    have ht1_eq : t1 = π / 2 - π / p := rfl
    have ht2_eq : t2 = π / 2 + π / p := rfl
    apply antitoneOn_of_deriv_nonpos (convex_Icc t1 t2) hc_F.continuousOn
    · intro x hx; rw [interior_Icc] at hx
      have hlt := hcos_lt x hx
      have hx0 : 0 < x := by linarith [hx.1, ht1_pos]
      have hxpi : x < π := by linarith [hx.2, ht2_lt_pi]
      have hopen : ∀ᶠ y in 𝓝 x, |cos y| < sin (π / p) ∧ 0 < y ∧ y < π := by
        filter_upwards [(isOpen_lt (continuous_abs.comp continuous_cos) continuous_const).mem_nhds hlt,
          isOpen_Ioo.mem_nhds ⟨hx0, hxpi⟩] with y hy1 hy2
        exact ⟨hy1, hy2.1, hy2.2⟩
      have heq : hpFn p =ᶠ[𝓝 x] fun y => p * cotAlpha p * sin (p * (π / 2 - y)) := by
        filter_upwards [hopen] with y ⟨hy1, hy2, hy3⟩
        unfold hpFn
        have hs : 0 ≤ sin y := (sin_pos_of_pos_of_lt_pi hy2 hy3).le
        have harc : arcsin (cos y) = π / 2 - y := by
          rw [← sin_pi_div_two_sub, arcsin_sin (by linarith) (by linarith)]
        rw [if_pos hy1.le, if_pos hs, mul_one, harc]
      have hd_hp : HasDerivAt (hpFn p) (-(p ^ 2 * cotAlpha p * cos (p * (π / 2 - x)))) x := by
        have hlin : HasDerivAt (fun y : ℝ => p * (π / 2 - y)) (-p) x := by
          have := ((hasDerivAt_const x (π / 2)).sub (hasDerivAt_id x)).const_mul p
          simpa using this
        have h1 := ((hasDerivAt_sin (p * (π / 2 - x))).comp x hlin).const_mul (p * cotAlpha p)
        exact (h1.congr_of_eventuallyEq heq).congr_deriv (by ring)
      exact (hd_hp.add (hI_deriv x)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hlt := hcos_lt x hx
      have hx0 : 0 < x := by linarith [hx.1, ht1_pos]
      have hxpi : x < π := by linarith [hx.2, ht2_lt_pi]
      have hopen : ∀ᶠ y in 𝓝 x, |cos y| < sin (π / p) ∧ 0 < y ∧ y < π := by
        filter_upwards [(isOpen_lt (continuous_abs.comp continuous_cos) continuous_const).mem_nhds hlt,
          isOpen_Ioo.mem_nhds ⟨hx0, hxpi⟩] with y hy1 hy2
        exact ⟨hy1, hy2.1, hy2.2⟩
      have heq : hpFn p =ᶠ[𝓝 x] fun y => p * cotAlpha p * sin (p * (π / 2 - y)) := by
        filter_upwards [hopen] with y ⟨hy1, hy2, hy3⟩
        unfold hpFn
        have hs : 0 ≤ sin y := (sin_pos_of_pos_of_lt_pi hy2 hy3).le
        have harc : arcsin (cos y) = π / 2 - y := by
          rw [← sin_pi_div_two_sub, arcsin_sin (by linarith) (by linarith)]
        rw [if_pos hy1.le, if_pos hs, mul_one, harc]
      have hd_hp : HasDerivAt (hpFn p) (-(p ^ 2 * cotAlpha p * cos (p * (π / 2 - x)))) x := by
        have hlin : HasDerivAt (fun y : ℝ => p * (π / 2 - y)) (-p) x := by
          have := ((hasDerivAt_const x (π / 2)).sub (hasDerivAt_id x)).const_mul p
          simpa using this
        have h1 := ((hasDerivAt_sin (p * (π / 2 - x))).comp x hlin).const_mul (p * cotAlpha p)
        exact (h1.congr_of_eventuallyEq heq).congr_deriv (by ring)
      have hderiv : deriv (F_antitone_aux p) x =
          -(p ^ 2 * cotAlpha p * cos (p * (π / 2 - x))) + p ^ 2 * h p x :=
        (hd_hp.add (hI_deriv x)).deriv
      have harc : arcsin (cos x) = π / 2 - x := by
        rw [← sin_pi_div_two_sub, arcsin_sin (by linarith) (by linarith)]
      rw [hderiv]; unfold h; rw [if_pos hlt.le, harc]; linarith
  have hanti3 : AntitoneOn (F_antitone_aux p) (Set.Icc t2 π) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t2 π) hc_F.continuousOn
    · intro x hx; rw [interior_Icc] at hx
      have hopen := (isOpen_lt continuous_const (continuous_abs.comp continuous_cos)).mem_nhds
        (hcos_gt x (Or.inr hx))
      have hd_hp : HasDerivAt (hpFn p) 0 x :=
        (hasDerivAt_const x 0).congr_of_eventuallyEq
          (Filter.Eventually.mono hopen fun y hy => by unfold hpFn; rw [if_neg (not_le_of_gt (show sin (π / p) < |cos y| from hy))])
      exact (hd_hp.add (hI_deriv x)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hgt := hcos_gt x (Or.inr hx)
      have hopen := (isOpen_lt continuous_const (continuous_abs.comp continuous_cos)).mem_nhds hgt
      have hd_hp : HasDerivAt (hpFn p) 0 x :=
        (hasDerivAt_const x 0).congr_of_eventuallyEq
          (Filter.Eventually.mono hopen fun y hy => by unfold hpFn; rw [if_neg (not_le_of_gt (show sin (π / p) < |cos y| from hy))])
      have hderiv : deriv (F_antitone_aux p) x = 0 + p ^ 2 * h p x := (hd_hp.add (hI_deriv x)).deriv
      rw [hderiv, zero_add]
      unfold h; rw [if_neg (not_le_of_gt hgt)]
      have := cotAlpha_pos hp; nlinarith
  intro a ha b hb hab
  rcases le_or_gt b t1 with hbt1 | ht1b
  · exact hanti1 ⟨ha.1, le_trans hab hbt1⟩ ⟨hb.1, hbt1⟩ hab
  · rcases le_or_gt a t1 with hat1 | ht1a
    · have h1 := hanti1 ⟨ha.1, hat1⟩ ⟨ht1_pos.le, le_rfl⟩ hat1
      rcases le_or_gt b t2 with hbt2 | ht2b
      · exact le_trans (hanti2 ⟨le_rfl, ht1_lt_t2.le⟩ ⟨ht1b.le, hbt2⟩ ht1b.le) h1
      · have h2 := hanti2 ⟨le_rfl, ht1_lt_t2.le⟩ ⟨ht1_lt_t2.le, le_rfl⟩ ht1_lt_t2.le
        have h3 := hanti3 ⟨le_rfl, ht2_lt_pi.le⟩ ⟨ht2b.le, hb.2⟩ ht2b.le
        linarith
    · rcases le_or_gt b t2 with hbt2 | ht2b
      · exact hanti2 ⟨ht1a.le, le_trans hab hbt2⟩ ⟨ht1b.le, hbt2⟩ hab
      · rcases le_or_gt a t2 with hat2 | ht2a
        · exact le_trans (hanti3 ⟨le_rfl, ht2_lt_pi.le⟩ ⟨ht2b.le, hb.2⟩ ht2b.le)
            (hanti2 ⟨ht1a.le, hat2⟩ ⟨ht1_lt_t2.le, le_rfl⟩ hat2)
        · exact hanti3 ⟨ht2a.le, ha.2⟩ ⟨ht2b.le, hb.2⟩ hab

private lemma F_aux_antitone {p : ℝ} (hp : 2 < p) : Antitone (F_antitone_aux p) := by
  set c := p ^ 2 * ∫ s in (0 : ℝ)..π, h p s
  have hc_nonpos : c ≤ 0 := by
    have h1 := F_aux_antitoneOn_Icc hp ⟨le_rfl, pi_pos.le⟩ ⟨pi_pos.le, le_rfl⟩ pi_pos.le
    have h2 := F_aux_add_pi hp 0
    rw [zero_add] at h2; linarith
  have hshift : ∀ (k : ℤ) (θ : ℝ), F_antitone_aux p (θ + k * π) = F_antitone_aux p θ + k * c := by
    intro k
    induction k using Int.induction_on with
    | zero => intro θ; simp
    | succ n ih =>
      intro θ
      have hstep := F_aux_add_pi hp (θ + (n : ℤ) * π)
      have hih := ih θ
      have h1 : θ + ((n : ℤ) + 1) * π = (θ + (n : ℤ) * π) + π := by push_cast; ring
      change F_antitone_aux p (θ + (((n : ℤ) + 1 : ℤ) : ℝ) * π) =
        F_antitone_aux p θ + (((n : ℤ) + 1 : ℤ) : ℝ) * c
      rw [show (((n : ℤ) + 1 : ℤ) : ℝ) = ((n : ℤ) : ℝ) + 1 by push_cast; rfl]
      rw [show θ + (((n : ℤ) : ℝ) + 1) * π = (θ + ((n : ℤ) : ℝ) * π) + π by ring]
      linarith
    | pred n ih =>
      intro θ
      have hstep := F_aux_add_pi hp (θ + (-(n : ℤ) - 1) * π)
      have hih := ih θ
      have h1 : θ + (-(n : ℤ) - 1) * π + π = θ + (-(n : ℤ)) * π := by push_cast; ring
      rw [h1] at hstep
      push_cast at hstep hih ⊢; linarith
  intro a b hab
  set k : ℤ := ⌊a / π⌋
  set m : ℤ := ⌊b / π⌋
  have hkm : k ≤ m := Int.floor_mono (div_le_div_of_nonneg_right hab pi_pos.le)
  set ra : ℝ := a - k * π
  set rb : ℝ := b - m * π
  have hra : ra ∈ Set.Icc 0 π := by
    have h1 := Int.floor_le (a / π)
    have h2 := Int.lt_floor_add_one (a / π)
    constructor
    · have := (le_div_iff₀ pi_pos).mp h1; linarith
    · have := (div_lt_iff₀ pi_pos).mp h2; linarith
  have hrb : rb ∈ Set.Icc 0 π := by
    have h1 := Int.floor_le (b / π)
    have h2 := Int.lt_floor_add_one (b / π)
    constructor
    · have := (le_div_iff₀ pi_pos).mp h1; linarith
    · have := (div_lt_iff₀ pi_pos).mp h2; linarith
  have hFa : F_antitone_aux p a = F_antitone_aux p ra + k * c := by
    have : a = ra + k * π := by ring
    rw [this, hshift]
  have hFb : F_antitone_aux p b = F_antitone_aux p rb + m * c := by
    have : b = rb + m * π := by ring
    rw [this, hshift]
  rw [hFa, hFb]
  rcases eq_or_lt_of_le hkm with heq | hlt
  · rw [heq]
    have hrarb : ra ≤ rb := by simp only [ra, rb, heq]; linarith
    linarith [F_aux_antitoneOn_Icc hp hra hrb hrarb]
  · have h1 := F_aux_antitoneOn_Icc hp ⟨le_rfl, pi_pos.le⟩ hrb hrb.1
    have h2 := F_aux_antitoneOn_Icc hp hra ⟨pi_pos.le, le_rfl⟩ hra.2
    have h3 : F_antitone_aux p π = F_antitone_aux p 0 + c := by
      have := F_aux_add_pi hp 0; rw [zero_add] at this; linarith
    have hmk : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hlt)
    nlinarith

/-- Averaged `C²` smoothing of `h`. -/
private noncomputable def hEps (p ε θ : ℝ) : ℝ :=
  (2 * ε)⁻¹ * ∫ u in (θ - ε)..(θ + ε), h p u

private noncomputable def hpEps (p ε θ : ℝ) : ℝ :=
  (2 * ε)⁻¹ * (h p (θ + ε) - h p (θ - ε))

private noncomputable def hppEps (p ε θ : ℝ) : ℝ :=
  (2 * ε)⁻¹ * (hpFn p (θ + ε) - hpFn p (θ - ε))

private lemma hEps_periodic {p ε : ℝ} (θ : ℝ) : hEps p ε (θ + π) = hEps p ε θ := by
  unfold hEps
  congr 1
  have h1 : θ + π - ε = (θ - ε) + π := by ring
  have h2 : θ + π + ε = (θ + ε) + π := by ring
  rw [h1, h2]
  have := intervalIntegral.integral_comp_add_right (h p) π (a := θ - ε) (b := θ + ε)
  simpa [h_periodic p] using this.symm

private lemma hpEps_periodic {p ε : ℝ} (θ : ℝ) : hpEps p ε (θ + π) = hpEps p ε θ := by
  unfold hpEps
  have h1 : θ + π - ε = (θ - ε) + π := by ring
  have h2 : θ + π + ε = (θ + ε) + π := by ring
  rw [h1, h2, h_periodic p, h_periodic p]

private lemma hppEps_periodic {p ε : ℝ} (hp : 2 < p) (θ : ℝ) :
    hppEps p ε (θ + π) = hppEps p ε θ := by
  unfold hppEps
  have h1 : θ + π - ε = (θ - ε) + π := by ring
  have h2 : θ + π + ε = (θ + ε) + π := by ring
  rw [h1, h2, hpFn_periodic hp, hpFn_periodic hp]

private lemma hasDerivAt_hEps {p ε : ℝ} (hp : 2 < p) (θ : ℝ) :
    HasDerivAt (hEps p ε) (hpEps p ε θ) θ := by
  have hc := continuous_h hp
  have hd_add : HasDerivAt (fun t => ∫ u in (0 : ℝ)..(t + ε), h p u) (h p (θ + ε)) θ := by
    have h1 : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, h p u) (h p (θ + ε)) (θ + ε) :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 (θ + ε))
        (hc.stronglyMeasurableAtFilter volume (𝓝 (θ + ε))) hc.continuousAt
    exact (h1.comp θ ((hasDerivAt_id θ).add_const ε)).congr_deriv (mul_one _)
  have hd_sub : HasDerivAt (fun t => ∫ u in (0 : ℝ)..(t - ε), h p u) (h p (θ - ε)) θ := by
    have h1 : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, h p u) (h p (θ - ε)) (θ - ε) :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 (θ - ε))
        (hc.stronglyMeasurableAtFilter volume (𝓝 (θ - ε))) hc.continuousAt
    exact (h1.comp θ ((hasDerivAt_id θ).sub_const ε)).congr_deriv (mul_one _)
  have heq : (fun t => ∫ u in (t - ε)..(t + ε), h p u) =
      fun t => (∫ u in (0 : ℝ)..(t + ε), h p u) - ∫ u in (0 : ℝ)..(t - ε), h p u := by
    ext t
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (t - ε)) (hc.intervalIntegrable (μ := volume) (t - ε) (t + ε))]
  show HasDerivAt (fun t => (2 * ε)⁻¹ * ∫ u in (t - ε)..(t + ε), h p u)
    ((2 * ε)⁻¹ * (h p (θ + ε) - h p (θ - ε))) θ
  have hfun : (fun t => (2 * ε)⁻¹ * ∫ u in (t - ε)..(t + ε), h p u) =
      fun t => (2 * ε)⁻¹ * ((∫ u in (0 : ℝ)..(t + ε), h p u) - ∫ u in (0 : ℝ)..(t - ε), h p u) := by
    ext t; exact congrArg ((2 * ε)⁻¹ * ·) (congrFun heq t)
  rw [hfun]
  exact (hd_add.sub hd_sub).const_mul _

private lemma hasDerivAt_hpEps {p ε : ℝ} (hp : 2 < p) (θ : ℝ) :
    HasDerivAt (hpEps p ε) (hppEps p ε θ) θ := by
  unfold hpEps hppEps
  have h1 := (hasDerivAt_h hp (θ + ε)).comp θ ((hasDerivAt_id θ).add_const ε)
  have h2 := (hasDerivAt_h hp (θ - ε)).comp θ ((hasDerivAt_id θ).sub_const ε)
  simpa using (h1.sub h2).const_mul (2 * ε)⁻¹

private lemma continuous_hppEps {p ε : ℝ} (hp : 2 < p) : Continuous (hppEps p ε) :=
  (((continuous_hpFn hp).comp (continuous_id.add continuous_const)).sub
    ((continuous_hpFn hp).comp (continuous_id.sub continuous_const))).const_mul _

private lemma continuous_hpEps {p ε : ℝ} (hp : 2 < p) : Continuous (hpEps p ε) :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_hpEps hp θ).continuousAt

private lemma continuous_hEps {p ε : ℝ} (hp : 2 < p) : Continuous (hEps p ε) :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_hEps hp θ).continuousAt

private lemma hEps_superharm {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) (θ : ℝ) :
    hppEps p ε θ + p ^ 2 * hEps p ε θ ≤ 0 := by
  have hc := continuous_h hp
  have hsub : (∫ u in (θ - ε)..(θ + ε), h p u) =
      (∫ u in (0 : ℝ)..(θ + ε), h p u) - ∫ u in (0 : ℝ)..(θ - ε), h p u := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (θ - ε)) (hc.intervalIntegrable (μ := volume) (θ - ε) (θ + ε))]
  have hanti := F_aux_antitone hp (show θ - ε ≤ θ + ε by linarith)
  unfold F_antitone_aux at hanti
  have hval : hppEps p ε θ + p ^ 2 * hEps p ε θ =
      (2 * ε)⁻¹ * ((hpFn p (θ + ε) + p ^ 2 * ∫ s in (0 : ℝ)..(θ + ε), h p s) -
        (hpFn p (θ - ε) + p ^ 2 * ∫ s in (0 : ℝ)..(θ - ε), h p s)) := by
    unfold hppEps hEps; rw [hsub]; ring
  rw [hval]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (by linarith)) (by linarith)

private lemma hEps_bounds {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) :
    ∃ M0 M1 M2 : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧ 0 ≤ M2 ∧
      (∀ θ, |hEps p ε θ| ≤ M0) ∧
      (∀ θ, |hpEps p ε θ| ≤ M1) ∧
      (∀ θ, |hppEps p ε θ| ≤ M2) := by
  refine ⟨cotAlpha p, ε⁻¹ * cotAlpha p, ε⁻¹ * (p * cotAlpha p),
    (cotAlpha_pos hp).le, by have := cotAlpha_pos hp; positivity,
    by have := cotAlpha_pos hp; positivity, ?_, ?_, ?_⟩
  · intro θ
    unfold hEps
    rw [abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < 2 * ε))]
    have hle : |∫ u in (θ - ε)..(θ + ε), h p u| ≤ cotAlpha p * |(θ + ε) - (θ - ε)| := by
      have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := θ - ε) (b := θ + ε)
        (C := cotAlpha p) (f := h p) (fun u _ => by rw [Real.norm_eq_abs]; exact h_bound hp u)
      rwa [Real.norm_eq_abs] at h0
    have hlen : |(θ + ε) - (θ - ε)| = 2 * ε := by
      have : (θ + ε) - (θ - ε) = 2 * ε := by ring
      rw [this, abs_of_pos (by linarith)]
    rw [hlen] at hle
    calc (2 * ε)⁻¹ * |∫ u in (θ - ε)..(θ + ε), h p u|
        ≤ (2 * ε)⁻¹ * (cotAlpha p * (2 * ε)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (by linarith))
      _ = cotAlpha p := by field_simp [hε.ne']
  · intro θ
    unfold hpEps
    rw [abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < 2 * ε))]
    have h1 := abs_sub (h p (θ + ε)) (h p (θ - ε))
    have h2 := h_bound hp (θ + ε)
    have h3 := h_bound hp (θ - ε)
    calc (2 * ε)⁻¹ * |h p (θ + ε) - h p (θ - ε)|
        ≤ (2 * ε)⁻¹ * (2 * cotAlpha p) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by linarith))
      _ = ε⁻¹ * cotAlpha p := by field_simp [hε.ne']
  · intro θ
    unfold hppEps
    rw [abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < 2 * ε))]
    have h1 := abs_sub (hpFn p (θ + ε)) (hpFn p (θ - ε))
    have h2 := hpFn_bound hp (θ + ε)
    have h3 := hpFn_bound hp (θ - ε)
    calc (2 * ε)⁻¹ * |hpFn p (θ + ε) - hpFn p (θ - ε)|
        ≤ (2 * ε)⁻¹ * (2 * (p * cotAlpha p)) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by linarith))
      _ = ε⁻¹ * (p * cotAlpha p) := by field_simp [hε.ne']

private lemma hEps_approx {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) (θ : ℝ) :
    |hEps p ε θ - h p θ| ≤ p * cotAlpha p * ε := by
  have hc := continuous_h hp
  have hlip : ∀ u : ℝ, |h p u - h p θ| ≤ p * cotAlpha p * |u - θ| := fun u => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h p) (f' := hpFn p) (s := Set.univ) (C := p * cotAlpha p)
      (fun x _ => (hasDerivAt_h hp x).hasDerivWithinAt)
      (fun x _ => hpFn_bound hp x) convex_univ (Set.mem_univ θ) (Set.mem_univ u)
    simpa [Real.norm_eq_abs] using this
  have hconst : h p θ = (2 * ε)⁻¹ * ∫ _u in (θ - ε)..(θ + ε), h p θ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hε.ne']; ring
  calc |hEps p ε θ - h p θ|
      = |(2 * ε)⁻¹ * ((∫ u in (θ - ε)..(θ + ε), h p u) -
          ∫ _u in (θ - ε)..(θ + ε), h p θ)| := by
          congr 1; unfold hEps
          have hc' : (2 * ε)⁻¹ * ∫ _u in (θ - ε)..(θ + ε), h p θ = h p θ := hconst.symm
          linarith
    _ = (2 * ε)⁻¹ * |∫ u in (θ - ε)..(θ + ε), (h p u - h p θ)| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < 2 * ε)),
            ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
              intervalIntegrable_const]
    _ ≤ (2 * ε)⁻¹ * (p * cotAlpha p * ε * |(θ + ε) - (θ - ε)|) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (by linarith))
          have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := θ - ε) (b := θ + ε)
            (C := p * cotAlpha p * ε) (f := fun u => h p u - h p θ) fun u hu => by
            rw [Set.uIoc_of_le (by linarith : θ - ε ≤ θ + ε)] at hu
            have hu' : |u - θ| ≤ ε := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
            rw [Real.norm_eq_abs]
            exact le_trans (hlip u) (mul_le_mul_of_nonneg_left hu' (by have := cotAlpha_pos hp; positivity))
          rwa [Real.norm_eq_abs] at h0
    _ = p * cotAlpha p * ε := by
          have : (θ + ε) - (θ - ε) = 2 * ε := by ring
          rw [this, abs_of_pos (by linarith)]; field_simp [hε.ne']

/-! ### Part 4: The `C²` superharmonic function `F_ε(z) = ‖z‖^p h_ε(arg z)` on `ℂ` -/

private lemma periodic_arg_shift {f : ℝ → ℝ} (hper : ∀ θ, f (θ + π) = f θ)
    {z0 w : ℂ} (hz0 : z0 ≠ 0) (hre : 0 < (w * star z0).re) :
    f (Complex.arg w) = f (Complex.arg z0 + Real.arctan ((w * star z0).im / (w * star z0).re)) := by
  have h2pi : ∀ (k : ℤ) (θ : ℝ), f (θ + k * (2 * π)) = f θ := by
    intro k
    induction k using Int.induction_on with
    | zero => intro θ; simp
    | succ n ih =>
      intro θ
      have h1 : θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * π) = ((θ + ((n : ℤ) : ℝ) * (2 * π)) + π) + π := by
        push_cast; ring
      change f (θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * π)) = f θ
      rw [h1, hper, hper, ih]
    | pred n ih =>
      intro θ
      have h1 : θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + π + π = θ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * π) := by
        push_cast; ring
      change f (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π)) = f θ
      rw [← hper (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π)),
        ← hper (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + π), h1, ih]
  set q : ℂ := w * star z0
  have hq_ne : q ≠ 0 := by intro h0; rw [h0] at hre; simp at hre
  have harg_q : Complex.arg q = Real.arctan (q.im / q.re) := by
    have hlt : |Complex.arg q| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have htan : Real.tan (Complex.arg q) = q.im / q.re := by
      rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hq_ne]
      have hnr : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq_ne
      field_simp [hnr]
    rw [← htan, Real.arctan_tan (abs_lt.mp hlt).1 (abs_lt.mp hlt).2]
  have hw_eq : w = q * z0 / (‖z0‖ ^ 2 : ℝ) := by
    have hmul : z0 * star z0 = ((‖z0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm_ne : ((‖z0‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hz0)).ne'
    apply eq_div_of_mul_eq hnorm_ne
    rw [← hmul]; simp only [q, Complex.star_def]; ring
  have hscale_arg : Complex.arg (q * z0 / (‖z0‖ ^ 2 : ℝ)) = Complex.arg (q * z0) := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.arg_real_mul]
    exact inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hz0))
  have harg_mul : ∃ k : ℤ, Complex.arg (q * z0) = Complex.arg q + Complex.arg z0 + k * (2 * π) := by
    have hnorm_prod : (‖q * z0‖ : ℂ) ≠ 0 := by
      exact_mod_cast (norm_pos_iff.mpr (mul_ne_zero hq_ne hz0)).ne'
    have hexp : Complex.exp ((Complex.arg (q * z0) : ℂ) * Complex.I) =
        Complex.exp (((Complex.arg q + Complex.arg z0 : ℝ) : ℂ) * Complex.I) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (q * z0)
      have h2 := Complex.norm_mul_exp_arg_mul_I q
      have h3 := Complex.norm_mul_exp_arg_mul_I z0
      have hprod : (‖q * z0‖ : ℂ) * Complex.exp ((Complex.arg (q * z0) : ℂ) * Complex.I) =
          (‖q * z0‖ : ℂ) * Complex.exp (((Complex.arg q + Complex.arg z0 : ℝ) : ℂ) * Complex.I) := by
        rw [h1, norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
        calc q * z0 = ((‖q‖ : ℂ) * Complex.exp ((Complex.arg q : ℂ) * Complex.I)) *
              ((‖z0‖ : ℂ) * Complex.exp ((Complex.arg z0 : ℂ) * Complex.I)) := by rw [h2, h3]
          _ = _ := by ring
      exact mul_left_cancel₀ hnorm_prod hprod
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    rcases hexp with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hcancel : (Complex.arg (q * z0) : ℂ) = ((Complex.arg q + Complex.arg z0 + k * (2 * π) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ hI
      rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      calc (Complex.arg (q * z0) : ℂ) * Complex.I
          = ((Complex.arg q + Complex.arg z0 : ℝ) : ℂ) * Complex.I + k * (2 * (π : ℂ) * Complex.I) := hk
        _ = ((Complex.arg q : ℂ) + (Complex.arg z0 : ℂ) + (k : ℂ) * (2 * (π : ℂ))) * Complex.I := by
            push_cast; ring
    exact_mod_cast hcancel
  rcases harg_mul with ⟨k, hk⟩
  rw [hw_eq, hscale_arg, hk, harg_q, add_comm (Real.arctan _), h2pi k]

private noncomputable def FEps (p ε : ℝ) (z : ℂ) : ℝ :=
  ‖z‖ ^ p * hEps p ε (Complex.arg z)

private noncomputable def dFEps (p ε : ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  if z = 0 then 0 else
    let r := ‖z‖
    let a := hEps p ε (Complex.arg z)
    let b := hpEps p ε (Complex.arg z)
    (r ^ (p - 2) * (p * a * z.re - b * z.im)) • Complex.reCLM +
    (r ^ (p - 2) * (p * a * z.im + b * z.re)) • Complex.imCLM

private noncomputable def ddFEps (p ε : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  if z = 0 then 0 else
    let r := ‖z‖
    let a := hEps p ε (Complex.arg z)
    let b := hpEps p ε (Complex.arg z)
    let c := hppEps p ε (Complex.arg z)
    let x := z.re / r
    let y := z.im / r
    let α11 := r ^ (p - 2) * (p * (p - 1) * a * x ^ 2 - 2 * (p - 1) * b * x * y + (p * a + c) * y ^ 2)
    let α12 := r ^ (p - 2) * (p * (p - 1) * a * x * y + (p - 1) * b * (x ^ 2 - y ^ 2) - (p * a + c) * x * y)
    let α22 := r ^ (p - 2) * (p * (p - 1) * a * y ^ 2 + 2 * (p - 1) * b * x * y + (p * a + c) * x ^ 2)
    Complex.reCLM.smulRight (α11 • Complex.reCLM + α12 • Complex.imCLM) +
    Complex.imCLM.smulRight (α12 • Complex.reCLM + α22 • Complex.imCLM)

private lemma dFEps_zero (p ε : ℝ) : dFEps p ε 0 = 0 := by simp [dFEps]
private lemma ddFEps_zero (p ε : ℝ) : ddFEps p ε 0 = 0 := by simp [ddFEps]

private lemma norm_dFEps_le {p ε : ℝ} {M0 M1 : ℝ} (hp : 2 < p)
    (h0 : ∀ θ, |hEps p ε θ| ≤ M0) (h1 : ∀ θ, |hpEps p ε θ| ≤ M1) (z : ℂ) :
    ‖dFEps p ε z‖ ≤ (p * M0 + M1) * ‖z‖ ^ (p - 1) := by
  by_cases hz : z = 0
  · subst hz
    simp only [dFEps_zero, norm_zero, zero_rpow (by linarith : p - 1 ≠ 0), mul_zero, le_refl]
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    apply ContinuousLinearMap.opNorm_le_bound _ (by
      have hM0 : 0 ≤ M0 := le_trans (abs_nonneg _) (h0 0)
      have hM1 : 0 ≤ M1 := le_trans (abs_nonneg _) (h1 0)
      positivity)
    intro w
    simp only [dFEps, if_neg hz, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply, Real.norm_eq_abs]
    have hre_eq : (p * hEps p ε (Complex.arg z) * z.re - hpEps p ε (Complex.arg z) * z.im) * w.re +
        (p * hEps p ε (Complex.arg z) * z.im + hpEps p ε (Complex.arg z) * z.re) * w.im =
        p * hEps p ε (Complex.arg z) * (z.re * w.re + z.im * w.im) +
        hpEps p ε (Complex.arg z) * (z.re * w.im - z.im * w.re) := by ring
    have hfactor : ‖z‖ ^ (p - 2) * (p * hEps p ε (Complex.arg z) * z.re -
          hpEps p ε (Complex.arg z) * z.im) * w.re +
        ‖z‖ ^ (p - 2) * (p * hEps p ε (Complex.arg z) * z.im +
          hpEps p ε (Complex.arg z) * z.re) * w.im =
        ‖z‖ ^ (p - 2) * (p * hEps p ε (Complex.arg z) * (z.re * w.re + z.im * w.im) +
          hpEps p ε (Complex.arg z) * (z.re * w.im - z.im * w.re)) := by
      linarith [congrArg (‖z‖ ^ (p - 2) * ·) hre_eq]
    rw [hfactor, abs_mul, abs_of_pos (rpow_pos_of_pos hr _)]
    have hcs1 : |z.re * w.re + z.im * w.im| ≤ ‖z‖ * ‖w‖ := by
      have := Complex.abs_re_le_norm (w * star z)
      simpa [Complex.mul_re, mul_comm, norm_mul] using this
    have hcs2 : |z.re * w.im - z.im * w.re| ≤ ‖z‖ * ‖w‖ := by
      have := Complex.abs_im_le_norm (w * star z)
      have him : (w * star z).im = z.re * w.im - z.im * w.re := by
        simp [Complex.mul_im]; ring
      rw [him, norm_mul, norm_star, mul_comm ‖w‖] at this
      exact this
    have hM0 : 0 ≤ M0 := le_trans (abs_nonneg _) (h0 0)
    have hM1 : 0 ≤ M1 := le_trans (abs_nonneg _) (h1 0)
    have htri : |p * hEps p ε (Complex.arg z) * (z.re * w.re + z.im * w.im) +
        hpEps p ε (Complex.arg z) * (z.re * w.im - z.im * w.re)| ≤
        (p * M0 + M1) * (‖z‖ * ‖w‖) := by
      calc _ ≤ |p * hEps p ε (Complex.arg z) * (z.re * w.re + z.im * w.im)| +
              |hpEps p ε (Complex.arg z) * (z.re * w.im - z.im * w.re)| := abs_add_le _ _
        _ = p * |hEps p ε (Complex.arg z)| * |z.re * w.re + z.im * w.im| +
              |hpEps p ε (Complex.arg z)| * |z.re * w.im - z.im * w.re| := by
              simp [abs_mul, abs_of_pos (by linarith : 0 < p)]
        _ ≤ p * M0 * (‖z‖ * ‖w‖) + M1 * (‖z‖ * ‖w‖) := by
              gcongr
              · exact h0 _
              · exact h1 _
        _ = _ := by ring
    calc ‖z‖ ^ (p - 2) * |p * hEps p ε (Complex.arg z) * (z.re * w.re + z.im * w.im) +
            hpEps p ε (Complex.arg z) * (z.re * w.im - z.im * w.re)|
        ≤ ‖z‖ ^ (p - 2) * ((p * M0 + M1) * (‖z‖ * ‖w‖)) :=
          mul_le_mul_of_nonneg_left htri (rpow_nonneg hr.le _)
      _ = (p * M0 + M1) * (‖z‖ ^ (p - 2) * ‖z‖ ^ (1 : ℝ)) * ‖w‖ := by rw [rpow_one]; ring
      _ = (p * M0 + M1) * ‖z‖ ^ (p - 1) * ‖w‖ := by rw [← rpow_add hr]; ring_nf

private lemma bilin_bound_helper {S m11 m12 m22 : ℝ} {v w : ℂ}
    (hS : 0 ≤ S) (h11 : |m11| ≤ S) (h12 : |m12| ≤ S) (h22 : |m22| ≤ S) :
    |v.re * (m11 * w.re + m12 * w.im) + v.im * (m12 * w.re + m22 * w.im)| ≤
      2 * S * ‖v‖ * ‖w‖ := by
  have hv1 : |v.re| + |v.im| ≤ √2 * ‖v‖ := by
    have hnv : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hnv]
    nlinarith [sq_abs v.re, sq_abs v.im, sq_nonneg (|v.re| - |v.im|)]
  have hw1 : |w.re| + |w.im| ≤ √2 * ‖w‖ := by
    have hnw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hnw]
    nlinarith [sq_abs w.re, sq_abs w.im, sq_nonneg (|w.re| - |w.im|)]
  have hr1 : |m11 * w.re + m12 * w.im| ≤ S * |w.re| + S * |w.im| := by
    calc |m11 * w.re + m12 * w.im| ≤ |m11 * w.re| + |m12 * w.im| := abs_add_le _ _
      _ = |m11| * |w.re| + |m12| * |w.im| := by rw [abs_mul, abs_mul]
      _ ≤ S * |w.re| + S * |w.im| := add_le_add
          (mul_le_mul_of_nonneg_right h11 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right h12 (abs_nonneg _))
  have hr2 : |m12 * w.re + m22 * w.im| ≤ S * |w.re| + S * |w.im| := by
    calc |m12 * w.re + m22 * w.im| ≤ |m12 * w.re| + |m22 * w.im| := abs_add_le _ _
      _ = |m12| * |w.re| + |m22| * |w.im| := by rw [abs_mul, abs_mul]
      _ ≤ S * |w.re| + S * |w.im| := add_le_add
          (mul_le_mul_of_nonneg_right h12 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right h22 (abs_nonneg _))
  calc |v.re * (m11 * w.re + m12 * w.im) + v.im * (m12 * w.re + m22 * w.im)|
      ≤ |v.re * (m11 * w.re + m12 * w.im)| + |v.im * (m12 * w.re + m22 * w.im)| := abs_add_le _ _
    _ = |v.re| * |m11 * w.re + m12 * w.im| + |v.im| * |m12 * w.re + m22 * w.im| := by rw [abs_mul, abs_mul]
    _ ≤ |v.re| * (S * |w.re| + S * |w.im|) + |v.im| * (S * |w.re| + S * |w.im|) :=
        add_le_add (mul_le_mul_of_nonneg_left hr1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left hr2 (abs_nonneg _))
    _ = S * ((|v.re| + |v.im|) * (|w.re| + |w.im|)) := by ring
    _ ≤ S * ((√2 * ‖v‖) * (√2 * ‖w‖)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hv1 hw1 (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))) hS
    _ = S * ((√2 * √2) * ‖v‖ * ‖w‖) := by ring
    _ = 2 * S * ‖v‖ * ‖w‖ := by rw [mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

private lemma norm_ddFEps_le {p ε : ℝ} {M0 M1 M2 : ℝ} (hp : 2 < p)
    (h0 : ∀ θ, |hEps p ε θ| ≤ M0) (h1 : ∀ θ, |hpEps p ε θ| ≤ M1)
    (h2 : ∀ θ, |hppEps p ε θ| ≤ M2) (z : ℂ) :
    ‖ddFEps p ε z‖ ≤ (2 * p ^ 2 * M0 + 4 * p * M1 + 2 * M2) * ‖z‖ ^ (p - 2) := by
  have hM0 : 0 ≤ M0 := le_trans (abs_nonneg _) (h0 0)
  have hM1 : 0 ≤ M1 := le_trans (abs_nonneg _) (h1 0)
  have hM2 : 0 ≤ M2 := le_trans (abs_nonneg _) (h2 0)
  by_cases hz : z = 0
  · subst hz
    rw [ddFEps_zero, norm_zero, zero_rpow (by linarith : p - 2 ≠ 0), mul_zero]
    exact le_of_eq (norm_zero (E := ℂ →L[ℝ] ℂ →L[ℝ] ℝ))
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hK : 0 ≤ (2 * p ^ 2 * M0 + 4 * p * M1 + 2 * M2) * ‖z‖ ^ (p - 2) := by
      have hrp : 0 ≤ ‖z‖ ^ (p - 2) := rpow_nonneg hr.le _
      have hp0 : 0 ≤ p := by linarith
      nlinarith [mul_nonneg (sq_nonneg p) hM0, mul_nonneg hp0 hM1, hM2]
    have hp1_nn : 0 ≤ p - 1 := by linarith
    have hp0_nn : 0 ≤ p := by linarith
    have hpp1_nn : 0 ≤ p * (p - 1) := mul_nonneg hp0_nn hp1_nn
    apply ContinuousLinearMap.opNorm_le_bound _ hK
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (norm_nonneg v))
    intro w
    simp only [ddFEps, if_neg hz, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply, Real.norm_eq_abs]
    set a := hEps p ε (Complex.arg z)
    set b := hpEps p ε (Complex.arg z)
    set c := hppEps p ε (Complex.arg z)
    set x := z.re / ‖z‖
    set y := z.im / ‖z‖
    have hx : |x| ≤ 1 := by
      simp only [x, abs_div, abs_of_pos hr]; exact (div_le_one hr).mpr (Complex.abs_re_le_norm z)
    have hy : |y| ≤ 1 := by
      simp only [y, abs_div, abs_of_pos hr]; exact (div_le_one hr).mpr (Complex.abs_im_le_norm z)
    have ha := h0 (Complex.arg z)
    have hb := h1 (Complex.arg z)
    have hc := h2 (Complex.arg z)
    have hB :
        |‖z‖ ^ (p - 2) * (p * (p - 1) * a * x ^ 2 - 2 * (p - 1) * b * x * y + (p * a + c) * y ^ 2)| ≤
          (p ^ 2 * M0 + 2 * p * M1 + M2) * ‖z‖ ^ (p - 2) := by
      rw [abs_mul, abs_of_pos (rpow_pos_of_pos hr _), mul_comm _ (‖z‖ ^ (p - 2))]
      apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hr.le _)
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, hx, abs_nonneg x]
      have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, hy, abs_nonneg y]
      have hxy : |x * y| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y, hx, hy]
      calc |p * (p - 1) * a * x ^ 2 - 2 * (p - 1) * b * x * y + (p * a + c) * y ^ 2|
          ≤ |p * (p - 1) * a * x ^ 2| + |2 * (p - 1) * b * (x * y)| + |(p * a + c) * y ^ 2| := by
              have t1 := abs_add_le (p * (p - 1) * a * x ^ 2 - 2 * (p - 1) * b * x * y) ((p * a + c) * y ^ 2)
              have t2 := abs_sub (p * (p - 1) * a * x ^ 2) (2 * (p - 1) * b * x * y)
              have heq_t : 2 * (p - 1) * b * x * y = 2 * (p - 1) * b * (x * y) := by ring
              rw [heq_t] at t1 t2 ⊢
              linarith
        _ ≤ p * (p - 1) * M0 * 1 + 2 * (p - 1) * M1 * 1 + (p * M0 + M2) * 1 := by
              gcongr
              · rw [abs_mul, abs_mul, abs_of_nonneg hpp1_nn, abs_of_nonneg (sq_nonneg x)]
                exact mul_le_mul (mul_le_mul_of_nonneg_left ha hpp1_nn) hx2 (sq_nonneg x) (mul_nonneg hpp1_nn hM0)
              · rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * (p - 1))]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by linarith)) hxy (abs_nonneg _) (mul_nonneg (by linarith) hM1)
              · rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
                have hp_ac : |p * a + c| ≤ p * M0 + M2 := by
                  calc _ ≤ |p * a| + |c| := abs_add_le _ _
                    _ = p * |a| + |c| := by rw [abs_mul, abs_of_pos (by linarith)]
                    _ ≤ p * M0 + M2 := by gcongr
                exact mul_le_mul hp_ac hy2 (sq_nonneg y) (add_nonneg (mul_nonneg hp0_nn hM0) hM2)
        _ ≤ p ^ 2 * M0 + 2 * p * M1 + M2 := by nlinarith [mul_nonneg hp0_nn hM0]
    have hB12 :
        |‖z‖ ^ (p - 2) * (p * (p - 1) * a * x * y + (p - 1) * b * (x ^ 2 - y ^ 2) - (p * a + c) * x * y)| ≤
          (p ^ 2 * M0 + 2 * p * M1 + M2) * ‖z‖ ^ (p - 2) := by
      rw [abs_mul, abs_of_pos (rpow_pos_of_pos hr _), mul_comm _ (‖z‖ ^ (p - 2))]
      apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hr.le _)
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, hx, abs_nonneg x]
      have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, hy, abs_nonneg y]
      have hxy : |x * y| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y, hx, hy]
      have hdiff : |x ^ 2 - y ^ 2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg y]⟩
      calc |p * (p - 1) * a * x * y + (p - 1) * b * (x ^ 2 - y ^ 2) - (p * a + c) * x * y|
          ≤ |p * (p - 1) * a * (x * y)| + |(p - 1) * b * (x ^ 2 - y ^ 2)| + |(p * a + c) * (x * y)| := by
              have t1 := abs_sub (p * (p - 1) * a * (x * y) + (p - 1) * b * (x ^ 2 - y ^ 2)) ((p * a + c) * (x * y))
              have t2 := abs_add_le (p * (p - 1) * a * (x * y)) ((p - 1) * b * (x ^ 2 - y ^ 2))
              have hrew : p * (p - 1) * a * x * y + (p - 1) * b * (x ^ 2 - y ^ 2) - (p * a + c) * x * y =
                  p * (p - 1) * a * (x * y) + (p - 1) * b * (x ^ 2 - y ^ 2) - (p * a + c) * (x * y) := by ring
              rw [hrew]; linarith
        _ ≤ p * (p - 1) * M0 * 1 + (p - 1) * M1 * 1 + (p * M0 + M2) * 1 := by
              gcongr
              · rw [abs_mul, abs_mul, abs_of_nonneg hpp1_nn]
                exact mul_le_mul (mul_le_mul_of_nonneg_left ha hpp1_nn) hxy (abs_nonneg _) (mul_nonneg hpp1_nn hM0)
              · rw [abs_mul, abs_mul, abs_of_nonneg hp1_nn]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hb hp1_nn) hdiff (abs_nonneg _) (mul_nonneg hp1_nn hM1)
              · rw [abs_mul]
                have hp_ac : |p * a + c| ≤ p * M0 + M2 := by
                  calc _ ≤ |p * a| + |c| := abs_add_le _ _
                    _ = p * |a| + |c| := by rw [abs_mul, abs_of_pos (by linarith)]
                    _ ≤ p * M0 + M2 := by gcongr
                exact mul_le_mul hp_ac hxy (abs_nonneg _) (add_nonneg (mul_nonneg hp0_nn hM0) hM2)
        _ ≤ p ^ 2 * M0 + 2 * p * M1 + M2 := by nlinarith [mul_nonneg hp0_nn hM0, mul_nonneg hp0_nn hM1]
    have hB22 :
        |‖z‖ ^ (p - 2) * (p * (p - 1) * a * y ^ 2 + 2 * (p - 1) * b * x * y + (p * a + c) * x ^ 2)| ≤
          (p ^ 2 * M0 + 2 * p * M1 + M2) * ‖z‖ ^ (p - 2) := by
      rw [abs_mul, abs_of_pos (rpow_pos_of_pos hr _), mul_comm _ (‖z‖ ^ (p - 2))]
      apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hr.le _)
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, hx, abs_nonneg x]
      have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, hy, abs_nonneg y]
      have hxy : |x * y| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y, hx, hy]
      calc |p * (p - 1) * a * y ^ 2 + 2 * (p - 1) * b * x * y + (p * a + c) * x ^ 2|
          ≤ |p * (p - 1) * a * y ^ 2| + |2 * (p - 1) * b * (x * y)| + |(p * a + c) * x ^ 2| := by
              have t1 := abs_add_le (p * (p - 1) * a * y ^ 2 + 2 * (p - 1) * b * (x * y)) ((p * a + c) * x ^ 2)
              have t2 := abs_add_le (p * (p - 1) * a * y ^ 2) (2 * (p - 1) * b * (x * y))
              have hrew : p * (p - 1) * a * y ^ 2 + 2 * (p - 1) * b * x * y + (p * a + c) * x ^ 2 =
                  p * (p - 1) * a * y ^ 2 + 2 * (p - 1) * b * (x * y) + (p * a + c) * x ^ 2 := by ring
              rw [hrew]; linarith
        _ ≤ p * (p - 1) * M0 * 1 + 2 * (p - 1) * M1 * 1 + (p * M0 + M2) * 1 := by
              gcongr
              · rw [abs_mul, abs_mul, abs_of_nonneg hpp1_nn, abs_of_nonneg (sq_nonneg y)]
                exact mul_le_mul (mul_le_mul_of_nonneg_left ha hpp1_nn) hy2 (sq_nonneg y) (mul_nonneg hpp1_nn hM0)
              · rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * (p - 1))]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by linarith)) hxy (abs_nonneg _) (mul_nonneg (by linarith) hM1)
              · rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
                have hp_ac : |p * a + c| ≤ p * M0 + M2 := by
                  calc _ ≤ |p * a| + |c| := abs_add_le _ _
                    _ = p * |a| + |c| := by rw [abs_mul, abs_of_pos (by linarith)]
                    _ ≤ p * M0 + M2 := by gcongr
                exact mul_le_mul hp_ac hx2 (sq_nonneg x) (add_nonneg (mul_nonneg hp0_nn hM0) hM2)
        _ ≤ p ^ 2 * M0 + 2 * p * M1 + M2 := by nlinarith [mul_nonneg hp0_nn hM0]
    have hS : 0 ≤ (p ^ 2 * M0 + 2 * p * M1 + M2) * ‖z‖ ^ (p - 2) :=
      mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg p) hM0) (mul_nonneg (by linarith) hM1)) hM2)
        (rpow_nonneg hr.le _)
    have hres := bilin_bound_helper (v := v) (w := w) hS hB hB12 hB22
    have heq2 : 2 * ((p ^ 2 * M0 + 2 * p * M1 + M2) * ‖z‖ ^ (p - 2)) * ‖v‖ * ‖w‖ =
        (2 * p ^ 2 * M0 + 4 * p * M1 + 2 * M2) * ‖z‖ ^ (p - 2) * ‖v‖ * ‖w‖ := by ring
    exact hres.trans_eq heq2

private lemma hasFDerivAt_arg_local {z0 : ℂ} (hz0 : z0 ≠ 0) :
    HasFDerivAt (fun w : ℂ => Complex.arg z0 +
      Real.arctan ((w * star z0).im / (w * star z0).re))
      ((‖z0‖ ^ 2)⁻¹ • ((-z0.im) • Complex.reCLM + z0.re • Complex.imCLM)) z0 := by
  have hr2 : 0 < ‖z0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
  have hre0 : (z0 * star z0).re = ‖z0‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have him0 : (z0 * star z0).im = 0 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
  have hmul_re : HasFDerivAt (fun w : ℂ => (w * star z0).re)
      (z0.re • Complex.reCLM + z0.im • Complex.imCLM) z0 := by
    have heq : (fun w : ℂ => (w * star z0).re) = fun w => z0.re * w.re + z0.im * w.im := by
      ext w; simp [Complex.mul_re]; ring
    rw [heq]
    exact (Complex.reCLM.hasFDerivAt.const_mul z0.re).add (Complex.imCLM.hasFDerivAt.const_mul z0.im)
  have hmul_im : HasFDerivAt (fun w : ℂ => (w * star z0).im)
      ((-z0.im) • Complex.reCLM + z0.re • Complex.imCLM) z0 := by
    have heq : (fun w : ℂ => (w * star z0).im) = fun w => (-z0.im) * w.re + z0.re * w.im := by
      ext w; simp [Complex.mul_im]; ring
    rw [heq]
    exact (Complex.reCLM.hasFDerivAt.const_mul (-z0.im)).add (Complex.imCLM.hasFDerivAt.const_mul z0.re)
  have hinv_re : HasFDerivAt (fun w : ℂ => ((w * star z0).re)⁻¹)
      ((-((z0 * star z0).re ^ 2)⁻¹) • (z0.re • Complex.reCLM + z0.im • Complex.imCLM)) z0 :=
    (hasDerivAt_inv (by rw [hre0]; exact hr2.ne')).comp_hasFDerivAt z0 hmul_re
  have hdiv_raw := hmul_im.mul hinv_re
  have hdiv : HasFDerivAt (fun w : ℂ => (w * star z0).im / (w * star z0).re)
      ((z0 * star z0).im • ((-((z0 * star z0).re ^ 2)⁻¹) • (z0.re • Complex.reCLM + z0.im • Complex.imCLM)) +
        ((z0 * star z0).re)⁻¹ • ((-z0.im) • Complex.reCLM + z0.re • Complex.imCLM)) z0 :=
    hdiv_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => div_eq_mul_inv _ _)
  have hatan := (Real.hasDerivAt_arctan ((z0 * star z0).im / (z0 * star z0).re)).comp_hasFDerivAt z0 hdiv
  have hadd := hatan.const_add (Complex.arg z0)
  refine hadd.congr_fderiv ?_
  ext w
  simp only [hre0, him0, zero_div, zero_pow two_ne_zero, add_zero, div_one, one_mul,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
    zero_mul]
  field_simp [hr2.ne']
  ring

private lemma hasFDerivAt_norm_rpow {q : ℝ} {z0 : ℂ} (hz0 : z0 ≠ 0) :
    HasFDerivAt (fun w : ℂ => ‖w‖ ^ q)
      ((q * ‖z0‖ ^ (q - 2)) • (z0.re • Complex.reCLM + z0.im • Complex.imCLM)) z0 := by
  have hr : 0 < ‖z0‖ := norm_pos_iff.mpr hz0
  have hns : (fun w : ℂ => ‖w‖ ^ q) = fun w => (w.re ^ 2 + w.im ^ 2) ^ (q / 2) := by
    ext w
    have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hsq, ← rpow_natCast ‖w‖ 2, ← rpow_mul (norm_nonneg w)]
    congr 1; push_cast; ring
  rw [hns]
  have hpos : z0.re ^ 2 + z0.im ^ 2 = ‖z0‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hd_sq : HasFDerivAt (fun w : ℂ => w.re ^ 2 + w.im ^ 2)
      ((2 * z0.re) • Complex.reCLM + (2 * z0.im) • Complex.imCLM) z0 := by
    have h1 := (Complex.reCLM.hasFDerivAt (x := z0)).pow 2
    have h2 := (Complex.imCLM.hasFDerivAt (x := z0)).pow 2
    exact (h1.add h2).congr_fderiv (by ext w; simp [pow_one])
  have hd := (Real.hasDerivAt_rpow_const (p := q / 2)
    (Or.inl (by rw [hpos]; exact (sq_pos_of_pos hr).ne'))).comp_hasFDerivAt z0 hd_sq
  refine hd.congr_fderiv ?_
  ext w
  simp only [hpos, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
  have hpow : (‖z0‖ ^ 2) ^ (q / 2 - 1) = ‖z0‖ ^ (q - 2) := by
    rw [← rpow_natCast ‖z0‖ 2, ← rpow_mul hr.le]; ring_nf
  rw [hpow]; ring

private lemma hasFDerivAt_FEps {p ε : ℝ} (hp : 2 < p) (z : ℂ) :
    HasFDerivAt (FEps p ε) (dFEps p ε z) z := by
  by_cases hz : z = 0
  · subst hz
    rw [dFEps_zero, hasFDerivAt_iff_isLittleO]
    have hM0 : 0 ≤ cotAlpha p := (cotAlpha_pos hp).le
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hr_lt : ∃ δ > 0, ∀ w : ℂ, ‖w‖ < δ → cotAlpha p * ‖w‖ ^ (p - 1) ≤ c := by
      have ht : Tendsto (fun r : ℝ => cotAlpha p * r ^ (p - 1)) (𝓝 0) (𝓝 0) := by
        simpa [zero_rpow (by linarith : p - 1 ≠ 0)] using
          ((continuous_rpow_const (by linarith : 0 ≤ p - 1)).tendsto 0).const_mul (cotAlpha p)
      rcases Metric.tendsto_nhds_nhds.mp ht c hc with ⟨δ, hδ, hδs⟩
      refine ⟨δ, hδ, fun w hw => ?_⟩
      have h1 := hδs (show dist ‖w‖ 0 < δ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg w)] using hw)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1.le
    rcases hr_lt with ⟨δ, hδ, hδs⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    simp only [FEps, norm_zero, zero_rpow (by linarith : p ≠ 0), zero_mul, sub_zero,
      ContinuousLinearMap.zero_apply, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (rpow_nonneg (norm_nonneg w) p)]
    have hbd : |hEps p ε (Complex.arg w)| ≤ cotAlpha p := by
      by_cases hε0 : 0 < ε
      · have := hEps_bounds hp hε0
        unfold hEps
        rw [abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < 2 * ε))]
        have hle : |∫ u in (Complex.arg w - ε)..(Complex.arg w + ε), h p u| ≤
            cotAlpha p * |(Complex.arg w + ε) - (Complex.arg w - ε)| := by
          have h0 := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := Complex.arg w - ε) (b := Complex.arg w + ε) (C := cotAlpha p) (f := h p)
            (fun u _ => by rw [Real.norm_eq_abs]; exact h_bound hp u)
          rwa [Real.norm_eq_abs] at h0
        have hlen : |(Complex.arg w + ε) - (Complex.arg w - ε)| = 2 * ε := by
          rw [show (Complex.arg w + ε) - (Complex.arg w - ε) = 2 * ε by ring, abs_of_pos (by linarith)]
        rw [hlen] at hle
        calc (2 * ε)⁻¹ * _ ≤ (2 * ε)⁻¹ * (cotAlpha p * (2 * ε)) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (by linarith))
          _ = cotAlpha p := by field_simp [hε0.ne']
      · unfold hEps
        rcases eq_or_lt_of_le (not_lt.mp hε0) with rfl | hneg
        · simp [hM0]
        · rw [abs_mul, abs_of_neg (inv_lt_zero.mpr (by linarith : 2 * ε < 0))]
          have hle : |∫ u in (Complex.arg w - ε)..(Complex.arg w + ε), h p u| ≤
              cotAlpha p * |(Complex.arg w + ε) - (Complex.arg w - ε)| := by
            have h0 := intervalIntegral.norm_integral_le_of_norm_le_const
              (a := Complex.arg w - ε) (b := Complex.arg w + ε) (C := cotAlpha p) (f := h p)
              (fun u _ => by rw [Real.norm_eq_abs]; exact h_bound hp u)
            rwa [Real.norm_eq_abs] at h0
          have hlen : |(Complex.arg w + ε) - (Complex.arg w - ε)| = -(2 * ε) := by
            rw [show (Complex.arg w + ε) - (Complex.arg w - ε) = 2 * ε by ring, abs_of_neg (by linarith)]
          rw [hlen] at hle
          calc -(2 * ε)⁻¹ * _ ≤ -(2 * ε)⁻¹ * (cotAlpha p * -(2 * ε)) :=
                mul_le_mul_of_nonneg_left hle (by have := inv_lt_zero.mpr (by linarith : 2 * ε < 0); linarith)
            _ = cotAlpha p := by field_simp [hneg.ne]
    by_cases hw0 : w = 0
    · subst hw0; simp [zero_rpow (by linarith : p ≠ 0)]
    · have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      calc ‖w‖ ^ p * |hEps p ε (Complex.arg w)|
          ≤ ‖w‖ ^ p * cotAlpha p := mul_le_mul_of_nonneg_left hbd (rpow_nonneg hwp.le p)
        _ = (cotAlpha p * ‖w‖ ^ (p - 1)) * ‖w‖ := by
            rw [show p = (p - 1) + 1 by ring, rpow_add hwp, rpow_one]; ring
        _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right (hδs w hw) hwp.le
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set locH : ℂ → ℝ := fun w => hEps p ε (Complex.arg z +
      Real.arctan ((w * star z).im / (w * star z).re))
    have hre_pos : 0 < (z * star z).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      exact sq_pos_of_pos hr
    have hopen : ∀ᶠ w in 𝓝 z, 0 < (w * star z).re :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))).mem_nhds hre_pos
    have heq : FEps p ε =ᶠ[𝓝 z] fun w => ‖w‖ ^ p * locH w :=
      Filter.Eventually.mono hopen fun w hw => by
        simp only [FEps, locH]
        rw [periodic_arg_shift hEps_periodic hz hw]
    have hval0 : Complex.arg z + Real.arctan ((z * star z).im / (z * star z).re) = Complex.arg z := by
      have him0 : (z * star z).im = 0 := by rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
      rw [him0, zero_div, Real.arctan_zero, add_zero]
    have hd_locH : HasFDerivAt locH
        ((hpEps p ε (Complex.arg z) * (‖z‖ ^ 2)⁻¹) •
          ((-z.im) • Complex.reCLM + z.re • Complex.imCLM)) z := by
      have harg := hasFDerivAt_arg_local hz
      have hd_h := hasDerivAt_hEps (ε := ε) hp (Complex.arg z)
      rw [← hval0] at hd_h
      have hcomp := hd_h.comp_hasFDerivAt z harg
      refine hcomp.congr_fderiv ?_
      ext w
      simp only [hval0, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
        smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
      ring
    have hd_r := hasFDerivAt_norm_rpow (q := p) hz
    have hd_prod := (hd_r.mul hd_locH).congr_of_eventuallyEq heq
    refine hd_prod.congr_fderiv ?_
    ext w
    simp only [dFEps, if_neg hz, locH, hval0, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
    have hpow : ‖z‖ ^ p * (‖z‖ ^ 2)⁻¹ = ‖z‖ ^ (p - 2) := by
      rw [← rpow_natCast ‖z‖ 2, ← rpow_neg hr.le, ← rpow_add hr]; ring_nf
    linear_combination (hpEps p ε (Complex.arg z) * (-z.im * w.re + z.re * w.im)) * hpow

private lemma hasFDerivAt_dFEps_comp_basis {p ε : ℝ} (hp : 2 < p) {z : ℂ} (hz : z ≠ 0) (j : Bool) :
    HasFDerivAt (fun w : ℂ => dFEps p ε w (if j then 1 else Complex.I))
      (ContinuousLinearMap.flip (ddFEps p ε z) (if j then 1 else Complex.I)) z := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hre_pos : 0 < (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    exact sq_pos_of_pos hr
  have hopen : ∀ᶠ w in 𝓝 z, 0 < (w * star z).re ∧ w ≠ 0 :=
    Filter.inter_mem
      ((isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))).mem_nhds hre_pos)
      (isOpen_ne.mem_nhds hz)
  set locA : ℂ → ℝ := fun w => hEps p ε (Complex.arg z + Real.arctan ((w * star z).im / (w * star z).re))
  set locB : ℂ → ℝ := fun w => hpEps p ε (Complex.arg z + Real.arctan ((w * star z).im / (w * star z).re))
  have hval0 : Complex.arg z + Real.arctan ((z * star z).im / (z * star z).re) = Complex.arg z := by
    have him0 : (z * star z).im = 0 := by rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
    rw [him0, zero_div, Real.arctan_zero, add_zero]
  have hd_arg := hasFDerivAt_arg_local hz
  have hd_A : HasFDerivAt locA
      ((hpEps p ε (Complex.arg z) * (‖z‖ ^ 2)⁻¹) • ((-z.im) • Complex.reCLM + z.re • Complex.imCLM)) z := by
    have h1 := hasDerivAt_hEps (ε := ε) hp (Complex.arg z)
    rw [← hval0] at h1
    refine (h1.comp_hasFDerivAt z hd_arg).congr_fderiv ?_
    ext w; simp only [hval0, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]; ring
  have hd_B : HasFDerivAt locB
      ((hppEps p ε (Complex.arg z) * (‖z‖ ^ 2)⁻¹) • ((-z.im) • Complex.reCLM + z.re • Complex.imCLM)) z := by
    have h1 := hasDerivAt_hpEps (ε := ε) hp (Complex.arg z)
    rw [← hval0] at h1
    refine (h1.comp_hasFDerivAt z hd_arg).congr_fderiv ?_
    ext w; simp only [hval0, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]; ring
  have hd_r := hasFDerivAt_norm_rpow (q := p - 2) hz
  have hpow2 : ‖z‖ ^ (p - 2 - 2) = ‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹ := by
    rw [← rpow_natCast ‖z‖ 2, ← rpow_neg hr.le, ← rpow_add hr]; ring_nf
  have hnr : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  cases j
  · -- w ↦ dFEps w I = ‖w‖^(p-2) * (p * a * w.im + b * w.re)
    have heq : (fun w => dFEps p ε w Complex.I) =ᶠ[𝓝 z]
        fun w => ‖w‖ ^ (p - 2) * (p * locA w * w.im + locB w * w.re) :=
      Filter.Eventually.mono hopen fun w ⟨hw1, hw2⟩ => by
        simp only [dFEps, if_neg hw2, locA, locB, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
        rw [periodic_arg_shift hEps_periodic hz hw1, periodic_arg_shift hpEps_periodic hz hw1]
    have hd_in := ((hd_A.const_mul p).mul Complex.imCLM.hasFDerivAt).add
      (hd_B.mul Complex.reCLM.hasFDerivAt)
    have hd_tot := (hd_r.mul hd_in).congr_of_eventuallyEq heq
    refine hd_tot.congr_fderiv ?_
    ext v
    have hval0_s : Complex.arg z + Real.arctan ((star z * z).im / (star z * z).re) = Complex.arg z := by
      rw [mul_comm (star z) z, hval0]
    simp only [ddFEps, if_neg hz, locA, locB, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply, hpow2, ← div_eq_mul_inv, hval0, hval0_s]
    set a := hEps p ε (Complex.arg z)
    set b := hpEps p ε (Complex.arg z)
    set c := hppEps p ε (Complex.arg z)
    have hcoeff_re :
        (p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * z.re * (p * a * z.im + b * z.re) +
          ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * -z.im) * z.im + (c * (‖z‖ ^ 2)⁻¹ * -z.im * z.re + b)) =
        ‖z‖ ^ (p - 2) * (p * (p - 1) * a * (z.re / ‖z‖) * (z.im / ‖z‖) +
          (p - 1) * b * ((z.re / ‖z‖) ^ 2 - (z.im / ‖z‖) ^ 2) - (p * a + c) * (z.re / ‖z‖) * (z.im / ‖z‖)) := by
      field_simp [hr.ne']
      rw [← hnr]; ring
    have hcoeff_im :
        (p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * z.im * (p * a * z.im + b * z.re) +
          ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * z.re) * z.im + p * a + c * (‖z‖ ^ 2)⁻¹ * z.re * z.re) =
        ‖z‖ ^ (p - 2) * (p * (p - 1) * a * (z.im / ‖z‖) ^ 2 +
          2 * (p - 1) * b * (z.re / ‖z‖) * (z.im / ‖z‖) + (p * a + c) * (z.re / ‖z‖) ^ 2) := by
      field_simp [hr.ne']
      rw [← hnr]; ring
    calc _ = (p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * (p * a * z.im + b * z.re) * (z.re * v.re + z.im * v.im) +
              ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * (-z.im * v.re + z.re * v.im)) * z.im +
                p * a * v.im + c * (‖z‖ ^ 2)⁻¹ * (-z.im * v.re + z.re * v.im) * z.re + b * v.re) := by ring
      _ = v.re * ((p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * z.re * (p * a * z.im + b * z.re) +
              ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * -z.im) * z.im + (c * (‖z‖ ^ 2)⁻¹ * -z.im * z.re + b))) +
            v.im * ((p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * z.im * (p * a * z.im + b * z.re) +
              ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * z.re) * z.im + p * a + c * (‖z‖ ^ 2)⁻¹ * z.re * z.re)) := by ring
      _ = _ := by
        rw [hcoeff_re, hcoeff_im]
        simp only [Bool.false_eq_true, ↓reduceIte, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
        ring
  · -- w ↦ dFEps w 1 = ‖w‖^(p-2) * (p * a * w.re - b * w.im)
    have heq : (fun w => dFEps p ε w 1) =ᶠ[𝓝 z]
        fun w => ‖w‖ ^ (p - 2) * (p * locA w * w.re - locB w * w.im) :=
      Filter.Eventually.mono hopen fun w ⟨hw1, hw2⟩ => by
        simp only [dFEps, if_neg hw2, locA, locB, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
          Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero]
        rw [periodic_arg_shift hEps_periodic hz hw1, periodic_arg_shift hpEps_periodic hz hw1]
    have hd_in := ((hd_A.const_mul p).mul Complex.reCLM.hasFDerivAt).sub
      (hd_B.mul Complex.imCLM.hasFDerivAt)
    have hd_tot := (hd_r.mul hd_in).congr_of_eventuallyEq heq
    refine hd_tot.congr_fderiv ?_
    ext v
    have hval0_s : Complex.arg z + Real.arctan ((star z * z).im / (star z * z).re) = Complex.arg z := by
      rw [mul_comm (star z) z, hval0]
    simp only [ddFEps, if_neg hz, locA, locB, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply, hpow2, ← div_eq_mul_inv, hval0, hval0_s]
    set a := hEps p ε (Complex.arg z)
    set b := hpEps p ε (Complex.arg z)
    set c := hppEps p ε (Complex.arg z)
    have hcoeff_re :
        (p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * z.re * (p * a * z.re - b * z.im) +
          ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * -z.im) * z.re + p * a - c * (‖z‖ ^ 2)⁻¹ * -z.im * z.im) =
        ‖z‖ ^ (p - 2) * (p * (p - 1) * a * (z.re / ‖z‖) ^ 2 -
          2 * (p - 1) * b * (z.re / ‖z‖) * (z.im / ‖z‖) + (p * a + c) * (z.im / ‖z‖) ^ 2) := by
      field_simp [hr.ne']
      rw [← hnr]; ring
    have hcoeff_im :
        (p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * z.im * (p * a * z.re - b * z.im) +
          ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * z.re) * z.re - (c * (‖z‖ ^ 2)⁻¹ * z.re * z.im + b)) =
        ‖z‖ ^ (p - 2) * (p * (p - 1) * a * (z.re / ‖z‖) * (z.im / ‖z‖) +
          (p - 1) * b * ((z.re / ‖z‖) ^ 2 - (z.im / ‖z‖) ^ 2) - (p * a + c) * (z.re / ‖z‖) * (z.im / ‖z‖)) := by
      field_simp [hr.ne']
      rw [← hnr]; ring
    calc _ = (p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * (p * a * z.re - b * z.im) * (z.re * v.re + z.im * v.im) +
              ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * (-z.im * v.re + z.re * v.im)) * z.re +
                p * a * v.re - (c * (‖z‖ ^ 2)⁻¹ * (-z.im * v.re + z.re * v.im) * z.im + b * v.im)) := by ring
      _ = v.re * ((p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * z.re * (p * a * z.re - b * z.im) +
              ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * -z.im) * z.re + p * a - c * (‖z‖ ^ 2)⁻¹ * -z.im * z.im)) +
            v.im * ((p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * z.im * (p * a * z.re - b * z.im) +
              ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * z.re) * z.re - (c * (‖z‖ ^ 2)⁻¹ * z.re * z.im + b))) := by ring
      _ = _ := by
        rw [hcoeff_re, hcoeff_im]
        simp only [Bool.false_eq_true, ↓reduceIte, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
        ring

private lemma hasFDerivAt_dFEps {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) (z : ℂ) :
    HasFDerivAt (dFEps p ε) (ddFEps p ε z) z := by
  rcases hEps_bounds hp hε with ⟨M0, M1, M2, hM0, hM1, hM2, hb0, hb1, hb2⟩
  by_cases hz : z = 0
  · subst hz
    rw [ddFEps_zero, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have ht : Tendsto (fun r : ℝ => (p * M0 + M1) * r ^ (p - 2)) (𝓝 0) (𝓝 0) := by
      simpa [zero_rpow (by linarith : p - 2 ≠ 0)] using
        ((continuous_rpow_const (by linarith : 0 ≤ p - 2)).tendsto 0).const_mul (p * M0 + M1)
    rcases Metric.tendsto_nhds_nhds.mp ht c hc with ⟨δ, hδ, hδs⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    simp only [dFEps_zero, sub_zero, ContinuousLinearMap.zero_apply]
    have h1 := norm_dFEps_le hp hb0 hb1 w
    have h2 : (p * M0 + M1) * ‖w‖ ^ (p - 2) ≤ c := by
      have := hδs (show dist ‖w‖ 0 < δ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg w)] using hw)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this.le
    by_cases hw0 : w = 0
    · subst hw0; simp [dFEps_zero]
    · have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      calc ‖dFEps p ε w‖ ≤ (p * M0 + M1) * ‖w‖ ^ (p - 1) := h1
        _ = ((p * M0 + M1) * ‖w‖ ^ (p - 2)) * ‖w‖ := by
            rw [show p - 1 = (p - 2) + 1 by ring, rpow_add hwp, rpow_one]; ring
        _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right h2 hwp.le
  · have hd1 := hasFDerivAt_dFEps_comp_basis (ε := ε) hp hz true
    have hdI := hasFDerivAt_dFEps_comp_basis (ε := ε) hp hz false
    have heq : dFEps p ε = fun w =>
        (dFEps p ε w 1) • Complex.reCLM + (dFEps p ε w Complex.I) • Complex.imCLM := by
      funext w
      ext v
      have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
      simp [smul_eq_mul, mul_comm]
    have hsm1 : HasFDerivAt (fun w => (dFEps p ε w 1) • Complex.reCLM)
        ((ContinuousLinearMap.flip (ddFEps p ε z) 1).smulRight Complex.reCLM) z :=
      hd1.smul_const Complex.reCLM
    have hsmI : HasFDerivAt (fun w => (dFEps p ε w Complex.I) • Complex.imCLM)
        ((ContinuousLinearMap.flip (ddFEps p ε z) Complex.I).smulRight Complex.imCLM) z :=
      hdI.smul_const Complex.imCLM
    rw [heq]
    refine (hsm1.add hsmI).congr_fderiv ?_
    ext v w
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
    conv_rhs => rw [hw]
    rw [map_add, map_smul, map_smul]
    simp [smul_eq_mul, mul_comm]

private lemma continuous_ddFEps_apply {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) :
    Continuous (fun x : ℂ × ℂ × ℂ => ddFEps p ε x.1 x.2.1 x.2.2) := by
  rcases hEps_bounds hp hε with ⟨M0, M1, M2, hM0, hM1, hM2, hb0, hb1, hb2⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨z, u0, v0⟩
  by_cases hz : z = 0
  · subst hz
    refine Metric.continuousAt_iff.mpr fun δ hδ => ?_
    set K : ℝ := 2 * p ^ 2 * M0 + 4 * p * M1 + 2 * M2
    have hK_nn : 0 ≤ K := by
      have hp0 : 0 ≤ p := by linarith
      exact add_nonneg (add_nonneg (mul_nonneg (by positivity) hM0) (mul_nonneg (by positivity) hM1))
        (mul_nonneg (by norm_num) hM2)
    set B : ℝ := (‖u0‖ + 1) * (‖v0‖ + 1)
    have hB_pos : 0 < B := by positivity
    have ht : Tendsto (fun r : ℝ => K * r ^ (p - 2) * B) (𝓝 0) (𝓝 0) := by
      simpa [zero_rpow (by linarith : p - 2 ≠ 0)] using
        (((continuous_rpow_const (by linarith : 0 ≤ p - 2)).tendsto 0).const_mul K).mul_const B
    obtain ⟨η, hη, hηs⟩ := Metric.tendsto_nhds_nhds.mp ht δ hδ
    refine ⟨min η 1, lt_min hη zero_lt_one, fun ⟨w, u, v⟩ hw => ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hw
    obtain ⟨hwz, hu, hv⟩ := hw
    have hw_lt : ‖w‖ < η := by
      have h1 : dist w 0 < η := lt_of_lt_of_le hwz (min_le_left _ _)
      simpa [Complex.dist_eq, sub_zero] using h1
    have hu_le : ‖u‖ ≤ ‖u0‖ + 1 := by
      have h1 : ‖u - u0‖ < 1 := by simpa [Complex.dist_eq] using lt_of_lt_of_le hu (min_le_right _ _)
      have h2 := norm_add_le (u - u0) u0
      rw [sub_add_cancel] at h2; linarith
    have hv_le : ‖v‖ ≤ ‖v0‖ + 1 := by
      have h1 : ‖v - v0‖ < 1 := by simpa [Complex.dist_eq] using lt_of_lt_of_le hv (min_le_right _ _)
      have h2 := norm_add_le (v - v0) v0
      rw [sub_add_cancel] at h2; linarith
    have hval := hηs (show dist ‖w‖ 0 < η by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg w)] using hw_lt)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg hK_nn (rpow_nonneg (norm_nonneg w) _)) hB_pos.le)] at hval
    rw [Real.dist_eq, ddFEps_zero, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply, sub_zero]
    calc |ddFEps p ε w u v|
        = ‖ddFEps p ε w u v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ddFEps p ε w u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖ddFEps p ε w‖ * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
      _ ≤ ((K * ‖w‖ ^ (p - 2)) * ‖u‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_ddFEps_le hp hb0 hb1 hb2 w) (norm_nonneg u)) (norm_nonneg v)
      _ = K * ‖w‖ ^ (p - 2) * (‖u‖ * ‖v‖) := by ring
      _ ≤ K * ‖w‖ ^ (p - 2) * B := mul_le_mul_of_nonneg_left
          (mul_le_mul hu_le hv_le (norm_nonneg v) (by positivity))
          (mul_nonneg hK_nn (rpow_nonneg (norm_nonneg w) _))
      _ < δ := hval
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hre_pos : 0 < (z * star z).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      exact sq_pos_of_pos hr
    have hopen_w : ∀ᶠ w in 𝓝 z, 0 < (w * star z).re ∧ w ≠ 0 :=
      Filter.inter_mem
        ((isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))).mem_nhds hre_pos)
        (isOpen_ne.mem_nhds hz)
    have hopen : ∀ᶠ x : ℂ × ℂ × ℂ in 𝓝 (z, u0, v0), 0 < (x.1 * star z).re ∧ x.1 ≠ 0 :=
      (continuous_fst.continuousAt (x := (z, u0, v0))).eventually hopen_w
    let locArg : ℂ → ℝ := fun w => Complex.arg z + Real.arctan ((w * star z).im / (w * star z).re)
    have hc_arg : ContinuousAt locArg z :=
      continuousAt_const.add (Real.continuous_arctan.continuousAt.comp
        ((Complex.continuous_im.comp (continuous_id.mul continuous_const)).continuousAt.div
          (Complex.continuous_re.comp (continuous_id.mul continuous_const)).continuousAt hre_pos.ne'))
    have hc_a : ContinuousAt (fun w => hEps p ε (locArg w)) z := (continuous_hEps hp).continuousAt.comp hc_arg
    have hc_b : ContinuousAt (fun w => hpEps p ε (locArg w)) z := (continuous_hpEps hp).continuousAt.comp hc_arg
    have hc_c : ContinuousAt (fun w => hppEps p ε (locArg w)) z := (continuous_hppEps (ε := ε) hp).continuousAt.comp hc_arg
    have hc_r : ContinuousAt (fun w : ℂ => ‖w‖ ^ (p - 2)) z :=
      continuous_norm.continuousAt.rpow_const (Or.inl hr.ne')
    have hc_x : ContinuousAt (fun w : ℂ => w.re / ‖w‖) z :=
      Complex.continuous_re.continuousAt.div continuous_norm.continuousAt hr.ne'
    have hc_y : ContinuousAt (fun w : ℂ => w.im / ‖w‖) z :=
      Complex.continuous_im.continuousAt.div continuous_norm.continuousAt hr.ne'
    have hc_11 : ContinuousAt (fun w : ℂ =>
        ‖w‖ ^ (p - 2) * (p * (p - 1) * hEps p ε (locArg w) * (w.re / ‖w‖) ^ 2 -
          2 * (p - 1) * hpEps p ε (locArg w) * (w.re / ‖w‖) * (w.im / ‖w‖) +
          (p * hEps p ε (locArg w) + hppEps p ε (locArg w)) * (w.im / ‖w‖) ^ 2)) z :=
      hc_r.mul (((((continuousAt_const.mul hc_a).mul (hc_x.pow 2)).sub
        (((continuousAt_const.mul hc_b).mul hc_x).mul hc_y)).add
        (((continuousAt_const.mul hc_a).add hc_c).mul (hc_y.pow 2))))
    have hc_12 : ContinuousAt (fun w : ℂ =>
        ‖w‖ ^ (p - 2) * (p * (p - 1) * hEps p ε (locArg w) * (w.re / ‖w‖) * (w.im / ‖w‖) +
          (p - 1) * hpEps p ε (locArg w) * ((w.re / ‖w‖) ^ 2 - (w.im / ‖w‖) ^ 2) -
          (p * hEps p ε (locArg w) + hppEps p ε (locArg w)) * (w.re / ‖w‖) * (w.im / ‖w‖))) z :=
      hc_r.mul ((((((continuousAt_const.mul hc_a).mul hc_x).mul hc_y).add
        ((continuousAt_const.mul hc_b).mul ((hc_x.pow 2).sub (hc_y.pow 2)))).sub
        ((((continuousAt_const.mul hc_a).add hc_c).mul hc_x).mul hc_y)))
    have hc_22 : ContinuousAt (fun w : ℂ =>
        ‖w‖ ^ (p - 2) * (p * (p - 1) * hEps p ε (locArg w) * (w.im / ‖w‖) ^ 2 +
          2 * (p - 1) * hpEps p ε (locArg w) * (w.re / ‖w‖) * (w.im / ‖w‖) +
          (p * hEps p ε (locArg w) + hppEps p ε (locArg w)) * (w.re / ‖w‖) ^ 2)) z :=
      hc_r.mul (((((continuousAt_const.mul hc_a).mul (hc_y.pow 2)).add
        (((continuousAt_const.mul hc_b).mul hc_x).mul hc_y)).add
        (((continuousAt_const.mul hc_a).add hc_c).mul (hc_x.pow 2))))
    have hf_fst : ContinuousAt (Prod.fst : ℂ × ℂ × ℂ → ℂ) (z, u0, v0) := continuous_fst.continuousAt
    have hf_u : ContinuousAt (fun x : ℂ × ℂ × ℂ => x.2.1) (z, u0, v0) :=
      (continuous_fst.comp continuous_snd).continuousAt
    have hf_v : ContinuousAt (fun x : ℂ × ℂ × ℂ => x.2.2) (z, u0, v0) :=
      (continuous_snd.comp continuous_snd).continuousAt
    have hf11 := hc_11.comp hf_fst
    have hf12 := hc_12.comp hf_fst
    have hf22 := hc_22.comp hf_fst
    have hure := Complex.continuous_re.continuousAt.comp hf_u
    have huim := Complex.continuous_im.continuousAt.comp hf_u
    have hvre := Complex.continuous_re.continuousAt.comp hf_v
    have hvim := Complex.continuous_im.continuousAt.comp hf_v
    have hpoly := (hure.mul ((hf11.mul hvre).add (hf12.mul hvim))).add (huim.mul ((hf12.mul hvre).add (hf22.mul hvim)))
    refine hpoly.congr (Filter.Eventually.mono hopen fun x ⟨hw1, hw2⟩ => ?_)
    simp only [ddFEps, if_neg hw2, Function.comp_def, locArg, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      Pi.add_apply, Pi.mul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
    rw [periodic_arg_shift hEps_periodic hz hw1, periodic_arg_shift hpEps_periodic hz hw1,
      periodic_arg_shift (hppEps_periodic hp) hz hw1]

private lemma ddFEps_symm (p ε : ℝ) (z v w : ℂ) :
    ddFEps p ε z v w = ddFEps p ε z w v := by
  by_cases hz : z = 0
  · simp [ddFEps, hz]
  · simp only [ddFEps, if_neg hz, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
    ring

private lemma ddFEps_laplacian_nonpos {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) (z w : ℂ) :
    ddFEps p ε z w w + ddFEps p ε z (Complex.I * w) (Complex.I * w) ≤ 0 := by
  by_cases hz : z = 0
  · simp [ddFEps, hz]
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hxy : (z.re / ‖z‖) ^ 2 + (z.im / ‖z‖) ^ 2 = 1 := by
      have hnr : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      field_simp [hr.ne']; exact hnr
    have hcalc : ddFEps p ε z w w + ddFEps p ε z (Complex.I * w) (Complex.I * w) =
        ‖w‖ ^ 2 * ‖z‖ ^ (p - 2) * (hppEps p ε (Complex.arg z) + p ^ 2 * hEps p ε (Complex.arg z)) := by
      simp only [ddFEps, if_neg hz, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, add_zero]
      have hnw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hnw]
      linear_combination (w.re ^ 2 + w.im ^ 2) * ‖z‖ ^ (p - 2) *
        (p ^ 2 * hEps p ε (Complex.arg z) + hppEps p ε (Complex.arg z)) * hxy
    rw [hcalc]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hEps_superharm hp hε _)

/-! ### Part 5: Polar-coordinate mean-value inequality for `F_ε ∘ a` -/

private lemma mean_FEps_comp_nonpos {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε)
    {a : ℂ → ℂ} (ha : DifferentiableOn ℂ a (Metric.ball 0 1)) (ha0 : a 0 = 0)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..(2 * π), FEps p ε (a ((r : ℂ) * Complex.exp (Complex.I * t))) ≤ 0 := by
  have hd_a : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt a (deriv a z) z := fun z hz =>
    (ha.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have hda_hol : DifferentiableOn ℂ (deriv a) (Metric.ball 0 1) :=
    ha.deriv Metric.isOpen_ball
  have hd_a2 : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (deriv a) (deriv (deriv a) z) z := fun z hz =>
    (hda_hol.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have hc_a : ContinuousOn a (Metric.ball 0 1) := ha.continuousOn
  have hc_da : ContinuousOn (deriv a) (Metric.ball 0 1) := hda_hol.continuousOn
  have hc_d2a : ContinuousOn (deriv (deriv a)) (Metric.ball 0 1) :=
    (hda_hol.deriv Metric.isOpen_ball).continuousOn
  have hc_dF : Continuous (dFEps p ε) :=
    continuous_iff_continuousAt.mpr fun z => (hasFDerivAt_dFEps hp hε z).continuousAt
  have hc_ddF : Continuous (fun x : ℂ × ℂ × ℂ => ddFEps p ε x.1 x.2.1 x.2.2) := continuous_ddFEps_apply hp hε
  have hc_F : Continuous (FEps p ε) :=
    continuous_iff_continuousAt.mpr fun z => (hasFDerivAt_FEps hp z).continuousAt
  set e : ℝ → ℂ := fun t => Complex.exp (Complex.I * t)
  have he_norm : ∀ t : ℝ, ‖e t‖ = 1 := fun t => by
    simp [e, Complex.norm_exp_I_mul_ofReal]
  have he_deriv : ∀ t : ℝ, HasDerivAt e (Complex.I * e t) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I t := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
    have h2 : HasFDerivAt Complex.exp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (Complex.I * t))) (Complex.I * t) :=
      (Complex.hasDerivAt_exp _).hasFDerivAt
    exact ((h2.restrictScalars ℝ).comp_hasDerivAt t h1).congr_deriv (by simp [e, mul_comm])
  have hmem : ∀ s t : ℝ, s ∈ Set.Ico (0 : ℝ) 1 → (s : ℂ) * e t ∈ Metric.ball (0 : ℂ) 1 := by
    intro s t hs
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs.1, he_norm, mul_one]
    exact hs.2
  set g : ℝ → ℝ → ℝ := fun s t => FEps p ε (a ((s : ℂ) * e t))
  set gr : ℝ → ℝ → ℝ := fun s t => dFEps p ε (a ((s : ℂ) * e t)) (deriv a ((s : ℂ) * e t) * e t)
  set grr : ℝ → ℝ → ℝ := fun s t =>
    ddFEps p ε (a ((s : ℂ) * e t)) (deriv a ((s : ℂ) * e t) * e t) (deriv a ((s : ℂ) * e t) * e t) +
    dFEps p ε (a ((s : ℂ) * e t)) (deriv (deriv a) ((s : ℂ) * e t) * (e t) ^ 2)
  set gt : ℝ → ℝ → ℝ := fun s t =>
    s * dFEps p ε (a ((s : ℂ) * e t)) (deriv a ((s : ℂ) * e t) * (Complex.I * e t))
  set gtt : ℝ → ℝ → ℝ := fun s t =>
    s ^ 2 * ddFEps p ε (a ((s : ℂ) * e t))
      (deriv a ((s : ℂ) * e t) * (Complex.I * e t)) (deriv a ((s : ℂ) * e t) * (Complex.I * e t)) +
    s ^ 2 * dFEps p ε (a ((s : ℂ) * e t)) (deriv (deriv a) ((s : ℂ) * e t) * -(e t) ^ 2) -
    s * gr s t
  -- Derivative relations
  have hgr : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, HasDerivAt (fun s => g s t) (gr s t) s := by
    intro s hs t
    have hmem_s := hmem s t ⟨hs.1.le, hs.2⟩
    have hz_d : HasDerivAt (fun s : ℝ => (s : ℂ) * e t) (e t) s := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const (e t)
    have ha_d : HasDerivAt (fun s : ℝ => a ((s : ℂ) * e t)) (deriv a ((s : ℂ) * e t) * e t) s :=
      (HasFDerivAt.comp_hasDerivAt s ((hd_a _ hmem_s).hasFDerivAt.restrictScalars ℝ) hz_d).congr_deriv
        (by simp [mul_comm])
    exact (hasFDerivAt_FEps hp _).comp_hasDerivAt s ha_d
  have hgrr : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, HasDerivAt (fun s => gr s t) (grr s t) s := by
    intro s hs t
    have hmem_s := hmem s t ⟨hs.1.le, hs.2⟩
    have hz_d : HasDerivAt (fun s : ℝ => (s : ℂ) * e t) (e t) s := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const (e t)
    have ha_d : HasDerivAt (fun s : ℝ => a ((s : ℂ) * e t)) (deriv a ((s : ℂ) * e t) * e t) s :=
      (HasFDerivAt.comp_hasDerivAt s ((hd_a _ hmem_s).hasFDerivAt.restrictScalars ℝ) hz_d).congr_deriv
        (by simp [mul_comm])
    have hd_w : HasDerivAt (fun s : ℝ => deriv a ((s : ℂ) * e t) * e t)
        (deriv (deriv a) ((s : ℂ) * e t) * (e t) ^ 2) s := by
      have h1 : HasDerivAt (fun s : ℝ => deriv a ((s : ℂ) * e t))
          (deriv (deriv a) ((s : ℂ) * e t) * e t) s := by
        have hraw : HasDerivAt (deriv a ∘ fun s : ℝ => (s : ℂ) * e t) _ s :=
          ((hd_a2 _ hmem_s).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hz_d
        exact hraw.congr_deriv (by simp [mul_comm])
      simpa [sq, mul_assoc] using h1.mul_const (e t)
    have hd_L : HasDerivAt (fun s : ℝ => dFEps p ε (a ((s : ℂ) * e t)))
        (ddFEps p ε (a ((s : ℂ) * e t)) (deriv a ((s : ℂ) * e t) * e t)) s :=
      (hasFDerivAt_dFEps hp hε _).comp_hasDerivAt s ha_d
    exact (hd_L.clm_apply hd_w).congr_deriv (by simp [grr, add_comm])
  have hgt : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, HasDerivAt (fun t => g s t) (gt s t) t := by
    intro s hs t
    have hmem_s := hmem s t ⟨hs.1.le, hs.2⟩
    have hz_d : HasDerivAt (fun t : ℝ => (s : ℂ) * e t) ((s : ℂ) * (Complex.I * e t)) t :=
      (he_deriv t).const_mul (s : ℂ)
    have ha_d : HasDerivAt (fun t : ℝ => a ((s : ℂ) * e t))
        (deriv a ((s : ℂ) * e t) * ((s : ℂ) * (Complex.I * e t))) t :=
      (HasFDerivAt.comp_hasDerivAt t ((hd_a _ hmem_s).hasFDerivAt.restrictScalars ℝ) hz_d).congr_deriv
        (by simp [mul_comm])
    refine ((hasFDerivAt_FEps hp _).comp_hasDerivAt t ha_d).congr_deriv ?_
    simp only [gt]
    rw [show deriv a ((s : ℂ) * e t) * ((s : ℂ) * (Complex.I * e t)) =
      s • (deriv a ((s : ℂ) * e t) * (Complex.I * e t)) by rw [Complex.real_smul]; ring,
      map_smul, smul_eq_mul]
  have hgtt : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, HasDerivAt (fun t => gt s t) (gtt s t) t := by
    intro s hs t
    have hmem_s := hmem s t ⟨hs.1.le, hs.2⟩
    have hz_d : HasDerivAt (fun t : ℝ => (s : ℂ) * e t) ((s : ℂ) * (Complex.I * e t)) t :=
      (he_deriv t).const_mul (s : ℂ)
    have ha_d : HasDerivAt (fun t : ℝ => a ((s : ℂ) * e t))
        (s • (deriv a ((s : ℂ) * e t) * (Complex.I * e t))) t :=
      (HasFDerivAt.comp_hasDerivAt t ((hd_a _ hmem_s).hasFDerivAt.restrictScalars ℝ) hz_d).congr_deriv
        (by simp [Complex.real_smul]; ring)
    have hd_w : HasDerivAt (fun t : ℝ => deriv a ((s : ℂ) * e t) * (Complex.I * e t))
        (s • (deriv (deriv a) ((s : ℂ) * e t) * -(e t) ^ 2) - deriv a ((s : ℂ) * e t) * e t) t := by
      have h1 : HasDerivAt (fun t : ℝ => deriv a ((s : ℂ) * e t))
          (deriv (deriv a) ((s : ℂ) * e t) * ((s : ℂ) * (Complex.I * e t))) t := by
        have hraw : HasDerivAt (deriv a ∘ fun t : ℝ => (s : ℂ) * e t) _ t :=
          ((hd_a2 _ hmem_s).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hz_d
        exact hraw.congr_deriv (by simp [mul_comm])
      have h2 := (he_deriv t).const_mul Complex.I
      refine (h1.mul h2).congr_deriv ?_
      rw [Complex.real_smul]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination ((s : ℂ) * deriv (deriv a) ((s : ℂ) * e t) * (e t) ^ 2 +
        deriv a ((s : ℂ) * e t) * e t) * hI2
    have hd_L : HasDerivAt (fun t : ℝ => dFEps p ε (a ((s : ℂ) * e t)))
        (s • ddFEps p ε (a ((s : ℂ) * e t)) (deriv a ((s : ℂ) * e t) * (Complex.I * e t))) t :=
      ((hasFDerivAt_dFEps hp hε _).comp_hasDerivAt t ha_d).congr_deriv (by rw [map_smul])
    refine ((hd_L.clm_apply hd_w).const_mul s).congr_deriv ?_
    simp only [gtt, gr, map_sub, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  -- Polar Laplacian identity: s * gr s t + s^2 * grr s t + gtt s t = s^2 * ΔF(a)(|a'|)^2 ≤ 0
  have hpolar : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ,
      s * gr s t + s ^ 2 * grr s t + gtt s t ≤ 0 := by
    intro s hs t
    have hsum : s * gr s t + s ^ 2 * grr s t + gtt s t =
        s ^ 2 * (ddFEps p ε (a ((s : ℂ) * e t))
            (deriv a ((s : ℂ) * e t) * e t) (deriv a ((s : ℂ) * e t) * e t) +
          ddFEps p ε (a ((s : ℂ) * e t))
            (Complex.I * (deriv a ((s : ℂ) * e t) * e t))
            (Complex.I * (deriv a ((s : ℂ) * e t) * e t))) := by
      simp only [grr, gtt, show deriv a ((s : ℂ) * e t) * (Complex.I * e t) =
        Complex.I * (deriv a ((s : ℂ) * e t) * e t) by ring]
      have hneg : deriv (deriv a) ((s : ℂ) * e t) * -(e t) ^ 2 =
          -(deriv (deriv a) ((s : ℂ) * e t) * (e t) ^ 2) := by ring
      rw [hneg, map_neg]; ring
    rw [hsum]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) (ddFEps_laplacian_nonpos hp hε _ _)
  -- Continuity of g, gr, grr, gt, gtt on [0, R] × [0, 2π] for any R ∈ (r, 1)
  set R := (r + 1) / 2
  have hR_lt : R < 1 := by unfold R; linarith [hr.2]
  have hr_lt_R : r < R := by unfold R; linarith [hr.2]
  have hz_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * e p.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
  set K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) R ×ˢ Set.Icc (0 : ℝ) (2 * π)
  have hK_mem : ∀ x ∈ K, (x.1 : ℂ) * e x.2 ∈ Metric.ball (0 : ℂ) 1 := fun x hx =>
    hmem x.1 x.2 ⟨hx.1.1, lt_of_le_of_lt hx.1.2 hR_lt⟩
  have hgr_cont : ContinuousOn (fun x : ℝ × ℝ => gr x.1 x.2) K :=
    hc_dF.comp_continuousOn (hc_a.comp hz_cont.continuousOn hK_mem)
      |>.clm_apply ((hc_da.comp hz_cont.continuousOn hK_mem).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).continuousOn)
  have hgrr_cont : ContinuousOn (fun x : ℝ × ℝ => grr x.1 x.2) K := by
    have haK := hc_a.comp hz_cont.continuousOn hK_mem
    have hdaK := hc_da.comp hz_cont.continuousOn hK_mem
    have hd2aK := hc_d2a.comp hz_cont.continuousOn hK_mem
    have heK : ContinuousOn (fun x : ℝ × ℝ => e x.2) K :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).continuousOn
    exact (hc_ddF.comp_continuousOn (haK.prodMk ((hdaK.mul heK).prodMk (hdaK.mul heK)))).add
      ((hc_dF.comp_continuousOn haK).clm_apply (hd2aK.mul (heK.pow 2)))
  have hgtt_cont : ContinuousOn (fun x : ℝ × ℝ => gtt x.1 x.2) K := by
    have haK := hc_a.comp hz_cont.continuousOn hK_mem
    have hdaK := hc_da.comp hz_cont.continuousOn hK_mem
    have hd2aK := hc_d2a.comp hz_cont.continuousOn hK_mem
    have heK : ContinuousOn (fun x : ℝ × ℝ => e x.2) K :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).continuousOn
    exact (((continuousOn_fst.pow 2).mul
      (hc_ddF.comp_continuousOn (haK.prodMk ((hdaK.mul (continuousOn_const.mul heK)).prodMk (hdaK.mul (continuousOn_const.mul heK)))))).add
      ((continuousOn_fst.pow 2).mul
        ((hc_dF.comp_continuousOn haK).clm_apply (hd2aK.mul (heK.pow 2).neg)))).sub
      (continuousOn_fst.mul hgr_cont)
  have hg_cont : ContinuousOn (fun x : ℝ × ℝ => g x.1 x.2) K :=
    hc_F.comp_continuousOn (hc_a.comp hz_cont.continuousOn hK_mem)
  -- Uniform bounds on K for Leibniz rule
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B1, hB1⟩ := hK_cpt.exists_bound_of_continuousOn hgr_cont
  obtain ⟨B2, hB2⟩ := hK_cpt.exists_bound_of_continuousOn hgrr_cont
  -- Define Φ(s) = ∫_0^{2π} g(s, t) dt and Ψ(s) = s * ∫_0^{2π} gr(s, t) dt
  set Φ : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..(2 * π), g s t
  set Ψ : ℝ → ℝ := fun s => s * ∫ t in (0 : ℝ)..(2 * π), gr s t
  have hΦ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) R, HasDerivAt Φ (∫ t in (0 : ℝ)..(2 * π), gr s t) s := by
    intro s hs
    have hmem_I : ∀ x ∈ Set.Ioo (0 : ℝ) R, x ∈ Set.Ioo (0 : ℝ) 1 := fun x hx => ⟨hx.1, lt_trans hx.2 hR_lt⟩
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := g) (F' := gr) (s := Set.Ioo (0 : ℝ) R) (bound := fun _ => B1)
      (a := 0) (b := 2 * π) (x₀ := s)
      (isOpen_Ioo.mem_nhds hs)
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs) fun x hx =>
        (hg_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun t ht => ⟨⟨hx.1.le, hx.2.le⟩, by
            rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
            exact ⟨ht.1.le, ht.2⟩⟩)).aestronglyMeasurable measurableSet_uIoc)
      ((hg_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨⟨hs.1.le, hs.2.le⟩, ht⟩)).intervalIntegrable_of_Icc (by positivity))
      ((hgr_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨⟨hs.1.le, hs.2.le⟩, by
          rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
          exact ⟨ht.1.le, ht.2⟩⟩)).aestronglyMeasurable measurableSet_uIoc)
      (ae_of_all _ fun t ht x hx =>
        hB1 (x, t) ⟨⟨hx.1.le, hx.2.le⟩, by
          rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
          exact ⟨ht.1.le, ht.2⟩⟩)
      intervalIntegrable_const
      (ae_of_all _ fun t _ x hx => hgr x (hmem_I x hx) t)).2
  have hΨ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) R,
      HasDerivAt Ψ ((∫ t in (0 : ℝ)..(2 * π), gr s t) +
        s * ∫ t in (0 : ℝ)..(2 * π), grr s t) s := by
    intro s hs
    have hmem_I : ∀ x ∈ Set.Ioo (0 : ℝ) R, x ∈ Set.Ioo (0 : ℝ) 1 := fun x hx => ⟨hx.1, lt_trans hx.2 hR_lt⟩
    have hdI := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := gr) (F' := grr) (s := Set.Ioo (0 : ℝ) R) (bound := fun _ => B2)
      (a := 0) (b := 2 * π) (x₀ := s)
      (isOpen_Ioo.mem_nhds hs)
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs) fun x hx =>
        (hgr_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun t ht => ⟨⟨hx.1.le, hx.2.le⟩, by
            rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
            exact ⟨ht.1.le, ht.2⟩⟩)).aestronglyMeasurable measurableSet_uIoc)
      ((hgr_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨⟨hs.1.le, hs.2.le⟩, ht⟩)).intervalIntegrable_of_Icc (by positivity))
      ((hgrr_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨⟨hs.1.le, hs.2.le⟩, by
          rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
          exact ⟨ht.1.le, ht.2⟩⟩)).aestronglyMeasurable measurableSet_uIoc)
      (ae_of_all _ fun t ht x hx =>
        hB2 (x, t) ⟨⟨hx.1.le, hx.2.le⟩, by
          rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
          exact ⟨ht.1.le, ht.2⟩⟩)
      (intervalIntegrable_const (μ := volume))
      (ae_of_all _ fun t _ x hx => hgrr x (hmem_I x hx) t)).2
    have hmul := (hasDerivAt_id s).mul hdI
    have hcongr : HasDerivAt Ψ (1 * (∫ t in (0 : ℝ)..(2 * π), gr s t) + s * ∫ t in (0 : ℝ)..(2 * π), grr s t) s :=
      hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    exact hcongr.congr_deriv (by ring)
  have hΨ_deriv_nonpos : ∀ s ∈ Set.Ioo (0 : ℝ) R,
      (∫ t in (0 : ℝ)..(2 * π), gr s t) + s * ∫ t in (0 : ℝ)..(2 * π), grr s t ≤ 0 := by
    intro s hs
    have hs1 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, lt_trans hs.2 hR_lt⟩
    have hi_gr : IntervalIntegrable (gr s) volume 0 (2 * π) :=
      (hgr_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨⟨hs.1.le, hs.2.le⟩, ht⟩)).intervalIntegrable_of_Icc (by positivity)
    have hi_grr : IntervalIntegrable (grr s) volume 0 (2 * π) :=
      (hgrr_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨⟨hs.1.le, hs.2.le⟩, ht⟩)).intervalIntegrable_of_Icc (by positivity)
    have hi_gtt : IntervalIntegrable (gtt s) volume 0 (2 * π) :=
      (hgtt_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨⟨hs.1.le, hs.2.le⟩, ht⟩)).intervalIntegrable_of_Icc (by positivity)
    have hftc : ∫ t in (0 : ℝ)..(2 * π), gtt s t = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hgtt s hs1 t) hi_gtt]
      have he_per : e (2 * π) = e 0 := by
        simp [e, mul_comm Complex.I, Complex.exp_two_pi_mul_I]
      simp [gt, he_per]
    have hmul : s * ((∫ t in (0 : ℝ)..(2 * π), gr s t) + s * ∫ t in (0 : ℝ)..(2 * π), grr s t) =
        ∫ t in (0 : ℝ)..(2 * π), (s * gr s t + s ^ 2 * grr s t + gtt s t) := by
      rw [intervalIntegral.integral_add ((hi_gr.const_mul s).add (hi_grr.const_mul (s ^ 2))) hi_gtt,
        intervalIntegral.integral_add (hi_gr.const_mul s) (hi_grr.const_mul (s ^ 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc]
      ring
    have hle : ∫ t in (0 : ℝ)..(2 * π), (s * gr s t + s ^ 2 * grr s t + gtt s t) ≤ 0 := by
      have := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π)
        (((hi_gr.const_mul s).add (hi_grr.const_mul (s ^ 2))).add hi_gtt)
        intervalIntegrable_const (fun t _ => hpolar s hs1 t)
      simpa using this
    exact nonpos_of_mul_nonpos_right (by linarith) hs.1
  -- Continuity of Φ and Ψ on [0, R]
  obtain ⟨B0g, hB0g⟩ := hK_cpt.exists_bound_of_continuousOn hg_cont
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 R) := by
    intro s hs
    exact intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun _ => B0g)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
        (hg_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun t ht => ⟨hx, by
            rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
            exact ⟨ht.1.le, ht.2⟩⟩)).aestronglyMeasurable measurableSet_uIoc)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
        ae_of_all _ fun t ht => hB0g (x, t) ⟨hx, by
          rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
          exact ⟨ht.1.le, ht.2⟩⟩)
      intervalIntegrable_const
      (ae_of_all _ fun t ht =>
        hg_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun x hx => ⟨hx, by
            rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
            exact ⟨ht.1.le, ht.2⟩⟩) s hs)
  have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 R) := by
    refine continuousOn_id.mul ?_
    obtain ⟨B0, hB0⟩ := hK_cpt.exists_bound_of_continuousOn hgr_cont
    have hcI : ContinuousOn (fun s => ∫ t in (0 : ℝ)..(2 * π), gr s t) (Set.Icc 0 R) := by
      intro s hs
      exact intervalIntegral.continuousWithinAt_of_dominated_interval
        (bound := fun _ => B0)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
          (hgr_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun t ht => ⟨hx, by
              rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
              exact ⟨ht.1.le, ht.2⟩⟩)).aestronglyMeasurable measurableSet_uIoc)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
          ae_of_all _ fun t ht => hB0 (x, t) ⟨hx, by
            rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
            exact ⟨ht.1.le, ht.2⟩⟩)
        intervalIntegrable_const
        (ae_of_all _ fun t ht =>
          hgr_cont.comp (continuousOn_id.prodMk continuousOn_const)
            (fun x hx => ⟨hx, by
              rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
              exact ⟨ht.1.le, ht.2⟩⟩) s hs)
    exact hcI
  have hΨ_anti : AntitoneOn Ψ (Set.Icc 0 R) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 R) hΨ_cont
      (fun s hs => by rw [interior_Icc] at hs; exact (hΨ_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [interior_Icc] at hs; rw [(hΨ_deriv s hs).deriv]; exact hΨ_deriv_nonpos s hs)
  have hΦ_anti : AntitoneOn Φ (Set.Icc 0 R) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 R) hΦ_cont
      (fun s hs => by rw [interior_Icc] at hs; exact (hΦ_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs; rw [(hΦ_deriv s hs).deriv]
        have hΨle := hΨ_anti ⟨le_rfl, (lt_trans hr.1 hr_lt_R).le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le
        simp only [Ψ, zero_mul] at hΨle
        exact nonpos_of_mul_nonpos_right hΨle hs.1)
  have hres := hΦ_anti ⟨le_rfl, (lt_trans hr.1 hr_lt_R).le⟩ ⟨hr.1.le, hr_lt_R.le⟩ hr.1.le
  have hΦ0 : Φ 0 = 0 := by
    simp [Φ, g, ha0, FEps, zero_rpow (by linarith : p ≠ 0)]
  linarith

/-! ### Part 6: Radial inequality, boundary inequality, sharpness, and `p = 4` -/

lemma radial_ineq {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ}
    (ha : IsBoundedDiskHol a) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    circleLp p (fun t => ‖a ((r : ℂ) * Complex.exp (Complex.I * t))‖) ≤
      sharpConst p *
        circleLp p (fun t => (a ((r : ℂ) * Complex.exp (Complex.I * t))).re) := by
  rcases ha with ⟨hhol, ha0, M, hM⟩
  set C := sharpConst p
  have hC : 0 < C := sharpConst_pos hp
  set z : ℝ → ℂ := fun t => (r : ℂ) * Complex.exp (Complex.I * t)
  have hz_mem : ∀ t : ℝ, z t ∈ Metric.ball (0 : ℂ) 1 := fun t => by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1, Complex.norm_exp_I_mul_ofReal, mul_one]; exact hr.2
  have hc_a : Continuous (fun t => a (z t)) :=
    hhol.continuousOn.comp_continuous
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      hz_mem
  have hF_le : ∫ t in (0 : ℝ)..(2 * π), ‖a (z t)‖ ^ p * h p (Complex.arg (a (z t))) ≤ 0 := by
    have hstep : ∀ n : ℕ,
        ∫ t in (0 : ℝ)..(2 * π), ‖a (z t)‖ ^ p * h p (Complex.arg (a (z t))) ≤
          2 * π * (max M 0) ^ p * (p * cotAlpha p * (1 / ((n : ℝ) + 1))) := by
      intro n
      set ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hε_le := mean_FEps_comp_nonpos hp hε hhol ha0 hr
      have hdiff_pt : ∀ t : ℝ,
          ‖a (z t)‖ ^ p * h p (Complex.arg (a (z t))) - FEps p ε (a (z t)) ≤
            (max M 0) ^ p * (p * cotAlpha p * ε) := by
        intro t
        have hnM : ‖a (z t)‖ ≤ max M 0 := le_trans (hM _ (hz_mem t)) (le_max_left _ _)
        have h1 : |h p (Complex.arg (a (z t))) - hEps p ε (Complex.arg (a (z t)))| ≤
            p * cotAlpha p * ε := by
          rw [abs_sub_comm]; exact hEps_approx hp hε _
        have h2 : h p (Complex.arg (a (z t))) - hEps p ε (Complex.arg (a (z t))) ≤
            p * cotAlpha p * ε := le_trans (le_abs_self _) h1
        simp only [FEps]
        calc ‖a (z t)‖ ^ p * h p (Complex.arg (a (z t))) -
              ‖a (z t)‖ ^ p * hEps p ε (Complex.arg (a (z t)))
            = ‖a (z t)‖ ^ p * (h p (Complex.arg (a (z t))) - hEps p ε (Complex.arg (a (z t)))) := by ring
          _ ≤ ‖a (z t)‖ ^ p * (p * cotAlpha p * ε) :=
              mul_le_mul_of_nonneg_left h2 (rpow_nonneg (norm_nonneg _) p)
          _ ≤ (max M 0) ^ p * (p * cotAlpha p * ε) :=
              mul_le_mul_of_nonneg_right
                (rpow_le_rpow (norm_nonneg _) hnM (by linarith))
                (by have := cotAlpha_pos hp; positivity)
      have hc_FEps : Continuous (fun t => FEps p ε (a (z t))) :=
        (continuous_iff_continuousAt.mpr fun w => (hasFDerivAt_FEps hp w).continuousAt).comp hc_a
      have hc_F0 : Continuous (fun t => ‖a (z t)‖ ^ p * h p (Complex.arg (a (z t)))) := by
        rw [continuous_iff_continuousAt]; intro t
        by_cases ht : a (z t) = 0
        · rw [Metric.continuousAt_iff]; intro δ hδ
          have hlim : Tendsto (fun s => ‖a (z s)‖ ^ p * cotAlpha p) (𝓝 t) (𝓝 0) := by
            have h1 : Tendsto (fun s => ‖a (z s)‖ ^ p) (𝓝 t) (𝓝 (‖a (z t)‖ ^ p)) :=
              ((continuous_norm.comp hc_a).rpow_const (fun _ => Or.inr (by linarith))).tendsto t
            have h2 := h1.mul_const (cotAlpha p)
            simpa [ht, zero_rpow (by linarith : p ≠ 0)] using h2
          rcases Metric.tendsto_nhds_nhds.mp hlim δ hδ with ⟨η, hη, hηs⟩
          refine ⟨η, hη, fun s hs => ?_⟩
          have h1 := hηs hs
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (rpow_nonneg (norm_nonneg _) _) (cotAlpha_pos hp).le)] at h1
          rw [ht, norm_zero, zero_rpow (by linarith : p ≠ 0), zero_mul, Real.dist_eq, sub_zero,
            abs_mul, abs_of_nonneg (rpow_nonneg (norm_nonneg _) p)]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h_bound hp _) (rpow_nonneg (norm_nonneg _) p)) h1
        · have hre_pos : 0 < (a (z t) * star (a (z t))).re := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
            exact sq_pos_of_pos (norm_pos_iff.mpr ht)
          have hopen := (isOpen_lt continuous_const
            (Complex.continuous_re.comp (hc_a.mul continuous_const))).mem_nhds hre_pos
          have hc_loc : ContinuousAt (fun s => ‖a (z s)‖ ^ p *
              h p (Complex.arg (a (z t)) +
                Real.arctan ((a (z s) * star (a (z t))).im / (a (z s) * star (a (z t))).re))) t := by
            refine ((continuous_norm.comp hc_a).continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr ht))).mul ?_
            exact (continuous_h hp).continuousAt.comp (continuousAt_const.add
              (Real.continuous_arctan.continuousAt.comp
                ((Complex.continuous_im.comp (hc_a.mul continuous_const)).continuousAt.div
                  (Complex.continuous_re.comp (hc_a.mul continuous_const)).continuousAt hre_pos.ne')))
          exact hc_loc.congr (Filter.Eventually.mono hopen fun s hs => by
            dsimp only; rw [periodic_arg_shift (h_periodic p) ht hs])
      have hi := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π)
        ((hc_F0.sub hc_FEps).intervalIntegrable (μ := volume) 0 (2 * π)) intervalIntegrable_const (fun t _ => hdiff_pt t)
      dsimp only [Pi.sub_apply] at hi
      rw [intervalIntegral.integral_sub (hc_F0.intervalIntegrable (μ := volume) 0 (2 * π)) (hc_FEps.intervalIntegrable (μ := volume) 0 (2 * π)),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hi
      linarith
    have htend : Tendsto (fun n : ℕ => 2 * π * (max M 0) ^ p * (p * cotAlpha p * (1 / ((n : ℝ) + 1))))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (h0.const_mul (p * cotAlpha p)).const_mul (2 * π * (max M 0) ^ p)
    exact ge_of_tendsto htend (Eventually.of_forall hstep)
  have hpt : ∀ t : ℝ, ‖a (z t)‖ ^ p - C ^ p * |(a (z t)).re| ^ p ≤
      ‖a (z t)‖ ^ p * h p (Complex.arg (a (z t))) := by
    intro t
    have hre_eq : |(a (z t)).re| = ‖a (z t)‖ * |cos (Complex.arg (a (z t)))| := by
      rw [← Complex.norm_mul_cos_arg, abs_mul, abs_of_nonneg (norm_nonneg _)]
    rw [hre_eq]
    have hmul : C ^ p * (‖a (z t)‖ * |cos (Complex.arg (a (z t)))|) ^ p =
        ‖a (z t)‖ ^ p * (C * |cos (Complex.arg (a (z t)))|) ^ p := by
      rw [mul_rpow (norm_nonneg _) (abs_nonneg _), mul_rpow hC.le (abs_nonneg _)]; ring
    rw [hmul, show ‖a (z t)‖ ^ p - ‖a (z t)‖ ^ p * (C * |cos (Complex.arg (a (z t)))|) ^ p =
      ‖a (z t)‖ ^ p * (1 - (C * |cos (Complex.arg (a (z t)))|) ^ p) by ring]
    exact mul_le_mul_of_nonneg_left (majorant_le_h hp _) (rpow_nonneg (norm_nonneg _) p)
  have hc_lhs : Continuous (fun t => ‖a (z t)‖ ^ p) :=
    (continuous_norm.comp hc_a).rpow_const (fun _ => Or.inr (by linarith))
  have hc_rhs : Continuous (fun t => |(a (z t)).re| ^ p) :=
    (continuous_abs.comp (Complex.continuous_re.comp hc_a)).rpow_const (fun _ => Or.inr (by linarith))
  have hc_F0 : Continuous (fun t => ‖a (z t)‖ ^ p * h p (Complex.arg (a (z t)))) := by
    rw [continuous_iff_continuousAt]; intro t
    by_cases ht : a (z t) = 0
    · rw [Metric.continuousAt_iff]; intro δ hδ
      have hlim : Tendsto (fun s => ‖a (z s)‖ ^ p * cotAlpha p) (𝓝 t) (𝓝 0) := by
        have h1 : Tendsto (fun s => ‖a (z s)‖ ^ p) (𝓝 t) (𝓝 (‖a (z t)‖ ^ p)) :=
          ((continuous_norm.comp hc_a).rpow_const (fun _ => Or.inr (by linarith))).tendsto t
        have h2 := h1.mul_const (cotAlpha p)
        simpa [ht, zero_rpow (by linarith : p ≠ 0)] using h2
      rcases Metric.tendsto_nhds_nhds.mp hlim δ hδ with ⟨η, hη, hηs⟩
      refine ⟨η, hη, fun s hs => ?_⟩
      have h1 := hηs hs
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (rpow_nonneg (norm_nonneg _) _) (cotAlpha_pos hp).le)] at h1
      rw [ht, norm_zero, zero_rpow (by linarith : p ≠ 0), zero_mul, Real.dist_eq, sub_zero,
        abs_mul, abs_of_nonneg (rpow_nonneg (norm_nonneg _) p)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h_bound hp _) (rpow_nonneg (norm_nonneg _) p)) h1
    · have hre_pos : 0 < (a (z t) * star (a (z t))).re := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        exact sq_pos_of_pos (norm_pos_iff.mpr ht)
      have hopen := (isOpen_lt continuous_const
        (Complex.continuous_re.comp (hc_a.mul continuous_const))).mem_nhds hre_pos
      have hc_loc : ContinuousAt (fun s => ‖a (z s)‖ ^ p *
          h p (Complex.arg (a (z t)) +
            Real.arctan ((a (z s) * star (a (z t))).im / (a (z s) * star (a (z t))).re))) t := by
        refine ((continuous_norm.comp hc_a).continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr ht))).mul ?_
        exact (continuous_h hp).continuousAt.comp (continuousAt_const.add
          (Real.continuous_arctan.continuousAt.comp
            ((Complex.continuous_im.comp (hc_a.mul continuous_const)).continuousAt.div
              (Complex.continuous_re.comp (hc_a.mul continuous_const)).continuousAt hre_pos.ne')))
      exact hc_loc.congr (Filter.Eventually.mono hopen fun s hs => by
        dsimp only; rw [periodic_arg_shift (h_periodic p) ht hs])
  have hint_le : ∫ t in (0 : ℝ)..(2 * π), ‖a (z t)‖ ^ p ≤
      C ^ p * ∫ t in (0 : ℝ)..(2 * π), |(a (z t)).re| ^ p := by
    have h1 := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π)
      ((hc_lhs.sub (hc_rhs.const_mul (C ^ p))).intervalIntegrable (μ := volume) 0 (2 * π))
      (hc_F0.intervalIntegrable (μ := volume) 0 (2 * π)) (fun t _ => hpt t)
    dsimp only [Pi.sub_apply] at h1
    rw [intervalIntegral.integral_sub (hc_lhs.intervalIntegrable (μ := volume) 0 (2 * π))
      ((hc_rhs.const_mul (C ^ p)).intervalIntegrable (μ := volume) 0 (2 * π)),
      intervalIntegral.integral_const_mul] at h1
    linarith
  unfold circleLp
  have hl_nn : 0 ≤ ∫ t in (0 : ℝ)..(2 * π), ‖a (z t)‖ ^ p :=
    intervalIntegral.integral_nonneg (by positivity) (fun t _ => rpow_nonneg (norm_nonneg _) p)
  have hr_nn : 0 ≤ ∫ t in (0 : ℝ)..(2 * π), |(a (z t)).re| ^ p :=
    intervalIntegral.integral_nonneg (by positivity) (fun t _ => rpow_nonneg (abs_nonneg _) p)
  have heq_abs : (fun t => |‖a (z t)‖| ^ p) = fun t => ‖a (z t)‖ ^ p := by
    ext t; simp [abs_of_nonneg (norm_nonneg _)]
  rw [heq_abs]
  calc (∫ t in (0 : ℝ)..(2 * π), ‖a (z t)‖ ^ p) ^ (1 / p)
      ≤ (C ^ p * ∫ t in (0 : ℝ)..(2 * π), |(a (z t)).re| ^ p) ^ (1 / p) :=
        rpow_le_rpow hl_nn hint_le (by positivity)
    _ = (C ^ p) ^ (1 / p) * (∫ t in (0 : ℝ)..(2 * π), |(a (z t)).re| ^ p) ^ (1 / p) :=
        mul_rpow (rpow_nonneg hC.le p) hr_nn
    _ = C * (∫ t in (0 : ℝ)..(2 * π), |(a (z t)).re| ^ p) ^ (1 / p) := by
        rw [← rpow_mul hC.le, mul_one_div_cancel (by linarith : p ≠ 0), rpow_one]

lemma boundary_ineq {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ} {b : ℝ → ℂ}
    (ha : IsBoundedDiskHol a)
    (hb : HasRadialBoundary a b) :
    circleLp p (fun t => ‖b t‖) ≤
      sharpConst p * circleLp p (fun t => (b t).re) := by
  rcases ha with ⟨hhol, ha0, M, hM⟩
  set M0 := max M 0
  set μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  have hIoc_ae : ∀ᵐ (t : ℝ) ∂μ,
      Tendsto (fun r : ℝ => a ((r : ℂ) * Complex.exp (Complex.I * t))) (𝓝[<] 1) (𝓝 (b t)) :=
    ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hb
  have hz_mem : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ,
      (r : ℂ) * Complex.exp (Complex.I * t) ∈ Metric.ball (0 : ℂ) 1 := fun r hr t => by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1, Complex.norm_exp_I_mul_ofReal, mul_one]; exact hr.2
  have hc_a : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      Continuous (fun t : ℝ => a ((r : ℂ) * Complex.exp (Complex.I * t))) := fun r hr =>
    hhol.continuousOn.comp_continuous
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      (hz_mem r hr)
  have hmem_ev : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
  have ht1 : Tendsto (fun r : ℝ =>
      ∫ t in (0 : ℝ)..(2 * π), ‖a ((r : ℂ) * Complex.exp (Complex.I * t))‖ ^ p)
      (𝓝[<] 1) (𝓝 (∫ t in (0 : ℝ)..(2 * π), ‖b t‖ ^ p)) := by
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M0 ^ p) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.mono hmem_ev fun r hr =>
        ((continuous_norm.comp (hc_a r hr)).rpow_const (fun _ => Or.inr (by linarith))).aestronglyMeasurable
    · exact Filter.Eventually.mono hmem_ev fun r hr => ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg _) p)]
        exact rpow_le_rpow (norm_nonneg _) (le_trans (hM _ (hz_mem r hr t)) (le_max_left _ _)) (by linarith)
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · exact Filter.Eventually.mono hIoc_ae fun t ht =>
        ((continuous_norm.rpow_const (fun _ => Or.inr (by linarith))).tendsto (b t)).comp ht
  have ht2 : Tendsto (fun r : ℝ =>
      ∫ t in (0 : ℝ)..(2 * π), |(a ((r : ℂ) * Complex.exp (Complex.I * t))).re| ^ p)
      (𝓝[<] 1) (𝓝 (∫ t in (0 : ℝ)..(2 * π), |(b t).re| ^ p)) := by
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M0 ^ p) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.mono hmem_ev fun r hr =>
        ((continuous_abs.comp (Complex.continuous_re.comp (hc_a r hr))).rpow_const
          (fun _ => Or.inr (by linarith))).aestronglyMeasurable
    · exact Filter.Eventually.mono hmem_ev fun r hr => ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) p)]
        exact rpow_le_rpow (abs_nonneg _)
          (le_trans (Complex.abs_re_le_norm _) (le_trans (hM _ (hz_mem r hr t)) (le_max_left _ _)))
          (by linarith)
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · exact Filter.Eventually.mono hIoc_ae fun t ht =>
        (((continuous_abs.comp Complex.continuous_re).rpow_const
          (fun _ => Or.inr (by linarith))).tendsto (b t)).comp ht
  have ht1' : Tendsto (fun r : ℝ =>
      circleLp p (fun t => ‖a ((r : ℂ) * Complex.exp (Complex.I * t))‖))
      (𝓝[<] 1) (𝓝 (circleLp p (fun t => ‖b t‖))) := by
    unfold circleLp
    simp only [abs_of_nonneg (norm_nonneg _)]
    exact ((continuous_rpow_const (by positivity : 0 ≤ 1 / p)).tendsto _).comp ht1
  have ht2' : Tendsto (fun r : ℝ =>
      sharpConst p *
        circleLp p (fun t => (a ((r : ℂ) * Complex.exp (Complex.I * t))).re))
      (𝓝[<] 1) (𝓝 (sharpConst p *
        circleLp p (fun t => (b t).re))) := by
    unfold circleLp
    exact (((continuous_rpow_const (by positivity : 0 ≤ 1 / p)).tendsto _).comp ht2).const_mul _
  exact le_of_tendsto_of_tendsto ht1' ht2'
    (hmem_ev.mono fun r hr => radial_ineq hp ⟨hhol, ha0, M, hM⟩ hr)


end Mo255268Proof
end MRiesz423769

open scoped BigOperators ComplexConjugate
open MeasureTheory Real Filter Topology

namespace OMA.P_mo_423769_c2

open OMA.S_mo_423769_c2
open scoped ENNReal NNReal

section FourierHelpers

lemma fact_one_le_ofReal {p : ℝ} (hp : 1 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩

lemma fHat_eq_fourierCoeff {p : ℝ}
    (f : Lp ℂ (ENNReal.ofReal p) circleMeasure) (n : ℤ) :
    fHat f n = fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) n := rfl

lemma integrable_fourier_mul {p : ℝ} (hp : 1 ≤ p)
    (f : Lp ℂ (ENNReal.ofReal p) circleMeasure) (n : ℤ) :
    Integrable (fun t => fourier (-n) t * (f : AddCircle (1 : ℝ) → ℂ) t) circleMeasure := by
  haveI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal p := Fact.out
  have hf : Integrable (f : AddCircle (1 : ℝ) → ℂ) circleMeasure := (Lp.memLp f).integrable hp1
  exact hf.norm.mono' ((fourier (-n)).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun t => by rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul])

lemma fHat_zero {p : ℝ} (hp : 1 ≤ p) (n : ℤ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    fHat (0 : Lp ℂ (ENNReal.ofReal p) circleMeasure) n = 0 := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  change ∫ t, fourier (-n) t * ((0 : Lp ℂ (ENNReal.ofReal p) circleMeasure) :
    AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure = 0
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℂ (ENNReal.ofReal p) circleMeasure] with t ht
  rw [ht]; simp

lemma fHat_add {p : ℝ} (hp : 1 ≤ p)
    (f g : Lp ℂ (ENNReal.ofReal p) circleMeasure) (n : ℤ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    fHat (f + g) n = fHat f n + fHat g n := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  have hae : (fun t => fourier (-n) t * ((f + g : Lp ℂ (ENNReal.ofReal p) circleMeasure) :
      AddCircle (1 : ℝ) → ℂ) t) =ᵐ[circleMeasure]
      fun t => fourier (-n) t * (f : AddCircle (1 : ℝ) → ℂ) t +
        fourier (-n) t * (g : AddCircle (1 : ℝ) → ℂ) t := by
    filter_upwards [Lp.coeFn_add f g] with t ht
    rw [ht, Pi.add_apply, mul_add]
  change ∫ t, fourier (-n) t * ((f + g : Lp ℂ (ENNReal.ofReal p) circleMeasure) :
    AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure = _
  rw [integral_congr_ae hae, integral_add (integrable_fourier_mul hp f n) (integrable_fourier_mul hp g n)]
  rfl

lemma fHat_smul {p : ℝ} (hp : 1 ≤ p) (c : ℂ)
    (f : Lp ℂ (ENNReal.ofReal p) circleMeasure) (n : ℤ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    fHat (c • f) n = c * fHat f n := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  have hae : (fun t => fourier (-n) t * ((c • f : Lp ℂ (ENNReal.ofReal p) circleMeasure) :
      AddCircle (1 : ℝ) → ℂ) t) =ᵐ[circleMeasure]
      fun t => c * (fourier (-n) t * (f : AddCircle (1 : ℝ) → ℂ) t) := by
    filter_upwards [Lp.coeFn_smul c f] with t ht
    rw [ht, Pi.smul_apply, smul_eq_mul]; ring
  change ∫ t, fourier (-n) t * ((c • f : Lp ℂ (ENNReal.ofReal p) circleMeasure) :
    AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure = _
  rw [integral_congr_ae hae, integral_const_mul]
  rfl

lemma fHat_neg {p : ℝ} (hp : 1 ≤ p)
    (f : Lp ℂ (ENNReal.ofReal p) circleMeasure) (n : ℤ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    fHat (-f) n = -fHat f n := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  simpa using fHat_smul hp (-1) f n

lemma fHat_sub {p : ℝ} (hp : 1 ≤ p)
    (f g : Lp ℂ (ENNReal.ofReal p) circleMeasure) (n : ℤ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    fHat (f - g) n = fHat f n - fHat g n := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  rw [sub_eq_add_neg, fHat_add hp, fHat_neg hp, sub_eq_add_neg]

lemma fHat_sum {p : ℝ} (hp : 1 ≤ p) {ι : Type*} (s : Finset ι)
    (f : ι → Lp ℂ (ENNReal.ofReal p) circleMeasure) (n : ℤ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    fHat (∑ i ∈ s, f i) n = ∑ i ∈ s, fHat (f i) n := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  classical
  induction s using Finset.induction with
  | empty => simp [fHat_zero hp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fHat_add hp, ih, Finset.sum_insert ha]

lemma fHat_congr_ae {p : ℝ} {f : Lp ℂ (ENNReal.ofReal p) circleMeasure}
    {g : AddCircle (1 : ℝ) → ℂ} (h : (f : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] g) (n : ℤ) :
    fHat f n = ∫ t, fourier (-n) t * g t ∂circleMeasure :=
  integral_congr_ae (h.mono fun t ht => by dsimp only; rw [ht])

lemma fHat_fourierLp {p : ℝ} (hp : 1 ≤ p) (k n : ℤ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    fHat (fourierLp (T := (1 : ℝ)) (ENNReal.ofReal p) k : Lp ℂ (ENNReal.ofReal p) circleMeasure) n =
      if n = k then 1 else 0 := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  rw [fHat_eq_fourierCoeff, fourierCoeff_congr_ae (coeFn_fourierLp (T := (1 : ℝ)) (ENNReal.ofReal p) k)]
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) k) n
  simp only [Pi.single_apply] at h
  exact h

lemma mem_span_fourierLp_decomp {p : ℝ} (hp : 1 ≤ p)
    {u : letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
      Lp ℂ (ENNReal.ofReal p) circleMeasure}
    (hu : letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
      u ∈ Submodule.span ℂ
        (Set.range (fourierLp (T := (1 : ℝ)) (ENNReal.ofReal p) :
          ℤ → Lp ℂ (ENNReal.ofReal p) circleMeasure))) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    ∃ (s : Finset ℤ) (c : ℤ → ℂ),
      u = ∑ k ∈ s, c k • fourierLp (T := (1 : ℝ)) (ENNReal.ofReal p) k := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  induction hu using Submodule.span_induction with
  | mem x hx => rcases hx with ⟨m, rfl⟩; exact ⟨{m}, fun _ => 1, by simp⟩
  | zero => exact ⟨∅, fun _ => 0, by simp⟩
  | add x y _ _ ihx ihy =>
    rcases ihx with ⟨T1, d1, hx⟩; rcases ihy with ⟨T2, d2, hy⟩
    refine ⟨T1 ∪ T2, fun m => (if m ∈ T1 then d1 m else 0) + (if m ∈ T2 then d2 m else 0), ?_⟩
    rw [hx, hy]; simp only [add_smul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_subset_zero_on_sdiff Finset.subset_union_left
        (fun m hm => by simp [(Finset.mem_sdiff.mp hm).2]) (fun m hm => by simp [hm])
    · refine Finset.sum_subset_zero_on_sdiff Finset.subset_union_right
        (fun m hm => by simp [(Finset.mem_sdiff.mp hm).2]) (fun m hm => by simp [hm])
  | smul a x _ ihx =>
    rcases ihx with ⟨T, d, hx⟩
    exact ⟨T, fun m => a * d m, by
      rw [hx, Finset.smul_sum]; exact Finset.sum_congr rfl fun m _ => by rw [smul_smul]⟩

lemma mem_Hp_fourierLp {p : ℝ} (hp : 1 ≤ p) (k : ℕ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    (fourierLp (T := (1 : ℝ)) (ENNReal.ofReal p) (k : ℤ) : Lp ℂ (ENNReal.ofReal p) circleMeasure) ∈ Hp p hp := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  intro n hn
  rw [fHat_fourierLp hp (k : ℤ) n, if_neg (by omega)]

lemma norm_fHat_le {p : ℝ} (hp : 1 ≤ p)
    (f : Lp ℂ (ENNReal.ofReal p) circleMeasure) (n : ℤ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    ‖fHat f n‖ ≤ ‖f‖ := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal p := Fact.out
  calc ‖fHat f n‖
      = ‖∫ t, fourier (-n) t * (f : AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure‖ := rfl
    _ ≤ ∫ t, ‖fourier (-n) t * (f : AddCircle (1 : ℝ) → ℂ) t‖ ∂circleMeasure :=
        norm_integral_le_integral_norm _
    _ = ∫ t, ‖(f : AddCircle (1 : ℝ) → ℂ) t‖ ∂circleMeasure := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only; rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
    _ = (eLpNorm (f : AddCircle (1 : ℝ) → ℂ) 1 circleMeasure).toReal := by
        rw [eLpNorm_one_eq_lintegral_enorm,
          integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _)
            (Lp.aestronglyMeasurable f).norm]
        congr 1; exact lintegral_congr fun t => ofReal_norm _
    _ ≤ (eLpNorm (f : AddCircle (1 : ℝ) → ℂ) (ENNReal.ofReal p) circleMeasure).toReal := by
        refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top ?_
        have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 (Lp.aestronglyMeasurable f)
        simpa [measure_univ] using h
    _ = ‖f‖ := (Lp.norm_def f).symm

noncomputable def fHatCLM {p : ℝ} (hp : 1 ≤ p) (n : ℤ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    Lp ℂ (ENNReal.ofReal p) circleMeasure →L[ℂ] ℂ :=
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  LinearMap.mkContinuous
    { toFun := fun f => fHat f n
      map_add' := fun f g => fHat_add hp f g n
      map_smul' := fun c f => by simpa [smul_eq_mul] using fHat_smul hp c f n }
    1
    (fun f => by simpa using norm_fHat_le hp f n)

lemma hp_isClosed {p : ℝ} (hp : 1 ≤ p) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    IsClosed (Hp p hp : Set (Lp ℂ (ENNReal.ofReal p) circleMeasure)) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  have hset : (Hp p hp : Set (Lp ℂ (ENNReal.ofReal p) circleMeasure)) =
      ⋂ (n : ℤ) (_ : n < 0), (fHatCLM hp n) ⁻¹' {0} := by
    ext f; simp [Hp, fHatCLM]
  rw [hset]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_singleton.preimage (fHatCLM hp n).continuous

lemma conj_exp_pair {p : ℝ} (hp : 1 < p) :
    let q := p / (p - 1)
    1 < q ∧ 1 / p + 1 / q = 1 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [one_lt_div (by linarith)]; linarith
  · field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]; ring

lemma norm_toReal_Lp_eq {p : ℝ} (hp : 1 ≤ p)
    (f : Lp ℂ (ENNReal.ofReal p) circleMeasure) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    ‖f‖ = (∫ t, ‖(f : AddCircle (1 : ℝ) → ℂ) t‖ ^ p ∂circleMeasure) ^ (1 / p) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  have hp_pos : 0 < p := by linarith
  have hpE_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hpE_net : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal hpE_ne0 hpE_net]
  simp only [ENNReal.toReal_ofReal hp_pos.le, one_div]
  have hint : Integrable (fun t => ‖(f : AddCircle (1 : ℝ) → ℂ) t‖ ^ p) circleMeasure := by
    simpa [ENNReal.toReal_ofReal hp_pos.le] using
      (Lp.memLp f).integrable_norm_rpow hpE_ne0 hpE_net
  have hl : (∫⁻ t, ‖(f : AddCircle (1 : ℝ) → ℂ) t‖ₑ ^ p ∂circleMeasure) =
      ENNReal.ofReal (∫ t, ‖(f : AddCircle (1 : ℝ) → ℂ) t‖ ^ p ∂circleMeasure) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) p)
      hint.aestronglyMeasurable, ENNReal.ofReal_toReal]
    · exact lintegral_congr fun t => by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    · have hfin := (Lp.memLp f).eLpNorm_ne_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpE_ne0 hpE_net] at hfin
      simp only [ENNReal.toReal_ofReal hp_pos.le] at hfin
      intro htop
      apply hfin
      have : (∫⁻ t, ENNReal.ofReal (‖(f : AddCircle (1 : ℝ) → ℂ) t‖ ^ p) ∂circleMeasure) =
          ∫⁻ t, ‖(f : AddCircle (1 : ℝ) → ℂ) t‖ₑ ^ p ∂circleMeasure :=
        lintegral_congr fun t => by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
      rw [← this, htop, ENNReal.top_rpow_of_pos (by positivity)]
  rw [hl, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) p) (by positivity)]
  exact ENNReal.toReal_ofReal (Real.rpow_nonneg
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) p) _)

lemma norm_memLp_eq_integral_rpow {p : ℝ} (hp : 1 ≤ p)
    {f : AddCircle (1 : ℝ) → ℂ} (hf : MemLp f (ENNReal.ofReal p) circleMeasure) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    ‖hf.toLp f‖ = (∫ t, ‖f t‖ ^ p ∂circleMeasure) ^ (1 / p) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  rw [norm_toReal_Lp_eq hp]
  congr 1
  exact integral_congr_ae ((MemLp.coeFn_toLp hf).mono fun t ht => by dsimp only; rw [ht])

/-- Dual witness function `g(t) = ‖f(t)‖^{p-2} conj(f(t))` in `L^q` (works even at `0`). -/
lemma memLp_dual_witness {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f : AddCircle (1 : ℝ) → ℂ} (hf : MemLp f (ENNReal.ofReal p) circleMeasure) :
    let g : AddCircle (1 : ℝ) → ℂ := fun t => ((‖f t‖ ^ (p - 2) : ℝ) : ℂ) * conj (f t)
    MemLp g (ENNReal.ofReal q) circleMeasure ∧
    (∀ t, f t * g t = ((‖f t‖ ^ p : ℝ) : ℂ)) ∧
    (∀ t, ‖g t‖ = ‖f t‖ ^ (p - 1)) ∧
    (∫ t, ‖g t‖ ^ q ∂circleMeasure) = ∫ t, ‖f t‖ ^ p ∂circleMeasure := by
  intro g
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hp1q : (p - 1) * q = p := by
    field_simp [hp_pos.ne', hq_pos.ne'] at hpq
    nlinarith
  have hfg : ∀ t, f t * g t = ((‖f t‖ ^ p : ℝ) : ℂ) := fun t => by
    dsimp only [g]
    by_cases h : f t = 0
    · simp [h, Real.zero_rpow hp_pos.ne']
    · have hpos : 0 < ‖f t‖ := norm_pos_iff.mpr h
      calc f t * (((‖f t‖ ^ (p - 2) : ℝ) : ℂ) * conj (f t))
          = ((‖f t‖ ^ (p - 2) : ℝ) : ℂ) * (f t * conj (f t)) := by ring
        _ = ((‖f t‖ ^ (p - 2) : ℝ) : ℂ) * ((‖f t‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = ((‖f t‖ ^ (p - 2) * ‖f t‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.rpow_two]
        _ = ((‖f t‖ ^ p : ℝ) : ℂ) := by
            rw [← Real.rpow_add hpos]; congr 2; ring
  have hgnorm : ∀ t, ‖g t‖ = ‖f t‖ ^ (p - 1) := fun t => by
    dsimp only [g]
    by_cases h : f t = 0
    · simp [h, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · have hpos : 0 < ‖f t‖ := norm_pos_iff.mpr h
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
        RCLike.norm_conj]
      calc ‖f t‖ ^ (p - 2) * ‖f t‖
          = ‖f t‖ ^ (p - 2) * ‖f t‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ‖f t‖ ^ (p - 1) := by rw [← Real.rpow_add hpos]; congr 1; ring
  have hgpow : ∀ t, ‖g t‖ ^ q = ‖f t‖ ^ p := fun t => by
    rw [hgnorm t, ← Real.rpow_mul (norm_nonneg _), hp1q]
  have hgm : AEStronglyMeasurable g circleMeasure := by
    have hmeas_g : Measurable (fun z : ℂ => ((‖z‖ ^ (p - 2) : ℝ) : ℂ) * conj z) :=
      (Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const (p - 2))).mul
        Complex.continuous_conj.measurable
    exact (hmeas_g.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hmem : MemLp g (ENNReal.ofReal q) circleMeasure := by
    refine ⟨hgm, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal hq_pos.le]
    have hfin := hf.eLpNorm_ne_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top] at hfin
    simp only [ENNReal.toReal_ofReal hp_pos.le] at hfin
    have heq : (∫⁻ t, ‖g t‖ₑ ^ q ∂circleMeasure) = ∫⁻ t, ‖f t‖ₑ ^ p ∂circleMeasure :=
      lintegral_congr fun t => by
        rw [← ofReal_norm, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, hgpow t]
    rw [heq]
    have hlt : (∫⁻ t, ‖f t‖ₑ ^ p ∂circleMeasure) ≠ ∞ := by
      intro ht; apply hfin; rw [ht, ENNReal.top_rpow_of_pos (by positivity)]
    exact (ENNReal.rpow_ne_top_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / q) hlt).lt_top
  exact ⟨hmem, hfg, hgnorm, integral_congr_ae (ae_of_all _ hgpow)⟩

lemma lp_eq_of_fHat_eq {p : ℝ} (hp : 1 < p)
    {f g : Lp ℂ (ENNReal.ofReal p) circleMeasure}
    (h : ∀ n : ℤ, fHat f n = fHat g n) : f = g := by
  haveI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
  suffices hzero : ∀ u : Lp ℂ (ENNReal.ofReal p) circleMeasure,
      (∀ n : ℤ, fHat u n = 0) → u = 0 by
    have := hzero (f - g) fun n => by rw [fHat_sub hp.le, h n, sub_self]
    exact sub_eq_zero.mp this
  intro u hu
  let q := p / (p - 1)
  obtain ⟨hq, hpq⟩ := conj_exp_pair hp
  haveI : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq.le
  have hp_pos : 0 < p := by linarith
  obtain ⟨hmem_v, huv, _, _⟩ := memLp_dual_witness hp hq hpq (Lp.memLp u)
  let vLp : Lp ℂ (ENNReal.ofReal q) circleMeasure := hmem_v.toLp _
  have hzero_span : ∀ w : Lp ℂ (ENNReal.ofReal q) circleMeasure,
      w ∈ Submodule.span ℂ (Set.range (fourierLp (T := (1 : ℝ)) (ENNReal.ofReal q) : ℤ → Lp ℂ (ENNReal.ofReal q) circleMeasure)) →
      ∫ t, (u : AddCircle (1 : ℝ) → ℂ) t * (w : AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨m, rfl⟩
      have hae : (fun t => (u : AddCircle (1 : ℝ) → ℂ) t *
          ((fourierLp (T := (1 : ℝ)) (ENNReal.ofReal q) m : Lp ℂ (ENNReal.ofReal q) circleMeasure) :
            AddCircle (1 : ℝ) → ℂ) t) =ᵐ[circleMeasure]
          fun t => fourier (-(-m)) t * (u : AddCircle (1 : ℝ) → ℂ) t := by
        filter_upwards [coeFn_fourierLp (T := (1 : ℝ)) (ENNReal.ofReal q) m] with t ht
        rw [ht, neg_neg, mul_comm]
      rw [integral_congr_ae hae]
      exact hu (-m)
    | zero =>
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℂ (ENNReal.ofReal q) circleMeasure] with t ht
      rw [ht]; simp
    | add x y _ _ ihx ihy =>
      have hae : (fun t => (u : AddCircle (1 : ℝ) → ℂ) t *
          ((x + y : Lp ℂ (ENNReal.ofReal q) circleMeasure) : AddCircle (1 : ℝ) → ℂ) t) =ᵐ[circleMeasure]
          fun t => (u : AddCircle (1 : ℝ) → ℂ) t * (x : AddCircle (1 : ℝ) → ℂ) t +
            (u : AddCircle (1 : ℝ) → ℂ) t * (y : AddCircle (1 : ℝ) → ℂ) t := by
        filter_upwards [Lp.coeFn_add x y] with t ht
        rw [ht, Pi.add_apply, mul_add]
      rw [integral_congr_ae hae,
        integral_add (integrable_mul_of_memLp hp hq hpq (Lp.memLp u) (Lp.memLp x))
          (integrable_mul_of_memLp hp hq hpq (Lp.memLp u) (Lp.memLp y)),
        ihx, ihy, add_zero]
    | smul c x _ ihx =>
      have hae : (fun t => (u : AddCircle (1 : ℝ) → ℂ) t *
          ((c • x : Lp ℂ (ENNReal.ofReal q) circleMeasure) : AddCircle (1 : ℝ) → ℂ) t) =ᵐ[circleMeasure]
          fun t => c * ((u : AddCircle (1 : ℝ) → ℂ) t * (x : AddCircle (1 : ℝ) → ℂ) t) := by
        filter_upwards [Lp.coeFn_smul c x] with t ht
        rw [ht, Pi.smul_apply, smul_eq_mul]; ring
      rw [integral_congr_ae hae, integral_const_mul, ihx, mul_zero]
  have hint_zero : ∫ t, (u : AddCircle (1 : ℝ) → ℂ) t * (vLp : AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure = 0 := by
    have hnorm0 : ‖∫ t, (u : AddCircle (1 : ℝ) → ℂ) t * (vLp : AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      have hdense : vLp ∈ (Submodule.span ℂ
          (Set.range (fourierLp (T := (1 : ℝ)) (ENNReal.ofReal q) : ℤ → Lp ℂ (ENNReal.ofReal q) circleMeasure))).topologicalClosure := by
        rw [span_fourierLp_closure_eq_top (T := (1 : ℝ)) ENNReal.ofReal_ne_top]
        trivial
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hdense
      obtain ⟨w, hw, hdist⟩ := hdense (ε / (‖u‖ + 1)) (by positivity)
      have hsub : ∫ t, (u : AddCircle (1 : ℝ) → ℂ) t * (vLp : AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure =
          ∫ t, (u : AddCircle (1 : ℝ) → ℂ) t * ((vLp - w : Lp ℂ (ENNReal.ofReal q) circleMeasure) :
            AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure := by
        have hae : (fun t => (u : AddCircle (1 : ℝ) → ℂ) t *
            ((vLp - w : Lp ℂ (ENNReal.ofReal q) circleMeasure) : AddCircle (1 : ℝ) → ℂ) t) =ᵐ[circleMeasure]
            fun t => (u : AddCircle (1 : ℝ) → ℂ) t * (vLp : AddCircle (1 : ℝ) → ℂ) t -
              (u : AddCircle (1 : ℝ) → ℂ) t * (w : AddCircle (1 : ℝ) → ℂ) t := by
          filter_upwards [Lp.coeFn_sub vLp w] with t ht
          rw [ht, Pi.sub_apply, mul_sub]
        rw [integral_congr_ae hae,
          integral_sub (integrable_mul_of_memLp hp hq hpq (Lp.memLp u) (Lp.memLp vLp))
            (integrable_mul_of_memLp hp hq hpq (Lp.memLp u) (Lp.memLp w)),
          hzero_span w hw, sub_zero]
      rw [hsub]
      calc ‖∫ t, (u : AddCircle (1 : ℝ) → ℂ) t * ((vLp - w : Lp ℂ (ENNReal.ofReal q) circleMeasure) :
              AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure‖
          ≤ ‖u‖ * ‖vLp - w‖ := by
            have := norm_integral_mul_le hp hq hpq (Lp.memLp u) (Lp.memLp (vLp - w))
            simpa only [Lp.norm_def] using this
        _ ≤ ‖u‖ * (ε / (‖u‖ + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [← dist_eq_norm]; exact hdist.le
        _ ≤ ε := by
            rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
            nlinarith [norm_nonneg u]
    exact norm_eq_zero.mp hnorm0
  have hae_uv : (fun t => (u : AddCircle (1 : ℝ) → ℂ) t * (vLp : AddCircle (1 : ℝ) → ℂ) t) =ᵐ[circleMeasure]
      fun t => ((‖(u : AddCircle (1 : ℝ) → ℂ) t‖ ^ p : ℝ) : ℂ) := by
    filter_upwards [MemLp.coeFn_toLp hmem_v] with t ht
    rw [ht, huv t]
  rw [integral_congr_ae hae_uv, integral_complex_ofReal] at hint_zero
  have hint_real : ∫ t, ‖(u : AddCircle (1 : ℝ) → ℂ) t‖ ^ p ∂circleMeasure = 0 :=
    Complex.ofReal_eq_zero.mp hint_zero
  rw [← norm_eq_zero, norm_toReal_Lp_eq hp.le u, hint_real, Real.zero_rpow (by positivity)]

/-! ### M. Riesz Theorem for `1 < p < ∞` -/

lemma circleMeasure_integral_eq_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : AddCircle (1 : ℝ) → E) :
    ∫ t : AddCircle (1 : ℝ), f t ∂circleMeasure = ∫ x in (0 : ℝ)..1, f x := by
  have h := AddCircle.intervalIntegral_preimage (1 : ℝ) 0 f
  simp only [zero_add] at h
  rw [h, AddCircle.volume_eq_smul_haarAddCircle]
  simp [circleMeasure]

lemma circleLp_eq_scale_Lp {p : ℝ} (hp : 1 ≤ p) (g : AddCircle (1 : ℝ) → ℝ) :
    MRiesz423769.circleLp p (fun θ => g ((θ / (2 * π) : ℝ) : AddCircle (1 : ℝ))) =
      (2 * π) ^ (1 / p) * (∫ t : AddCircle (1 : ℝ), |g t| ^ p ∂circleMeasure) ^ (1 / p) := by
  have hpi : 0 < 2 * π := by positivity
  have hscale : ∫ θ in (0 : ℝ)..(2 * π), |g ((θ / (2 * π) : ℝ) : AddCircle (1 : ℝ))| ^ p =
      (2 * π) * ∫ x in (0 : ℝ)..1, |g x| ^ p := by
    have h := intervalIntegral.integral_comp_div
      (fun x : ℝ => |g (x : AddCircle (1 : ℝ))| ^ p) hpi.ne' (a := (0 : ℝ)) (b := 2 * π)
    simpa [div_self hpi.ne', smul_eq_mul] using h
  unfold MRiesz423769.circleLp
  rw [hscale, ← circleMeasure_integral_eq_interval (fun t => |g t| ^ p),
    Real.mul_rpow hpi.le (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p)]

lemma fourier_div_two_pi (k : ℤ) (θ : ℝ) :
    fourier (T := (1 : ℝ)) k ((θ / (2 * π) : ℝ) : AddCircle (1 : ℝ)) =
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  push_cast
  field_simp [hpi]

lemma fourier_nat_div_two_pi (k : ℕ) (θ : ℝ) :
    fourier (T := (1 : ℝ)) (k : ℤ) ((θ / (2 * π) : ℝ) : AddCircle (1 : ℝ)) =
      (Complex.exp (Complex.I * (θ : ℂ))) ^ k := by
  rw [fourier_div_two_pi, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

noncomputable def rieszConst (p : ℝ) : ℝ :=
  if 2 < p then 2 * (1 + MRiesz423769.sharpConst p)
  else if p = 2 then 1
  else 2 * (1 + MRiesz423769.sharpConst (p / (p - 1)))

lemma rieszConst_pos {p : ℝ} (hp : 1 < p) : 0 < rieszConst p := by
  unfold rieszConst
  split_ifs with h1 h2
  · have := MRiesz423769.Mo255268Proof.sharpConst_pos h1; linarith
  · norm_num
  · have hlt2 : p < 2 := lt_of_le_of_ne (not_lt.mp h1) h2
    have hq : 2 < p / (p - 1) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    have := MRiesz423769.Mo255268Proof.sharpConst_pos hq; linarith

lemma riesz_poly_real_gt2 {p : ℝ} (hp : 2 < p) (s : Finset ℤ) (c : ℤ → ℂ)
    (hreal : ∀ t : AddCircle (1 : ℝ), (∑ k ∈ s, c k * fourier k t).im = 0) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal (by linarith)
    ‖∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), c k • fourierLp (T := (1 : ℝ)) (ENNReal.ofReal p) k‖ ≤
      (1 + MRiesz423769.sharpConst p) *
        ‖∑ k ∈ s, c k • fourierLp (T := (1 : ℝ)) (ENNReal.ofReal p) k‖ := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal (by linarith)
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  let pE := ENNReal.ofReal p
  let u : Lp ℂ pE circleMeasure := ∑ k ∈ s, c k • fourierLp (T := (1 : ℝ)) pE k
  let ru : Lp ℂ pE circleMeasure := ∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), c k • fourierLp (T := (1 : ℝ)) pE k
  let uFun : AddCircle (1 : ℝ) → ℂ := fun t => ∑ k ∈ s, c k * fourier k t
  let ruFun : AddCircle (1 : ℝ) → ℂ := fun t => ∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), c k * fourier k t
  have hu_ae : (u : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] uFun := by
    have hsum : ∀ (S : Finset ℤ),
        ((∑ k ∈ S, c k • fourierLp (T := (1 : ℝ)) pE k : Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
          fun t => ∑ k ∈ S, c k * fourier k t := by
      intro S; classical
      induction S using Finset.induction with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ pE circleMeasure] with t ht
        simp [ht]
      | insert a S ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (c a • fourierLp (T := (1 : ℝ)) pE a) (∑ k ∈ S, c k • fourierLp (T := (1 : ℝ)) pE k),
          Lp.coeFn_smul (c a) (fourierLp (T := (1 : ℝ)) pE a), coeFn_fourierLp (T := (1 : ℝ)) pE a, ih] with t hadd hsmul hf hS
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hf, hS, Finset.sum_insert ha]
    exact hsum s
  have hru_ae : (ru : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] ruFun := by
    have hsum : ∀ (S : Finset ℤ),
        ((∑ k ∈ S, c k • fourierLp (T := (1 : ℝ)) pE k : Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
          fun t => ∑ k ∈ S, c k * fourier k t := by
      intro S; classical
      induction S using Finset.induction with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ pE circleMeasure] with t ht
        simp [ht]
      | insert a S ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (c a • fourierLp (T := (1 : ℝ)) pE a) (∑ k ∈ S, c k • fourierLp (T := (1 : ℝ)) pE k),
          Lp.coeFn_smul (c a) (fourierLp (T := (1 : ℝ)) pE a), coeFn_fourierLp (T := (1 : ℝ)) pE a, ih] with t hadd hsmul hf hS
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hf, hS, Finset.sum_insert ha]
    exact hsum (s.filter (fun k : ℤ => 0 ≤ k))
  have hfHat_u : ∀ m : ℤ, fHat u m = if m ∈ s then c m else 0 := fun m => by
    simp only [u, fHat_sum hp1, fHat_smul hp1]
    simp_rw [show ∀ x : ℤ, fHat (fourierLp (T := (1 : ℝ)) pE x) m = if m = x then 1 else 0 from
      fun x => fHat_fourierLp hp1 x m, mul_ite, mul_one, mul_zero]
    exact Finset.sum_ite_eq s m c
  have hconj_coeff : ∀ m : ℤ, conj (fHat u m) = fHat u (-m) := fun m => by
    rw [fHat_congr_ae hu_ae m, fHat_congr_ae hu_ae (-m), ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only; rw [map_mul, ← fourier_neg, neg_neg, Complex.conj_eq_iff_im.mpr (hreal t)]
  let N : ℕ := s.sup Int.natAbs
  let a : ℂ → ℂ := fun z => 2 * ∑ k ∈ Finset.Icc 1 N, fHat u (k : ℤ) * z ^ k
  have ha_bd : MRiesz423769.IsBoundedDiskHol a := by
    refine ⟨?_, ?_, ?_⟩
    · have hd : Differentiable ℂ a := by
        dsimp only [a]
        exact (Differentiable.fun_sum fun k _ => (differentiable_pow k).const_mul _).const_mul 2
      exact hd.differentiableOn
    · simp only [a]
      have : ∀ k ∈ Finset.Icc 1 N, fHat u (k : ℤ) * (0 : ℂ) ^ k = 0 := fun k hk => by
        rw [zero_pow (by have := (Finset.mem_Icc.mp hk).1; omega), mul_zero]
      simp [Finset.sum_eq_zero this]
    · refine ⟨2 * ∑ k ∈ Finset.Icc 1 N, ‖fHat u (k : ℤ)‖, fun z hz => ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hz
      dsimp only [a]
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.le)
  have ha_rb : MRiesz423769.HasRadialBoundary a (fun θ => a (Complex.exp (Complex.I * θ))) := by
    have hcont : Continuous a :=
      (continuous_finset_sum _ fun k _ => (continuous_pow k).const_mul _).const_mul 2
    refine ae_of_all _ fun θ => ?_
    have ht : Tendsto (fun r : ℝ => (r : ℂ) * Complex.exp (Complex.I * θ))
        (𝓝[<] (1 : ℝ)) (𝓝 (Complex.exp (Complex.I * θ))) := by
      have h1 : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
      simpa using h1.mul_const (Complex.exp (Complex.I * θ))
    exact (hcont.tendsto _).comp ht
  have hbd_ineq := MRiesz423769.Mo255268Proof.boundary_ineq hp ha_bd ha_rb
  -- Relate a(e^{iθ}) to uFun and ruFun
  have ha_ru : ∀ θ : ℝ, ruFun ((θ / (2 * π) : ℝ) : AddCircle (1 : ℝ)) =
      fHat u 0 + (1 / 2 : ℂ) * a (Complex.exp (Complex.I * θ)) := fun θ => by
    let t : AddCircle (1 : ℝ) := ((θ / (2 * π) : ℝ) : AddCircle (1 : ℝ))
    have hsum_eq : ruFun t = fHat u 0 + ∑ k ∈ Finset.Icc 1 N, fHat u (k : ℤ) * fourier (k : ℤ) t := by
      have h1 : ruFun t = ∑ m ∈ Finset.Icc (0 : ℤ) (N : ℤ), fHat u m * fourier m t := by
        rw [show ruFun t = ∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), c k * fourier k t from rfl]
        refine Finset.sum_subset_zero_on_sdiff (fun m hm => ?_) (fun m hm => ?_) (fun m hm => ?_)
        · rw [Finset.mem_filter] at hm
          refine Finset.mem_Icc.mpr ⟨hm.2, ?_⟩
          have : m.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hm.1
          omega
        · have hns : m ∉ s := fun hs =>
            (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨hs, (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hm).1).1⟩)
          simp [hfHat_u m, hns]
        · rw [Finset.mem_filter] at hm
          simp [hfHat_u m, hm.1]
      rw [h1]
      have hsplit : Finset.Icc (0 : ℤ) (N : ℤ) = insert 0 ((Finset.Icc 1 N).image (fun k : ℕ => (k : ℤ))) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro ⟨h0, hN⟩
          by_cases hm0 : m = 0
          · left; exact hm0
          · right; exact ⟨m.toNat, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨k, ⟨hk1, hkN⟩, rfl⟩) <;> omega
      rw [hsplit, Finset.sum_insert (by simp), fourier_zero, mul_one,
        Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
    rw [hsum_eq]
    dsimp only [a]
    rw [show (1 / 2 : ℂ) * (2 * ∑ k ∈ Finset.Icc 1 N, fHat u (k : ℤ) * Complex.exp (Complex.I * ↑θ) ^ k) =
        ∑ k ∈ Finset.Icc 1 N, fHat u (k : ℤ) * Complex.exp (Complex.I * ↑θ) ^ k by ring]
    congr 1; exact Finset.sum_congr rfl fun k _ => by rw [fourier_nat_div_two_pi]
  have ha_re : ∀ θ : ℝ, (a (Complex.exp (Complex.I * θ))).re =
      (uFun ((θ / (2 * π) : ℝ) : AddCircle (1 : ℝ)) - fHat u 0).re := fun θ => by
    let t : AddCircle (1 : ℝ) := ((θ / (2 * π) : ℝ) : AddCircle (1 : ℝ))
    have hu_split : uFun t = fHat u 0 +
        ∑ k ∈ Finset.Icc 1 N, (fHat u (k : ℤ) * fourier (k : ℤ) t +
          fHat u (-(k : ℤ)) * fourier (-(k : ℤ)) t) := by
      have h1 : uFun t = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fHat u m * fourier m t := by
        refine Finset.sum_subset_zero_on_sdiff (fun m hm => ?_) (fun m hm => ?_) (fun m hm => ?_)
        · have : m.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hm
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · have hns : m ∉ s := fun hs => (Finset.mem_sdiff.mp hm).2 hs
          simp [hfHat_u m, hns]
        · simp [hfHat_u m, hm]
      rw [h1]
      have hsplit : Finset.Icc (-(N : ℤ)) (N : ℤ) =
          insert 0 ((Finset.Icc 1 N).image (fun k : ℕ => (k : ℤ)) ∪
            (Finset.Icc 1 N).image (fun k : ℕ => -(k : ℤ))) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        constructor
        · intro ⟨hl, hr⟩
          by_cases hm0 : m = 0
          · left; exact hm0
          · by_cases hmpos : 0 < m
            · right; left; exact ⟨m.toNat, ⟨by omega, by omega⟩, by omega⟩
            · right; right; exact ⟨(-m).toNat, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨k, ⟨hk1, hkN⟩, rfl⟩ | ⟨k, ⟨hk1, hkN⟩, rfl⟩) <;> omega
      rw [hsplit, Finset.sum_insert (by simp), fourier_zero, mul_one,
        Finset.sum_union (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨k1, hk1, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨k2, hk2, heq⟩
          have := (Finset.mem_Icc.mp hk1).1; have := (Finset.mem_Icc.mp hk2).1; omega),
        Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
        Finset.sum_image (fun a _ b _ h => by omega), ← Finset.sum_add_distrib]
    have hre_sum : (uFun t - fHat u 0).re =
        2 * ∑ k ∈ Finset.Icc 1 N, (fHat u (k : ℤ) * fourier (k : ℤ) t).re := by
      rw [hu_split, add_sub_cancel_left, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.add_re, ← hconj_coeff (k : ℤ), fourier_neg, ← map_mul, Complex.conj_re]; ring
    rw [hre_sum]
    dsimp only [a]
    rw [Complex.mul_re, Complex.re_sum]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    congr 1; exact Finset.sum_congr rfl fun k _ => by rw [fourier_nat_div_two_pi]
  -- Convert boundary_ineq to Lp norms on AddCircle 1
  have hnorm_a_le : (∫ t : AddCircle (1 : ℝ), ‖ruFun t - fHat u 0‖ ^ p ∂circleMeasure) ^ (1 / p) ≤
      (1 / 2) * MRiesz423769.sharpConst p *
        (∫ t : AddCircle (1 : ℝ), ‖uFun t - fHat u 0‖ ^ p ∂circleMeasure) ^ (1 / p) := by
    have hL : MRiesz423769.circleLp p (fun θ => ‖a (Complex.exp (Complex.I * θ))‖) =
        (2 * π) ^ (1 / p) * (∫ t : AddCircle (1 : ℝ), |2 * ‖ruFun t - fHat u 0‖| ^ p ∂circleMeasure) ^ (1 / p) := by
      rw [← circleLp_eq_scale_Lp hp1 (fun t => 2 * ‖ruFun t - fHat u 0‖)]
      congr 1; ext θ
      have := ha_ru θ
      have heq : a (Complex.exp (Complex.I * θ)) = 2 * (ruFun ((θ / (2 * π) : ℝ) : AddCircle (1 : ℝ)) - fHat u 0) := by
        linear_combination -2 * this
      rw [heq, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hR : MRiesz423769.circleLp p (fun θ => (a (Complex.exp (Complex.I * θ))).re) =
        (2 * π) ^ (1 / p) * (∫ t : AddCircle (1 : ℝ), |(uFun t - fHat u 0).re| ^ p ∂circleMeasure) ^ (1 / p) := by
      rw [← circleLp_eq_scale_Lp hp1 (fun t => (uFun t - fHat u 0).re)]
      congr 1; ext θ; rw [ha_re θ]
    rw [hL, hR] at hbd_ineq
    have hsc : 0 < (2 * π) ^ (1 / p) := by positivity
    have hcancel : (∫ t : AddCircle (1 : ℝ), |2 * ‖ruFun t - fHat u 0‖| ^ p ∂circleMeasure) ^ (1 / p) ≤
        MRiesz423769.sharpConst p *
          (∫ t : AddCircle (1 : ℝ), |(uFun t - fHat u 0).re| ^ p ∂circleMeasure) ^ (1 / p) := by
      refine le_of_mul_le_mul_left ?_ hsc
      linarith
    have h2out : (∫ t : AddCircle (1 : ℝ), |2 * ‖ruFun t - fHat u 0‖| ^ p ∂circleMeasure) ^ (1 / p) =
        2 * (∫ t : AddCircle (1 : ℝ), ‖ruFun t - fHat u 0‖ ^ p ∂circleMeasure) ^ (1 / p) := by
      have : ∀ t, |2 * ‖ruFun t - fHat u 0‖| ^ p = 2 ^ p * ‖ruFun t - fHat u 0‖ ^ p := fun t => by
        rw [abs_of_nonneg (by positivity), Real.mul_rpow (by norm_num) (norm_nonneg _)]
      simp_rw [this, integral_const_mul]
      rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) p),
        ← Real.rpow_mul (by norm_num)]
      have : p * (1 / p) = 1 := by field_simp
      rw [this, Real.rpow_one]
    have hre_norm : ∀ t, |(uFun t - fHat u 0).re| ^ p = ‖uFun t - fHat u 0‖ ^ p := fun t => by
      have him0 : (uFun t - fHat u 0).im = 0 := by
        rw [Complex.sub_im, hreal t, zero_sub, neg_eq_zero]
        have h0 := hconj_coeff 0; simp only [neg_zero] at h0
        exact Complex.conj_eq_iff_im.mp h0
      have hnorm_eq : uFun t - fHat u 0 = ((uFun t - fHat u 0).re : ℂ) :=
        Complex.ext rfl him0
      conv_rhs => rw [hnorm_eq]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h2out] at hcancel
    simp_rw [hre_norm] at hcancel
    linarith
  -- Finish via triangle inequality in L^p and |c0| ≤ ‖u‖_p
  let c0Lp : Lp ℂ pE circleMeasure := fHat u 0 • fourierLp (T := (1 : ℝ)) pE 0
  have hc0_norm : ‖c0Lp‖ = ‖fHat u 0‖ := by
    rw [norm_toReal_Lp_eq hp1 c0Lp]
    have hae : (fun t => ‖(c0Lp : AddCircle (1 : ℝ) → ℂ) t‖ ^ p) =ᵐ[circleMeasure]
        fun _ => ‖fHat u 0‖ ^ p := by
      filter_upwards [Lp.coeFn_smul (fHat u 0) (fourierLp (T := (1 : ℝ)) pE 0), coeFn_fourierLp (T := (1 : ℝ)) pE 0] with t hs hf
      rw [hs, Pi.smul_apply, smul_eq_mul, hf, fourier_zero, mul_one]
    rw [integral_congr_ae hae, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hru_sub_norm : ‖ru - c0Lp‖ =
      (∫ t : AddCircle (1 : ℝ), ‖ruFun t - fHat u 0‖ ^ p ∂circleMeasure) ^ (1 / p) := by
    rw [norm_toReal_Lp_eq hp1 (ru - c0Lp)]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ru c0Lp, hru_ae,
      Lp.coeFn_smul (fHat u 0) (fourierLp (T := (1 : ℝ)) pE 0), coeFn_fourierLp (T := (1 : ℝ)) pE 0] with t hsub hr hs hf
    rw [hsub, Pi.sub_apply, hr, hs, Pi.smul_apply, smul_eq_mul, hf, fourier_zero, mul_one]
  have hu_sub_norm : ‖u - c0Lp‖ =
      (∫ t : AddCircle (1 : ℝ), ‖uFun t - fHat u 0‖ ^ p ∂circleMeasure) ^ (1 / p) := by
    rw [norm_toReal_Lp_eq hp1 (u - c0Lp)]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u c0Lp, hu_ae,
      Lp.coeFn_smul (fHat u 0) (fourierLp (T := (1 : ℝ)) pE 0), coeFn_fourierLp (T := (1 : ℝ)) pE 0] with t hsub hu' hs hf
    rw [hsub, Pi.sub_apply, hu', hs, Pi.smul_apply, smul_eq_mul, hf, fourier_zero, mul_one]
  have hc0_le : ‖c0Lp‖ ≤ ‖u‖ := by rw [hc0_norm]; exact norm_fHat_le hp1 u 0
  have hC_pos : 0 < MRiesz423769.sharpConst p := MRiesz423769.Mo255268Proof.sharpConst_pos hp
  calc ‖ru‖ = ‖c0Lp + (ru - c0Lp)‖ := by abel_nf
    _ ≤ ‖c0Lp‖ + ‖ru - c0Lp‖ := norm_add_le _ _
    _ ≤ ‖c0Lp‖ + (1 / 2) * MRiesz423769.sharpConst p * ‖u - c0Lp‖ := by
        rw [hru_sub_norm, hu_sub_norm]; linarith
    _ ≤ ‖c0Lp‖ + (1 / 2) * MRiesz423769.sharpConst p * (‖u‖ + ‖c0Lp‖) := by
        have := norm_sub_le u c0Lp; nlinarith
    _ ≤ ‖u‖ + (1 / 2) * MRiesz423769.sharpConst p * (‖u‖ + ‖u‖) := by nlinarith
    _ = (1 + MRiesz423769.sharpConst p) * ‖u‖ := by ring

lemma riesz_poly_gt2 {p : ℝ} (hp : 2 < p) (s : Finset ℤ) (c : ℤ → ℂ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal (by linarith)
    ‖∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), c k • fourierLp (T := (1 : ℝ)) (ENNReal.ofReal p) k‖ ≤
      rieszConst p * ‖∑ k ∈ s, c k • fourierLp (T := (1 : ℝ)) (ENNReal.ofReal p) k‖ := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal (by linarith)
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  let pE := ENNReal.ofReal p
  have hrc : rieszConst p = 2 * (1 + MRiesz423769.sharpConst p) := by simp [rieszConst, hp]
  rw [hrc]
  let P : Lp ℂ pE circleMeasure := ∑ k ∈ s, c k • fourierLp (T := (1 : ℝ)) pE k
  let rP : Lp ℂ pE circleMeasure := ∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), c k • fourierLp (T := (1 : ℝ)) pE k
  let S : Finset ℤ := s ∪ s.image (fun k => -k)
  let cu : ℤ → ℂ := fun k => (1 / 2 : ℂ) * ((if k ∈ s then c k else 0) + (if -k ∈ s then conj (c (-k)) else 0))
  let cv : ℤ → ℂ := fun k => (-Complex.I / 2 : ℂ) * ((if k ∈ s then c k else 0) - (if -k ∈ s then conj (c (-k)) else 0))
  let PFun : AddCircle (1 : ℝ) → ℂ := fun t => ∑ k ∈ s, c k * fourier k t
  have hsum_ae : ∀ (T : Finset ℤ) (d : ℤ → ℂ),
      ((∑ k ∈ T, d k • fourierLp (T := (1 : ℝ)) pE k : Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
        fun t => ∑ k ∈ T, d k * fourier k t := by
    intro T d; classical
    induction T using Finset.induction with
    | empty => filter_upwards [Lp.coeFn_zero ℂ pE circleMeasure] with t _; simp
    | insert a T ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (d a • fourierLp (T := (1 : ℝ)) pE a) (∑ k ∈ T, d k • fourierLp (T := (1 : ℝ)) pE k),
        Lp.coeFn_smul (d a) (fourierLp (T := (1 : ℝ)) pE a), coeFn_fourierLp (T := (1 : ℝ)) pE a, ih] with t hadd hsmul hf hT
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hf, hT, Finset.sum_insert ha]
  have hPbar_eval : ∀ t, ∑ k ∈ S, (if -k ∈ s then conj (c (-k)) else 0) * fourier k t = conj (PFun t) := fun t => by
    have h1 : ∑ k ∈ S, (if -k ∈ s then conj (c (-k)) else 0) * fourier k t =
        ∑ k ∈ s.image (fun k => -k), conj (c (-k)) * fourier k t := by
      symm; refine Finset.sum_subset_zero_on_sdiff Finset.subset_union_right (fun k hk => ?_) (fun k hk => ?_)
      · have hns : -k ∉ s := fun hs =>
          (Finset.mem_sdiff.mp hk).2 (Finset.mem_image.mpr ⟨-k, hs, neg_neg k⟩)
        simp [hns]
      · rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
        simp [hm]
    rw [h1, Finset.sum_image (fun a _ b _ h => by omega)]
    simp only [PFun, neg_neg, map_sum, map_mul, fourier_neg]
  have hP_eval : ∀ t, ∑ k ∈ S, (if k ∈ s then c k else 0) * fourier k t = PFun t := fun t => by
    symm; refine Finset.sum_subset_zero_on_sdiff Finset.subset_union_left (fun k hk => ?_) (fun k hk => ?_)
    · simp [(Finset.mem_sdiff.mp hk).2]
    · simp [hk]
  have hu_eval : ∀ t, ∑ k ∈ S, cu k * fourier k t = ((PFun t).re : ℂ) := fun t => by
    have : ∑ k ∈ S, cu k * fourier k t =
        (1 / 2 : ℂ) * ((∑ k ∈ S, (if k ∈ s then c k else 0) * fourier k t) +
          ∑ k ∈ S, (if -k ∈ s then conj (c (-k)) else 0) * fourier k t) := by
      simp only [cu, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, hP_eval, hPbar_eval, Complex.add_conj]
    push_cast; ring
  have hv_eval : ∀ t, ∑ k ∈ S, cv k * fourier k t = ((PFun t).im : ℂ) := fun t => by
    have : ∑ k ∈ S, cv k * fourier k t =
        (-Complex.I / 2 : ℂ) * ((∑ k ∈ S, (if k ∈ s then c k else 0) * fourier k t) -
          ∑ k ∈ S, (if -k ∈ s then conj (c (-k)) else 0) * fourier k t) := by
      simp only [cv, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, hP_eval, hPbar_eval, Complex.sub_conj]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    apply Complex.ext <;> simp [div_eq_mul_inv] <;> ring
  let U : Lp ℂ pE circleMeasure := ∑ k ∈ S, cu k • fourierLp (T := (1 : ℝ)) pE k
  let V : Lp ℂ pE circleMeasure := ∑ k ∈ S, cv k • fourierLp (T := (1 : ℝ)) pE k
  let rU : Lp ℂ pE circleMeasure := ∑ k ∈ S.filter (fun k : ℤ => 0 ≤ k), cu k • fourierLp (T := (1 : ℝ)) pE k
  let rV : Lp ℂ pE circleMeasure := ∑ k ∈ S.filter (fun k : ℤ => 0 ≤ k), cv k • fourierLp (T := (1 : ℝ)) pE k
  have hru_bd := riesz_poly_real_gt2 hp S cu (fun t => by rw [hu_eval]; exact Complex.ofReal_im _)
  have hrv_bd := riesz_poly_real_gt2 hp S cv (fun t => by rw [hv_eval]; exact Complex.ofReal_im _)
  have hrP_eq : rP = rU + Complex.I • rV := by
    refine lp_eq_of_fHat_eq (by linarith) fun n => ?_
    rw [fHat_add hp1, fHat_smul hp1]
    have hsum_f : ∀ (T : Finset ℤ) (d : ℤ → ℂ),
        fHat (∑ k ∈ T.filter (fun k : ℤ => 0 ≤ k), d k • fourierLp (T := (1 : ℝ)) pE k) n =
          if 0 ≤ n then (if n ∈ T then d n else 0) else 0 := fun T d => by
      simp only [fHat_sum hp1, fHat_smul hp1]
      simp_rw [show ∀ x : ℤ, fHat (fourierLp (T := (1 : ℝ)) pE x) n = if n = x then 1 else 0 from
        fun x => fHat_fourierLp hp1 x n, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      by_cases hn0 : 0 ≤ n <;> simp [Finset.mem_filter, hn0]
    rw [hsum_f s c, hsum_f S cu, hsum_f S cv]
    by_cases hn0 : 0 ≤ n
    · simp only [if_pos hn0]
      by_cases hns : n ∈ s
      · have hnS : n ∈ S := Finset.mem_union_left _ hns
        simp only [if_pos hns, if_pos hnS, cu, cv]
        have hI : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
          rw [show Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 by ring, Complex.I_mul_I]
          norm_num
        rw [show Complex.I * (-Complex.I / 2 * (c n - if -n ∈ s then conj (c (-n)) else 0)) =
            (Complex.I * (-Complex.I / 2)) * (c n - if -n ∈ s then conj (c (-n)) else 0) by ring, hI]
        ring
      · by_cases hnS : n ∈ S
        · simp only [if_neg hns, if_pos hnS, cu, cv]
          have hI : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
            rw [show Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 by ring, Complex.I_mul_I]
            norm_num
          rw [show Complex.I * (-Complex.I / 2 * (0 - if -n ∈ s then conj (c (-n)) else 0)) =
              (Complex.I * (-Complex.I / 2)) * (0 - if -n ∈ s then conj (c (-n)) else 0) by ring, hI]
          ring
        · simp [hns, hnS]
    · simp [hn0]
  have hU_le : ‖U‖ ≤ ‖P‖ := by
    rw [norm_toReal_Lp_eq hp1 U, norm_toReal_Lp_eq hp1 P]
    refine Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) p) ?_ (by positivity)
    refine integral_mono_ae ?_ ?_ ?_
    · simpa [pE, ENNReal.toReal_ofReal hp_pos.le] using (Lp.memLp U).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    · simpa [pE, ENNReal.toReal_ofReal hp_pos.le] using (Lp.memLp P).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    · filter_upwards [hsum_ae S cu, hsum_ae s c] with t htU htP
      rw [htU, htP, hu_eval, Complex.norm_real, Real.norm_eq_abs]
      exact Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm _) hp_pos.le
  have hV_le : ‖V‖ ≤ ‖P‖ := by
    rw [norm_toReal_Lp_eq hp1 V, norm_toReal_Lp_eq hp1 P]
    refine Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) p) ?_ (by positivity)
    refine integral_mono_ae ?_ ?_ ?_
    · simpa [pE, ENNReal.toReal_ofReal hp_pos.le] using (Lp.memLp V).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    · simpa [pE, ENNReal.toReal_ofReal hp_pos.le] using (Lp.memLp P).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    · filter_upwards [hsum_ae S cv, hsum_ae s c] with t htV htP
      rw [htV, htP, hv_eval, Complex.norm_real, Real.norm_eq_abs]
      exact Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm _) hp_pos.le
  have hC_nn : 0 ≤ 1 + MRiesz423769.sharpConst p := by
    have := MRiesz423769.Mo255268Proof.sharpConst_pos hp; linarith
  calc ‖rP‖ = ‖rU + Complex.I • rV‖ := by rw [hrP_eq]
    _ ≤ ‖rU‖ + ‖Complex.I • rV‖ := norm_add_le _ _
    _ = ‖rU‖ + ‖rV‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ (1 + MRiesz423769.sharpConst p) * ‖U‖ + (1 + MRiesz423769.sharpConst p) * ‖V‖ :=
        add_le_add hru_bd hrv_bd
    _ ≤ (1 + MRiesz423769.sharpConst p) * ‖P‖ + (1 + MRiesz423769.sharpConst p) * ‖P‖ := by
        nlinarith
    _ = 2 * (1 + MRiesz423769.sharpConst p) * ‖P‖ := by ring

lemma riesz_poly_eq2 (s : Finset ℤ) (c : ℤ → ℂ) :
    letI : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := fact_one_le_ofReal (by norm_num)
    ‖∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), c k • fourierLp (T := (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) k‖ ≤
      rieszConst 2 * ‖∑ k ∈ s, c k • fourierLp (T := (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) k‖ := by
  letI : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := fact_one_le_ofReal (by norm_num)
  have hrc : rieszConst 2 = 1 := by simp [rieszConst]
  rw [hrc, one_mul]
  let pE := ENNReal.ofReal (2 : ℝ)
  have hpE2 : pE = 2 := by simp [pE]
  let P : Lp ℂ pE circleMeasure := ∑ k ∈ s, c k • fourierLp (T := (1 : ℝ)) pE k
  let rP : Lp ℂ pE circleMeasure := ∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), c k • fourierLp (T := (1 : ℝ)) pE k
  have hsq : ∀ (T : Finset ℤ),
      ‖∑ k ∈ T, c k • fourierLp (T := (1 : ℝ)) pE k‖ ^ 2 = ∑ k ∈ T, ‖c k‖ ^ 2 := fun T => by
    have hnorm : ‖∑ k ∈ T, c k • fourierLp (T := (1 : ℝ)) pE k‖ ^ 2 =
        ∫ t : AddCircle (1 : ℝ), ‖((∑ k ∈ T, c k • fourierLp (T := (1 : ℝ)) pE k : Lp ℂ pE circleMeasure) :
          AddCircle (1 : ℝ) → ℂ) t‖ ^ (2 : ℝ) ∂circleMeasure := by
      rw [norm_toReal_Lp_eq (by norm_num : (1 : ℝ) ≤ 2),
        ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) 2)]
      norm_num
    rw [hnorm]
    let f2 : Lp ℂ 2 circleMeasure := ∑ k ∈ T, c k • fourierLp (T := (1 : ℝ)) 2 k
    have hae_eq : ((∑ k ∈ T, c k • fourierLp (T := (1 : ℝ)) pE k : Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
        (f2 : AddCircle (1 : ℝ) → ℂ) := by
      have h1 : ∀ (S : Finset ℤ),
          ((∑ k ∈ S, c k • fourierLp (T := (1 : ℝ)) pE k : Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
            fun t => ∑ k ∈ S, c k * fourier k t := by
        intro S; classical
        induction S using Finset.induction with
        | empty => filter_upwards [Lp.coeFn_zero ℂ pE circleMeasure] with t _; simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (c a • fourierLp (T := (1 : ℝ)) pE a) (∑ k ∈ S, c k • fourierLp (T := (1 : ℝ)) pE k),
            Lp.coeFn_smul (c a) (fourierLp (T := (1 : ℝ)) pE a), coeFn_fourierLp (T := (1 : ℝ)) pE a, ih] with t ha' hs' hf' hS'
          rw [ha', Pi.add_apply, hs', Pi.smul_apply, smul_eq_mul, hf', hS', Finset.sum_insert ha]
      have h2 : ∀ (S : Finset ℤ),
          ((∑ k ∈ S, c k • fourierLp (T := (1 : ℝ)) 2 k : Lp ℂ 2 circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
            fun t => ∑ k ∈ S, c k * fourier k t := by
        intro S; classical
        induction S using Finset.induction with
        | empty => filter_upwards [Lp.coeFn_zero ℂ 2 circleMeasure] with t ht; simp [ht]
        | insert a S ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (c a • fourierLp (T := (1 : ℝ)) 2 a) (∑ k ∈ S, c k • fourierLp (T := (1 : ℝ)) 2 k),
            Lp.coeFn_smul (c a) (fourierLp (T := (1 : ℝ)) 2 a), coeFn_fourierLp (T := (1 : ℝ)) 2 a, ih] with t ha' hs' hf' hS'
          rw [ha', Pi.add_apply, hs', Pi.smul_apply, smul_eq_mul, hf', hS', Finset.sum_insert ha]
      exact (h1 T).trans (h2 T).symm
    have hint_eq : ∫ t, ‖((∑ k ∈ T, c k • fourierLp (T := (1 : ℝ)) pE k : Lp ℂ pE circleMeasure) :
        AddCircle (1 : ℝ) → ℂ) t‖ ^ (2 : ℝ) ∂circleMeasure =
        ∫ t, ‖(f2 : AddCircle (1 : ℝ) → ℂ) t‖ ^ 2 ∂circleMeasure :=
      integral_congr_ae (hae_eq.mono fun t ht => by dsimp only; rw [ht, Real.rpow_two])
    rw [hint_eq, ← (hasSum_sq_fourierCoeff f2).tsum_eq]
    have hcoeff : ∀ n : ℤ, fourierCoeff (f2 : AddCircle (1 : ℝ) → ℂ) n = if n ∈ T then c n else 0 := fun n => by
      have hae : (f2 : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] fun t => ∑ k ∈ T, c k * fourier k t := by
        have h2 : ∀ (S : Finset ℤ),
            ((∑ k ∈ S, c k • fourierLp (T := (1 : ℝ)) 2 k : Lp ℂ 2 circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
              fun t => ∑ k ∈ S, c k * fourier k t := by
          intro S; classical
          induction S using Finset.induction with
          | empty => filter_upwards [Lp.coeFn_zero ℂ 2 circleMeasure] with t ht; simp [ht]
          | insert a S ha ih =>
            rw [Finset.sum_insert ha]
            filter_upwards [Lp.coeFn_add (c a • fourierLp (T := (1 : ℝ)) 2 a) (∑ k ∈ S, c k • fourierLp (T := (1 : ℝ)) 2 k),
              Lp.coeFn_smul (c a) (fourierLp (T := (1 : ℝ)) 2 a), coeFn_fourierLp (T := (1 : ℝ)) 2 a, ih] with t ha' hs' hf' hS'
            rw [ha', Pi.add_apply, hs', Pi.smul_apply, smul_eq_mul, hf', hS', Finset.sum_insert ha]
        exact h2 T
      rw [fourierCoeff_congr_ae hae]
      change ∫ t, fourier (-n) t * (∑ k ∈ T, c k * fourier k t) ∂circleMeasure = _
      rw [show (fun t => fourier (-n) t * (∑ k ∈ T, c k * fourier k t)) =
          fun t => ∑ k ∈ T, fourier (-n) t * (c k * fourier k t) by funext t; exact Finset.mul_sum _ _ _]
      rw [integral_finset_sum (f := fun k t => fourier (-n) t * (c k * fourier k t)) T (fun k _ =>
        ((fourier (-n)).continuous.mul (continuous_const.mul (fourier k).continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      have : ∀ k ∈ T, (∫ t, fourier (-n) t * (c k * fourier k t) ∂circleMeasure) =
          c k * (if n = k then 1 else 0) := fun k _ => by
        rw [show (fun t => fourier (-n) t * (c k * fourier k t)) =
            fun t => c k * (fourier (-n) t * fourier k t) by funext t; ring, integral_const_mul]
        congr 1
        have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) k) n
        simpa [fourierCoeff, Pi.single_apply, smul_eq_mul] using h
      rw [Finset.sum_congr rfl this]
      simp [mul_ite, Finset.sum_ite_eq]
    have hfun : (fun n : ℤ => ‖fourierCoeff (f2 : AddCircle (1 : ℝ) → ℂ) n‖ ^ 2) =
        fun n => if n ∈ T then ‖c n‖ ^ 2 else 0 := by
      funext n; rw [hcoeff n]; split_ifs <;> simp
    rw [hfun, tsum_eq_sum (s := T) (fun n hn => if_neg hn)]
    exact Finset.sum_congr rfl fun n hn => if_pos hn
  have hle_sq : ‖rP‖ ^ 2 ≤ ‖P‖ ^ 2 := by
    rw [hsq (s.filter (fun k : ℤ => 0 ≤ k)), hsq s]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  nlinarith [norm_nonneg rP, norm_nonneg P]

lemma riesz_poly_bound {p : ℝ} (hp : 1 < p) (s : Finset ℤ) (c : ℤ → ℂ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
    ‖∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), c k • fourierLp (T := (1 : ℝ)) (ENNReal.ofReal p) k‖ ≤
      rieszConst p * ‖∑ k ∈ s, c k • fourierLp (T := (1 : ℝ)) (ENNReal.ofReal p) k‖ := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
  by_cases hgt : 2 < p
  · exact riesz_poly_gt2 hgt s c
  · by_cases heq : p = 2
    · subst heq; exact riesz_poly_eq2 s c
    · -- 1 < p < 2: duality via q = p / (p - 1) > 2
      have hlt2 : p < 2 := lt_of_le_of_ne (not_lt.mp hgt) heq
      let q := p / (p - 1)
      obtain ⟨hq, hpq⟩ := conj_exp_pair hp
      have hq_gt2 : 2 < q := by
        rw [lt_div_iff₀ (by linarith)]; linarith
      haveI : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq.le
      have hp_pos : 0 < p := by linarith
      have hrc : rieszConst p = rieszConst q := by
        simp [rieszConst, hgt, heq, hq_gt2, q]
      rw [hrc]
      let pE := ENNReal.ofReal p
      let qE := ENNReal.ofReal q
      let P : Lp ℂ pE circleMeasure := ∑ k ∈ s, c k • fourierLp (T := (1 : ℝ)) pE k
      let rP : Lp ℂ pE circleMeasure := ∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), c k • fourierLp (T := (1 : ℝ)) pE k
      by_cases hr0 : ‖rP‖ = 0
      · rw [hr0]; exact mul_nonneg (rieszConst_pos hq).le (norm_nonneg _)
      have hrpos : 0 < ‖rP‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
      -- Dual witness g(t) = w(-t) where w = |rP|^{p-2} conj(rP)
      let w : AddCircle (1 : ℝ) → ℂ := fun t =>
        ((‖(rP : AddCircle (1 : ℝ) → ℂ) t‖ ^ (p - 2) : ℝ) : ℂ) * conj ((rP : AddCircle (1 : ℝ) → ℂ) t)
      have hw_spec := memLp_dual_witness hp hq hpq (Lp.memLp rP)
      have hmem_w : MemLp w qE circleMeasure := hw_spec.1
      have hrw : ∀ t, (rP : AddCircle (1 : ℝ) → ℂ) t * w t = ((‖(rP : AddCircle (1 : ℝ) → ℂ) t‖ ^ p : ℝ) : ℂ) := hw_spec.2.1
      have hw_int : (∫ t, ‖w t‖ ^ q ∂circleMeasure) = ∫ t, ‖(rP : AddCircle (1 : ℝ) → ℂ) t‖ ^ p ∂circleMeasure := hw_spec.2.2.2
      have hmem_g : MemLp (fun t => w (-t)) qE circleMeasure := memLp_comp_neg hmem_w
      let gLp : Lp ℂ qE circleMeasure := hmem_g.toLp _
      have hg_norm : ‖gLp‖ = ‖rP‖ ^ (p - 1) := by
        rw [norm_memLp_eq_integral_rpow hq.le hmem_g]
        have hcomp : ∫ t, ‖w (-t)‖ ^ q ∂circleMeasure = ∫ t, ‖w t‖ ^ q ∂circleMeasure :=
          measurePreserving_neg_circle.integral_comp (MeasurableEquiv.neg _).measurableEmbedding (fun t => ‖w t‖ ^ q)
        rw [hcomp, hw_int, norm_toReal_Lp_eq hp.le rP,
          ← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) p)]
        congr 1; field_simp [hp_pos.ne', (by linarith : q ≠ 0)] at hpq ⊢
      have hpair_rP : ∫ t, (rP : AddCircle (1 : ℝ) → ℂ) t * (gLp : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure =
          ((‖rP‖ ^ p : ℝ) : ℂ) := by
        have hng : (fun t => (gLp : AddCircle (1 : ℝ) → ℂ) (-t)) =ᵐ[circleMeasure] w := by
          have := measurePreserving_neg_circle.quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp hmem_g)
          filter_upwards [this] with t ht
          simpa [neg_neg] using ht
        have hae : (fun t => (rP : AddCircle (1 : ℝ) → ℂ) t * (gLp : AddCircle (1 : ℝ) → ℂ) (-t)) =ᵐ[circleMeasure]
            fun t => ((‖(rP : AddCircle (1 : ℝ) → ℂ) t‖ ^ p : ℝ) : ℂ) :=
          hng.mono fun t ht => by dsimp only at ht ⊢; rw [ht, hrw t]
        rw [integral_congr_ae hae, integral_complex_ofReal]
        congr 1
        rw [norm_toReal_Lp_eq hp.le rP,
          ← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) p),
          one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have hpoly_bound : ∀ (Q : Lp ℂ qE circleMeasure),
          Q ∈ Submodule.span ℂ (Set.range (fourierLp (T := (1 : ℝ)) qE : ℤ → Lp ℂ qE circleMeasure)) →
          ‖∫ t, (rP : AddCircle (1 : ℝ) → ℂ) t * (Q : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure‖ ≤
            rieszConst q * ‖P‖ * ‖Q‖ := by
        intro Q hQ
        have hdecomp := mem_span_fourierLp_decomp hq.le hQ
        rcases hdecomp with ⟨T, d, rfl⟩
        let rQ : Lp ℂ qE circleMeasure := ∑ m ∈ T.filter (fun m : ℤ => 0 ≤ m), d m • fourierLp (T := (1 : ℝ)) qE m
        have hswap : ∫ t, (rP : AddCircle (1 : ℝ) → ℂ) t *
            ((∑ m ∈ T, d m • fourierLp (T := (1 : ℝ)) qE m : Lp ℂ qE circleMeasure) : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure =
            ∫ t, (P : AddCircle (1 : ℝ) → ℂ) t * (rQ : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure := by
          have hsum_ae_q : ∀ (S : Finset ℤ),
              ((∑ m ∈ S, d m • fourierLp (T := (1 : ℝ)) qE m : Lp ℂ qE circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
                fun t => ∑ m ∈ S, d m * fourier m t := by
            intro S; classical
            induction S using Finset.induction with
            | empty => filter_upwards [Lp.coeFn_zero ℂ qE circleMeasure] with t ht; simp [ht]
            | insert a S ha ih =>
              rw [Finset.sum_insert ha]
              filter_upwards [Lp.coeFn_add (d a • fourierLp (T := (1 : ℝ)) qE a) (∑ m ∈ S, d m • fourierLp (T := (1 : ℝ)) qE m),
                Lp.coeFn_smul (d a) (fourierLp (T := (1 : ℝ)) qE a), coeFn_fourierLp (T := (1 : ℝ)) qE a, ih] with t ha' hs' hf' hS'
              rw [ha', Pi.add_apply, hs', Pi.smul_apply, smul_eq_mul, hf', hS', Finset.sum_insert ha]
          have hL_ae := measurePreserving_neg_circle.quasiMeasurePreserving.ae_eq_comp (hsum_ae_q T)
          have hR_ae := measurePreserving_neg_circle.quasiMeasurePreserving.ae_eq_comp (hsum_ae_q (T.filter (fun m : ℤ => 0 ≤ m)))
          have hL : ∫ t, (rP : AddCircle (1 : ℝ) → ℂ) t *
              ((∑ m ∈ T, d m • fourierLp (T := (1 : ℝ)) qE m : Lp ℂ qE circleMeasure) : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure =
              ∑ m ∈ T, d m * fHat rP m := by
            rw [integral_congr_ae (hL_ae.mono fun t ht => by dsimp only [Function.comp_apply] at ht; rw [ht, Finset.mul_sum])]
            rw [integral_finset_sum _ (fun m _ => by
              have := integrable_fourier_mul hp.le rP m
              have hfn : (fun t => (rP : AddCircle (1 : ℝ) → ℂ) t * (d m * fourier m (-t))) =
                  fun t => d m * (fourier (-m) t * (rP : AddCircle (1 : ℝ) → ℂ) t) := by
                funext t; rw [show fourier m (-t) = fourier (-m) t by simp [fourier_apply]]; ring
              rw [hfn]; exact this.const_mul (d m))]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hfn : (fun t => (rP : AddCircle (1 : ℝ) → ℂ) t * (d m * fourier m (-t))) =
                fun t => d m * (fourier (-m) t * (rP : AddCircle (1 : ℝ) → ℂ) t) := by
              funext t; rw [show fourier m (-t) = fourier (-m) t by simp [fourier_apply]]; ring
            rw [hfn, integral_const_mul]; rfl
          have hR : ∫ t, (P : AddCircle (1 : ℝ) → ℂ) t * (rQ : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure =
              ∑ m ∈ T.filter (fun m : ℤ => 0 ≤ m), d m * fHat P m := by
            rw [integral_congr_ae (hR_ae.mono fun t ht => by dsimp only [Function.comp_apply] at ht; rw [ht, Finset.mul_sum])]
            rw [integral_finset_sum _ (fun m _ => by
              have := integrable_fourier_mul hp.le P m
              have hfn : (fun t => (P : AddCircle (1 : ℝ) → ℂ) t * (d m * fourier m (-t))) =
                  fun t => d m * (fourier (-m) t * (P : AddCircle (1 : ℝ) → ℂ) t) := by
                funext t; rw [show fourier m (-t) = fourier (-m) t by simp [fourier_apply]]; ring
              rw [hfn]; exact this.const_mul (d m))]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hfn : (fun t => (P : AddCircle (1 : ℝ) → ℂ) t * (d m * fourier m (-t))) =
                fun t => d m * (fourier (-m) t * (P : AddCircle (1 : ℝ) → ℂ) t) := by
              funext t; rw [show fourier m (-t) = fourier (-m) t by simp [fourier_apply]]; ring
            rw [hfn, integral_const_mul]; rfl
          rw [hL, hR]
          have hrP_hat : ∀ m : ℤ, fHat rP m = if 0 ≤ m then fHat P m else 0 := fun m => by
            simp only [rP, P, fHat_sum hp.le, fHat_smul hp.le]
            simp_rw [show ∀ x : ℤ, fHat (fourierLp (T := (1 : ℝ)) pE x) m = if m = x then 1 else 0 from
              fun x => fHat_fourierLp hp.le x m, mul_ite, mul_one, mul_zero]
            rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
            by_cases hm0 : 0 ≤ m <;> simp [Finset.mem_filter, hm0]
          simp_rw [hrP_hat, mul_ite, mul_zero, ← Finset.sum_filter]
        rw [hswap]
        calc ‖∫ t, (P : AddCircle (1 : ℝ) → ℂ) t * (rQ : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure‖
            ≤ ‖P‖ * ‖rQ‖ := by
              have hbn : ‖cauchyPairLp p q hp hq hpq‖ ≤ 1 := norm_cauchyPairLp_le hp hq hpq
              have h1 := (cauchyPairLp p q hp hq hpq rQ).le_opNorm P
              have h2 := (cauchyPairLp p q hp hq hpq).le_opNorm rQ
              calc ‖∫ t, (P : AddCircle (1 : ℝ) → ℂ) t * (rQ : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure‖
                  = ‖cauchyPairLp p q hp hq hpq rQ P‖ := rfl
                _ ≤ ‖cauchyPairLp p q hp hq hpq rQ‖ * ‖P‖ := h1
                _ ≤ (‖cauchyPairLp p q hp hq hpq‖ * ‖rQ‖) * ‖P‖ :=
                    mul_le_mul_of_nonneg_right h2 (norm_nonneg P)
                _ ≤ (1 * ‖rQ‖) * ‖P‖ :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbn (norm_nonneg rQ)) (norm_nonneg P)
                _ = ‖P‖ * ‖rQ‖ := by ring
          _ ≤ ‖P‖ * (rieszConst q * ‖∑ m ∈ T, d m • fourierLp (T := (1 : ℝ)) qE m‖) :=
              mul_le_mul_of_nonneg_left (riesz_poly_gt2 hq_gt2 T d) (norm_nonneg P)
          _ = rieszConst q * ‖P‖ * ‖∑ m ∈ T, d m • fourierLp (T := (1 : ℝ)) qE m‖ := by ring
      -- Pass to limit Q → gLp
      have hpair_le : ‖rP‖ ^ p ≤ rieszConst q * ‖P‖ * ‖gLp‖ := by
        have hLHS : ‖rP‖ ^ p = ‖∫ t, (rP : AddCircle (1 : ℝ) → ℂ) t * (gLp : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure‖ := by
          rw [hpair_rP, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hrpos.le p)]
        rw [hLHS]
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hdense : gLp ∈ (Submodule.span ℂ
            (Set.range (fourierLp (T := (1 : ℝ)) qE : ℤ → Lp ℂ qE circleMeasure))).topologicalClosure := by
          rw [span_fourierLp_closure_eq_top (T := (1 : ℝ)) ENNReal.ofReal_ne_top]
          trivial
        rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hdense
        have hrc_pos : 0 < rieszConst q := rieszConst_pos hq
        let K := ‖rP‖ + rieszConst q * ‖P‖ + 1
        have hK_pos : 0 < K := by dsimp only [K]; nlinarith [norm_nonneg rP, norm_nonneg P]
        obtain ⟨Q, hQ, hdist⟩ := hdense (ε / K) (div_pos hε hK_pos)
        have hdiff : ‖∫ t, (rP : AddCircle (1 : ℝ) → ℂ) t * (gLp : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure‖ ≤
            ‖∫ t, (rP : AddCircle (1 : ℝ) → ℂ) t * (Q : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure‖ +
            ‖rP‖ * ‖gLp - Q‖ := by
          have heq : cauchyPairLp p q hp hq hpq gLp rP - cauchyPairLp p q hp hq hpq Q rP =
              cauchyPairLp p q hp hq hpq (gLp - Q) rP := by
            rw [← ContinuousLinearMap.sub_apply, ← map_sub]
          have hsub_le : ‖cauchyPairLp p q hp hq hpq (gLp - Q) rP‖ ≤ ‖rP‖ * ‖gLp - Q‖ := by
            have hbn : ‖cauchyPairLp p q hp hq hpq‖ ≤ 1 := norm_cauchyPairLp_le hp hq hpq
            have h1 := (cauchyPairLp p q hp hq hpq (gLp - Q)).le_opNorm rP
            have h2 := (cauchyPairLp p q hp hq hpq).le_opNorm (gLp - Q)
            calc ‖cauchyPairLp p q hp hq hpq (gLp - Q) rP‖
                ≤ ‖cauchyPairLp p q hp hq hpq (gLp - Q)‖ * ‖rP‖ := h1
              _ ≤ (‖cauchyPairLp p q hp hq hpq‖ * ‖gLp - Q‖) * ‖rP‖ :=
                  mul_le_mul_of_nonneg_right h2 (norm_nonneg rP)
              _ ≤ (1 * ‖gLp - Q‖) * ‖rP‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbn (norm_nonneg _)) (norm_nonneg rP)
              _ = ‖rP‖ * ‖gLp - Q‖ := by ring
          have h1 := norm_add_le (cauchyPairLp p q hp hq hpq Q rP)
            (cauchyPairLp p q hp hq hpq gLp rP - cauchyPairLp p q hp hq hpq Q rP)
          rw [add_sub_cancel, heq] at h1
          exact le_trans h1 (add_le_add le_rfl hsub_le)
        have hQ_norm : ‖Q‖ ≤ ‖gLp‖ + ‖gLp - Q‖ := by
          calc ‖Q‖ = ‖gLp - (gLp - Q)‖ := by abel_nf
            _ ≤ ‖gLp‖ + ‖gLp - Q‖ := norm_sub_le _ _
        have hdist' : ‖gLp - Q‖ < ε / K := by rw [← dist_eq_norm]; exact hdist
        have hQb := hpoly_bound Q hQ
        have hK_nn : 0 ≤ rieszConst q * ‖P‖ := mul_nonneg hrc_pos.le (norm_nonneg P)
        have hlast : (‖rP‖ + rieszConst q * ‖P‖) * ‖gLp - Q‖ ≤ ε := by
          calc (‖rP‖ + rieszConst q * ‖P‖) * ‖gLp - Q‖
              ≤ K * (ε / K) := mul_le_mul (by dsimp only [K]; linarith) hdist'.le (norm_nonneg _) hK_pos.le
            _ = ε := mul_div_cancel₀ ε hK_pos.ne'
        calc ‖∫ t, (rP : AddCircle (1 : ℝ) → ℂ) t * (gLp : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure‖
            ≤ ‖∫ t, (rP : AddCircle (1 : ℝ) → ℂ) t * (Q : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure‖ +
                ‖rP‖ * ‖gLp - Q‖ := hdiff
          _ ≤ rieszConst q * ‖P‖ * ‖Q‖ + ‖rP‖ * ‖gLp - Q‖ := add_le_add hQb le_rfl
          _ ≤ rieszConst q * ‖P‖ * (‖gLp‖ + ‖gLp - Q‖) + ‖rP‖ * ‖gLp - Q‖ :=
              add_le_add (mul_le_mul_of_nonneg_left hQ_norm hK_nn) le_rfl
          _ = rieszConst q * ‖P‖ * ‖gLp‖ + (‖rP‖ + rieszConst q * ‖P‖) * ‖gLp - Q‖ := by ring
          _ ≤ rieszConst q * ‖P‖ * ‖gLp‖ + ε := add_le_add le_rfl hlast
      rw [hg_norm] at hpair_le
      have hrp_split : ‖rP‖ ^ p = ‖rP‖ * ‖rP‖ ^ (p - 1) := by
        calc ‖rP‖ ^ p = ‖rP‖ ^ (1 + (p - 1)) := by ring_nf
          _ = ‖rP‖ ^ (1 : ℝ) * ‖rP‖ ^ (p - 1) := Real.rpow_add hrpos 1 (p - 1)
          _ = ‖rP‖ * ‖rP‖ ^ (p - 1) := by rw [Real.rpow_one]
      rw [hrp_split] at hpair_le
      exact le_of_mul_le_mul_right hpair_le (Real.rpow_pos_of_pos hrpos (p - 1))

private lemma rieszSpan_exists {p : ℝ} (hp : 1 < p) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
    ∃ R : Lp ℂ (ENNReal.ofReal p) circleMeasure →L[ℂ] Hp p hp.le,
      ∀ (f : Lp ℂ (ENNReal.ofReal p) circleMeasure) (n : ℤ),
        fHat (R f).val n = if 0 ≤ n then fHat f n else 0 := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
  let pE := ENNReal.ofReal p
  let S : Submodule ℂ (Lp ℂ pE circleMeasure) :=
    Submodule.span ℂ (Set.range (fourierLp (T := (1 : ℝ)) pE : ℤ → Lp ℂ pE circleMeasure))
  have hdecomp : ∀ w : S, ∃ (s : Finset ℤ) (c : ℤ → ℂ), w.val = ∑ k ∈ s, c k • fourierLp (T := (1 : ℝ)) pE k := fun w => mem_span_fourierLp_decomp hp.le w.property
  let rval : S → Hp p hp.le := fun w =>
    let s := (hdecomp w).choose
    let c := (hdecomp w).choose_spec.choose
    ⟨∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), c k • fourierLp (T := (1 : ℝ)) pE k, by
      intro n hn
      rw [fHat_sum hp.le]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [fHat_smul hp.le, fHat_fourierLp hp.le, if_neg (by have := (Finset.mem_filter.mp hk).2; omega), mul_zero]⟩
  have hrval_hat : ∀ (w : S) (n : ℤ), fHat (rval w).val n = if 0 ≤ n then fHat w.val n else 0 := by
    intro w n
    dsimp only [rval]
    set s := (hdecomp w).choose
    set c := (hdecomp w).choose_spec.choose
    have hw_eq : w.val = ∑ k ∈ s, c k • fourierLp (T := (1 : ℝ)) pE k := (hdecomp w).choose_spec.choose_spec
    rw [show fHat w.val n = fHat (∑ k ∈ s, c k • fourierLp (T := (1 : ℝ)) pE k) n from congrArg (fun u => fHat u n) hw_eq, fHat_sum hp.le, fHat_sum hp.le]
    simp_rw [fHat_smul hp.le]
    simp_rw [show ∀ x : ℤ, fHat (fourierLp (T := (1 : ℝ)) pE x) n = if n = x then 1 else 0 from
      fun x => fHat_fourierLp hp.le x n, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
    by_cases hn0 : 0 ≤ n
    · simp only [Finset.mem_filter, hn0, and_true, ↓reduceIte]; rfl
    · simp [Finset.mem_filter, hn0]
  let rlin : S →ₗ[ℂ] Hp p hp.le :=
    { toFun := rval
      map_add' := fun w1 w2 => Subtype.ext <| lp_eq_of_fHat_eq hp fun n => by
        change fHat (rval (w1 + w2)).val n = fHat ((rval w1).val + (rval w2).val) n
        rw [hrval_hat, fHat_add hp.le, hrval_hat, hrval_hat]
        change (if 0 ≤ n then fHat (w1.val + w2.val) n else 0) = _
        rw [fHat_add hp.le]; split_ifs <;> simp
      map_smul' := fun a w => Subtype.ext <| lp_eq_of_fHat_eq hp fun n => by
        change fHat (rval (a • w)).val n = fHat (a • (rval w).val) n
        rw [hrval_hat, fHat_smul hp.le, hrval_hat]
        change (if 0 ≤ n then fHat (a • w.val) n else 0) = _
        rw [fHat_smul hp.le]; split_ifs <;> simp }
  let rCLM : S →L[ℂ] Hp p hp.le :=
    LinearMap.mkContinuous rlin (rieszConst p) fun w => by
      change ‖(rval w).val‖ ≤ rieszConst p * ‖w.val‖
      dsimp only [rval]
      have hw_eq := (hdecomp w).choose_spec.choose_spec
      conv_rhs => rw [hw_eq]
      exact riesz_poly_bound hp (hdecomp w).choose (hdecomp w).choose_spec.choose
  haveI : CompleteSpace (Hp p hp.le) := (hp_isClosed hp.le).completeSpace_coe
  have hdense : DenseRange (S.subtypeL : S → Lp ℂ pE circleMeasure) := by
    rw [DenseRange, show Set.range (S.subtypeL : S → Lp ℂ pE circleMeasure) = (S : Set (Lp ℂ pE circleMeasure)) by
      ext x; simp]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (span_fourierLp_closure_eq_top (T := (1 : ℝ)) ENNReal.ofReal_ne_top)
  have huni : IsUniformInducing (S.subtypeL : S → Lp ℂ pE circleMeasure) :=
    isUniformEmbedding_subtype_val.isUniformInducing
  let R : Lp ℂ pE circleMeasure →L[ℂ] Hp p hp.le := rCLM.extend S.subtypeL
  refine ⟨R, fun f n => ?_⟩
  have hcontL : Continuous (fun g : Lp ℂ pE circleMeasure => fHat (R g).val n) :=
    (fHatCLM hp.le n).continuous.comp (continuous_subtype_val.comp R.continuous)
  have hcontR : Continuous (fun g : Lp ℂ pE circleMeasure => if 0 ≤ n then fHat g n else 0) := by
    split_ifs
    · exact (fHatCLM hp.le n).continuous
    · exact continuous_const
  refine congrFun (hdense.equalizer hcontL hcontR ?_) f
  funext w
  change fHat (R w.val).val n = _
  rw [show R w.val = rCLM w from ContinuousLinearMap.extend_eq rCLM hdense huni w]
  exact hrval_hat w n

/-- The Riesz projection `R : L^p(T) →L[ℂ] H^p(T)` for all `1 < p < ∞`. -/
noncomputable def rieszProj (p : ℝ) (hp : 1 < p) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
    Lp ℂ (ENNReal.ofReal p) circleMeasure →L[ℂ] Hp p hp.le :=
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
  (rieszSpan_exists hp).choose

lemma rieszProj_fHat {p : ℝ} (hp : 1 < p) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
    ∀ (f : Lp ℂ (ENNReal.ofReal p) circleMeasure) (n : ℤ),
      fHat (rieszProj p hp f).val n = if 0 ≤ n then fHat f n else 0 :=
  (rieszSpan_exists hp).choose_spec

lemma rieszProj_of_mem_Hp {p : ℝ} (hp : 1 < p) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
    ∀ f : Hp p hp.le, rieszProj p hp f.val = f := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
  intro f
  apply Subtype.ext
  refine lp_eq_of_fHat_eq hp fun n => ?_
  rw [rieszProj_fHat hp f.val n]
  split_ifs with hn
  · rfl
  · exact (f.property n (not_le.mp hn)).symm

lemma rieszProj_fourierLp {p : ℝ} (hp : 1 < p) (k : ℤ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
    (rieszProj p hp (fourierLp (T := (1 : ℝ)) (ENNReal.ofReal p) k)).val =
      if 0 ≤ k then fourierLp (T := (1 : ℝ)) (ENNReal.ofReal p) k else 0 := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
  refine lp_eq_of_fHat_eq hp fun n => ?_
  rw [rieszProj_fHat hp, fHat_fourierLp hp.le]
  by_cases hn : 0 ≤ n
  · rw [if_pos hn]
    by_cases hk : 0 ≤ k
    · rw [if_pos hk, fHat_fourierLp hp.le]
    · rw [if_neg hk, fHat_zero hp.le, if_neg (by omega)]
  · rw [if_neg hn]
    by_cases hk : 0 ≤ k
    · rw [if_pos hk, fHat_fourierLp hp.le, if_neg (by omega)]
    · rw [if_neg hk, fHat_zero hp.le]

/-! ### Multiplication by `fourier k` and Schauder partial sums on `H^p` -/

private lemma memLp_fourier_mul {p : ℝ} (hp : 1 ≤ p) (k : ℤ)
    (f : Lp ℂ (ENNReal.ofReal p) circleMeasure) :
    MemLp (fun t => fourier (T := (1 : ℝ)) k t * (f : AddCircle (1 : ℝ) → ℂ) t)
      (ENNReal.ofReal p) circleMeasure :=
  (Lp.memLp f).mono
    ((fourier (T := (1 : ℝ)) k).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun t => by rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul])

noncomputable def mulFourierCLM (p : ℝ) (hp : 1 ≤ p) (k : ℤ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    Lp ℂ (ENNReal.ofReal p) circleMeasure →L[ℂ] Lp ℂ (ENNReal.ofReal p) circleMeasure :=
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_fourier_mul hp k f).toLp _
      map_add' := fun f g => Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (memLp_fourier_mul hp k (f + g)),
          Lp.coeFn_add ((memLp_fourier_mul hp k f).toLp _) ((memLp_fourier_mul hp k g).toLp _),
          MemLp.coeFn_toLp (memLp_fourier_mul hp k f), MemLp.coeFn_toLp (memLp_fourier_mul hp k g),
          Lp.coeFn_add f g] with t hfg ha hf hg hadd
        rw [hfg, ha, Pi.add_apply, hf, hg, hadd, Pi.add_apply, mul_add]
      map_smul' := fun c f => Lp.ext <| by
        simp only [RingHom.id_apply]
        filter_upwards [MemLp.coeFn_toLp (memLp_fourier_mul hp k (c • f)),
          Lp.coeFn_smul c ((memLp_fourier_mul hp k f).toLp _),
          MemLp.coeFn_toLp (memLp_fourier_mul hp k f), Lp.coeFn_smul c f] with t hcf hs hf hsm
        rw [hcf, hs, Pi.smul_apply, smul_eq_mul, hf, hsm, Pi.smul_apply, smul_eq_mul]; ring }
    1
    (fun f => by
      simp only [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_memLp_eq_integral_rpow hp (memLp_fourier_mul hp k f), norm_toReal_Lp_eq hp f]
      refine le_of_eq ?_
      congr 1; refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only; rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul])

lemma mulFourierCLM_fHat {p : ℝ} (hp : 1 ≤ p) (k : ℤ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    ∀ (f : Lp ℂ (ENNReal.ofReal p) circleMeasure) (n : ℤ),
      fHat (mulFourierCLM p hp k f) n = fHat f (n - k) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  intro f n
  change fHat ((memLp_fourier_mul hp k f).toLp _) n = _
  rw [fHat_congr_ae (MemLp.coeFn_toLp (memLp_fourier_mul hp k f)) n]
  change ∫ t, fourier (-n) t * (fourier k t * (f : AddCircle (1 : ℝ) → ℂ) t) ∂circleMeasure =
    ∫ t, fourier (-(n - k)) t * (f : AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only; rw [← mul_assoc, ← fourier_add, show -n + k = -(n - k) by omega]

lemma mulFourierCLM_norm_le {p : ℝ} (hp : 1 ≤ p) (k : ℤ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    ∀ f : Lp ℂ (ENNReal.ofReal p) circleMeasure, ‖mulFourierCLM p hp k f‖ ≤ ‖f‖ := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  intro f
  change ‖(memLp_fourier_mul hp k f).toLp _‖ ≤ ‖f‖
  rw [norm_memLp_eq_integral_rpow hp (memLp_fourier_mul hp k f), norm_toReal_Lp_eq hp f]
  refine le_of_eq ?_
  congr 1; refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only; rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]

noncomputable def partialSumCLM (p : ℝ) (hp : 1 < p) (M : ℕ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
    Hp p hp.le →L[ℂ] Hp p hp.le :=
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
  let tail : Hp p hp.le →L[ℂ] Hp p hp.le :=
    { toFun := fun f => ⟨mulFourierCLM p hp.le (M : ℤ) (rieszProj p hp (mulFourierCLM p hp.le (-(M : ℤ)) f.val)).val, by
        intro n hn
        rw [mulFourierCLM_fHat hp.le, rieszProj_fHat hp]
        split_ifs with h
        · omega
        · rfl⟩
      map_add' := fun f g => Subtype.ext (by simp [map_add])
      map_smul' := fun c f => Subtype.ext (by simp [map_smul])
      cont := Continuous.subtype_mk
        ((mulFourierCLM p hp.le (M : ℤ)).continuous.comp
          (continuous_subtype_val.comp ((rieszProj p hp).continuous.comp
            ((mulFourierCLM p hp.le (-(M : ℤ))).continuous.comp continuous_subtype_val)))) _ }
  ContinuousLinearMap.id ℂ (Hp p hp.le) - tail

lemma partialSumCLM_fHat {p : ℝ} (hp : 1 < p) (M : ℕ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
    ∀ (f : Hp p hp.le) (n : ℤ),
      fHat (partialSumCLM p hp M f).val n = if n < (M : ℤ) then fHat f.val n else 0 := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
  intro f n
  change fHat (f.val - mulFourierCLM p hp.le (M : ℤ)
    (rieszProj p hp (mulFourierCLM p hp.le (-(M : ℤ)) f.val)).val) n = _
  rw [fHat_sub hp.le, mulFourierCLM_fHat hp.le, rieszProj_fHat hp, mulFourierCLM_fHat hp.le]
  by_cases h : n < (M : ℤ)
  · rw [if_neg (by omega), sub_zero, if_pos h]
  · rw [if_pos (by omega), if_neg h, show n - (M : ℤ) - -(M : ℤ) = n by omega, sub_self]

lemma partialSumCLM_eq_sum {p : ℝ} (hp : 1 < p) (M : ℕ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
    ∀ f : Hp p hp.le,
      (partialSumCLM p hp M f).val =
        ∑ m ∈ Finset.range M, fHat f.val (m : ℤ) • fourierLp (T := (1 : ℝ)) (ENNReal.ofReal p) (m : ℤ) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
  intro f
  refine lp_eq_of_fHat_eq hp fun n => ?_
  rw [partialSumCLM_fHat hp M f n, fHat_sum hp.le]
  simp_rw [fHat_smul hp.le, fHat_fourierLp hp.le, mul_ite, mul_one, mul_zero]
  by_cases hn0 : n < 0
  · rw [if_pos (by omega), f.property n hn0]
    exact (Finset.sum_eq_zero fun m _ => if_neg (by omega)).symm
  · by_cases hM : n < (M : ℤ)
    · rw [if_pos hM]
      have hmem : n.toNat ∈ Finset.range M := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single n.toNat]
      · simp [show (n.toNat : ℤ) = n by omega]
      · intro m _ hm; exact if_neg (by omega)
      · intro habs; exact (habs hmem).elim
    · rw [if_neg hM]
      exact (Finset.sum_eq_zero fun m hm => if_neg (by have := Finset.mem_range.mp hm; omega)).symm

lemma partialSumCLM_norm_le {p : ℝ} (hp : 1 < p) (M : ℕ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
    ∀ f : Hp p hp.le, ‖partialSumCLM p hp M f‖ ≤ (1 + ‖rieszProj p hp‖) * ‖f‖ := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
  intro f
  have h1 := norm_sub_le f.val (mulFourierCLM p hp.le (M : ℤ)
    (rieszProj p hp (mulFourierCLM p hp.le (-(M : ℤ)) f.val)).val)
  have h2 := mulFourierCLM_norm_le hp.le (M : ℤ)
    (rieszProj p hp (mulFourierCLM p hp.le (-(M : ℤ)) f.val)).val
  have h3 := (rieszProj p hp).le_opNorm (mulFourierCLM p hp.le (-(M : ℤ)) f.val)
  have h4 := mulFourierCLM_norm_le hp.le (-(M : ℤ)) f.val
  have h5 : ‖partialSumCLM p hp M f‖ =
      ‖f.val - mulFourierCLM p hp.le (M : ℤ)
        (rieszProj p hp (mulFourierCLM p hp.le (-(M : ℤ)) f.val)).val‖ := rfl
  rw [h5]
  have hR_nn : 0 ≤ ‖rieszProj p hp‖ := norm_nonneg (rieszProj p hp)
  have hf_nn : 0 ≤ ‖f.val‖ := norm_nonneg f.val
  have h1' : ‖f.val - mulFourierCLM p hp.le (M : ℤ)
        (rieszProj p hp (mulFourierCLM p hp.le (-(M : ℤ)) f.val)).val‖ ≤
      ‖f.val‖ + ‖rieszProj p hp‖ * ‖f.val‖ :=
    le_trans h1 (add_le_add le_rfl (le_trans h2 (le_trans h3 (mul_le_mul_of_nonneg_left h4 hR_nn))))
  change _ ≤ (1 + ‖rieszProj p hp‖) * ‖f.val‖
  linarith

lemma tendsto_partialSumCLM {p : ℝ} (hp : 1 < p) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
    ∀ f : Hp p hp.le, Tendsto (fun M : ℕ => partialSumCLM p hp M f) atTop (𝓝 f) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
  intro f
  let pE := ENNReal.ofReal p
  let K : ℝ := 1 + ‖rieszProj p hp‖
  have hK_pos : 0 < K := by have := norm_nonneg (rieszProj p hp); linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense : f.val ∈ (Submodule.span ℂ
      (Set.range (fourierLp (T := (1 : ℝ)) pE : ℤ → Lp ℂ pE circleMeasure))).topologicalClosure := by
    rw [span_fourierLp_closure_eq_top (T := (1 : ℝ)) ENNReal.ofReal_ne_top]
    trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hdense
  obtain ⟨w, hw, hdist⟩ := hdense (ε / ((K + 1) * (K + 1))) (by positivity)
  have hdecomp := mem_span_fourierLp_decomp hp.le hw
  rcases hdecomp with ⟨s, c, rfl⟩
  let g : Hp p hp.le := rieszProj p hp (∑ k ∈ s, c k • fourierLp (T := (1 : ℝ)) pE k)
  let M0 : ℕ := s.sup Int.natAbs + 1
  refine ⟨M0, fun M hM => ?_⟩
  have hfix : partialSumCLM p hp M g = g := Subtype.ext <| lp_eq_of_fHat_eq hp fun n => by
    rw [partialSumCLM_fHat hp M g n]
    by_cases hn : n < (M : ℤ)
    · rw [if_pos hn]
    · rw [if_neg hn]
      symm
      rw [rieszProj_fHat hp]
      split_ifs with hn0
      · rw [fHat_sum hp.le]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [fHat_smul hp.le]
        rw [show fHat (fourierLp (T := (1 : ℝ)) pE k) n = if n = k then 1 else 0 from fHat_fourierLp hp.le k n]
        rw [if_neg (by
          have : k.natAbs ≤ s.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hk
          omega), mul_zero]
      · rfl
  have hfg : ‖f - g‖ ≤ ‖rieszProj p hp‖ * ‖f.val - ∑ k ∈ s, c k • fourierLp (T := (1 : ℝ)) pE k‖ := by
    have : f - g = rieszProj p hp (f.val - ∑ k ∈ s, c k • fourierLp (T := (1 : ℝ)) pE k) := by
      rw [map_sub, rieszProj_of_mem_Hp hp f]
    rw [this]; exact (rieszProj p hp).le_opNorm _
  have hfgK : ‖f - g‖ ≤ K * ‖f.val - ∑ k ∈ s, c k • fourierLp (T := (1 : ℝ)) pE k‖ :=
    le_trans hfg (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _))
  have hdist' : ‖f.val - ∑ k ∈ s, c k • fourierLp (T := (1 : ℝ)) pE k‖ < ε / ((K + 1) * (K + 1)) := by
    rw [← dist_eq_norm]; exact hdist
  have hps : ‖partialSumCLM p hp M (f - g)‖ ≤ K * ‖f - g‖ := partialSumCLM_norm_le hp M (f - g)
  rw [dist_eq_norm]
  calc ‖partialSumCLM p hp M f - f‖
      = ‖partialSumCLM p hp M (f - g) - (f - g)‖ := by rw [map_sub, hfix]; abel_nf
    _ ≤ ‖partialSumCLM p hp M (f - g)‖ + ‖f - g‖ := norm_sub_le _ _
    _ ≤ K * ‖f - g‖ + ‖f - g‖ := add_le_add hps le_rfl
    _ = (K + 1) * ‖f - g‖ := by ring
    _ ≤ (K + 1) * (K * ‖f.val - ∑ k ∈ s, c k • fourierLp (T := (1 : ℝ)) pE k‖) :=
        mul_le_mul_of_nonneg_left hfgK (by linarith)
    _ < (K + 1) * (K * (ε / ((K + 1) * (K + 1)))) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hdist' hK_pos) (by linarith)
    _ < ε := by
        have hEq : (K + 1) * (K * (ε / ((K + 1) * (K + 1)))) = ε * (K / (K + 1)) := by
          field_simp [show K + 1 ≠ 0 by linarith]
        rw [hEq]
        have hfrac : K / (K + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
        simpa using mul_lt_mul_of_pos_left hfrac hε

end FourierHelpers

end OMA.P_mo_423769_c2

open scoped BigOperators ComplexConjugate
open MeasureTheory Real Filter Topology

namespace OMA.P_mo_423769_c2

open OMA.S_mo_423769_c2
open scoped ENNReal NNReal

/-! ### Part 1: Hardy space duality `U : H^q ≃L[ℂ] (H^p)*` -/

lemma fourier_neg_arg (n : ℤ) (t : AddCircle (1 : ℝ)) :
    fourier (T := (1 : ℝ)) n (-t) = fourier (T := (1 : ℝ)) (-n) t := by
  simp only [fourier_apply, smul_neg, neg_smul]

lemma cauchy_pairing_fourier {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (n : ℕ)
    (e_n : Hp q hq.le)
    (he : (e_n.val : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] fourier (n : ℤ))
    (f : Hp p hp.le) :
    ∫ t, (f.val : AddCircle (1 : ℝ) → ℂ) t * (e_n.val : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure =
      fHat f.val (n : ℤ) := by
  have hneg := measurePreserving_neg_circle.quasiMeasurePreserving.ae_eq_comp he
  have hae : (fun t => (f.val : AddCircle (1 : ℝ) → ℂ) t *
      (e_n.val : AddCircle (1 : ℝ) → ℂ) (-t)) =ᵐ[circleMeasure]
      fun t => fourier (-(n : ℤ)) t * (f.val : AddCircle (1 : ℝ) → ℂ) t := by
    filter_upwards [hneg] with t ht
    dsimp only [Function.comp_apply] at ht
    rw [ht, fourier_neg_arg, mul_comm]
  exact integral_congr_ae hae

lemma cauchy_pairing_symm {p q : ℝ}
    (f : Lp ℂ (ENNReal.ofReal p) circleMeasure)
    (g : Lp ℂ (ENNReal.ofReal q) circleMeasure) :
    ∫ t, (f : AddCircle (1 : ℝ) → ℂ) t * (g : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure =
      ∫ t, (g : AddCircle (1 : ℝ) → ℂ) t * (f : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure := by
  have h := measurePreserving_neg_circle.integral_comp (MeasurableEquiv.neg _).measurableEmbedding
    (fun t : AddCircle (1 : ℝ) => (f : AddCircle (1 : ℝ) → ℂ) (-t) * (g : AddCircle (1 : ℝ) → ℂ) t)
  simp only [neg_neg] at h
  calc ∫ t, (f : AddCircle (1 : ℝ) → ℂ) t * (g : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure
      = ∫ t, (f : AddCircle (1 : ℝ) → ℂ) (-t) * (g : AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure := h
    _ = ∫ t, (g : AddCircle (1 : ℝ) → ℂ) t * (f : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure :=
          integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)

lemma cauchyEquivHp_exists {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
    letI : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq.le
    ∃ U : Hp q hq.le ≃L[ℂ] StrongDual ℂ (Hp p hp.le),
      (∀ (f : Hp p hp.le) (g : Hp q hq.le),
        U g f = ∫ t, (f.val : AddCircle (1 : ℝ) → ℂ) t *
          (g.val : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure) ∧
      (∀ (n : ℕ) (e_n : Hp q hq.le),
        (e_n.val : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] fourier (n : ℤ) →
        ∀ f : Hp p hp.le, U e_n f = fHat f.val (n : ℤ)) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
  letI : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq.le
  let pE := ENNReal.ofReal p
  let qE := ENNReal.ofReal q
  let Ulin : Hp q hq.le →ₗ[ℂ] StrongDual ℂ (Hp p hp.le) :=
    { toFun := fun g => (cauchyPairLp p q hp hq hpq g.val).comp (Hp p hp.le).subtypeL
      map_add' := fun g1 g2 => ContinuousLinearMap.ext fun f => by simp [map_add]
      map_smul' := fun c g => ContinuousLinearMap.ext fun f => by simp [map_smul] }
  have hU_bound : ∀ g : Hp q hq.le, ‖Ulin g‖ ≤ 1 * ‖g‖ := fun g => by
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound (Ulin g) (norm_nonneg g.val) fun f => ?_
    change ‖cauchyPairLp p q hp hq hpq g.val f.val‖ ≤ ‖g.val‖ * ‖f.val‖
    have hbn : ‖cauchyPairLp p q hp hq hpq‖ ≤ 1 := norm_cauchyPairLp_le hp hq hpq
    calc ‖cauchyPairLp p q hp hq hpq g.val f.val‖
        ≤ ‖cauchyPairLp p q hp hq hpq g.val‖ * ‖f.val‖ := (cauchyPairLp p q hp hq hpq g.val).le_opNorm f.val
      _ ≤ (‖cauchyPairLp p q hp hq hpq‖ * ‖g.val‖) * ‖f.val‖ :=
          mul_le_mul_of_nonneg_right ((cauchyPairLp p q hp hq hpq).le_opNorm g.val) (norm_nonneg f.val)
      _ ≤ (1 * ‖g.val‖) * ‖f.val‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbn (norm_nonneg g.val)) (norm_nonneg f.val)
      _ = ‖g.val‖ * ‖f.val‖ := by ring
  let Uclm : Hp q hq.le →L[ℂ] StrongDual ℂ (Hp p hp.le) := { toLinearMap := Ulin, cont := AddMonoidHomClass.continuous_of_bound Ulin 1 hU_bound }
  have hrep : ∀ φ : StrongDual ℂ (Hp p hp.le),
      ∃ g : Hp q hq.le, ‖g‖ ≤ ‖rieszProj p hp‖ * ‖φ‖ ∧ Uclm g = φ := by
    intro φ
    let ψ : StrongDual ℂ (Lp ℂ pE circleMeasure) := φ.comp (rieszProj p hp)
    obtain ⟨g, hg_norm, hg_eq⟩ := lp_dual_repr hp hq hpq ψ
    have hg_Hp : g ∈ Hp q hq.le := by
      intro n hn
      have h1 : fHat g n = ∫ t, fourier n t * (g : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure := by
        have h := measurePreserving_neg_circle.integral_comp (MeasurableEquiv.neg _).measurableEmbedding
          (fun t : AddCircle (1 : ℝ) => fourier (-n) t * (g : AddCircle (1 : ℝ) → ℂ) t)
        rw [fHat, ← h]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only; rw [fourier_neg_arg, neg_neg]
      have hae : (fun t => ((fourierLp (T := (1 : ℝ)) pE n : Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ) t *
          (g : AddCircle (1 : ℝ) → ℂ) (-t)) =ᵐ[circleMeasure]
          fun t => fourier n t * (g : AddCircle (1 : ℝ) → ℂ) (-t) :=
        (coeFn_fourierLp (T := (1 : ℝ)) pE n).mono fun t ht => by dsimp only; rw [ht]
      rw [h1, ← integral_congr_ae hae]
      change cauchyPairLp p q hp hq hpq g (fourierLp (T := (1 : ℝ)) pE n) = 0
      rw [hg_eq]
      change φ (rieszProj p hp (fourierLp (T := (1 : ℝ)) pE n)) = 0
      have hr0 : rieszProj p hp (fourierLp (T := (1 : ℝ)) pE n) = 0 := Subtype.ext <| by
        rw [rieszProj_fourierLp hp n, if_neg (not_le.mpr hn)]; rfl
      rw [hr0, map_zero]
    refine ⟨⟨g, hg_Hp⟩, ?_, ?_⟩
    · calc ‖(⟨g, hg_Hp⟩ : Hp q hq.le)‖ = ‖g‖ := rfl
        _ ≤ ‖ψ‖ := hg_norm
        _ ≤ ‖φ‖ * ‖rieszProj p hp‖ := ContinuousLinearMap.opNorm_comp_le φ (rieszProj p hp)
        _ = ‖rieszProj p hp‖ * ‖φ‖ := mul_comm _ _
    · ext f
      change ∫ t, (f.val : AddCircle (1 : ℝ) → ℂ) t * (g : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure = φ f
      change cauchyPairLp p q hp hq hpq g f.val = φ f
      rw [hg_eq]
      change φ (rieszProj p hp f.val) = φ f
      rw [rieszProj_of_mem_Hp hp f]
  have hU_inj : Function.Injective Uclm := by
    intro g1 g2 heq
    apply Subtype.ext
    refine lp_eq_of_fHat_eq hq fun n => ?_
    by_cases hn : n < 0
    · rw [g1.property n hn, g2.property n hn]
    · let en : Hp p hp.le := ⟨fourierLp (T := (1 : ℝ)) pE (n.toNat : ℤ), mem_Hp_fourierLp hp.le n.toNat⟩
      have h1 := congrArg (fun φ : StrongDual ℂ (Hp p hp.le) => φ en) heq
      change ∫ t, (en.val : AddCircle (1 : ℝ) → ℂ) t * (g1.val : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure =
        ∫ t, (en.val : AddCircle (1 : ℝ) → ℂ) t * (g2.val : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure at h1
      have hs1 : ∫ t, (en.val : AddCircle (1 : ℝ) → ℂ) t * (g1.val : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure =
          fHat g1.val (n.toNat : ℤ) := by
        rw [cauchy_pairing_symm en.val g1.val]
        exact cauchy_pairing_fourier hq hp n.toNat en (coeFn_fourierLp (T := (1 : ℝ)) pE _) g1
      have hs2 : ∫ t, (en.val : AddCircle (1 : ℝ) → ℂ) t * (g2.val : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure =
          fHat g2.val (n.toNat : ℤ) := by
        rw [cauchy_pairing_symm en.val g2.val]
        exact cauchy_pairing_fourier hq hp n.toNat en (coeFn_fourierLp (T := (1 : ℝ)) pE _) g2
      rw [hs1, hs2] at h1
      rwa [show (n.toNat : ℤ) = n by omega] at h1
  let Vfun : StrongDual ℂ (Hp p hp.le) → Hp q hq.le := fun φ => (hrep φ).choose
  have hUV : ∀ φ, Uclm (Vfun φ) = φ := fun φ => (hrep φ).choose_spec.2
  have hVU : ∀ g, Vfun (Uclm g) = g := fun g => hU_inj (hUV (Uclm g))
  let Vlin : StrongDual ℂ (Hp p hp.le) →ₗ[ℂ] Hp q hq.le :=
    { toFun := Vfun
      map_add' := fun φ1 φ2 => hU_inj (by rw [hUV, map_add, hUV, hUV])
      map_smul' := fun c φ => hU_inj (by rw [hUV, map_smul, hUV]; rfl) }
  let Vclm : StrongDual ℂ (Hp p hp.le) →L[ℂ] Hp q hq.le :=
    LinearMap.mkContinuous Vlin ‖rieszProj p hp‖ fun φ => (hrep φ).choose_spec.1
  let U : Hp q hq.le ≃L[ℂ] StrongDual ℂ (Hp p hp.le) :=
    ContinuousLinearEquiv.equivOfInverse Uclm Vclm hVU hUV
  refine ⟨U, fun f g => rfl, fun n e_n he f => cauchy_pairing_fourier hp hq n e_n he f⟩

/-! ### Part 2: Poisson kernel and Siskakis subordination bound for `A_p` -/

private noncomputable def poissonK (w : ℂ) (t : ℝ) : ℝ :=
  (1 - ‖w‖ ^ 2) / ‖Complex.exp (2 * π * Complex.I * t) - w‖ ^ 2

private lemma norm_exp_two_pi_I (t : ℝ) : ‖Complex.exp (2 * π * Complex.I * (t : ℂ))‖ = 1 := by
  have : (2 * π * Complex.I * (t : ℂ)) = ((2 * π * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private lemma poissonK_nonneg {w : ℂ} (hw : ‖w‖ < 1) (t : ℝ) : 0 ≤ poissonK w t := by
  unfold poissonK
  refine div_nonneg ?_ (sq_nonneg _)
  nlinarith [norm_nonneg w]

private lemma poissonK_eq_re_div {w : ℂ} (hw : ‖w‖ < 1) (t : ℝ) :
    let z := Complex.exp (2 * π * Complex.I * (t : ℂ))
    poissonK w t = ((z + w) / (z - w)).re := by
  intro z
  have hz : ‖z‖ = 1 := norm_exp_two_pi_I t
  have hne : z - w ≠ 0 := by
    intro h; have : z = w := sub_eq_zero.mp h; rw [this] at hz; linarith
  have hns : Complex.normSq (z - w) = ‖z - w‖ ^ 2 := Complex.normSq_eq_norm_sq _
  rw [Complex.div_re, hns, ← add_div]
  unfold poissonK
  congr 1
  have hzns : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hz, one_pow, Complex.normSq_apply] at this; exact this
  have hwns : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
    have := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply] at this; exact this
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  linarith

private lemma integral_exp_two_pi_I_int (m : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * π * Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [if_neg hm]
    let c : ℂ := 2 * π * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, mul_ne_zero_iff]
      refine ⟨⟨⟨by norm_num, by exact_mod_cast Real.pi_ne_zero⟩, Complex.I_ne_zero⟩,
        by exact_mod_cast hm⟩
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 := h1.cexp
      have h3 := h2.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h3
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume 0 1 :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp c = 1 := by
      dsimp only [c]
      rw [show 2 * ↑π * Complex.I * ↑m = (m : ℂ) * (2 * ↑π * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [hexp1]

private lemma poissonK_term_eq {w : ℂ} (hw : ‖w‖ < 1) (t : ℝ) :
    let z := Complex.exp (2 * π * Complex.I * (t : ℂ))
    HasSum (fun m : ℕ => if m = 0 then (1 : ℝ) else 2 * ((w * z⁻¹) ^ m).re) (poissonK w t) := by
  intro z
  have hz : ‖z‖ = 1 := norm_exp_two_pi_I t
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  let r : ℂ := w * z⁻¹
  have hr : ‖r‖ < 1 := by rw [norm_mul, norm_inv, hz, inv_one, mul_one]; exact hw
  have hg : HasSum (fun m : ℕ => r ^ m) (1 - r)⁻¹ := hasSum_geometric_of_norm_lt_one hr
  have hg_tail : HasSum (fun m : ℕ => r ^ (m + 1)) (r * (1 - r)⁻¹) := by
    have := hg.mul_left r
    simpa [pow_succ'] using this
  have hsum_c : HasSum (fun m : ℕ => if m = 0 then (1 : ℂ) else 2 * r ^ m) ((z + w) / (z - w)) := by
    have hsplit : (fun m : ℕ => if m = 0 then (1 : ℂ) else 2 * r ^ m) =
        fun m : ℕ => (if m = 0 then (1 : ℂ) else 0) + (if m = 0 then (0 : ℂ) else 2 * r ^ m) := by
      funext m; split_ifs <;> simp
    rw [hsplit]
    have h0 : HasSum (fun m : ℕ => if m = 0 then (1 : ℂ) else 0) 1 := hasSum_ite_eq 0 1
    have h1 : HasSum (fun m : ℕ => if m = 0 then (0 : ℂ) else 2 * r ^ m) (2 * (r * (1 - r)⁻¹)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, sub_zero]
      simpa [Nat.succ_ne_zero] using hg_tail.mul_left (2 : ℂ)
    have hadd := h0.add h1
    have hval : (1 : ℂ) + 2 * (r * (1 - r)⁻¹) = (z + w) / (z - w) := by
      have h1mr : 1 - r ≠ 0 := by intro h; have : r = 1 := (sub_eq_zero.mp h).symm; rw [this] at hr; simp at hr
      have hzw : z - w ≠ 0 := by intro h; have : z = w := sub_eq_zero.mp h; rw [this] at hz; linarith
      dsimp only [r] at h1mr ⊢
      field_simp [h1mr, hzw, hz0]
      ring
    rwa [hval] at hadd
  have hre := Complex.reCLM.hasSum hsum_c
  rw [show Complex.reCLM ((z + w) / (z - w)) = poissonK w t from (poissonK_eq_re_div hw t).symm] at hre
  refine hre.congr_fun fun m => ?_
  split_ifs <;> simp [Complex.reCLM_apply, r]

private lemma poissonK_poly_formula {w : ℂ} (hw : ‖w‖ < 1) (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (poissonK w t : ℂ) * (Complex.exp (2 * π * Complex.I * (t : ℂ))) ^ k = w ^ k := by
  let z : ℝ → ℂ := fun t => Complex.exp (2 * π * Complex.I * (t : ℂ))
  let F : ℕ → ℝ → ℂ := fun m t =>
    if m = 0 then (z t) ^ k
    else (w * (z t)⁻¹) ^ m * (z t) ^ k + (conj w * z t) ^ m * (z t) ^ k
  have hz_norm : ∀ t, ‖z t‖ = 1 := norm_exp_two_pi_I
  have hpt : ∀ t, HasSum (fun m => F m t) ((poissonK w t : ℂ) * (z t) ^ k) := fun t => by
    have hre := poissonK_term_eq hw t
    have hc : HasSum (fun m : ℕ => ((if m = 0 then (1 : ℝ) else 2 * ((w * (z t)⁻¹) ^ m).re : ℝ) : ℂ))
        (poissonK w t : ℂ) := Complex.ofRealCLM.hasSum hre
    have hmul := hc.mul_right ((z t) ^ k)
    refine hmul.congr_fun fun m => ?_
    dsimp only [F]
    split_ifs with hm
    · simp
    · have hconj_z : conj (z t)⁻¹ = z t := by
        have h1 : (z t)⁻¹ = Complex.exp (-(2 * π * Complex.I * (t : ℂ))) := (Complex.exp_neg _).symm
        rw [h1, ← Complex.exp_conj]
        congr 1
        simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        ring
      have h2re : ((2 * ((w * (z t)⁻¹) ^ m).re : ℝ) : ℂ) =
          (w * (z t)⁻¹) ^ m + (conj w * z t) ^ m := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
        calc (2 : ℂ) * (((w * (z t)⁻¹) ^ m).re : ℂ)
            = (w * (z t)⁻¹) ^ m + conj ((w * (z t)⁻¹) ^ m) := by rw [Complex.add_conj]; push_cast; ring
          _ = (w * (z t)⁻¹) ^ m + (conj w * z t) ^ m := by rw [map_pow, map_mul, hconj_z]
      rw [h2re, add_mul]
  have hbound : ∀ m : ℕ, ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖F m t‖ₑ ≤
      ENNReal.ofReal (if m = 0 then 1 else 2 * ‖w‖ ^ m) := fun m => by
    have hle : ∀ t, ‖F m t‖ ≤ if m = 0 then 1 else 2 * ‖w‖ ^ m := fun t => by
      dsimp only [F]
      split_ifs with hm
      · rw [norm_pow, hz_norm t, one_pow]
      · refine le_trans (norm_add_le _ _) ?_
        rw [norm_mul, norm_pow, norm_mul, norm_inv, hz_norm t, inv_one, mul_one,
          norm_pow, hz_norm t, one_pow, mul_one,
          norm_mul, norm_pow, norm_mul, RCLike.norm_conj, hz_norm t, mul_one,
          norm_pow, hz_norm t, one_pow, mul_one]; linarith
    calc ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖F m t‖ₑ
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (if m = 0 then 1 else 2 * ‖w‖ ^ m) :=
          lintegral_mono fun t => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hle t)
      _ = ENNReal.ofReal (if m = 0 then 1 else 2 * ‖w‖ ^ m) := by simp
  have hsum_ne_top : (∑' m : ℕ, ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖F m t‖ₑ) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    have hsumm : Summable (fun m : ℕ => if m = 0 then (1 : ℝ) else 2 * ‖w‖ ^ m) := by
      rw [← summable_nat_add_iff 1]
      exact (summable_geometric_of_lt_one (norm_nonneg w) hw).comp_injective Nat.succ_injective |>.mul_left 2
        |>.congr fun m => by simp [Nat.succ_ne_zero]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by split_ifs <;> positivity) hsumm]
    exact ENNReal.ofReal_ne_top
  have hF_meas : ∀ m, AEStronglyMeasurable (F m) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun m => by
    dsimp only [F]
    have hzc : Continuous z := Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hz0 : ∀ t, z t ≠ 0 := fun t => Complex.exp_ne_zero _
    split_ifs
    · exact (hzc.pow k).aestronglyMeasurable
    · exact (((continuous_const.mul (hzc.inv₀ hz0)).pow m).mul (hzc.pow k) |>.add
        (((continuous_const.mul hzc).pow m).mul (hzc.pow k))).aestronglyMeasurable
  have hswap := MeasureTheory.integral_tsum hF_meas hsum_ne_top
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [show ∫ t in Set.Ioc (0 : ℝ) 1, (poissonK w t : ℂ) * (z t) ^ k =
      ∫ t in Set.Ioc (0 : ℝ) 1, ∑' m, F m t from
      integral_congr_ae (ae_of_all _ fun t => (hpt t).tsum_eq.symm)]
  rw [hswap]
  have hterm : ∀ m : ℕ, ∫ t in Set.Ioc (0 : ℝ) 1, F m t = if m = k then w ^ k else 0 := fun m => by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hzpow : ∀ (a : ℤ), ∫ t in (0 : ℝ)..1, Complex.exp (2 * π * Complex.I * (a : ℂ) * (t : ℂ)) =
        if a = 0 then 1 else 0 := integral_exp_two_pi_I_int
    dsimp only [F]
    split_ifs with hm0 hmk hmk
    · subst hm0; subst hmk; simp
    · have : (fun t : ℝ => (z t) ^ k) = fun t : ℝ => Complex.exp (2 * π * Complex.I * ((k : ℤ) : ℂ) * (t : ℂ)) := by
        funext t; dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [this, hzpow, if_neg (by omega)]
    · subst hmk
      have h1 : (fun t : ℝ => (w * (z t)⁻¹) ^ m * (z t) ^ m) = fun _ => w ^ m := by
        funext t; rw [mul_pow, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero m (Complex.exp_ne_zero _)), mul_one]
      have h2 : (fun t : ℝ => (conj w * z t) ^ m * (z t) ^ m) =
          fun t : ℝ => (conj w) ^ m * Complex.exp (2 * π * Complex.I * (((2 * m : ℕ) : ℤ) : ℂ) * (t : ℂ)) := by
        funext t; dsimp only [z]; rw [mul_pow, mul_assoc, ← pow_add, ← Complex.exp_nat_mul]
        congr 2; push_cast; ring
      have hzc : Continuous z := Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hint1 : IntervalIntegrable (fun t : ℝ => (w * (z t)⁻¹) ^ m * (z t) ^ m) volume 0 1 :=
        (((continuous_const.mul (hzc.inv₀ fun _ => Complex.exp_ne_zero _)).pow m).mul (hzc.pow m)).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable (fun t : ℝ => (conj w * z t) ^ m * (z t) ^ m) volume 0 1 :=
        (((continuous_const.mul hzc).pow m).mul (hzc.pow m)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add hint1 hint2, h1, h2,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hzpow, if_neg (by omega)]
      simp
    · have h1 : (fun t : ℝ => (w * (z t)⁻¹) ^ m * (z t) ^ k) =
          fun t : ℝ => w ^ m * Complex.exp (2 * π * Complex.I * (((k : ℤ) - (m : ℤ)) : ℂ) * (t : ℂ)) := by
        funext t; dsimp only [z]
        rw [mul_pow, inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg,
          mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      have h2 : (fun t : ℝ => (conj w * z t) ^ m * (z t) ^ k) =
          fun t : ℝ => (conj w) ^ m * Complex.exp (2 * π * Complex.I * (((k : ℤ) + (m : ℤ)) : ℂ) * (t : ℂ)) := by
        funext t; dsimp only [z]
        rw [mul_pow, mul_assoc, ← pow_add, ← Complex.exp_nat_mul]
        congr 2; push_cast; ring
      have hzc : Continuous z := Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hint1 : IntervalIntegrable (fun t : ℝ => (w * (z t)⁻¹) ^ m * (z t) ^ k) volume 0 1 :=
        (((continuous_const.mul (hzc.inv₀ fun _ => Complex.exp_ne_zero _)).pow m).mul (hzc.pow k)).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable (fun t : ℝ => (conj w * z t) ^ m * (z t) ^ k) volume 0 1 :=
        (((continuous_const.mul hzc).pow m).mul (hzc.pow k)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add hint1 hint2, h1, h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        show ∫ x in (0 : ℝ)..1, Complex.exp (2 * π * Complex.I * (((k : ℤ) : ℂ) - ((m : ℤ) : ℂ)) * (x : ℂ)) = 0 by
          have := hzpow ((k : ℤ) - (m : ℤ)); rw [if_neg (by omega)] at this; simpa [Int.cast_sub] using this,
        show ∫ x in (0 : ℝ)..1, Complex.exp (2 * π * Complex.I * (((k : ℤ) : ℂ) + ((m : ℤ) : ℂ)) * (x : ℂ)) = 0 by
          have := hzpow ((k : ℤ) + (m : ℤ)); rw [if_neg (by omega)] at this; simpa [Int.cast_add] using this]
      simp
  simp_rw [hterm]
  rw [tsum_eq_single k (fun m hm => if_neg hm), if_pos rfl]

private lemma poissonK_integral_one {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ t in (0 : ℝ)..1, poissonK w t = 1 := by
  have h := poissonK_poly_formula hw 0
  simp only [pow_zero, mul_one, intervalIntegral.integral_ofReal] at h
  exact Complex.ofReal_eq_one.mp h

private lemma poissonK_jensen_poly {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {w : ℂ} (hw : ‖w‖ < 1) (N : ℕ) (b : ℕ → ℂ) :
    ‖∑ k ∈ Finset.range N, b k * w ^ k‖ ^ p ≤
      ∫ t in (0 : ℝ)..1, poissonK w t *
        ‖∑ k ∈ Finset.range N, b k * (Complex.exp (2 * π * Complex.I * (t : ℂ))) ^ k‖ ^ p := by
  let z : ℝ → ℂ := fun t => Complex.exp (2 * π * Complex.I * (t : ℂ))
  let P : ℝ → ℂ := fun t => ∑ k ∈ Finset.range N, b k * (z t) ^ k
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hP_cont : Continuous P :=
    continuous_finset_sum _ fun k _ => continuous_const.mul
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).pow k)
  have hK_cont : Continuous (poissonK w) := by
    unfold poissonK
    refine continuous_const.div ?_ fun t => ?_
    · exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const).norm.pow 2
    · have hz : ‖z t‖ = 1 := norm_exp_two_pi_I t
      have hne : z t - w ≠ 0 := by intro h; have : z t = w := sub_eq_zero.mp h; rw [this] at hz; linarith
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hform : (∑ k ∈ Finset.range N, b k * w ^ k) =
      ∫ t in (0 : ℝ)..1, (poissonK w t : ℂ) * P t := by
    dsimp only [P]
    simp_rw [Finset.mul_sum]
    rw [intervalIntegral.integral_finset_sum (f := fun k t => (poissonK w t : ℂ) * (b k * (z t) ^ k)) fun k _ =>
      ((Complex.continuous_ofReal.comp hK_cont).mul (continuous_const.mul
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).pow k))).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (fun t : ℝ => (poissonK w t : ℂ) * (b k * (z t) ^ k)) =
        fun t => b k * ((poissonK w t : ℂ) * (z t) ^ k) by funext t; ring,
      intervalIntegral.integral_const_mul, poissonK_poly_formula hw k]
  have hnorm_le : ‖∑ k ∈ Finset.range N, b k * w ^ k‖ ≤
      ∫ t in (0 : ℝ)..1, poissonK w t * ‖P t‖ := by
    rw [hform]
    refine le_trans (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)) ?_
    refine le_of_eq (intervalIntegral.integral_congr fun t _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonK_nonneg hw t)]
  -- Hölder on μ = volume.restrict (Ioc 0 1)
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let f : ℝ → ℝ := fun t => poissonK w t ^ (1 / p) * ‖P t‖
  let g : ℝ → ℝ := fun t => poissonK w t ^ (1 / q)
  have hfg : ∀ t, f t * g t = poissonK w t * ‖P t‖ := fun t => by
    dsimp only [f, g]
    have hK := poissonK_nonneg hw t
    by_cases h0 : poissonK w t = 0
    · rw [h0, Real.zero_rpow (by positivity : (1 / p : ℝ) ≠ 0), Real.zero_rpow (by positivity : (1 / q : ℝ) ≠ 0)]; ring
    · calc poissonK w t ^ (1 / p) * ‖P t‖ * poissonK w t ^ (1 / q)
          = (poissonK w t ^ (1 / p) * poissonK w t ^ (1 / q)) * ‖P t‖ := by ring
        _ = poissonK w t ^ (1 / p + 1 / q) * ‖P t‖ := by
            rw [← Real.rpow_add (lt_of_le_of_ne hK (Ne.symm h0))]
        _ = poissonK w t * ‖P t‖ := by rw [hpq, Real.rpow_one]
  have hholder : ∫ t in Set.Ioc (0 : ℝ) 1, f t * g t ≤
      (∫ t in Set.Ioc (0 : ℝ) 1, (f t) ^ p) ^ (1 / p) *
      (∫ t in Set.Ioc (0 : ℝ) 1, (g t) ^ q) ^ (1 / q) := by
    have hpair := real_holder_pair hp hq hpq
    have hf_nn : ∀ t, 0 ≤ f t := fun t => mul_nonneg (Real.rpow_nonneg (poissonK_nonneg hw t) _) (norm_nonneg _)
    have hg_nn : ∀ t, 0 ≤ g t := fun t => Real.rpow_nonneg (poissonK_nonneg hw t) _
    have hfp : ∀ t, (f t) ^ p = poissonK w t * ‖P t‖ ^ p := fun t => by
      dsimp only [f]
      rw [Real.mul_rpow (Real.rpow_nonneg (poissonK_nonneg hw t) _) (norm_nonneg _),
        ← Real.rpow_mul (poissonK_nonneg hw t), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hgq : ∀ t, (g t) ^ q = poissonK w t := fun t => by
      dsimp only [g]
      rw [← Real.rpow_mul (poissonK_nonneg hw t), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    have hf_mem : MemLp f (ENNReal.ofReal p) μ := by
      have hc : Continuous f :=
        ((Real.continuous_rpow_const (by positivity)).comp hK_cont).mul hP_cont.norm
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
      refine MemLp.of_bound hc.aestronglyMeasurable M ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hM t (Set.Ioc_subset_Icc_self ht)
    have hg_mem : MemLp g (ENNReal.ofReal q) μ := by
      have hc : Continuous g := (Real.continuous_rpow_const (by positivity)).comp hK_cont
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
      refine MemLp.of_bound hc.aestronglyMeasurable M ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hM t (Set.Ioc_subset_Icc_self ht)
    have hle : (∫⁻ t, ENNReal.ofReal (f t) * ENNReal.ofReal (g t) ∂μ) ≤
        (∫⁻ t, ENNReal.ofReal (f t) ^ p ∂μ) ^ (1 / p) * (∫⁻ t, ENNReal.ofReal (g t) ^ q ∂μ) ^ (1 / q) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpair
        (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          (((Real.continuous_rpow_const (by positivity)).comp hK_cont).mul hP_cont.norm).aemeasurable)
        (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          ((Real.continuous_rpow_const (by positivity)).comp hK_cont).aemeasurable)
    have hL : (∫⁻ t, ENNReal.ofReal (f t) * ENNReal.ofReal (g t) ∂μ) =
        ENNReal.ofReal (∫ t, f t * g t ∂μ) := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => mul_nonneg (hf_nn t) (hg_nn t))
        (hf_mem.aestronglyMeasurable.mul hg_mem.aestronglyMeasurable), ENNReal.ofReal_toReal]
      · exact lintegral_congr fun t => (ENNReal.ofReal_mul (hf_nn t)).symm
      · have hint : Integrable (fun t => f t * g t) μ :=
          (hK_cont.mul hP_cont.norm).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
            |>.congr_fun (fun t _ => (hfg t).symm) measurableSet_Ioc
        refine ne_top_of_le_ne_top hint.hasFiniteIntegral.ne (lintegral_mono fun t => ?_)
        dsimp only; rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    have hR1 : (∫⁻ t, ENNReal.ofReal (f t) ^ p ∂μ) ^ (1 / p) =
        ENNReal.ofReal ((∫ t, (f t) ^ p ∂μ) ^ (1 / p)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun t => Real.rpow_nonneg (hf_nn t) p) (by positivity)]
      congr 1
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => Real.rpow_nonneg (hf_nn t) p)
        (((Real.continuous_rpow_const hp_pos.le).comp
          (((Real.continuous_rpow_const (by positivity)).comp hK_cont).mul hP_cont.norm)).aestronglyMeasurable),
        ENNReal.ofReal_toReal]
      · exact lintegral_congr fun t => ENNReal.ofReal_rpow_of_nonneg (hf_nn t) hp_pos.le
      · have hfin : Integrable (fun t => poissonK w t * ‖P t‖ ^ p) μ :=
          ((hK_cont.mul ((Real.continuous_rpow_const hp_pos.le).comp hP_cont.norm)).continuousOn.integrableOn_Icc
            (μ := volume)).mono_set Set.Ioc_subset_Icc_self
        refine ne_top_of_le_ne_top hfin.hasFiniteIntegral.ne (lintegral_mono fun t => ?_)
        dsimp only
        calc ENNReal.ofReal (f t ^ p)
            = ENNReal.ofReal (poissonK w t * ‖P t‖ ^ p) := by rw [hfp t]
          _ ≤ ‖poissonK w t * ‖P t‖ ^ p‖ₑ := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    have hR2 : (∫⁻ t, ENNReal.ofReal (g t) ^ q ∂μ) ^ (1 / q) =
        ENNReal.ofReal ((∫ t, (g t) ^ q ∂μ) ^ (1 / q)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun t => Real.rpow_nonneg (hg_nn t) q) (by positivity)]
      congr 1
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => Real.rpow_nonneg (hg_nn t) q)
        (((Real.continuous_rpow_const hq_pos.le).comp
          ((Real.continuous_rpow_const (by positivity)).comp hK_cont)).aestronglyMeasurable),
        ENNReal.ofReal_toReal]
      · exact lintegral_congr fun t => ENNReal.ofReal_rpow_of_nonneg (hg_nn t) hq_pos.le
      · have hfin : Integrable (poissonK w) μ := (hK_cont.continuousOn.integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self
        refine ne_top_of_le_ne_top hfin.hasFiniteIntegral.ne (lintegral_mono fun t => ?_)
        dsimp only
        calc ENNReal.ofReal (g t ^ q)
            = ENNReal.ofReal (poissonK w t) := by rw [hgq t]
          _ ≤ ‖poissonK w t‖ₑ := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    rw [hL, hR1, hR2, ← ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg fun t => Real.rpow_nonneg (hf_nn t) p) _)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
      (Real.rpow_nonneg (integral_nonneg fun t => Real.rpow_nonneg (hf_nn t) p) _)
      (Real.rpow_nonneg (integral_nonneg fun t => Real.rpow_nonneg (hg_nn t) q) _))).mp hle
  have hfp_eq : ∫ t in Set.Ioc (0 : ℝ) 1, (f t) ^ p = ∫ t in (0 : ℝ)..1, poissonK w t * ‖P t‖ ^ p := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [f]
    rw [Real.mul_rpow (Real.rpow_nonneg (poissonK_nonneg hw t) _) (norm_nonneg _),
      ← Real.rpow_mul (poissonK_nonneg hw t), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hgq_eq : ∫ t in Set.Ioc (0 : ℝ) 1, (g t) ^ q = 1 := by
    calc ∫ t in Set.Ioc (0 : ℝ) 1, (g t) ^ q
        = ∫ t in Set.Ioc (0 : ℝ) 1, poissonK w t := by
            refine integral_congr_ae (ae_of_all _ fun t => ?_)
            dsimp only [g]
            rw [← Real.rpow_mul (poissonK_nonneg hw t), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      _ = ∫ t in (0 : ℝ)..1, poissonK w t := (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
      _ = 1 := poissonK_integral_one hw
  have hfg_eq : ∫ t in Set.Ioc (0 : ℝ) 1, f t * g t = ∫ t in (0 : ℝ)..1, poissonK w t * ‖P t‖ := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_congr_ae (ae_of_all _ hfg)
  rw [hfg_eq, hfp_eq, hgq_eq, Real.one_rpow, mul_one] at hholder
  have htot := le_trans hnorm_le hholder
  have hnn_int : 0 ≤ ∫ t in (0 : ℝ)..1, poissonK w t * ‖P t‖ ^ p :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ =>
      mul_nonneg (poissonK_nonneg hw t) (Real.rpow_nonneg (norm_nonneg _) p)
  calc ‖∑ k ∈ Finset.range N, b k * w ^ k‖ ^ p
      ≤ ((∫ t in (0 : ℝ)..1, poissonK w t * ‖P t‖ ^ p) ^ (1 / p)) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) htot hp_pos.le
    _ = ∫ t in (0 : ℝ)..1, poissonK w t * ‖P t‖ ^ p := by
        rw [← Real.rpow_mul hnn_int, one_div_mul_cancel hp_pos.ne', Real.rpow_one]

private lemma poissonK_mean_phi {s r : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (t : ℝ) :
    ∫ θ in (0 : ℝ)..1, poissonK ((s : ℂ) + ((r * (1 - s) : ℝ) : ℂ) *
      Complex.exp (2 * π * Complex.I * (θ : ℂ))) t = poissonK (s : ℂ) t := by
  let z : ℝ → ℂ := fun θ => Complex.exp (2 * π * Complex.I * (θ : ℂ))
  let φ : ℝ → ℂ := fun θ => (s : ℂ) + ((r * (1 - s) : ℝ) : ℂ) * z θ
  let ρ : ℝ := s + r * (1 - s)
  have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; nlinarith [hs.2, hr.2]
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; nlinarith [hs.1, hs.2, hr.1]
  have hφ_le : ∀ θ, ‖φ θ‖ ≤ ρ := fun θ => by
    calc ‖φ θ‖ ≤ ‖(s : ℂ)‖ + ‖((r * (1 - s) : ℝ) : ℂ) * z θ‖ := norm_add_le _ _
      _ = s + r * (1 - s) := by
          rw [Complex.norm_real, Real.norm_of_nonneg hs.1, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hs.2, hr.1]),
            norm_exp_two_pi_I θ, mul_one]
  let zt : ℂ := Complex.exp (2 * π * Complex.I * (t : ℂ))
  have hzt_norm : ‖zt‖ = 1 := norm_exp_two_pi_I t
  let G : ℕ → ℝ → ℝ := fun m θ =>
    if m = 0 then 1 else 2 * ((φ θ * zt⁻¹) ^ m).re
  have hG_pt : ∀ θ, HasSum (fun m => G m θ) (poissonK (φ θ) t) := fun θ =>
    poissonK_term_eq (lt_of_le_of_lt (hφ_le θ) hρ_lt1) t
  have hG_meas : ∀ m, AEStronglyMeasurable (G m) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun m => by
    dsimp only [G]
    have hφc : Continuous φ := continuous_const.add (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
    split_ifs
    · exact continuous_const.aestronglyMeasurable
    · exact (continuous_const.mul (Complex.continuous_re.comp ((hφc.mul continuous_const).pow m))).aestronglyMeasurable
  have hG_bd : ∀ m, ∫⁻ θ in Set.Ioc (0 : ℝ) 1, ‖G m θ‖ₑ ≤
      ENNReal.ofReal (if m = 0 then 1 else 2 * ρ ^ m) := fun m => by
    have hle : ∀ θ, ‖G m θ‖ ≤ if m = 0 then 1 else 2 * ρ ^ m := fun θ => by
      dsimp only [G]
      split_ifs with hm
      · norm_num
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc |((φ θ * zt⁻¹) ^ m).re| ≤ ‖(φ θ * zt⁻¹) ^ m‖ := Complex.abs_re_le_norm _
          _ = ‖φ θ‖ ^ m := by rw [norm_pow, norm_mul, norm_inv, hzt_norm, inv_one, mul_one]
          _ ≤ ρ ^ m := pow_le_pow_left₀ (norm_nonneg _) (hφ_le θ) m
    calc ∫⁻ θ in Set.Ioc (0 : ℝ) 1, ‖G m θ‖ₑ
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (if m = 0 then 1 else 2 * ρ ^ m) :=
          lintegral_mono fun θ => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hle θ)
      _ = ENNReal.ofReal (if m = 0 then 1 else 2 * ρ ^ m) := by simp
  have hG_fin : (∑' m : ℕ, ∫⁻ θ in Set.Ioc (0 : ℝ) 1, ‖G m θ‖ₑ) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hG_bd)
    have hsumm : Summable (fun m : ℕ => if m = 0 then (1 : ℝ) else 2 * ρ ^ m) := by
      rw [← summable_nat_add_iff 1]
      exact (summable_geometric_of_lt_one hρ_nn hρ_lt1).comp_injective Nat.succ_injective |>.mul_left 2
        |>.congr fun m => by simp [Nat.succ_ne_zero]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by split_ifs <;> positivity) hsumm]
    exact ENNReal.ofReal_ne_top
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    show ∫ θ in Set.Ioc (0 : ℝ) 1, poissonK (φ θ) t =
      ∫ θ in Set.Ioc (0 : ℝ) 1, ∑' m, G m θ from
      integral_congr_ae (ae_of_all _ fun θ => (hG_pt θ).tsum_eq.symm),
    MeasureTheory.integral_tsum hG_meas hG_fin]
  have hs_norm : ‖(s : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hs.1]; exact hs.2
  have hterm : ∀ m : ℕ, ∫ θ in Set.Ioc (0 : ℝ) 1, G m θ =
      if m = 0 then 1 else 2 * (((s : ℂ) * zt⁻¹) ^ m).re := fun m => by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    dsimp only [G]
    split_ifs with hm
    · simp
    · have hpow_int : ∫ θ in (0 : ℝ)..1, (φ θ) ^ m = (s : ℂ) ^ m := by
        have hexp : ∀ θ : ℝ, (φ θ) ^ m = ∑ j ∈ Finset.range (m + 1),
            (((m.choose j : ℂ) * (s : ℂ) ^ (m - j) * ((r * (1 - s) : ℝ) : ℂ) ^ j)) *
              Complex.exp (2 * π * Complex.I * ((j : ℤ) : ℂ) * (θ : ℂ)) := fun θ => by
          dsimp only [φ]
          rw [add_comm, add_pow]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [z]
          rw [mul_pow, ← Complex.exp_nat_mul]
          push_cast; ring
        simp_rw [hexp]
        rw [intervalIntegral.integral_finset_sum (f := fun j θ =>
            (((m.choose j : ℂ) * (s : ℂ) ^ (m - j) * ((r * (1 - s) : ℝ) : ℂ) ^ j)) *
              Complex.exp (2 * π * Complex.I * ((j : ℤ) : ℂ) * (θ : ℂ))) fun j _ =>
          (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1]
        have : ∀ j ∈ Finset.range (m + 1),
            ∫ θ in (0 : ℝ)..1, (((m.choose j : ℂ) * (s : ℂ) ^ (m - j) * ((r * (1 - s) : ℝ) : ℂ) ^ j)) *
              Complex.exp (2 * π * Complex.I * ((j : ℤ) : ℂ) * (θ : ℂ)) =
              if j = 0 then (s : ℂ) ^ m else 0 := fun j _ => by
          rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int]
          by_cases hj : j = 0
          · subst hj; simp
          · rw [if_neg (by exact_mod_cast hj), if_neg hj, mul_zero]
        rw [Finset.sum_congr rfl this]
        simp
      have hmul_int : ∫ θ in (0 : ℝ)..1, (φ θ * zt⁻¹) ^ m = ((s : ℂ) * zt⁻¹) ^ m := by
        simp_rw [mul_pow, intervalIntegral.integral_mul_const, hpow_int]
      have hre_int : ∫ θ in (0 : ℝ)..1, ((φ θ * zt⁻¹) ^ m).re = (((s : ℂ) * zt⁻¹) ^ m).re := by
        rw [← hmul_int]
        have hcont : Continuous (fun θ : ℝ => (φ θ * zt⁻¹) ^ m) :=
          ((continuous_const.add (continuous_const.mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).mul
            continuous_const).pow m
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact Complex.reCLM.integral_comp_comm
          (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      rw [intervalIntegral.integral_const_mul, hre_int]
  simp_rw [hterm]
  exact (poissonK_term_eq hs_norm t).tsum_eq

private lemma poissonK_real_le {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (t : ℝ) :
    poissonK (s : ℂ) t ≤ 2 / (1 - s) := by
  unfold poissonK
  have hs_norm : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs.1]
  have hden_ge : 1 - s ≤ ‖Complex.exp (2 * π * Complex.I * (t : ℂ)) - (s : ℂ)‖ := by
    have := norm_sub_norm_le (Complex.exp (2 * π * Complex.I * (t : ℂ))) (s : ℂ)
    rwa [norm_exp_two_pi_I t, hs_norm] at this
  have h1ms : 0 < 1 - s := by linarith [hs.2]
  calc (1 - ‖(s : ℂ)‖ ^ 2) / ‖Complex.exp (2 * π * Complex.I * (t : ℂ)) - (s : ℂ)‖ ^ 2
      = (1 - s ^ 2) / ‖Complex.exp (2 * π * Complex.I * (t : ℂ)) - (s : ℂ)‖ ^ 2 := by rw [hs_norm]
    _ ≤ (1 - s ^ 2) / (1 - s) ^ 2 := by
        refine div_le_div_of_nonneg_left (by nlinarith [hs.1, hs.2]) (by positivity) ?_
        nlinarith
    _ = (1 + s) / (1 - s) := by field_simp [h1ms.ne']; ring
    _ ≤ 2 / (1 - s) := div_le_div_of_nonneg_right (by linarith [hs.2]) h1ms.le

private lemma siskakis_phi_bound {p : ℝ} (hp : 1 < p) (N : ℕ) (b : ℕ → ℂ)
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    (∫ θ in (0 : ℝ)..1,
      ‖∑ k ∈ Finset.range N, b k * ((s : ℂ) + (1 - (s : ℂ)) *
        Complex.exp (2 * π * Complex.I * (θ : ℂ))) ^ k‖ ^ p) ^ (1 / p) ≤
      2 ^ (1 / p) * (1 - s) ^ (-(1 / p)) *
        (∫ t in (0 : ℝ)..1,
          ‖∑ k ∈ Finset.range N, b k * (Complex.exp (2 * π * Complex.I * (t : ℂ))) ^ k‖ ^ p) ^ (1 / p) := by
  let q := p / (p - 1)
  obtain ⟨hq, hpq⟩ := conj_exp_pair hp
  have hp_pos : 0 < p := by linarith
  have h1ms : 0 < 1 - s := by linarith [hs.2]
  let z : ℝ → ℂ := fun θ => Complex.exp (2 * π * Complex.I * (θ : ℂ))
  let P : ℂ → ℂ := fun w => ∑ k ∈ Finset.range N, b k * w ^ k
  have hP_cont : Continuous P :=
    continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_pow k)
  have hz_cont : Continuous z :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  -- For each r ∈ (0, 1), prove the p-th power bound via Jensen + Fubini
  have hr_bd : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..1, ‖P ((s : ℂ) + ((r * (1 - s) : ℝ) : ℂ) * z θ)‖ ^ p ≤
        (2 / (1 - s)) * ∫ t in (0 : ℝ)..1, ‖P (z t)‖ ^ p := fun r hr => by
    let φ : ℝ → ℂ := fun θ => (s : ℂ) + ((r * (1 - s) : ℝ) : ℂ) * z θ
    have hρ_lt1 : s + r * (1 - s) < 1 := by nlinarith [hs.2, hr.2]
    have hφ_lt1 : ∀ θ, ‖φ θ‖ < 1 := fun θ => by
      refine lt_of_le_of_lt ?_ hρ_lt1
      calc ‖φ θ‖ ≤ ‖(s : ℂ)‖ + ‖((r * (1 - s) : ℝ) : ℂ) * z θ‖ := norm_add_le _ _
        _ = s + r * (1 - s) := by
            rw [Complex.norm_real, Real.norm_of_nonneg hs.1, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hs.2, hr.1]),
              norm_exp_two_pi_I θ, mul_one]
    have hφ_cont : Continuous φ := continuous_const.add (continuous_const.mul hz_cont)
    have hK_cont : Continuous (Function.uncurry fun θ t => poissonK (φ θ) t) := by
      change Continuous (fun p : ℝ × ℝ => (1 - ‖φ p.1‖ ^ 2) / ‖z p.2 - φ p.1‖ ^ 2)
      refine (continuous_const.sub ((hφ_cont.comp continuous_fst).norm.pow 2)).div
        (((hz_cont.comp continuous_snd).sub (hφ_cont.comp continuous_fst)).norm.pow 2) fun q => ?_
      have hne : z q.2 - φ q.1 ≠ 0 := by
        intro h; have : z q.2 = φ q.1 := sub_eq_zero.mp h
        have h1 : ‖z q.2‖ = 1 := norm_exp_two_pi_I q.2; have h2 := hφ_lt1 q.1; rw [this] at h1; linarith
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    have hjoint_cont : Continuous (Function.uncurry fun θ t => poissonK (φ θ) t * ‖P (z t)‖ ^ p) :=
      hK_cont.mul ((Real.continuous_rpow_const hp_pos.le).comp ((hP_cont.comp (hz_cont.comp continuous_snd)).norm))
    calc ∫ θ in (0 : ℝ)..1, ‖P (φ θ)‖ ^ p
        ≤ ∫ θ in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, poissonK (φ θ) t * ‖P (z t)‖ ^ p := by
          refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun θ _ =>
            poissonK_jensen_poly hp hq hpq (hφ_lt1 θ) N b
          · exact ((Real.continuous_rpow_const hp_pos.le).comp ((hP_cont.comp hφ_cont).norm)).intervalIntegrable 0 1
          · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              hjoint_cont 0 1).intervalIntegrable 0 1
      _ = ∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, poissonK (φ θ) t * ‖P (z t)‖ ^ p := by
          simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          refine MeasureTheory.integral_integral_swap ?_
          have hint_icc : IntegrableOn (Function.uncurry fun θ t => poissonK (φ θ) t * ‖P (z t)‖ ^ p)
              (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
            hjoint_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
          have hsub : Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1 ⊆
              Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
            Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
          have hint_ioc := hint_icc.mono_set hsub
          rwa [IntegrableOn, ← Measure.prod_restrict] at hint_ioc
      _ = ∫ t in (0 : ℝ)..1, poissonK (s : ℂ) t * ‖P (z t)‖ ^ p := by
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [intervalIntegral.integral_mul_const, poissonK_mean_phi hs hr t]
      _ ≤ ∫ t in (0 : ℝ)..1, (2 / (1 - s)) * ‖P (z t)‖ ^ p := by
          refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun t _ =>
            mul_le_mul_of_nonneg_right (poissonK_real_le hs t) (Real.rpow_nonneg (norm_nonneg _) p)
          · have hKs : Continuous (poissonK (s : ℂ)) := by
              unfold poissonK
              refine continuous_const.div ((hz_cont.sub continuous_const).norm.pow 2) fun t => ?_
              have hne : z t - (s : ℂ) ≠ 0 := by
                intro h; have : z t = (s : ℂ) := sub_eq_zero.mp h
                have h1 : ‖z t‖ = 1 := norm_exp_two_pi_I t
                rw [this, Complex.norm_real, Real.norm_of_nonneg hs.1] at h1; linarith [hs.2]
              exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
            exact (hKs.mul ((Real.continuous_rpow_const hp_pos.le).comp ((hP_cont.comp hz_cont).norm))).intervalIntegrable 0 1
          · exact (continuous_const.mul ((Real.continuous_rpow_const hp_pos.le).comp
              ((hP_cont.comp hz_cont).norm))).intervalIntegrable 0 1
      _ = (2 / (1 - s)) * ∫ t in (0 : ℝ)..1, ‖P (z t)‖ ^ p := intervalIntegral.integral_const_mul _ _
  -- Pass r_n = 1 - 1 / (n + 2) → 1⁻ by dominated convergence
  let rn : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hrn_mem : ∀ n, rn n ∈ Set.Ioo (0 : ℝ) 1 := fun n => by
    dsimp only [rn]; refine ⟨?_, ?_⟩
    · have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    · have : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
      linarith
  have hrn_tend : Tendsto rn atTop (𝓝 1) := by
    dsimp only [rn]
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h.congr fun n => ?_
      dsimp only [Function.comp_apply]; push_cast; ring
    simpa using tendsto_const_nhds.sub h0
  let B : ℝ := (∑ k ∈ Finset.range N, ‖b k‖) ^ p
  have hpow_le : ∫ θ in (0 : ℝ)..1, ‖P ((s : ℂ) + (1 - (s : ℂ)) * z θ)‖ ^ p ≤
      (2 / (1 - s)) * ∫ t in (0 : ℝ)..1, ‖P (z t)‖ ^ p := by
    have htend : Tendsto
        (fun n => ∫ θ in (0 : ℝ)..1, ‖P ((s : ℂ) + ((rn n * (1 - s) : ℝ) : ℂ) * z θ)‖ ^ p)
        atTop (𝓝 (∫ θ in (0 : ℝ)..1, ‖P ((s : ℂ) + (1 - (s : ℂ)) * z θ)‖ ^ p)) := by
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine tendsto_integral_of_dominated_convergence (fun _ => B) ?_ (integrable_const B) ?_ ?_
      · intro n
        exact ((Real.continuous_rpow_const hp_pos.le).comp
          ((hP_cont.comp (continuous_const.add (continuous_const.mul hz_cont))).norm)).aestronglyMeasurable
      · intro n; refine ae_of_all _ fun θ => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
        have hle1 : ‖(s : ℂ) + ((rn n * (1 - s) : ℝ) : ℂ) * z θ‖ ≤ 1 := by
          calc ‖(s : ℂ) + ((rn n * (1 - s) : ℝ) : ℂ) * z θ‖
              ≤ ‖(s : ℂ)‖ + ‖((rn n * (1 - s) : ℝ) : ℂ) * z θ‖ := norm_add_le _ _
            _ = s + rn n * (1 - s) := by
                rw [Complex.norm_real, Real.norm_of_nonneg hs.1, norm_mul,
                  Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hs.2, (hrn_mem n).1]),
                  norm_exp_two_pi_I θ, mul_one]
            _ ≤ 1 := by nlinarith [hs.2, (hrn_mem n).2]
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hle1)
      · refine ae_of_all _ fun θ => ?_
        have harg : Tendsto (fun n => (s : ℂ) + ((rn n * (1 - s) : ℝ) : ℂ) * z θ)
            atTop (𝓝 ((s : ℂ) + (1 - (s : ℂ)) * z θ)) := by
          have h1 : Tendsto (fun n => ((rn n * (1 - s) : ℝ) : ℂ)) atTop (𝓝 ((1 * (1 - s) : ℝ) : ℂ)) :=
            (Complex.continuous_ofReal.tendsto _).comp (hrn_tend.mul_const (1 - s))
          simpa using tendsto_const_nhds.add (h1.mul_const (z θ))
        exact (((Real.continuous_rpow_const hp_pos.le).comp continuous_norm).tendsto _).comp
          ((hP_cont.tendsto _).comp harg)
    exact le_of_tendsto htend (Eventually.of_forall fun n => hr_bd (rn n) (hrn_mem n))
  have hRHS_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖P (z t)‖ ^ p :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => Real.rpow_nonneg (norm_nonneg _) p
  have hLHS_nn : 0 ≤ ∫ θ in (0 : ℝ)..1, ‖P ((s : ℂ) + (1 - (s : ℂ)) * z θ)‖ ^ p :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => Real.rpow_nonneg (norm_nonneg _) p
  calc (∫ θ in (0 : ℝ)..1, ‖P ((s : ℂ) + (1 - (s : ℂ)) * z θ)‖ ^ p) ^ (1 / p)
      ≤ ((2 / (1 - s)) * ∫ t in (0 : ℝ)..1, ‖P (z t)‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow hLHS_nn hpow_le (by positivity)
    _ = (2 / (1 - s)) ^ (1 / p) * (∫ t in (0 : ℝ)..1, ‖P (z t)‖ ^ p) ^ (1 / p) :=
        Real.mul_rpow (by positivity) hRHS_nn
    _ = 2 ^ (1 / p) * (1 - s) ^ (-(1 / p)) * (∫ t in (0 : ℝ)..1, ‖P (z t)‖ ^ p) ^ (1 / p) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by positivity),
          Real.inv_rpow h1ms.le, ← Real.rpow_neg h1ms.le]


/-! ### Part 3: Siskakis `A_p` operator, dual `C_p`, Hilbert adjoint, and `OMA.solution` -/

private lemma integral_one_sub_rpow {p : ℝ} (hp : 1 < p) :
    ∫ s in (0 : ℝ)..1, (1 - s) ^ (-(1 / p)) = p / (p - 1) := by
  have h1 : -(1 : ℝ) < -(1 / p) := by
    have : 1 / p < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have h2 := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(1 / p))) (1 : ℝ)
    (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at h2
  rw [h2, integral_rpow (Or.inl h1)]
  have hexp : -(1 / p) + 1 = (p - 1) / p := by field_simp [show p ≠ 0 by linarith]; ring
  rw [hexp, Real.one_rpow, Real.zero_rpow (by
    have hp0 : 0 < p := by linarith
    have : 0 < (p - 1) / p := div_pos (by linarith) hp0
    exact this.ne'), sub_zero]
  field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]

private lemma integral_phi_pow_eq (k : ℕ) (z : ℂ) :
    ∫ s in (0 : ℝ)..1, ((s : ℂ) + (1 - (s : ℂ)) * z) ^ k =
      (1 / ((k : ℂ) + 1)) * ∑ n ∈ Finset.range (k + 1), z ^ n := by
  by_cases hz : z = 1
  · subst hz
    simp only [mul_one, add_sub_cancel, one_pow, intervalIntegral.integral_const,
      sub_zero, one_smul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    push_cast; field_simp [hk]
  · have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hc : ((k : ℂ) + 1) * (1 - z) ≠ 0 := mul_ne_zero hk h1z
    let F : ℝ → ℂ := fun s => ((s : ℂ) + (1 - (s : ℂ)) * z) ^ (k + 1) / (((k : ℂ) + 1) * (1 - z))
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (((s : ℂ) + (1 - (s : ℂ)) * z) ^ k) s := fun s _ => by
      have hg : HasDerivAt (fun x : ℝ => (x : ℂ) + (1 - (x : ℂ)) * z) (1 - z) s := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt (x := s)
        have h2 := (h1.const_sub 1).mul_const z
        exact (h1.add h2).congr_deriv (by ring)
      have hpow := hg.pow (k + 1)
      have hdiv := hpow.div_const (((k : ℂ) + 1) * (1 - z))
      refine hdiv.congr_deriv ?_
      push_cast; field_simp [hk, h1z]
    have hint : IntervalIntegrable (fun s : ℝ => ((s : ℂ) + (1 - (s : ℂ)) * z) ^ k) volume 0 1 :=
      ((Complex.continuous_ofReal.add ((continuous_const.sub Complex.continuous_ofReal).mul
        continuous_const)).pow k).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_self, zero_mul, add_zero, one_pow,
      sub_zero, one_mul, zero_add]
    have hgeom : (∑ n ∈ Finset.range (k + 1), z ^ n) * (1 - z) = 1 - z ^ (k + 1) := by
      have := geom_sum_mul z (k + 1)
      linear_combination -this
    rw [← sub_div]
    field_simp [hk, h1z]
    linear_combination -hgeom

private lemma siskakis_poly_bound {p : ℝ} (hp : 1 < p) (N : ℕ) (b : ℕ → ℂ) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
    ‖∑ k ∈ Finset.range N, b k • ((1 / ((k : ℂ) + 1)) •
      ∑ n ∈ Finset.range (k + 1), fourierLp (T := (1 : ℝ)) (ENNReal.ofReal p) (n : ℤ))‖ ≤
      (2 ^ (1 / p) * (p / (p - 1))) *
        ‖∑ k ∈ Finset.range N, b k • fourierLp (T := (1 : ℝ)) (ENNReal.ofReal p) (k : ℤ)‖ := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
  let q := p / (p - 1)
  obtain ⟨hq, hpq⟩ := conj_exp_pair hp
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hq_eq : q = p / (p - 1) := rfl
  let pE := ENNReal.ofReal p
  let z : ℝ → ℂ := fun θ => Complex.exp (2 * π * Complex.I * (θ : ℂ))
  let P : ℂ → ℂ := fun w => ∑ k ∈ Finset.range N, b k * w ^ k
  let A : ℂ → ℂ := fun w => ∑ k ∈ Finset.range N, b k * ((1 / ((k : ℂ) + 1)) * ∑ n ∈ Finset.range (k + 1), w ^ n)
  let PLp : Lp ℂ pE circleMeasure := ∑ k ∈ Finset.range N, b k • fourierLp (T := (1 : ℝ)) pE (k : ℤ)
  let ALp : Lp ℂ pE circleMeasure := ∑ k ∈ Finset.range N, b k • ((1 / ((k : ℂ) + 1)) •
    ∑ n ∈ Finset.range (k + 1), fourierLp (T := (1 : ℝ)) pE (n : ℤ))
  have hfourier_coe : ∀ (k : ℕ) (θ : ℝ), fourier (T := (1 : ℝ)) (k : ℤ) (θ : AddCircle (1 : ℝ)) = (z θ) ^ k :=
    fun k θ => by
      rw [fourier_coe_apply, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
  have hP_norm : ‖PLp‖ = (∫ t in (0 : ℝ)..1, ‖P (z t)‖ ^ p) ^ (1 / p) := by
    rw [norm_toReal_Lp_eq hp.le PLp]
    have hsum_ae : ∀ (S : Finset ℕ),
        ((∑ k ∈ S, b k • fourierLp (T := (1 : ℝ)) pE (k : ℤ) : Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
          fun t => ∑ k ∈ S, b k * fourier (k : ℤ) t := by
      intro S; induction S using Finset.induction with
      | empty => filter_upwards [Lp.coeFn_zero ℂ pE circleMeasure] with t _; simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (b a • fourierLp (T := (1 : ℝ)) pE (a : ℤ)) (∑ k ∈ S, b k • fourierLp (T := (1 : ℝ)) pE (k : ℤ)),
          Lp.coeFn_smul (b a) (fourierLp (T := (1 : ℝ)) pE (a : ℤ)), coeFn_fourierLp (T := (1 : ℝ)) pE (a : ℤ), ih] with t ha' hs' hf' hS'
        rw [ha', Pi.add_apply, hs', Pi.smul_apply, smul_eq_mul, hf', hS', Finset.sum_insert ha]
    congr 1
    rw [integral_congr_ae ((hsum_ae (Finset.range N)).mono fun t ht => by rw [ht]),
      circleMeasure_integral_eq_interval (fun t => ‖∑ k ∈ Finset.range N, b k * fourier (k : ℤ) t‖ ^ p)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    congr 2; exact Finset.sum_congr rfl fun k _ => by rw [hfourier_coe]
  have hA_ae : (ALp : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
      fun t => ∑ k ∈ Finset.range N, b k * ((1 / ((k : ℂ) + 1)) * ∑ n ∈ Finset.range (k + 1), fourier (n : ℤ) t) := by
    have hinner : ∀ (S : Finset ℕ),
        ((∑ n ∈ S, fourierLp (T := (1 : ℝ)) pE (n : ℤ) : Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
          fun t => ∑ n ∈ S, fourier (n : ℤ) t := by
      intro S; induction S using Finset.induction with
      | empty => filter_upwards [Lp.coeFn_zero ℂ pE circleMeasure] with t _; simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (fourierLp (T := (1 : ℝ)) pE (a : ℤ)) (∑ n ∈ S, fourierLp (T := (1 : ℝ)) pE (n : ℤ)),
          coeFn_fourierLp (T := (1 : ℝ)) pE (a : ℤ), ih] with t ha' hf' hS'
        rw [ha', Pi.add_apply, hf', hS', Finset.sum_insert ha]
    have houter : ∀ (S : Finset ℕ),
        ((∑ k ∈ S, b k • ((1 / ((k : ℂ) + 1)) • ∑ n ∈ Finset.range (k + 1), fourierLp (T := (1 : ℝ)) pE (n : ℤ)) :
          Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
          fun t => ∑ k ∈ S, b k * ((1 / ((k : ℂ) + 1)) * ∑ n ∈ Finset.range (k + 1), fourier (n : ℤ) t) := by
      intro S; induction S using Finset.induction with
      | empty => filter_upwards [Lp.coeFn_zero ℂ pE circleMeasure] with t _; simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha]
        let Sa : Lp ℂ pE circleMeasure := ∑ n ∈ Finset.range (a + 1), fourierLp (T := (1 : ℝ)) pE (n : ℤ)
        let Ta : Lp ℂ pE circleMeasure := (1 / ((a : ℂ) + 1)) • Sa
        let Ra : Lp ℂ pE circleMeasure := ∑ k ∈ S, b k • ((1 / ((k : ℂ) + 1)) • ∑ n ∈ Finset.range (k + 1), fourierLp (T := (1 : ℝ)) pE (n : ℤ))
        filter_upwards [Lp.coeFn_add (b a • Ta) Ra,
          Lp.coeFn_smul (b a) Ta, Lp.coeFn_smul (1 / ((a : ℂ) + 1)) Sa, hinner (Finset.range (a + 1)), ih]
          with t ha' hs1 hs2 hi hS'
        rw [ha', Pi.add_apply, hs1, Pi.smul_apply, smul_eq_mul, hs2, Pi.smul_apply, smul_eq_mul, hi, hS',
          Finset.sum_insert ha]
    exact houter (Finset.range N)
  have hA_norm : ‖ALp‖ = (∫ θ in (0 : ℝ)..1, ‖A (z θ)‖ ^ p) ^ (1 / p) := by
    rw [norm_toReal_Lp_eq hp.le ALp]
    congr 1
    rw [integral_congr_ae (hA_ae.mono fun t ht => by rw [ht]),
      circleMeasure_integral_eq_interval (fun t => ‖∑ k ∈ Finset.range N, b k * ((1 / ((k : ℂ) + 1)) * ∑ n ∈ Finset.range (k + 1), fourier (n : ℤ) t)‖ ^ p)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    congr 2; exact Finset.sum_congr rfl fun k _ => by
      congr 2; exact Finset.sum_congr rfl fun n _ => hfourier_coe n θ
  change ‖ALp‖ ≤ 2 ^ (1 / p) * q * ‖PLp‖
  by_cases hA0 : ‖ALp‖ = 0
  · rw [hA0]; exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hq_pos.le) (norm_nonneg PLp)
  have hA_pos : 0 < ‖ALp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA0)
  have hP_cont : Continuous P := continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_pow k)
  have hz_cont : Continuous z := Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hA_cont : Continuous (fun θ : ℝ => A (z θ)) :=
    continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_const.mul
      (continuous_finset_sum _ fun n _ => hz_cont.pow n))
  let g : ℝ → ℂ := fun θ => ((‖A (z θ)‖ ^ (p - 2) : ℝ) : ℂ) * conj (A (z θ))
  have hg_norm : ∀ θ, ‖g θ‖ = ‖A (z θ)‖ ^ (p - 1) := fun θ => by
    dsimp only [g]
    by_cases h : A (z θ) = 0
    · simp [h, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · have hpos : 0 < ‖A (z θ)‖ := norm_pos_iff.mpr h
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), RCLike.norm_conj]
      calc ‖A (z θ)‖ ^ (p - 2) * ‖A (z θ)‖ = ‖A (z θ)‖ ^ (p - 2) * ‖A (z θ)‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ‖A (z θ)‖ ^ (p - 1) := by rw [← Real.rpow_add hpos]; congr 1; ring
  have hAg : ∀ θ, A (z θ) * g θ = ((‖A (z θ)‖ ^ p : ℝ) : ℂ) := fun θ => by
    dsimp only [g]
    by_cases h : A (z θ) = 0
    · simp [h, Real.zero_rpow hp_pos.ne']
    · have hpos : 0 < ‖A (z θ)‖ := norm_pos_iff.mpr h
      calc A (z θ) * (((‖A (z θ)‖ ^ (p - 2) : ℝ) : ℂ) * conj (A (z θ)))
          = ((‖A (z θ)‖ ^ (p - 2) : ℝ) : ℂ) * (A (z θ) * conj (A (z θ))) := by ring
        _ = ((‖A (z θ)‖ ^ (p - 2) : ℝ) : ℂ) * ((‖A (z θ)‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = ((‖A (z θ)‖ ^ (p - 2) * ‖A (z θ)‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.rpow_two]
        _ = ((‖A (z θ)‖ ^ p : ℝ) : ℂ) := by rw [← Real.rpow_add hpos]; congr 2; ring
  have hg_meas : Measurable g :=
    (Complex.continuous_ofReal.measurable.comp (hA_cont.norm.measurable.pow_const (p - 2))).mul
      (Complex.continuous_conj.comp hA_cont).measurable
  have hA_int_p : ‖ALp‖ ^ p = ∫ θ in (0 : ℝ)..1, ‖A (z θ)‖ ^ p := by
    rw [hA_norm, ← Real.rpow_mul (intervalIntegral.integral_nonneg (by norm_num)
      fun _ _ => Real.rpow_nonneg (norm_nonneg _) p), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hp1q : (p - 1) * q = p := by dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith]
  have hg_q_norm : (∫ θ in (0 : ℝ)..1, ‖g θ‖ ^ q) ^ (1 / q) = ‖ALp‖ ^ (p - 1) := by
    have : ∀ θ, ‖g θ‖ ^ q = ‖A (z θ)‖ ^ p := fun θ => by
      rw [hg_norm θ, ← Real.rpow_mul (norm_nonneg _), hp1q]
    simp_rw [this, ← hA_int_p, ← Real.rpow_mul hA_pos.le]
    congr 1; dsimp only [q]; field_simp [hp_pos.ne', show p - 1 ≠ 0 by linarith]
  -- Write A(z θ) = ∫ s in 0..1, P(s + (1 - s) z θ), swap integrals, apply Hölder
  have hA_eq_int : ∀ θ : ℝ, A (z θ) = ∫ s in (0 : ℝ)..1, P ((s : ℂ) + (1 - (s : ℂ)) * z θ) := fun θ => by
    dsimp only [P, A]
    rw [intervalIntegral.integral_finset_sum (f := fun k s => b k * ((s : ℂ) + (1 - (s : ℂ)) * z θ) ^ k) fun k _ =>
      (continuous_const.mul ((Complex.continuous_ofReal.add ((continuous_const.sub Complex.continuous_ofReal).mul
        continuous_const)).pow k)).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_phi_pow_eq]
  have hswap : ∫ θ in (0 : ℝ)..1, A (z θ) * g θ =
      ∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, P ((s : ℂ) + (1 - (s : ℂ)) * z θ) * g θ := by
    have h1 : ∀ θ : ℝ, A (z θ) * g θ = ∫ s in (0 : ℝ)..1, P ((s : ℂ) + (1 - (s : ℂ)) * z θ) * g θ := fun θ => by
      rw [hA_eq_int θ, intervalIntegral.integral_mul_const]
    simp_rw [h1, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine MeasureTheory.integral_integral_swap ?_
    have hPφ_cont : Continuous (fun q : ℝ × ℝ => P ((q.2 : ℂ) + (1 - (q.2 : ℂ)) * z q.1)) :=
      hP_cont.comp ((Complex.continuous_ofReal.comp continuous_snd).add
        ((continuous_const.sub (Complex.continuous_ofReal.comp continuous_snd)).mul (hz_cont.comp continuous_fst)))
    have hg_bdd : ∃ M : ℝ, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖g θ‖ ≤ M := by
      obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont.continuousOn
      refine ⟨(max M0 0) ^ (p - 1), fun θ hθ => ?_⟩
      rw [hg_norm θ]
      exact Real.rpow_le_rpow (norm_nonneg _) (le_trans (hM0 θ hθ) (le_max_left _ _)) (by linarith)
    rcases hg_bdd with ⟨Mg, hMg⟩
    obtain ⟨MP, hMP⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hPφ_cont.continuousOn
    refine (integrable_const (MP * Mg)).mono'
      ((hPφ_cont.measurable.mul (hg_meas.comp measurable_fst)).aestronglyMeasurable) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with ⟨θ, s⟩ ⟨hθ, hs⟩
    dsimp only [Function.uncurry]; rw [norm_mul]
    exact mul_le_mul (hMP (θ, s) ⟨Set.Ioc_subset_Icc_self hθ, Set.Ioc_subset_Icc_self hs⟩)
      (hMg θ (Set.Ioc_subset_Icc_self hθ)) (norm_nonneg _) (le_trans (norm_nonneg _) (hMP (θ, s) ⟨Set.Ioc_subset_Icc_self hθ, Set.Ioc_subset_Icc_self hs⟩))
  have hinner_bd : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      ‖∫ θ in (0 : ℝ)..1, P ((s : ℂ) + (1 - (s : ℂ)) * z θ) * g θ‖ ≤
        2 ^ (1 / p) * (1 - s) ^ (-(1 / p)) * ‖PLp‖ * ‖ALp‖ ^ (p - 1) := fun s hs => by
    let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    let f1 : ℝ → ℂ := fun θ => P ((s : ℂ) + (1 - (s : ℂ)) * z θ)
    have hf1_cont : Continuous f1 :=
      hP_cont.comp (continuous_const.add (continuous_const.mul hz_cont))
    have hf1_mem : MemLp f1 (ENNReal.ofReal p) μ := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf1_cont.continuousOn
      refine MemLp.of_bound hf1_cont.aestronglyMeasurable M ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact hM θ (Set.Ioc_subset_Icc_self hθ)
    have hg_mem : MemLp g (ENNReal.ofReal q) μ := by
      obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont.continuousOn
      refine MemLp.of_bound hg_meas.aestronglyMeasurable ((max M0 0) ^ (p - 1)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      rw [hg_norm θ]
      exact Real.rpow_le_rpow (norm_nonneg _) (le_trans (hM0 θ (Set.Ioc_subset_Icc_self hθ)) (le_max_left _ _)) (by linarith)
    have hpair := real_holder_pair hp hq hpq
    have hle_e : (∫⁻ θ, ‖f1 θ‖ₑ * ‖g θ‖ₑ ∂μ) ≤
        (∫⁻ θ, ‖f1 θ‖ₑ ^ p ∂μ) ^ (1 / p) * (∫⁻ θ, ‖g θ‖ₑ ^ q ∂μ) ^ (1 / q) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpair
        hf1_cont.measurable.enorm.aemeasurable hg_meas.enorm.aemeasurable
    have hnorm_i : ‖∫ θ in (0 : ℝ)..1, f1 θ * g θ‖ ≤
        (∫ θ in (0 : ℝ)..1, ‖f1 θ‖ ^ p) ^ (1 / p) * (∫ θ in (0 : ℝ)..1, ‖g θ‖ ^ q) ^ (1 / q) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine le_trans (norm_integral_le_integral_norm _) ?_
      have hL : ENNReal.ofReal (∫ θ in Set.Ioc (0 : ℝ) 1, ‖f1 θ * g θ‖) ≤
          ∫⁻ θ, ‖f1 θ‖ₑ * ‖g θ‖ₑ ∂μ := by
        rw [integral_eq_lintegral_of_nonneg_ae (f := fun θ => ‖f1 θ * g θ‖)
          (ae_of_all _ fun _ => norm_nonneg _)
          (hf1_cont.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable).norm,
          ENNReal.ofReal_toReal]
        · exact le_of_eq (lintegral_congr fun θ => by rw [norm_mul, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm])
        · have hint : Integrable (fun θ => ‖f1 θ * g θ‖) μ := by
            obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hf1_cont.continuousOn
            obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont.continuousOn
            refine (integrable_const (M1 * (max M0 0) ^ (p - 1))).mono'
              (hf1_cont.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable).norm ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, hg_norm θ]
            exact mul_le_mul (hM1 θ (Set.Ioc_subset_Icc_self hθ))
              (Real.rpow_le_rpow (norm_nonneg _) (le_trans (hM0 θ (Set.Ioc_subset_Icc_self hθ)) (le_max_left _ _)) (by linarith))
              (Real.rpow_nonneg (norm_nonneg _) _) (le_trans (norm_nonneg _) (hM1 θ (Set.Ioc_subset_Icc_self hθ)))
          refine ne_top_of_le_ne_top hint.hasFiniteIntegral.ne (lintegral_mono fun θ => ?_)
          rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hR1 : (∫⁻ θ, ‖f1 θ‖ₑ ^ p ∂μ) ^ (1 / p) =
          ENNReal.ofReal ((∫ θ in (0 : ℝ)..1, ‖f1 θ‖ ^ p) ^ (1 / p)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => Real.rpow_nonneg (norm_nonneg _) p) (by positivity)]
        congr 1
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) p)
            ((Real.continuous_rpow_const hp_pos.le).comp hf1_cont.norm).aestronglyMeasurable,
          ENNReal.ofReal_toReal]
        · exact lintegral_congr fun θ => by rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
        · have hfin := hf1_mem.eLpNorm_ne_top
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top] at hfin
          simp only [ENNReal.toReal_ofReal hp_pos.le] at hfin
          intro ht; apply hfin
          have heq : (∫⁻ θ, ENNReal.ofReal (‖f1 θ‖ ^ p) ∂μ) = ∫⁻ θ, ‖f1 θ‖ₑ ^ p ∂μ :=
            lintegral_congr fun θ => by rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
          rw [← heq, ht, ENNReal.top_rpow_of_pos (by positivity)]
      have hR2 : (∫⁻ θ, ‖g θ‖ₑ ^ q ∂μ) ^ (1 / q) =
          ENNReal.ofReal ((∫ θ in (0 : ℝ)..1, ‖g θ‖ ^ q) ^ (1 / q)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => Real.rpow_nonneg (norm_nonneg _) q) (by positivity)]
        congr 1
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) q)
            ((Real.continuous_rpow_const hq_pos.le).comp_aestronglyMeasurable hg_meas.aestronglyMeasurable.norm),
          ENNReal.ofReal_toReal]
        · exact lintegral_congr fun θ => by rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
        · have hfin := hg_mem.eLpNorm_ne_top
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top] at hfin
          simp only [ENNReal.toReal_ofReal hq_pos.le] at hfin
          intro ht; apply hfin
          have heq : (∫⁻ θ, ENNReal.ofReal (‖g θ‖ ^ q) ∂μ) = ∫⁻ θ, ‖g θ‖ₑ ^ q ∂μ :=
            lintegral_congr fun θ => by rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
          rw [← heq, ht, ENNReal.top_rpow_of_pos (by positivity)]
      have htot := le_trans hL hle_e
      rw [hR1, hR2, ← ENNReal.ofReal_mul (Real.rpow_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => Real.rpow_nonneg (norm_nonneg _) p) _)] at htot
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
        (Real.rpow_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => Real.rpow_nonneg (norm_nonneg _) p) _)
        (Real.rpow_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => Real.rpow_nonneg (norm_nonneg _) q) _))).mp htot
    calc ‖∫ θ in (0 : ℝ)..1, f1 θ * g θ‖
        ≤ (∫ θ in (0 : ℝ)..1, ‖f1 θ‖ ^ p) ^ (1 / p) * (∫ θ in (0 : ℝ)..1, ‖g θ‖ ^ q) ^ (1 / q) := hnorm_i
      _ ≤ (2 ^ (1 / p) * (1 - s) ^ (-(1 / p)) * ‖PLp‖) * ‖ALp‖ ^ (p - 1) := by
          rw [hg_q_norm, hP_norm]
          exact mul_le_mul_of_nonneg_right (siskakis_phi_bound hp N b hs) (Real.rpow_nonneg hA_pos.le _)
      _ = 2 ^ (1 / p) * (1 - s) ^ (-(1 / p)) * ‖PLp‖ * ‖ALp‖ ^ (p - 1) := by ring
  have hRHS_int : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (-(1 / p))) volume 0 1 := by
    have h1 : -(1 : ℝ) < -(1 / p) := by
      have : 1 / p < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    simpa using ((intervalIntegral.intervalIntegrable_rpow' h1 (a := (0 : ℝ)) (b := 1)).comp_sub_left 1).symm
  have hLHS_int : IntervalIntegrable
      (fun s : ℝ => ‖∫ θ in (0 : ℝ)..1, P ((s : ℂ) + (1 - (s : ℂ)) * z θ) * g θ‖) volume 0 1 := by
    have hPφ_cont : Continuous (fun q : ℝ × ℝ => P ((q.2 : ℂ) + (1 - (q.2 : ℂ)) * z q.1)) :=
      hP_cont.comp ((Complex.continuous_ofReal.comp continuous_snd).add
        ((continuous_const.sub (Complex.continuous_ofReal.comp continuous_snd)).mul (hz_cont.comp continuous_fst)))
    obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont.continuousOn
    obtain ⟨MP, hMP⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hPφ_cont.continuousOn
    let Mg := (max M0 0) ^ (p - 1)
    have hmeas : AEStronglyMeasurable
        (fun s : ℝ => ∫ θ in (0 : ℝ)..1, P ((s : ℂ) + (1 - (s : ℂ)) * z θ) * g θ)
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact (hPφ_cont.measurable.mul (hg_meas.comp measurable_fst)).stronglyMeasurable.integral_prod_left.aestronglyMeasurable
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine (integrable_const (MP * Mg)).mono' hmeas.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    calc ∫ θ in Set.Ioc (0 : ℝ) 1, ‖P ((s : ℂ) + (1 - (s : ℂ)) * z θ) * g θ‖
        ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, MP * Mg := by
          refine setIntegral_mono_on ?_ (integrable_const _) measurableSet_Ioc fun θ hθ => ?_
          · exact (integrable_const (MP * Mg)).mono'
              ((hP_cont.comp (continuous_const.add (continuous_const.mul hz_cont))).measurable.mul hg_meas).aestronglyMeasurable.norm
              (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => by
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, hg_norm θ]
                exact mul_le_mul (hMP (θ, s) ⟨Set.Ioc_subset_Icc_self hθ, Set.Ioc_subset_Icc_self hs⟩)
                  (Real.rpow_le_rpow (norm_nonneg _) (le_trans (hM0 θ (Set.Ioc_subset_Icc_self hθ)) (le_max_left _ _)) (by linarith))
                  (Real.rpow_nonneg (norm_nonneg _) _) (le_trans (norm_nonneg _) (hMP (θ, s) ⟨Set.Ioc_subset_Icc_self hθ, Set.Ioc_subset_Icc_self hs⟩)))
          · rw [norm_mul, hg_norm θ]
            exact mul_le_mul (hMP (θ, s) ⟨Set.Ioc_subset_Icc_self hθ, Set.Ioc_subset_Icc_self hs⟩)
              (Real.rpow_le_rpow (norm_nonneg _) (le_trans (hM0 θ (Set.Ioc_subset_Icc_self hθ)) (le_max_left _ _)) (by linarith))
              (Real.rpow_nonneg (norm_nonneg _) _) (le_trans (norm_nonneg _) (hMP (θ, s) ⟨Set.Ioc_subset_Icc_self hθ, Set.Ioc_subset_Icc_self hs⟩))
      _ = MP * Mg := by simp
  have hmain : ‖ALp‖ ^ p ≤ 2 ^ (1 / p) * q * ‖PLp‖ * ‖ALp‖ ^ (p - 1) := by
    have hL : ‖ALp‖ ^ p = ‖∫ θ in (0 : ℝ)..1, A (z θ) * g θ‖ := by
      simp_rw [hAg, intervalIntegral.integral_ofReal, Complex.norm_real]
      rw [← hA_int_p, Real.norm_of_nonneg (Real.rpow_nonneg hA_pos.le p)]
    rw [hL, hswap]
    calc ‖∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, P ((s : ℂ) + (1 - (s : ℂ)) * z θ) * g θ‖
        ≤ ∫ s in (0 : ℝ)..1, ‖∫ θ in (0 : ℝ)..1, P ((s : ℂ) + (1 - (s : ℂ)) * z θ) * g θ‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)
      _ ≤ ∫ s in (0 : ℝ)..1, (2 ^ (1 / p) * ‖PLp‖ * ‖ALp‖ ^ (p - 1)) * (1 - s) ^ (-(1 / p)) := by
          rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
            intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          refine integral_mono_ae
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hLHS_int)
            (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hRHS_int).const_mul _) ?_
          have hne1 : ∀ᵐ s : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), s ≠ 1 := by
            rw [ae_iff]; simp [measure_singleton]
          filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with s hs hne
          have hs_ico : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1.le, lt_of_le_of_ne hs.2 hne⟩
          linarith [hinner_bd s hs_ico]
      _ = (2 ^ (1 / p) * ‖PLp‖ * ‖ALp‖ ^ (p - 1)) * ∫ s in (0 : ℝ)..1, (1 - s) ^ (-(1 / p)) :=
          intervalIntegral.integral_const_mul _ _
      _ = 2 ^ (1 / p) * q * ‖PLp‖ * ‖ALp‖ ^ (p - 1) := by
          rw [integral_one_sub_rpow hp]; dsimp only [q]; ring
  have hsplit : ‖ALp‖ ^ p = ‖ALp‖ * ‖ALp‖ ^ (p - 1) := by
    calc ‖ALp‖ ^ p = ‖ALp‖ ^ (1 + (p - 1)) := by ring_nf
      _ = ‖ALp‖ ^ (1 : ℝ) * ‖ALp‖ ^ (p - 1) := Real.rpow_add hA_pos 1 (p - 1)
      _ = ‖ALp‖ * ‖ALp‖ ^ (p - 1) := by rw [Real.rpow_one]
  rw [hsplit] at hmain
  exact le_of_mul_le_mul_right hmain (Real.rpow_pos_of_pos hA_pos (p - 1))

private lemma adjointCesaro_exists {p : ℝ} (hp : 1 < p) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
    ∃ A : Hp p hp.le →L[ℂ] Hp p hp.le,
      ∀ k : ℕ, (A ⟨fourierLp (T := (1 : ℝ)) (ENNReal.ofReal p) (k : ℤ), mem_Hp_fourierLp hp.le k⟩).val =
        (1 / ((k : ℂ) + 1)) • ∑ n ∈ Finset.range (k + 1), fourierLp (T := (1 : ℝ)) (ENNReal.ofReal p) (n : ℤ) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
  let pE := ENNReal.ofReal p
  let eBasis : ℕ → Hp p hp.le := fun k => ⟨fourierLp (T := (1 : ℝ)) pE (k : ℤ), mem_Hp_fourierLp hp.le k⟩
  let S : Submodule ℂ (Hp p hp.le) := Submodule.span ℂ (Set.range eBasis)
  have hdecomp : ∀ w : S, ∃ (N : ℕ) (b : ℕ → ℂ), w.val = ∑ k ∈ Finset.range N, b k • eBasis k := by
    intro ⟨w, hw⟩
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      exact ⟨k + 1, fun j => if j = k then 1 else 0, by simp⟩
    | zero => exact ⟨0, fun _ => 0, by simp⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨N1, b1, hx⟩
      rcases ihy with ⟨N2, b2, hy⟩
      refine ⟨max N1 N2, fun j => (if j < N1 then b1 j else 0) + (if j < N2 then b2 j else 0), ?_⟩
      change x + y = _; rw [show x = _ from hx, show y = _ from hy]
      simp only [add_smul, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (le_max_left _ _))
          (fun j hj => by simp [Finset.mem_range.not.mp (Finset.mem_sdiff.mp hj).2])
          (fun j hj => by simp [Finset.mem_range.mp hj])
      · refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (le_max_right _ _))
          (fun j hj => by simp [Finset.mem_range.not.mp (Finset.mem_sdiff.mp hj).2])
          (fun j hj => by simp [Finset.mem_range.mp hj])
    | smul c x _ ihx =>
      rcases ihx with ⟨N, b, hx⟩
      exact ⟨N, fun j => c * b j, by
        change c • x = _; rw [show x = _ from hx, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]⟩
  let aBasis : ℕ → Hp p hp.le := fun k =>
    ⟨(1 / ((k : ℂ) + 1)) • ∑ n ∈ Finset.range (k + 1), fourierLp (T := (1 : ℝ)) pE (n : ℤ), by
      intro m hm
      rw [fHat_smul hp.le, fHat_sum hp.le, Finset.sum_eq_zero fun n _ => by
        rw [fHat_fourierLp hp.le, if_neg (by omega)], mul_zero]⟩
  let aval : S → Hp p hp.le := fun w =>
    let N := (hdecomp w).choose
    let b := (hdecomp w).choose_spec.choose
    ∑ k ∈ Finset.range N, b k • aBasis k
  have haval_hat : ∀ (w : S) (n : ℤ),
      fHat (aval w).val n = if 0 ≤ n then
        ∑ k ∈ Finset.range (hdecomp w).choose,
          if n.toNat ≤ k then fHat w.val.val (k : ℤ) / ((k : ℂ) + 1) else 0
      else 0 := by
    intro w n
    dsimp only [aval]
    set N := (hdecomp w).choose
    set b := (hdecomp w).choose_spec.choose
    have hw_eq : w.val = ∑ k ∈ Finset.range N, b k • eBasis k := (hdecomp w).choose_spec.choose_spec
    have hbw : ∀ k ∈ Finset.range N, fHat w.val.val (k : ℤ) = b k := fun k hk => by
      rw [hw_eq, show (∑ j ∈ Finset.range N, b j • eBasis j).val =
          ∑ j ∈ Finset.range N, b j • fourierLp (T := (1 : ℝ)) pE (j : ℤ) from by
        change Submodule.subtype _ _ = _; simp [map_sum, map_smul, eBasis]]
      rw [fHat_sum hp.le]
      simp_rw [fHat_smul hp.le]
      simp_rw [show ∀ j : ℤ, fHat (fourierLp (T := (1 : ℝ)) pE j) (k : ℤ) = if (k : ℤ) = j then 1 else 0 from
        fun j => fHat_fourierLp hp.le j (k : ℤ), mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; exact if_neg (by omega)
      · intro habs; exact (habs hk).elim
    rw [show (∑ k ∈ Finset.range N, b k • aBasis k).val =
        ∑ k ∈ Finset.range N, b k • (aBasis k).val from by
      change Submodule.subtype _ _ = _; simp [map_sum, map_smul]]
    rw [fHat_sum hp.le]
    by_cases hn0 : 0 ≤ n
    · rw [if_pos hn0]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [fHat_smul hp.le, hbw k hk]
      dsimp only [aBasis]
      rw [fHat_smul hp.le, fHat_sum hp.le]
      simp_rw [show ∀ j : ℤ, fHat (fourierLp (T := (1 : ℝ)) pE j) n = if n = j then 1 else 0 from
        fun j => fHat_fourierLp hp.le j n]
      by_cases hnk : n.toNat ≤ k
      · rw [if_pos hnk, Finset.sum_eq_single n.toNat]
        · simp [show (n.toNat : ℤ) = n by omega]; ring
        · intro m _ hm; exact if_neg (by omega)
        · intro habs; exact (habs (Finset.mem_range.mpr (by omega))).elim
      · rw [if_neg hnk, Finset.sum_eq_zero fun m hm => if_neg (by have := Finset.mem_range.mp hm; omega)]
        simp
    · rw [if_neg hn0]
      exact Finset.sum_eq_zero fun k _ => by
        rw [fHat_smul hp.le, (aBasis k).property n (not_le.mp hn0), mul_zero]
  have haval_eq_of_le : ∀ (w : S) (M : ℕ), (∀ k : ℕ, M ≤ k → fHat w.val.val (k : ℤ) = 0) →
      ∀ n : ℤ, fHat (aval w).val n = if 0 ≤ n then
        ∑ k ∈ Finset.range M, if n.toNat ≤ k then fHat w.val.val (k : ℤ) / ((k : ℂ) + 1) else 0
      else 0 := by
    intro w M hM n
    rw [haval_hat w n]
    split_ifs with hn0
    · set N := (hdecomp w).choose
      have hN_zero : ∀ k : ℕ, N ≤ k → fHat w.val.val (k : ℤ) = 0 := fun k hk => by
        have hw_eq := (hdecomp w).choose_spec.choose_spec
        rw [hw_eq, show (∑ j ∈ Finset.range N, (hdecomp w).choose_spec.choose j • eBasis j).val =
            ∑ j ∈ Finset.range N, (hdecomp w).choose_spec.choose j • fourierLp (T := (1 : ℝ)) pE (j : ℤ) from by
          change Submodule.subtype _ _ = _; simp [map_sum, map_smul, eBasis]]
        rw [fHat_sum hp.le]
        exact Finset.sum_eq_zero fun j hj => by
          rw [fHat_smul hp.le, fHat_fourierLp hp.le, if_neg (by have := Finset.mem_range.mp hj; omega), mul_zero]
      have h1 : ∑ k ∈ Finset.range N, (if n.toNat ≤ k then fHat w.val.val (k : ℤ) / ((k : ℂ) + 1) else 0) =
          ∑ k ∈ Finset.range (max N M), (if n.toNat ≤ k then fHat w.val.val (k : ℤ) / ((k : ℂ) + 1) else 0) := by
        refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (le_max_left _ _)) (fun k hk => ?_) (fun _ _ => rfl)
        have hge : N ≤ k := by have := Finset.mem_range.not.mp (Finset.mem_sdiff.mp hk).2; omega
        simp [hN_zero k hge]
      have h2 : ∑ k ∈ Finset.range M, (if n.toNat ≤ k then fHat w.val.val (k : ℤ) / ((k : ℂ) + 1) else 0) =
          ∑ k ∈ Finset.range (max N M), (if n.toNat ≤ k then fHat w.val.val (k : ℤ) / ((k : ℂ) + 1) else 0) := by
        refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (le_max_right _ _)) (fun k hk => ?_) (fun _ _ => rfl)
        have hge : M ≤ k := by have := Finset.mem_range.not.mp (Finset.mem_sdiff.mp hk).2; omega
        simp [hM k hge]
      rw [h1, h2]
    · rfl
  let alin : S →ₗ[ℂ] Hp p hp.le :=
    { toFun := aval
      map_add' := fun w1 w2 => Subtype.ext <| lp_eq_of_fHat_eq hp fun n => by
        let M := max (hdecomp w1).choose (hdecomp w2).choose
        have hzero_of : ∀ (w : S), (hdecomp w).choose ≤ M → ∀ k, M ≤ k → fHat w.val.val (k : ℤ) = 0 := by
          intro w hle k hk
          have hw_eq := (hdecomp w).choose_spec.choose_spec
          rw [hw_eq, show (∑ j ∈ Finset.range (hdecomp w).choose, (hdecomp w).choose_spec.choose j • eBasis j).val =
              ∑ j ∈ Finset.range (hdecomp w).choose, (hdecomp w).choose_spec.choose j • fourierLp (T := (1 : ℝ)) pE (j : ℤ) from by
            change Submodule.subtype _ _ = _; simp [map_sum, map_smul, eBasis]]
          rw [fHat_sum hp.le]
          exact Finset.sum_eq_zero fun j hj => by
            rw [fHat_smul hp.le, fHat_fourierLp hp.le, if_neg (by have := Finset.mem_range.mp hj; omega), mul_zero]
        have h1 := hzero_of w1 (le_max_left _ _)
        have h2 := hzero_of w2 (le_max_right _ _)
        change fHat (aval (w1 + w2)).val n = fHat ((aval w1).val + (aval w2).val) n
        rw [haval_eq_of_le (w1 + w2) M (fun k hk => by
          change fHat (w1.val.val + w2.val.val) (k : ℤ) = 0
          rw [fHat_add hp.le, h1 k hk, h2 k hk, add_zero]),
          fHat_add hp.le, haval_eq_of_le w1 M h1, haval_eq_of_le w2 M h2]
        split_ifs
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          change (if n.toNat ≤ k then fHat (w1.val.val + w2.val.val) (k : ℤ) / _ else 0) = _
          rw [fHat_add hp.le, add_div]; split_ifs <;> simp
        · simp
      map_smul' := fun c w => Subtype.ext <| lp_eq_of_fHat_eq hp fun n => by
        let M := (hdecomp w).choose
        have h1 : ∀ k, M ≤ k → fHat w.val.val (k : ℤ) = 0 := by
          intro k hk
          have hw_eq := (hdecomp w).choose_spec.choose_spec
          rw [hw_eq, show (∑ j ∈ Finset.range M, (hdecomp w).choose_spec.choose j • eBasis j).val =
              ∑ j ∈ Finset.range M, (hdecomp w).choose_spec.choose j • fourierLp (T := (1 : ℝ)) pE (j : ℤ) from by
            change Submodule.subtype _ _ = _; simp [map_sum, map_smul, eBasis]]
          rw [fHat_sum hp.le]
          exact Finset.sum_eq_zero fun j hj => by
            rw [fHat_smul hp.le, fHat_fourierLp hp.le, if_neg (by have := Finset.mem_range.mp hj; omega), mul_zero]
        change fHat (aval (c • w)).val n = fHat (c • (aval w).val) n
        rw [haval_eq_of_le (c • w) M (fun k hk => by
          change fHat (c • w.val.val) (k : ℤ) = 0
          rw [fHat_smul hp.le, h1 k hk, mul_zero]),
          fHat_smul hp.le, haval_eq_of_le w M h1]
        split_ifs
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          change (if n.toNat ≤ k then fHat (c • w.val.val) (k : ℤ) / _ else 0) = _
          rw [fHat_smul hp.le, mul_div_assoc]; split_ifs <;> simp
        · simp }
  let aCLM : S →L[ℂ] Hp p hp.le :=
    LinearMap.mkContinuous alin (2 ^ (1 / p) * (p / (p - 1))) fun w => by
      change ‖(aval w).val‖ ≤ (2 ^ (1 / p) * (p / (p - 1))) * ‖w.val.val‖
      set N := (hdecomp w).choose
      set b := (hdecomp w).choose_spec.choose
      have hw_eq : w.val = ∑ k ∈ Finset.range N, b k • eBasis k := (hdecomp w).choose_spec.choose_spec
      have hL : (aval w).val = ∑ k ∈ Finset.range N, b k • ((1 / ((k : ℂ) + 1)) •
          ∑ n ∈ Finset.range (k + 1), fourierLp (T := (1 : ℝ)) pE (n : ℤ)) := by
        dsimp only [aval]
        change (Hp p hp.le).subtype _ = _
        simp only [map_sum, map_smul, aBasis]; rfl
      have hR : w.val.val = ∑ k ∈ Finset.range N, b k • fourierLp (T := (1 : ℝ)) pE (k : ℤ) := by
        rw [hw_eq]; change Submodule.subtype _ _ = _; simp [eBasis, map_sum, map_smul]
      rw [hL, hR]
      exact siskakis_poly_bound hp N b
  haveI : CompleteSpace (Hp p hp.le) := (hp_isClosed hp.le).completeSpace_coe
  have hdense : DenseRange (S.subtypeL : S → Hp p hp.le) := by
    rw [DenseRange, show Set.range (S.subtypeL : S → Hp p hp.le) = (S : Set (Hp p hp.le)) by ext x; simp]
    rw [Metric.dense_iff]
    intro f ε hε
    have ht := tendsto_partialSumCLM hp f
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨M, hM⟩ := ht ε hε
    refine ⟨partialSumCLM p hp M f, hM M le_rfl, ?_⟩
    have heq : partialSumCLM p hp M f = ∑ m ∈ Finset.range M, fHat f.val (m : ℤ) • eBasis m := by
      apply Subtype.ext
      rw [partialSumCLM_eq_sum hp M f]
      change _ = (Hp p hp.le).subtype _; simp only [map_sum, map_smul, eBasis]; rfl
    rw [heq]
    exact Submodule.sum_mem S fun m _ => Submodule.smul_mem S _ (Submodule.subset_span ⟨m, rfl⟩)
  have huni : IsUniformInducing (S.subtypeL : S → Hp p hp.le) := isUniformEmbedding_subtype_val.isUniformInducing
  let A : Hp p hp.le →L[ℂ] Hp p hp.le := aCLM.extend S.subtypeL
  refine ⟨A, fun k => ?_⟩
  let wk : S := ⟨eBasis k, Submodule.subset_span ⟨k, rfl⟩⟩
  have hAek : A (eBasis k) = aCLM wk := ContinuousLinearMap.extend_eq aCLM hdense huni wk
  have heq_a : aCLM wk = aBasis k := Subtype.ext <| lp_eq_of_fHat_eq hp fun n => by
    change fHat (aval wk).val n = fHat (aBasis k).val n
    rw [haval_eq_of_le wk (k + 1) (fun j hj => by
      change fHat (fourierLp (T := (1 : ℝ)) pE (k : ℤ)) (j : ℤ) = 0
      rw [fHat_fourierLp hp.le, if_neg (by omega)])]
    by_cases hn0 : 0 ≤ n
    · rw [if_pos hn0, Finset.sum_eq_single k]
      · dsimp only [aBasis]
        rw [fHat_smul hp.le, fHat_sum hp.le]
        simp_rw [show ∀ j : ℤ, fHat (fourierLp (T := (1 : ℝ)) pE j) n = if n = j then 1 else 0 from
        fun j => fHat_fourierLp hp.le j n]
        by_cases hnk : n.toNat ≤ k
        · rw [if_pos hnk, show fHat wk.val.val (k : ℤ) = 1 by
            change fHat (fourierLp (T := (1 : ℝ)) pE (k : ℤ)) (k : ℤ) = 1; rw [fHat_fourierLp hp.le, if_pos rfl],
            Finset.sum_eq_single n.toNat]
          · simp [show (n.toNat : ℤ) = n by omega]
          · intro m _ hm; exact if_neg (by omega)
          · intro habs; exact (habs (Finset.mem_range.mpr (by omega))).elim
        · rw [if_neg hnk, Finset.sum_eq_zero fun m hm => if_neg (by have := Finset.mem_range.mp hm; omega), mul_zero]
      · intro j hj hjk
        have : fHat wk.val.val (j : ℤ) = 0 := by
          change fHat (fourierLp (T := (1 : ℝ)) pE (k : ℤ)) (j : ℤ) = 0
          rw [fHat_fourierLp hp.le, if_neg (by omega)]
        simp [this]
      · intro habs; exact (habs (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim
    · rw [if_neg hn0, (aBasis k).property n (not_le.mp hn0)]
  change (A (eBasis k)).val = (aBasis k).val
  rw [hAek, heq_a]

noncomputable def precompCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) : StrongDual ℂ E →L[ℂ] StrongDual ℂ E :=
  LinearMap.mkContinuous
    { toFun := fun φ => φ.comp T
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl }
    ‖T‖
    (fun φ => by
      change ‖φ.comp T‖ ≤ ‖T‖ * ‖φ‖; rw [mul_comm]
      exact ContinuousLinearMap.opNorm_comp_le φ T)

end OMA.P_mo_423769_c2

/-! ### Main Theorem (`OMA.solution`) -/

private lemma part1_general :
    ∀ (p q : ℝ) (hp : 1 < p) (hq : 1 < q), 1 / p + 1 / q = 1 →
      letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
      letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
      IsClosed (OMA.S_mo_423769_c2.Hp p hp.le : Set (MeasureTheory.Lp ℂ (ENNReal.ofReal p) OMA.S_mo_423769_c2.circleMeasure)) ∧
      ∃ (C_p : OMA.S_mo_423769_c2.Hp p hp.le →L[ℂ] OMA.S_mo_423769_c2.Hp p hp.le)
        (A_p : OMA.S_mo_423769_c2.Hp p hp.le →L[ℂ] OMA.S_mo_423769_c2.Hp p hp.le)
        (A_q : OMA.S_mo_423769_c2.Hp q hq.le →L[ℂ] OMA.S_mo_423769_c2.Hp q hq.le)
        (U : OMA.S_mo_423769_c2.Hp q hq.le ≃L[ℂ] StrongDual ℂ (OMA.S_mo_423769_c2.Hp p hp.le)),
        (∀ (f : OMA.S_mo_423769_c2.Hp p hp.le) (n : ℕ),
          OMA.S_mo_423769_c2.fHat (C_p f).val n = (1 / ((n : ℂ) + 1)) * ∑ k ∈ Finset.range (n + 1), OMA.S_mo_423769_c2.fHat f.val k) ∧
        (∀ (f : OMA.S_mo_423769_c2.Hp p hp.le) (n : ℕ),
          Filter.Tendsto
            (fun N : ℕ => ∑ k ∈ Finset.range N, OMA.S_mo_423769_c2.fHat f.val ((n + k : ℕ) : ℤ) / (((n + k : ℕ) : ℂ) + 1))
            Filter.atTop (nhds (OMA.S_mo_423769_c2.fHat (A_p f).val n))) ∧
        (∀ (g : OMA.S_mo_423769_c2.Hp q hq.le) (n : ℕ),
          Filter.Tendsto
            (fun N : ℕ => ∑ k ∈ Finset.range N, OMA.S_mo_423769_c2.fHat g.val ((n + k : ℕ) : ℤ) / (((n + k : ℕ) : ℂ) + 1))
            Filter.atTop (nhds (OMA.S_mo_423769_c2.fHat (A_q g).val n))) ∧
        (∀ (f : OMA.S_mo_423769_c2.Hp p hp.le) (g : OMA.S_mo_423769_c2.Hp q hq.le),
          U g f = ∫ t, (f.val : AddCircle (1 : ℝ) → ℂ) t *
            (g.val : AddCircle (1 : ℝ) → ℂ) (-t) ∂OMA.S_mo_423769_c2.circleMeasure) ∧
        (∀ (n : ℕ) (e_n : OMA.S_mo_423769_c2.Hp q hq.le),
          (e_n.val : AddCircle (1 : ℝ) → ℂ) =ᵐ[OMA.S_mo_423769_c2.circleMeasure] fourier (n : ℤ) →
          ∀ f : OMA.S_mo_423769_c2.Hp p hp.le, U e_n f = OMA.S_mo_423769_c2.fHat f.val n) ∧
        (∀ g : OMA.S_mo_423769_c2.Hp q hq.le, A_q g = U.symm ((U g).comp C_p)) ∧
        (∀ (f : OMA.S_mo_423769_c2.Hp p hp.le) (z : ℂ), ‖z‖ < 1 →
          Summable (fun n : ℕ => OMA.S_mo_423769_c2.fHat f.val n * z ^ n)) := by
    open OMA.S_mo_423769_c2 OMA.P_mo_423769_c2 in
    intro p q hp hq hpq
    letI : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
    letI : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq.le
    let pE := ENNReal.ofReal p
    let qE := ENNReal.ofReal q
    obtain ⟨U, hU_int, hU_en⟩ := cauchyEquivHp_exists hp hq hpq
    obtain ⟨Urev, hUrev_int, hUrev_en⟩ := cauchyEquivHp_exists hq hp (by linarith)
    obtain ⟨A_p, hA_p_basis⟩ := adjointCesaro_exists hp
    obtain ⟨A_q, hA_q_basis⟩ := adjointCesaro_exists hq
    -- Define C_p as Urev⁻¹ ∘ A_q^* ∘ Urev, and C_q as U⁻¹ ∘ A_p^* ∘ U
    let C_p : Hp p hp.le →L[ℂ] Hp p hp.le :=
      Urev.symm.toContinuousLinearMap.comp ((precompCLM A_q).comp Urev.toContinuousLinearMap)
    let C_q : Hp q hq.le →L[ℂ] Hp q hq.le :=
      U.symm.toContinuousLinearMap.comp ((precompCLM A_p).comp U.toContinuousLinearMap)
    have hUrev_C : ∀ (f : Hp p hp.le) (g : Hp q hq.le), Urev (C_p f) g = Urev f (A_q g) := fun f g => by
      change Urev (Urev.symm ((Urev f).comp A_q)) g = Urev f (A_q g)
      rw [Urev.apply_symm_apply]; rfl
    have hU_C : ∀ (g : Hp q hq.le) (f : Hp p hp.le), U (C_q g) f = U g (A_p f) := fun g f => by
      change U (U.symm ((U g).comp A_p)) f = U g (A_p f)
      rw [U.apply_symm_apply]; rfl
    have hU_symm_eq : ∀ (f : Hp p hp.le) (g : Hp q hq.le), U g f = Urev f g := fun f g => by
      rw [hU_int f g, hUrev_int g f]
      exact cauchy_pairing_symm f.val g.val
    have hC_p_hat : ∀ (f : Hp p hp.le) (n : ℕ),
        fHat (C_p f).val (n : ℤ) = (1 / ((n : ℂ) + 1)) * ∑ k ∈ Finset.range (n + 1), fHat f.val (k : ℤ) :=
      fun f n => by
        let en : Hp q hq.le := ⟨fourierLp (T := (1 : ℝ)) qE (n : ℤ), mem_Hp_fourierLp hq.le n⟩
        rw [← hU_en n en (coeFn_fourierLp (T := (1 : ℝ)) qE _) (C_p f), hU_symm_eq, hUrev_C,
          ← hU_symm_eq, hU_int f (A_q en), hA_q_basis n]
        have hae : ((1 / ((n : ℂ) + 1)) • ∑ k ∈ Finset.range (n + 1), fourierLp (T := (1 : ℝ)) qE (k : ℤ) :
            Lp ℂ qE circleMeasure) =ᵐ[circleMeasure]
            fun t => (1 / ((n : ℂ) + 1)) * ∑ k ∈ Finset.range (n + 1), fourier (k : ℤ) t := by
          have hsum : ∀ S : Finset ℕ,
              ((∑ k ∈ S, fourierLp (T := (1 : ℝ)) qE (k : ℤ) : Lp ℂ qE circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
                fun t => ∑ k ∈ S, fourier (k : ℤ) t := by
            intro S; induction S using Finset.induction with
            | empty => filter_upwards [Lp.coeFn_zero ℂ qE circleMeasure] with t _; simp
            | insert a S ha ih =>
              rw [Finset.sum_insert ha]
              filter_upwards [Lp.coeFn_add (fourierLp (T := (1 : ℝ)) qE (a : ℤ)) _, coeFn_fourierLp (T := (1 : ℝ)) qE (a : ℤ), ih] with t ha' hf' hS'
              rw [ha', Pi.add_apply, hf', hS', Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_smul (1 / ((n : ℂ) + 1)) (∑ k ∈ Finset.range (n + 1), fourierLp (T := (1 : ℝ)) qE (k : ℤ)), hsum (Finset.range (n + 1))] with t hs hS
          rw [hs, Pi.smul_apply, smul_eq_mul, hS]
        have hneg := measurePreserving_neg_circle.quasiMeasurePreserving.ae_eq_comp hae
        rw [integral_congr_ae (hneg.mono fun t ht => by
          dsimp only [Function.comp_apply] at ht
          rw [ht, mul_left_comm, Finset.mul_sum])]
        rw [integral_const_mul, integral_finset_sum _ fun k _ => by
          have hfn : (fun t => (f.val : AddCircle (1 : ℝ) → ℂ) t * fourier (k : ℤ) (-t)) =
              fun t => fourier (-(k : ℤ)) t * (f.val : AddCircle (1 : ℝ) → ℂ) t := by
            funext t; rw [fourier_neg_arg, mul_comm]
          rw [hfn]; exact integrable_fourier_mul hp.le f.val (k : ℤ)]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        exact integral_congr_ae (ae_of_all _ fun t => by dsimp only; rw [fourier_neg_arg, mul_comm])
    have hC_q_hat : ∀ (g : Hp q hq.le) (n : ℕ),
        fHat (C_q g).val (n : ℤ) = (1 / ((n : ℂ) + 1)) * ∑ k ∈ Finset.range (n + 1), fHat g.val (k : ℤ) :=
      fun g n => by
        let en : Hp p hp.le := ⟨fourierLp (T := (1 : ℝ)) pE (n : ℤ), mem_Hp_fourierLp hp.le n⟩
        rw [← hUrev_en n en (coeFn_fourierLp (T := (1 : ℝ)) pE _) (C_q g), ← hU_symm_eq, hU_C,
          hU_symm_eq, hUrev_int g (A_p en), hA_p_basis n]
        have hae : ((1 / ((n : ℂ) + 1)) • ∑ k ∈ Finset.range (n + 1), fourierLp (T := (1 : ℝ)) pE (k : ℤ) :
            Lp ℂ pE circleMeasure) =ᵐ[circleMeasure]
            fun t => (1 / ((n : ℂ) + 1)) * ∑ k ∈ Finset.range (n + 1), fourier (k : ℤ) t := by
          have hsum : ∀ S : Finset ℕ,
              ((∑ k ∈ S, fourierLp (T := (1 : ℝ)) pE (k : ℤ) : Lp ℂ pE circleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
                fun t => ∑ k ∈ S, fourier (k : ℤ) t := by
            intro S; induction S using Finset.induction with
            | empty => filter_upwards [Lp.coeFn_zero ℂ pE circleMeasure] with t _; simp
            | insert a S ha ih =>
              rw [Finset.sum_insert ha]
              filter_upwards [Lp.coeFn_add (fourierLp (T := (1 : ℝ)) pE (a : ℤ)) _, coeFn_fourierLp (T := (1 : ℝ)) pE (a : ℤ), ih] with t ha' hf' hS'
              rw [ha', Pi.add_apply, hf', hS', Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_smul (1 / ((n : ℂ) + 1)) (∑ k ∈ Finset.range (n + 1), fourierLp (T := (1 : ℝ)) pE (k : ℤ)), hsum (Finset.range (n + 1))] with t hs hS
          rw [hs, Pi.smul_apply, smul_eq_mul, hS]
        have hneg := measurePreserving_neg_circle.quasiMeasurePreserving.ae_eq_comp hae
        rw [integral_congr_ae (hneg.mono fun t ht => by
          dsimp only [Function.comp_apply] at ht
          rw [ht, mul_left_comm, Finset.mul_sum])]
        rw [integral_const_mul, integral_finset_sum _ fun k _ => by
          have hfn : (fun t => (g.val : AddCircle (1 : ℝ) → ℂ) t * fourier (k : ℤ) (-t)) =
              fun t => fourier (-(k : ℤ)) t * (g.val : AddCircle (1 : ℝ) → ℂ) t := by
            funext t; rw [fourier_neg_arg, mul_comm]
          rw [hfn]; exact integrable_fourier_mul hq.le g.val (k : ℤ)]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        exact integral_congr_ae (ae_of_all _ fun t => by dsimp only; rw [fourier_neg_arg, mul_comm])
    have hA_p_tend : ∀ (f : Hp p hp.le) (n : ℕ),
        Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, fHat f.val ((n + k : ℕ) : ℤ) / (((n + k : ℕ) : ℂ) + 1))
          Filter.atTop (nhds (fHat (A_p f).val (n : ℤ))) := fun f n => by
      let en : Hp q hq.le := ⟨fourierLp (T := (1 : ℝ)) qE (n : ℤ), mem_Hp_fourierLp hq.le n⟩
      have hlim : fHat (A_p f).val (n : ℤ) = U (C_q en) f := by
        rw [← hU_en n en (coeFn_fourierLp (T := (1 : ℝ)) qE _) (A_p f), hU_C]
      rw [hlim]
      have hps : Filter.Tendsto (fun N : ℕ => partialSumCLM q hq (n + N) (C_q en))
          Filter.atTop (nhds (C_q en)) :=
        (tendsto_partialSumCLM hq (C_q en)).comp ((tendsto_add_atTop_nat n).congr fun N => Nat.add_comm N n)
      have hcont : Filter.Tendsto (fun N : ℕ => U (partialSumCLM q hq (n + N) (C_q en)) f)
          Filter.atTop (nhds (U (C_q en) f)) :=
        ((ContinuousLinearMap.apply ℂ ℂ f).continuous.comp U.continuous).tendsto _ |>.comp hps
      refine hcont.congr fun N => ?_
      have hsum_eq : partialSumCLM q hq (n + N) (C_q en) =
          ∑ m ∈ Finset.range (n + N), fHat (C_q en).val (m : ℤ) • ⟨fourierLp (T := (1 : ℝ)) qE (m : ℤ), mem_Hp_fourierLp hq.le m⟩ := by
        apply Subtype.ext; rw [partialSumCLM_eq_sum hq (n + N) (C_q en)]
        change _ = (Hp q hq.le).subtype _; simp only [map_sum, map_smul]; rfl
      rw [hsum_eq, map_sum, ContinuousLinearMap.sum_apply]
      have hterm : ∀ m ∈ Finset.range (n + N),
          U (fHat (C_q en).val (m : ℤ) • ⟨fourierLp (T := (1 : ℝ)) qE (m : ℤ), mem_Hp_fourierLp hq.le m⟩) f =
            if n ≤ m then fHat f.val (m : ℤ) / ((m : ℂ) + 1) else 0 := fun m _ => by
        rw [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
          hU_en m ⟨fourierLp (T := (1 : ℝ)) qE (m : ℤ), mem_Hp_fourierLp hq.le m⟩ (coeFn_fourierLp (T := (1 : ℝ)) qE _) f, hC_q_hat en m]
        have hsum_en : ∑ k ∈ Finset.range (m + 1), fHat en.val (k : ℤ) = if n ≤ m then 1 else 0 := by
          simp_rw [show ∀ k : ℕ, fHat en.val (k : ℤ) = if k = n then 1 else 0 from fun k => by
            change fHat (fourierLp (T := (1 : ℝ)) qE (n : ℤ)) (k : ℤ) = _
            rw [fHat_fourierLp hq.le]; simp [Int.ofNat_inj]]
          rw [Finset.sum_ite_eq']
          simp [Finset.mem_range, Nat.lt_succ_iff]
        rw [hsum_en]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun k _ => n + k) (fun k hk => ?_) (fun a _ b _ h => by omega)
        (fun m hm => ?_) (fun k _ => rfl)
      · rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by have := Finset.mem_range.mp hk; omega, Nat.le_add_right _ _⟩
      · rw [Finset.mem_filter, Finset.mem_range] at hm
        exact ⟨m - n, Finset.mem_range.mpr (by omega), by omega⟩
    have hA_q_tend : ∀ (g : Hp q hq.le) (n : ℕ),
        Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, fHat g.val ((n + k : ℕ) : ℤ) / (((n + k : ℕ) : ℂ) + 1))
          Filter.atTop (nhds (fHat (A_q g).val (n : ℤ))) := fun g n => by
      let en : Hp p hp.le := ⟨fourierLp (T := (1 : ℝ)) pE (n : ℤ), mem_Hp_fourierLp hp.le n⟩
      have hlim : fHat (A_q g).val (n : ℤ) = Urev (C_p en) g := by
        rw [← hUrev_en n en (coeFn_fourierLp (T := (1 : ℝ)) pE _) (A_q g), hUrev_C]
      rw [hlim]
      have hps : Filter.Tendsto (fun N : ℕ => partialSumCLM p hp (n + N) (C_p en))
          Filter.atTop (nhds (C_p en)) :=
        (tendsto_partialSumCLM hp (C_p en)).comp ((tendsto_add_atTop_nat n).congr fun N => Nat.add_comm N n)
      have hcont : Filter.Tendsto (fun N : ℕ => Urev (partialSumCLM p hp (n + N) (C_p en)) g)
          Filter.atTop (nhds (Urev (C_p en) g)) :=
        ((ContinuousLinearMap.apply ℂ ℂ g).continuous.comp Urev.continuous).tendsto _ |>.comp hps
      refine hcont.congr fun N => ?_
      have hsum_eq : partialSumCLM p hp (n + N) (C_p en) =
          ∑ m ∈ Finset.range (n + N), fHat (C_p en).val (m : ℤ) • ⟨fourierLp (T := (1 : ℝ)) pE (m : ℤ), mem_Hp_fourierLp hp.le m⟩ := by
        apply Subtype.ext; rw [partialSumCLM_eq_sum hp (n + N) (C_p en)]
        change _ = (Hp p hp.le).subtype _; simp only [map_sum, map_smul]; rfl
      rw [hsum_eq, map_sum, ContinuousLinearMap.sum_apply]
      have hterm : ∀ m ∈ Finset.range (n + N),
          Urev (fHat (C_p en).val (m : ℤ) • ⟨fourierLp (T := (1 : ℝ)) pE (m : ℤ), mem_Hp_fourierLp hp.le m⟩) g =
            if n ≤ m then fHat g.val (m : ℤ) / ((m : ℂ) + 1) else 0 := fun m _ => by
        rw [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
          hUrev_en m ⟨fourierLp (T := (1 : ℝ)) pE (m : ℤ), mem_Hp_fourierLp hp.le m⟩ (coeFn_fourierLp (T := (1 : ℝ)) pE _) g, hC_p_hat en m]
        have hsum_en : ∑ k ∈ Finset.range (m + 1), fHat en.val (k : ℤ) = if n ≤ m then 1 else 0 := by
          simp_rw [show ∀ k : ℕ, fHat en.val (k : ℤ) = if k = n then 1 else 0 from fun k => by
            change fHat (fourierLp (T := (1 : ℝ)) pE (n : ℤ)) (k : ℤ) = _
            rw [fHat_fourierLp hp.le]; simp [Int.ofNat_inj]]
          rw [Finset.sum_ite_eq']
          simp [Finset.mem_range, Nat.lt_succ_iff]
        rw [hsum_en]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun k _ => n + k) (fun k hk => ?_) (fun a _ b _ h => by omega)
        (fun m hm => ?_) (fun k _ => rfl)
      · rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by have := Finset.mem_range.mp hk; omega, Nat.le_add_right _ _⟩
      · rw [Finset.mem_filter, Finset.mem_range] at hm
        exact ⟨m - n, Finset.mem_range.mpr (by omega), by omega⟩
    have hA_q_adj : ∀ g : Hp q hq.le, A_q g = U.symm ((U g).comp C_p) := fun g => by
      apply U.injective
      rw [U.apply_symm_apply]
      ext f
      change U (A_q g) f = U g (C_p f)
      rw [hU_symm_eq f (A_q g), ← hUrev_C f g, ← hU_symm_eq (C_p f) g]
    have hdisk : ∀ (f : Hp p hp.le) (z : ℂ), ‖z‖ < 1 →
        Summable (fun n : ℕ => fHat f.val (n : ℤ) * z ^ n) := fun f z hz => by
      refine Summable.of_norm_bounded (g := fun n : ℕ => ‖f.val‖ * ‖z‖ ^ n)
        ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖f.val‖) fun n => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (norm_fHat_le hp.le f.val (n : ℤ)) (pow_nonneg (norm_nonneg z) n)
    exact ⟨hp_isClosed hp.le, C_p, A_p, A_q, U, hC_p_hat, hA_p_tend, hA_q_tend, hU_int, hU_en, hA_q_adj, hdisk⟩

private lemma part2_hilbert :
    letI : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
    ∃ (C_2 A_2 : OMA.S_mo_423769_c2.Hp 2 (by norm_num) →L[ℂ] OMA.S_mo_423769_c2.Hp 2 (by norm_num)),
      (∀ (f : OMA.S_mo_423769_c2.Hp 2 (by norm_num)) (n : ℕ),
        OMA.S_mo_423769_c2.fHat (C_2 f).val n = (1 / ((n : ℂ) + 1)) * ∑ k ∈ Finset.range (n + 1), OMA.S_mo_423769_c2.fHat f.val k) ∧
      (∀ (g : OMA.S_mo_423769_c2.Hp 2 (by norm_num)) (n : ℕ),
        Filter.Tendsto
          (fun N : ℕ => ∑ k ∈ Finset.range N, OMA.S_mo_423769_c2.fHat g.val ((n + k : ℕ) : ℤ) / (((n + k : ℕ) : ℂ) + 1))
          Filter.atTop (nhds (OMA.S_mo_423769_c2.fHat (A_2 g).val n))) ∧
      (∀ f g : OMA.S_mo_423769_c2.Hp 2 (by norm_num),
        ∫ t, conj ((g.val : AddCircle (1 : ℝ) → ℂ) t) *
          ((C_2 f).val : AddCircle (1 : ℝ) → ℂ) t ∂OMA.S_mo_423769_c2.circleMeasure =
        ∫ t, conj (((A_2 g).val : AddCircle (1 : ℝ) → ℂ) t) *
          (f.val : AddCircle (1 : ℝ) → ℂ) t ∂OMA.S_mo_423769_c2.circleMeasure) := by
    open OMA.S_mo_423769_c2 OMA.P_mo_423769_c2 in
    letI : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
    have hp2 : (1 : ℝ) < 2 := by norm_num
    have hpq2 : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
    obtain ⟨U, hU_int, hU_en⟩ := cauchyEquivHp_exists hp2 hp2 hpq2
    obtain ⟨A_2, hA_2_basis⟩ := adjointCesaro_exists hp2
    let C_2 : Hp 2 (by norm_num) →L[ℂ] Hp 2 (by norm_num) :=
      U.symm.toContinuousLinearMap.comp ((precompCLM A_2).comp U.toContinuousLinearMap)
    have hU_C2 : ∀ f g : Hp 2 (by norm_num), U (C_2 f) g = U f (A_2 g) := fun f g => by
      change U (U.symm ((U f).comp A_2)) g = U f (A_2 g)
      rw [U.apply_symm_apply]; rfl
    have hU_symm2 : ∀ f g : Hp 2 (by norm_num), U g f = U f g := fun f g => by
      rw [hU_int f g, hU_int g f]; exact cauchy_pairing_symm f.val g.val
    have hC2_hat : ∀ (f : Hp 2 (by norm_num)) (n : ℕ),
        fHat (C_2 f).val (n : ℤ) = (1 / ((n : ℂ) + 1)) * ∑ k ∈ Finset.range (n + 1), fHat f.val (k : ℤ) :=
      fun f n => by
        let en : Hp 2 (by norm_num) := ⟨fourierLp (T := (1 : ℝ)) (ENNReal.ofReal 2) (n : ℤ), mem_Hp_fourierLp (by norm_num) n⟩
        rw [← hU_en n en (coeFn_fourierLp _ _) (C_2 f), hU_symm2, hU_C2, hU_symm2,
          hU_int f (A_2 en), hA_2_basis n]
        have hae : ((1 / ((n : ℂ) + 1)) • ∑ k ∈ Finset.range (n + 1), fourierLp (T := (1 : ℝ)) (ENNReal.ofReal 2) (k : ℤ) :
            Lp ℂ (ENNReal.ofReal 2) circleMeasure) =ᵐ[circleMeasure]
            fun t => (1 / ((n : ℂ) + 1)) * ∑ k ∈ Finset.range (n + 1), fourier (k : ℤ) t := by
          have hsum : ∀ S : Finset ℕ,
              ((∑ k ∈ S, fourierLp (T := (1 : ℝ)) (ENNReal.ofReal 2) (k : ℤ) : Lp ℂ (ENNReal.ofReal 2) circleMeasure) :
                AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] fun t => ∑ k ∈ S, fourier (k : ℤ) t := by
            intro S; induction S using Finset.induction with
            | empty => filter_upwards [Lp.coeFn_zero ℂ (ENNReal.ofReal 2) circleMeasure] with t _; simp
            | insert a S ha ih =>
              rw [Finset.sum_insert ha]
              filter_upwards [Lp.coeFn_add (fourierLp (T := (1 : ℝ)) (ENNReal.ofReal 2) (a : ℤ)) _,
                coeFn_fourierLp (T := (1 : ℝ)) (ENNReal.ofReal 2) (a : ℤ), ih] with t ha' hf' hS'
              rw [ha', Pi.add_apply, hf', hS', Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_smul (1 / ((n : ℂ) + 1)) (∑ k ∈ Finset.range (n + 1), fourierLp (T := (1 : ℝ)) (ENNReal.ofReal 2) (k : ℤ)), hsum (Finset.range (n + 1))] with t hs hS
          rw [hs, Pi.smul_apply, smul_eq_mul, hS]
        have hneg := measurePreserving_neg_circle.quasiMeasurePreserving.ae_eq_comp hae
        rw [integral_congr_ae (hneg.mono fun t ht => by
          dsimp only [Function.comp_apply] at ht
          rw [ht, mul_left_comm, Finset.mul_sum])]
        rw [integral_const_mul, integral_finset_sum _ fun k _ => by
          have hfn : (fun t => (f.val : AddCircle (1 : ℝ) → ℂ) t * fourier (k : ℤ) (-t)) =
              fun t => fourier (-(k : ℤ)) t * (f.val : AddCircle (1 : ℝ) → ℂ) t := by
            funext t; rw [fourier_neg_arg, mul_comm]
          rw [hfn]; exact integrable_fourier_mul (by norm_num) f.val (k : ℤ)]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        exact integral_congr_ae (ae_of_all _ fun t => by dsimp only; rw [fourier_neg_arg, mul_comm])
    have hA2_tend : ∀ (g : Hp 2 (by norm_num)) (n : ℕ),
        Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, fHat g.val ((n + k : ℕ) : ℤ) / (((n + k : ℕ) : ℂ) + 1))
          Filter.atTop (nhds (fHat (A_2 g).val (n : ℤ))) := fun g n => by
      let en : Hp 2 (by norm_num) := ⟨fourierLp (T := (1 : ℝ)) (ENNReal.ofReal 2) (n : ℤ), mem_Hp_fourierLp (by norm_num) n⟩
      have hlim : fHat (A_2 g).val (n : ℤ) = U (C_2 en) g := by
        rw [← hU_en n en (coeFn_fourierLp _ _) (A_2 g), hU_C2]
      rw [hlim]
      have hps : Filter.Tendsto (fun N : ℕ => partialSumCLM 2 hp2 (n + N) (C_2 en))
          Filter.atTop (nhds (C_2 en)) :=
        (tendsto_partialSumCLM hp2 (C_2 en)).comp ((tendsto_add_atTop_nat n).congr fun N => Nat.add_comm N n)
      have hcont : Filter.Tendsto (fun N : ℕ => U (partialSumCLM 2 hp2 (n + N) (C_2 en)) g)
          Filter.atTop (nhds (U (C_2 en) g)) :=
        ((ContinuousLinearMap.apply ℂ ℂ g).continuous.comp U.continuous).tendsto _ |>.comp hps
      refine hcont.congr fun N => ?_
      have hsum_eq : partialSumCLM 2 hp2 (n + N) (C_2 en) =
          ∑ m ∈ Finset.range (n + N), fHat (C_2 en).val (m : ℤ) • ⟨fourierLp (T := (1 : ℝ)) (ENNReal.ofReal 2) (m : ℤ), mem_Hp_fourierLp (by norm_num) m⟩ := by
        apply Subtype.ext; rw [partialSumCLM_eq_sum hp2 (n + N) (C_2 en)]
        change _ = (Hp 2 (by norm_num)).subtype _; simp only [map_sum, map_smul]; rfl
      rw [hsum_eq, map_sum, ContinuousLinearMap.sum_apply]
      have hterm : ∀ m ∈ Finset.range (n + N),
          U (fHat (C_2 en).val (m : ℤ) • ⟨fourierLp (T := (1 : ℝ)) (ENNReal.ofReal 2) (m : ℤ), mem_Hp_fourierLp (by norm_num) m⟩) g =
            if n ≤ m then fHat g.val (m : ℤ) / ((m : ℂ) + 1) else 0 := fun m _ => by
        rw [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
          hU_en m ⟨fourierLp (T := (1 : ℝ)) (ENNReal.ofReal 2) (m : ℤ), mem_Hp_fourierLp (by norm_num) m⟩ (coeFn_fourierLp _ _) g, hC2_hat en m]
        have hsum_en : ∑ k ∈ Finset.range (m + 1), fHat en.val (k : ℤ) = if n ≤ m then 1 else 0 := by
          simp_rw [show ∀ k : ℕ, fHat en.val (k : ℤ) = if k = n then 1 else 0 from fun k => by
            change fHat (fourierLp (T := (1 : ℝ)) (ENNReal.ofReal 2) (n : ℤ)) (k : ℤ) = _
            rw [fHat_fourierLp (by norm_num)]; simp [Int.ofNat_inj]]
          rw [Finset.sum_ite_eq']
          simp [Finset.mem_range, Nat.lt_succ_iff]
        rw [hsum_en]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun k _ => n + k) (fun k hk => ?_) (fun a _ b _ h => by omega)
        (fun m hm => ?_) (fun k _ => rfl)
      · rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by have := Finset.mem_range.mp hk; omega, Nat.le_add_right _ _⟩
      · rw [Finset.mem_filter, Finset.mem_range] at hm
        exact ⟨m - n, Finset.mem_range.mpr (by omega), by omega⟩
    -- Conjugate-reflection involution J : H^2 → H^2, (J g)(t) = conj(g(-t))
    have hJ_mem : ∀ g : Hp 2 (by norm_num),
        MemLp (fun t => conj ((g.val : AddCircle (1 : ℝ) → ℂ) (-t))) (ENNReal.ofReal 2) circleMeasure := fun g =>
      (memLp_comp_neg (Lp.memLp g.val)).mono
        (Complex.continuous_conj.comp_aestronglyMeasurable
          (memLp_comp_neg (Lp.memLp g.val)).aestronglyMeasurable)
        (ae_of_all _ fun t => by simp)
    have hJ_fHat : ∀ (g : Hp 2 (by norm_num)) (n : ℤ),
        fHat ((hJ_mem g).toLp _) n = conj (fHat g.val n) := fun g n => by
      rw [fHat_congr_ae (MemLp.coeFn_toLp (hJ_mem g)) n, fHat, ← integral_conj]
      have h := measurePreserving_neg_circle.integral_comp (MeasurableEquiv.neg _).measurableEmbedding
        (fun t : AddCircle (1 : ℝ) => fourier (-n) t * conj ((g.val : AddCircle (1 : ℝ) → ℂ) (-t)))
      simp only [neg_neg] at h
      rw [← h]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only; rw [map_mul, fourier_neg_arg, neg_neg, ← fourier_neg, neg_neg]
    let J : Hp 2 (by norm_num) → Hp 2 (by norm_num) := fun g =>
      ⟨(hJ_mem g).toLp _, fun n hn => by rw [hJ_fHat g n, g.property n hn, map_zero]⟩
    have hJ_A2 : ∀ g : Hp 2 (by norm_num), J (A_2 g) = A_2 (J g) := fun g =>
      Subtype.ext <| lp_eq_of_fHat_eq hp2 fun n => by
        by_cases hn : n < 0
        · rw [(J (A_2 g)).property n hn, (A_2 (J g)).property n hn]
        · have hn_eq : n = (n.toNat : ℤ) := by omega
          rw [hn_eq, hJ_fHat (A_2 g) (n.toNat : ℤ)]
          have ht1 := (Complex.continuous_conj.tendsto _).comp (hA2_tend g n.toNat)
          have ht2 := hA2_tend (J g) n.toNat
          have heq_f : (fun N : ℕ => conj (∑ k ∈ Finset.range N, fHat g.val ((n.toNat + k : ℕ) : ℤ) / (((n.toNat + k : ℕ) : ℂ) + 1))) =
              fun N : ℕ => ∑ k ∈ Finset.range N, fHat (J g).val ((n.toNat + k : ℕ) : ℤ) / (((n.toNat + k : ℕ) : ℂ) + 1) := by
            funext N; rw [map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_div₀, map_add, map_natCast, map_one, ← hJ_fHat g ((n.toNat + k : ℕ) : ℤ)]
          have ht1' : Filter.Tendsto (fun N : ℕ => conj (∑ k ∈ Finset.range N, fHat g.val ((n.toNat + k : ℕ) : ℤ) / (((n.toNat + k : ℕ) : ℂ) + 1)))
              Filter.atTop (nhds (conj (fHat (A_2 g).val (n.toNat : ℤ)))) := ht1
          rw [heq_f] at ht1'
          exact tendsto_nhds_unique ht1' ht2
    have hU_J : ∀ f g : Hp 2 (by norm_num),
        U (J g) f = ∫ t, conj ((g.val : AddCircle (1 : ℝ) → ℂ) t) * (f.val : AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure :=
      fun f g => by
        rw [hU_int f (J g)]
        have hneg := measurePreserving_neg_circle.quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp (hJ_mem g))
        refine integral_congr_ae (hneg.mono fun t ht => ?_)
        dsimp only [Function.comp_apply, J] at ht ⊢
        simp only [neg_neg] at ht
        rw [ht, mul_comm]
    refine ⟨C_2, A_2, hC2_hat, hA2_tend, fun f g => ?_⟩
    calc ∫ t, conj ((g.val : AddCircle (1 : ℝ) → ℂ) t) * ((C_2 f).val : AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure
        = U (J g) (C_2 f) := (hU_J (C_2 f) g).symm
      _ = U (C_2 f) (J g) := hU_symm2 (C_2 f) (J g)
      _ = U f (A_2 (J g)) := hU_C2 f (J g)
      _ = U (A_2 (J g)) f := hU_symm2 (A_2 (J g)) f
      _ = U (J (A_2 g)) f := by rw [← hJ_A2 g]
      _ = ∫ t, conj (((A_2 g).val : AddCircle (1 : ℝ) → ℂ) t) * (f.val : AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure :=
          hU_J f (A_2 g)

theorem OMA.solution : type_of% @OMA.S_mo_423769_c2.main := by
  refine ⟨part1_general, part2_hilbert, ?_⟩
  · -- Part 3: Parent finite truncated matrix transpose identity
    intro n b c
    calc (∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n, if j ≤ i then b j / (i + 1 : ℂ) else 0) * c i)
        = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (if j ≤ i then b j / (i + 1 : ℂ) else 0) * c i := by
            simp_rw [Finset.sum_mul]
      _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, (if j ≤ i then b j / (i + 1 : ℂ) else 0) * c i :=
            Finset.sum_comm
      _ = ∑ j ∈ Finset.range n, b j * ∑ i ∈ Finset.range n, if j ≤ i then c i / (i + 1 : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> ring
