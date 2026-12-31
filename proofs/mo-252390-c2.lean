import OMAStatements.S_mo_252390_c2

namespace OMA.P_mo_252390_c2

open MeasureTheory ProbabilityTheory InformationTheory Set OMA.S_mo_252390_c2
open scoped ENNReal

lemma tvDist_bddAbove {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove (range fun s : {s : Set α // MeasurableSet s} => |(μ s.1).toReal - (ν s.1).toReal|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨s, rfl⟩
  have hμ0 : 0 ≤ (μ s.1).toReal := ENNReal.toReal_nonneg
  have hν0 : 0 ≤ (ν s.1).toReal := ENNReal.toReal_nonneg
  have hμ1 : (μ s.1).toReal ≤ 1 := by
    have := measure_mono (μ := μ) (Set.subset_univ s.1)
    rw [measure_univ] at this
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have hν1 : (ν s.1).toReal ≤ 1 := by
    have := measure_mono (μ := ν) (Set.subset_univ s.1)
    rw [measure_univ] at this
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  rw [abs_le]
  constructor <;> linarith

lemma tvDist_nonneg {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : 0 ≤ tvDist μ ν := by
  unfold tvDist
  exact le_trans (abs_nonneg _)
    (le_ciSup (tvDist_bddAbove μ ν) ⟨∅, MeasurableSet.empty⟩)

lemma abs_sub_le_tvDist {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) :
    |(μ s).toReal - (ν s).toReal| ≤ tvDist μ ν :=
  le_ciSup (tvDist_bddAbove μ ν) ⟨s, hs⟩

lemma tvDist_le_iff {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ} :
    tvDist μ ν ≤ c ↔ ∀ s : Set α, MeasurableSet s → |(μ s).toReal - (ν s).toReal| ≤ c := by
  constructor
  · intro h s hs; exact le_trans (abs_sub_le_tvDist μ ν hs) h
  · intro h
    unfold tvDist
    exact ciSup_le fun s => h s.1 s.2

lemma tvDist_self {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : tvDist μ μ = 0 := by
  apply le_antisymm _ (tvDist_nonneg μ μ)
  rw [tvDist_le_iff]
  intro s _
  simp

lemma tvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {k : α → β} (hk : Measurable k) :
    tvDist (μ.map k) (ν.map k) ≤ tvDist μ ν := by
  have : IsProbabilityMeasure (μ.map k) := Measure.isProbabilityMeasure_map hk.aemeasurable
  have : IsProbabilityMeasure (ν.map k) := Measure.isProbabilityMeasure_map hk.aemeasurable
  rw [tvDist_le_iff]
  intro s hs
  rw [Measure.map_apply hk hs, Measure.map_apply hk hs]
  exact abs_sub_le_tvDist μ ν (hk hs)

lemma tvDist_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) (ρ : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    tvDist (μ.prod ρ) (ν.prod ρ) ≤ tvDist μ ν := by
  rw [tvDist_le_iff]
  intro S hS
  have hslice : ∀ b, MeasurableSet ((fun a => (a, b)) ⁻¹' S) :=
    fun b => (measurable_id.prodMk measurable_const) hS
  have hmμ : Measurable (fun b => μ ((fun a => (a, b)) ⁻¹' S)) :=
    measurable_measure_prodMk_right hS
  have hmν : Measurable (fun b => ν ((fun a => (a, b)) ⁻¹' S)) :=
    measurable_measure_prodMk_right hS
  have hintμ : Integrable (fun b => (μ ((fun a => (a, b)) ⁻¹' S)).toReal) ρ :=
    integrable_toReal_of_lintegral_ne_top hmμ.aemeasurable
      (by
        have : ∫⁻ b, μ ((fun a => (a, b)) ⁻¹' S) ∂ρ ≤ ∫⁻ _b, (1 : ℝ≥0∞) ∂ρ :=
          lintegral_mono fun b => by
            simpa [measure_univ] using measure_mono (μ := μ) (Set.subset_univ _)
        exact ne_top_of_le_ne_top (by simp) this)
  have hintν : Integrable (fun b => (ν ((fun a => (a, b)) ⁻¹' S)).toReal) ρ :=
    integrable_toReal_of_lintegral_ne_top hmν.aemeasurable
      (by
        have : ∫⁻ b, ν ((fun a => (a, b)) ⁻¹' S) ∂ρ ≤ ∫⁻ _b, (1 : ℝ≥0∞) ∂ρ :=
          lintegral_mono fun b => by
            simpa [measure_univ] using measure_mono (μ := ν) (Set.subset_univ _)
        exact ne_top_of_le_ne_top (by simp) this)
  have hμeq : ((μ.prod ρ) S).toReal = ∫ b, (μ ((fun a => (a, b)) ⁻¹' S)).toReal ∂ρ := by
    rw [Measure.prod_apply_symm hS, integral_toReal hmμ.aemeasurable
      (ae_of_all _ fun b => measure_lt_top μ _)]
  have hνeq : ((ν.prod ρ) S).toReal = ∫ b, (ν ((fun a => (a, b)) ⁻¹' S)).toReal ∂ρ := by
    rw [Measure.prod_apply_symm hS, integral_toReal hmν.aemeasurable
      (ae_of_all _ fun b => measure_lt_top ν _)]
  rw [hμeq, hνeq, ← integral_sub hintμ hintν]
  calc |∫ b, ((μ ((fun a => (a, b)) ⁻¹' S)).toReal - (ν ((fun a => (a, b)) ⁻¹' S)).toReal) ∂ρ|
      ≤ ∫ b, |(μ ((fun a => (a, b)) ⁻¹' S)).toReal - (ν ((fun a => (a, b)) ⁻¹' S)).toReal| ∂ρ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _b, tvDist μ ν ∂ρ :=
        integral_mono (hintμ.sub hintν).abs (integrable_const _) fun b =>
          abs_sub_le_tvDist μ ν (hslice b)
    _ = tvDist μ ν := by simp

lemma fDiv_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {k : α → β} (hk : Measurable k)
    {f : ℝ → ℝ} (hf : StronglyMeasurable f) (hf_cvx : ConvexOn ℝ (Ici 0) f)
    (hf_cont : ContinuousWithinAt f (Ici 0) 0)
    (hac : μ ≪ ν) (hint : Integrable (fun x => f (μ.rnDeriv ν x).toReal) ν) :
    fDiv f (μ.map k) (ν.map k) ≤ fDiv f μ ν := by
  unfold fDiv
  have hint_map : Integrable (fun y => f ((μ.map k).rnDeriv (ν.map k) y).toReal) (ν.map k) :=
    hf_cvx.integrable_comp_rnDeriv_map hac hk hf hf_cont hint
  rw [integral_map hk.aemeasurable hint_map.aestronglyMeasurable]
  conv_rhs => rw [← integral_condExp hk.comap_le (f := fun x => f (μ.rnDeriv ν x).toReal)]
  refine integral_mono_ae ?_ integrable_condExp ?_
  · exact hint_map.comp_measurable hk
  · exact hf_cvx.comp_rnDeriv_map_le hac hk hf hf_cont hint

lemma fDiv_prod_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) (ρ : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {f : ℝ → ℝ} (hint : Integrable (fun x => f (μ.rnDeriv ν x).toReal) ν) :
    fDiv f (μ.prod ρ) (ν.prod ρ) = fDiv f μ ν := by
  unfold fDiv
  have h1 : μ.prod ρ = μ ⊗ₘ Kernel.const α ρ := (Measure.compProd_const).symm
  have h2 : ν.prod ρ = ν ⊗ₘ Kernel.const α ρ := (Measure.compProd_const).symm
  rw [h1, h2]
  have hrn : ((μ ⊗ₘ Kernel.const α ρ).rnDeriv (ν ⊗ₘ Kernel.const α ρ)) =ᵐ[ν ⊗ₘ Kernel.const α ρ]
      fun p => μ.rnDeriv ν p.1 :=
    rnDeriv_measure_compProd_left μ ν (Kernel.const α ρ)
  have hcongr : ∫ p, f (((μ ⊗ₘ Kernel.const α ρ).rnDeriv (ν ⊗ₘ Kernel.const α ρ)) p).toReal
        ∂(ν ⊗ₘ Kernel.const α ρ) =
      ∫ p, f (μ.rnDeriv ν p.1).toReal ∂(ν ⊗ₘ Kernel.const α ρ) := by
    refine integral_congr_ae ?_
    filter_upwards [hrn] with p hp using by rw [hp]
  rw [hcongr]
  have hint_cp : Integrable (fun p : α × β => f (μ.rnDeriv ν p.1).toReal)
      (ν ⊗ₘ Kernel.const α ρ) := by
    rw [← h2]; exact hint.comp_fst ρ
  rw [Measure.integral_compProd hint_cp]
  simp

lemma fDiv_prod_map_le {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ ν : Measure α) (ρ : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {k : α × β → γ} (hk : Measurable k)
    {f : ℝ → ℝ} (hf : StronglyMeasurable f) (hf_cvx : ConvexOn ℝ (Ici 0) f)
    (hf_cont : ContinuousWithinAt f (Ici 0) 0)
    (hac : μ ≪ ν) (hint : Integrable (fun x => f (μ.rnDeriv ν x).toReal) ν) :
    fDiv f ((μ.prod ρ).map k) ((ν.prod ρ).map k) ≤ fDiv f μ ν := by
  have h1 : μ.prod ρ = μ ⊗ₘ Kernel.const α ρ := (Measure.compProd_const).symm
  have h2 : ν.prod ρ = ν ⊗ₘ Kernel.const α ρ := (Measure.compProd_const).symm
  have hac_prod : μ.prod ρ ≪ ν.prod ρ := by
    rw [h1, h2, Measure.absolutelyContinuous_compProd_left_iff]
    exact hac
  have hrn : ((μ ⊗ₘ Kernel.const α ρ).rnDeriv (ν ⊗ₘ Kernel.const α ρ)) =ᵐ[ν ⊗ₘ Kernel.const α ρ]
      fun p => μ.rnDeriv ν p.1 :=
    rnDeriv_measure_compProd_left μ ν (Kernel.const α ρ)
  have hint_fst : Integrable (fun p : α × β => f (μ.rnDeriv ν p.1).toReal) (ν.prod ρ) :=
    hint.comp_fst ρ
  have hint_prod : Integrable (fun p => f (((μ.prod ρ).rnDeriv (ν.prod ρ)) p).toReal) (ν.prod ρ) := by
    refine hint_fst.congr ?_
    rw [h1, h2]
    filter_upwards [hrn] with p hp using by rw [hp]
  calc fDiv f ((μ.prod ρ).map k) ((ν.prod ρ).map k)
      ≤ fDiv f (μ.prod ρ) (ν.prod ρ) :=
        fDiv_map_le (μ.prod ρ) (ν.prod ρ) hk hf hf_cvx hf_cont hac_prod hint_prod
    _ = fDiv f μ ν := fDiv_prod_eq μ ν ρ hint

lemma klDiv_prod_map_le {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ ν : Measure α) (ρ : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {k : α × β → γ} (hk : Measurable k) :
    klDiv ((μ.prod ρ).map k) ((ν.prod ρ).map k) ≤ klDiv μ ν := by
  calc klDiv ((μ.prod ρ).map k) ((ν.prod ρ).map k)
      ≤ klDiv (μ.prod ρ) (ν.prod ρ) := klDiv_map_le (μ.prod ρ) (ν.prod ρ) hk
    _ = klDiv (μ ⊗ₘ Kernel.const α ρ) (ν ⊗ₘ Kernel.const α ρ) := by
        rw [Measure.compProd_const, Measure.compProd_const]
    _ = klDiv μ ν := klDiv_compProd_left μ ν (Kernel.const α ρ)

lemma factor_map_eq {n m : ℕ} (i : Fin n) (z : Fin m → ℝ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Ω → ℝ) (Y : Ω → ℝ)
    (hX : ∀ j, Measurable (X j)) (hY : Measurable Y)
    (hindX : iIndepFun X P)
    (hindY : IndepFun Y (fun ω (j : {j : Fin n // j ≠ i}) => X j.1 ω) P)
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (hg : Measurable (fun x => g x z)) :
    let rest : Ω → ({j : Fin n // j ≠ i} → ℝ) := fun ω j => X j.1 ω
    let k : ℝ × ({j : Fin n // j ≠ i} → ℝ) → ℝ :=
      fun p => g (fun j => if h : j = i then p.1 else p.2 ⟨j, h⟩) z
    Measurable k ∧
      P.map (fun ω => g (fun j => X j ω) z) = ((P.map (X i)).prod (P.map rest)).map k ∧
      P.map (fun ω => g (replaceCoord X i Y ω) z) = ((P.map Y).prod (P.map rest)).map k := by
  intro rest k
  have hrest : Measurable rest := measurable_pi_lambda _ fun j => hX j.1
  have hcomb : Measurable (fun p : ℝ × ({j : Fin n // j ≠ i} → ℝ) =>
      fun j : Fin n => if h : j = i then p.1 else p.2 ⟨j, h⟩) := by
    refine measurable_pi_lambda _ fun j => ?_
    by_cases h : j = i
    · simpa [h] using measurable_fst
    · simp only [dif_neg h]; exact (measurable_pi_apply (⟨j, h⟩ : {j : Fin n // j ≠ i})).comp measurable_snd
  have hk : Measurable k := hg.comp hcomb
  have hindXi : IndepFun (X i) rest P := by
    have hfin := hindX.indepFun_finset ({i} : Finset (Fin n)) (Finset.univ.erase i) (by simp)
      (by intro j; exact hX j)
    let fL : ({j : Fin n // j ∈ ({i} : Finset (Fin n))} → ℝ) → ℝ :=
      fun u => u ⟨i, Finset.mem_singleton_self i⟩
    let fR : ({j : Fin n // j ∈ Finset.univ.erase i} → ℝ) → ({j : Fin n // j ≠ i} → ℝ) :=
      fun u j => u ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
    have hfL : Measurable fL := measurable_pi_apply _
    have hfR : Measurable fR := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    exact hfin.comp hfL hfR
  have hmapX : P.map (fun ω => (X i ω, rest ω)) = (P.map (X i)).prod (P.map rest) :=
    (indepFun_iff_map_prod_eq_prod_map_map (hX i).aemeasurable hrest.aemeasurable).mp hindXi
  have hmapY : P.map (fun ω => (Y ω, rest ω)) = (P.map Y).prod (P.map rest) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hrest.aemeasurable).mp hindY
  refine ⟨hk, ?_, ?_⟩
  · have hcomp : (fun ω => g (fun j => X j ω) z) = k ∘ (fun ω => (X i ω, rest ω)) := by
      funext ω
      dsimp only [k, rest, Function.comp_apply]
      congr 1; funext j
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [hcomp, ← Measure.map_map hk ((hX i).prodMk hrest), hmapX]
  · have hcomp : (fun ω => g (replaceCoord X i Y ω) z) = k ∘ (fun ω => (Y ω, rest ω)) := by
      funext ω
      dsimp only [k, rest, replaceCoord, Function.comp_apply]
      congr 1
    rw [hcomp, ← Measure.map_map hk (hY.prodMk hrest), hmapY]

lemma l1_eq_two_tvDist {α : Type} [MeasurableSpace α] (lam : Measure α) [SigmaFinite lam]
    (p q : α → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp : Integrable p lam) (hq : Integrable q lam)
    (hμ : IsProbabilityMeasure (lam.withDensity (fun x => ENNReal.ofReal (p x))))
    (hν : IsProbabilityMeasure (lam.withDensity (fun x => ENNReal.ofReal (q x)))) :
    ∫ x, |p x - q x| ∂lam =
      2 * tvDist (lam.withDensity (fun x => ENNReal.ofReal (p x)))
        (lam.withDensity (fun x => ENNReal.ofReal (q x))) := by
  let μ := lam.withDensity (fun x => ENNReal.ofReal (p x))
  let ν := lam.withDensity (fun x => ENNReal.ofReal (q x))
  have : IsProbabilityMeasure μ := hμ
  have : IsProbabilityMeasure ν := hν
  have hwd_toReal : ∀ (r : α → ℝ), (∀ x, 0 ≤ r x) → Integrable r lam →
      ∀ s : Set α, MeasurableSet s →
        ((lam.withDensity (fun x => ENNReal.ofReal (r x))) s).toReal = ∫ x in s, r x ∂lam := by
    intro r hr0 hr s hs
    rw [withDensity_apply _ hs]
    rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hr0) hr.aestronglyMeasurable.restrict]
  have hdiff_set : ∀ s : Set α, MeasurableSet s →
      (μ s).toReal - (ν s).toReal = ∫ x in s, (p x - q x) ∂lam := by
    intro s hs
    rw [hwd_toReal p hp0 hp s hs, hwd_toReal q hq0 hq s hs,
      ← integral_sub hp.integrableOn hq.integrableOn]
  have htot_zero : ∫ x, (p x - q x) ∂lam = 0 := by
    have h1 := hdiff_set univ MeasurableSet.univ
    simp only [Measure.restrict_univ, measure_univ, ENNReal.toReal_one, sub_self] at h1
    exact h1.symm
  let p' : α → ℝ := hp.aestronglyMeasurable.mk p
  let q' : α → ℝ := hq.aestronglyMeasurable.mk q
  have hp_ae : p =ᵐ[lam] p' := hp.aestronglyMeasurable.ae_eq_mk
  have hq_ae : q =ᵐ[lam] q' := hq.aestronglyMeasurable.ae_eq_mk
  let A : Set α := {x | q' x ≤ p' x}
  have hA : MeasurableSet A := measurableSet_le hq.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    hp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hpos_int : ∫ x in A, (p x - q x) ∂lam = ∫ x in A, |p x - q x| ∂lam := by
    refine setIntegral_congr_ae hA ?_
    filter_upwards [hp_ae, hq_ae] with x hx hy hxA
    rw [hx, hy, abs_of_nonneg (sub_nonneg.mpr hxA)]
  have hneg_int : ∫ x in Aᶜ, (q x - p x) ∂lam = ∫ x in Aᶜ, |p x - q x| ∂lam := by
    refine setIntegral_congr_ae hA.compl ?_
    filter_upwards [hp_ae, hq_ae] with x hx hy hxA
    rw [hx, hy]
    have hlt : p' x < q' x := lt_of_not_ge hxA
    rw [abs_of_neg (sub_neg.mpr hlt)]
    ring
  have hpq : Integrable (fun x => p x - q x) lam := hp.sub hq
  have hqp : Integrable (fun x => q x - p x) lam := hq.sub hp
  have hsplit_signed : ∫ x in A, (p x - q x) ∂lam + ∫ x in Aᶜ, (p x - q x) ∂lam = 0 := by
    have := integral_add_compl hA hpq
    simpa [htot_zero] using this
  have hsplit_abs : ∫ x in A, |p x - q x| ∂lam + ∫ x in Aᶜ, |p x - q x| ∂lam =
      ∫ x, |p x - q x| ∂lam :=
    integral_add_compl hA (hp.sub hq).abs
  have heq_halves : ∫ x in A, (p x - q x) ∂lam = ∫ x in Aᶜ, (q x - p x) ∂lam := by
    have : ∫ x in Aᶜ, (p x - q x) ∂lam = -∫ x in Aᶜ, (q x - p x) ∂lam := by
      rw [← integral_neg]; congr 1; funext x; ring
    linarith
  have hhalf : ∫ x in A, (p x - q x) ∂lam = (1 / 2 : ℝ) * ∫ x, |p x - q x| ∂lam := by
    linarith
  have htv_eq : tvDist μ ν = (1 / 2 : ℝ) * ∫ x, |p x - q x| ∂lam := by
    apply le_antisymm
    · rw [tvDist_le_iff]
      intro s hs
      rw [hdiff_set s hs, abs_le]
      constructor
      · have hdisj : Disjoint (s ∩ A) (s ∩ Aᶜ) :=
          disjoint_left.mpr fun _ hx hy => hy.2 hx.2
        have h1 : ∫ x in s, (p x - q x) ∂lam =
            ∫ x in s ∩ A, (p x - q x) ∂lam + ∫ x in s ∩ Aᶜ, (p x - q x) ∂lam := by
          have hu := setIntegral_union hdisj (hs.inter hA.compl) hpq.integrableOn hpq.integrableOn
          have heq : (s ∩ A) ∪ (s ∩ Aᶜ) = s := by ext x; by_cases hx : x ∈ A <;> simp
          rw [heq] at hu
          exact hu
        have h2 : 0 ≤ ∫ x in s ∩ A, (p x - q x) ∂lam := by
          refine setIntegral_nonneg_ae (hs.inter hA) ?_
          filter_upwards [hp_ae, hq_ae] with x hx hy hxA
          rw [hx, hy]; exact sub_nonneg.mpr hxA.2
        have h3 : ∫ x in s ∩ Aᶜ, (q x - p x) ∂lam ≤ ∫ x in Aᶜ, (q x - p x) ∂lam := by
          have hnn : 0 ≤ᵐ[lam.restrict (Aᶜ \ s)] fun x => q x - p x := by
            refine (ae_restrict_iff' (hA.compl.diff hs)).mpr ?_
            filter_upwards [hp_ae, hq_ae] with x hx hy hxA
            rw [hx, hy]; exact sub_nonneg.mpr (le_of_not_ge hxA.1)
          have hdisj' : Disjoint (s ∩ Aᶜ) (Aᶜ \ s) :=
            disjoint_left.mpr fun _ hx hy => hy.2 hx.1
          have hunion : ∫ x in Aᶜ, (q x - p x) ∂lam =
              ∫ x in s ∩ Aᶜ, (q x - p x) ∂lam + ∫ x in Aᶜ \ s, (q x - p x) ∂lam := by
            have hu := setIntegral_union hdisj' (hA.compl.diff hs) hqp.integrableOn hqp.integrableOn
            have heq : (s ∩ Aᶜ) ∪ (Aᶜ \ s) = Aᶜ := by ext x; simp; tauto
            rw [heq] at hu
            exact hu
          have hrest : 0 ≤ ∫ x in Aᶜ \ s, (q x - p x) ∂lam := integral_nonneg_of_ae hnn
          linarith
        have hneg_s : ∫ x in s ∩ Aᶜ, (p x - q x) ∂lam = -∫ x in s ∩ Aᶜ, (q x - p x) ∂lam := by
          rw [← integral_neg]; congr 1; funext x; ring
        linarith
      · have hdisj : Disjoint (s ∩ A) (s ∩ Aᶜ) :=
          disjoint_left.mpr fun _ hx hy => hy.2 hx.2
        have h1 : ∫ x in s, (p x - q x) ∂lam =
            ∫ x in s ∩ A, (p x - q x) ∂lam + ∫ x in s ∩ Aᶜ, (p x - q x) ∂lam := by
          have hu := setIntegral_union hdisj (hs.inter hA.compl) hpq.integrableOn hpq.integrableOn
          have heq : (s ∩ A) ∪ (s ∩ Aᶜ) = s := by ext x; by_cases hx : x ∈ A <;> simp
          rw [heq] at hu
          exact hu
        have h2 : ∫ x in s ∩ Aᶜ, (p x - q x) ∂lam ≤ 0 := by
          refine setIntegral_nonpos_ae (hs.inter hA.compl) ?_
          filter_upwards [hp_ae, hq_ae] with x hx hy hxA
          rw [hx, hy]; exact sub_nonpos.mpr (le_of_not_ge hxA.2)
        have h3 : ∫ x in s ∩ A, (p x - q x) ∂lam ≤ ∫ x in A, (p x - q x) ∂lam := by
          have hnn : 0 ≤ᵐ[lam.restrict (A \ s)] fun x => p x - q x := by
            refine (ae_restrict_iff' (hA.diff hs)).mpr ?_
            filter_upwards [hp_ae, hq_ae] with x hx hy hxA
            rw [hx, hy]; exact sub_nonneg.mpr hxA.1
          have hdisj' : Disjoint (s ∩ A) (A \ s) :=
            disjoint_left.mpr fun _ hx hy => hy.2 hx.1
          have hunion : ∫ x in A, (p x - q x) ∂lam =
              ∫ x in s ∩ A, (p x - q x) ∂lam + ∫ x in A \ s, (p x - q x) ∂lam := by
            have hu := setIntegral_union hdisj' (hA.diff hs) hpq.integrableOn hpq.integrableOn
            have heq : (s ∩ A) ∪ (A \ s) = A := by ext x; simp; tauto
            rw [heq] at hu
            exact hu
          have hrest : 0 ≤ ∫ x in A \ s, (p x - q x) ∂lam := integral_nonneg_of_ae hnn
          linarith
        linarith
    · have hle := abs_sub_le_tvDist μ ν hA
      rw [hdiff_set A hA, hhalf] at hle
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∫ x, |p x - q x| ∂lam :=
        mul_nonneg (by norm_num) (integral_nonneg fun x => abs_nonneg _)
      rwa [abs_of_nonneg hnonneg] at hle
  linarith

lemma unifPair_counterexample :
    IsProbabilityMeasure unifPair ∧
    IndepFun binX₁ binX₂ unifPair ∧
    unifPair.map binX₁ = unifPair.map binX₂ ∧
    tvDist (unifPair.map binX₁) (unifPair.map binX₂) = 0 ∧
    klDiv (unifPair.map binX₁) (unifPair.map binX₂) = 0 ∧
    tvDist (unifPair.map (fun ω => binDiff (binX₁ ω) (binX₂ ω)))
      (unifPair.map (fun ω => binDiff (binX₂ ω) (binX₂ ω))) = 1 / 2 ∧
    klDiv (unifPair.map (fun ω => binDiff (binX₁ ω) (binX₂ ω)))
      (unifPair.map (fun ω => binDiff (binX₂ ω) (binX₂ ω))) = ⊤ := by
  have hunif_apply : ∀ s : Set (Fin 2 × Fin 2), unifPair s = (4 : ℝ≥0∞)⁻¹ * (s.ncard : ℝ≥0∞) := by
    intro s
    classical
    simp only [unifPair, Measure.smul_apply, smul_eq_mul]
    rw [← Set.coe_toFinset s, Measure.count_apply_finset, Set.ncard_coe_finset]
  have hprob : IsProbabilityMeasure unifPair := by
    constructor
    rw [hunif_apply]
    simp only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have : IsProbabilityMeasure unifPair := hprob
  have hm1 : Measurable binX₁ := measurable_of_finite _
  have hm2 : Measurable binX₂ := measurable_of_finite _
  have hmdiff : Measurable (fun ω : Fin 2 × Fin 2 => binDiff (binX₁ ω) (binX₂ ω)) :=
    measurable_of_finite _
  have hmdiff2 : Measurable (fun ω : Fin 2 × Fin 2 => binDiff (binX₂ ω) (binX₂ ω)) :=
    measurable_of_finite _
  have hmap_eq : unifPair.map binX₁ = unifPair.map binX₂ := by
    ext s hs
    rw [Measure.map_apply hm1 hs, Measure.map_apply hm2 hs, hunif_apply, hunif_apply]
    congr 1
    have hbij : Set.ncard (binX₁ ⁻¹' s) = Set.ncard (binX₂ ⁻¹' s) := by
      have : Prod.swap '' (binX₁ ⁻¹' s) = binX₂ ⁻¹' s := by
        ext ⟨a, b⟩
        simp [binX₁, binX₂]
      rw [← this, Set.ncard_image_of_injective _ Prod.swap_injective]
    exact_mod_cast hbij
  have hind : IndepFun binX₁ binX₂ unifPair := by
    classical
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    rw [hunif_apply, hunif_apply, hunif_apply]
    let A : Finset (Fin 2) := Finset.univ.filter fun a => ((a.val : ℝ) ∈ s)
    let B : Finset (Fin 2) := Finset.univ.filter fun b => ((b.val : ℝ) ∈ t)
    have h1 : (binX₁ ⁻¹' s ∩ binX₂ ⁻¹' t).ncard = A.card * B.card := by
      have heq : (binX₁ ⁻¹' s ∩ binX₂ ⁻¹' t) = ((A ×ˢ B : Finset (Fin 2 × Fin 2)) : Set _) := by
        ext ⟨a, b⟩; simp [A, B, binX₁, binX₂]
      rw [heq, Set.ncard_coe_finset, Finset.card_product]
    have h2 : (binX₁ ⁻¹' s).ncard = A.card * 2 := by
      have heq : (binX₁ ⁻¹' s) = ((A ×ˢ (Finset.univ : Finset (Fin 2))) : Set _) := by
        ext ⟨a, b⟩; simp [A, binX₁]
      rw [heq, ← Finset.coe_product, Set.ncard_coe_finset, Finset.card_product, Finset.card_fin]
    have h3 : (binX₂ ⁻¹' t).ncard = 2 * B.card := by
      have heq : (binX₂ ⁻¹' t) = (((Finset.univ : Finset (Fin 2)) ×ˢ B) : Set _) := by
        ext ⟨a, b⟩; simp [B, binX₂]
      rw [heq]
      rw [← Finset.coe_product, Set.ncard_coe_finset, Finset.card_product, Finset.card_fin]
    rw [h1, h2, h3]
    have hinv : (4 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞) = 1 :=
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    push_cast
    calc (4 : ℝ≥0∞)⁻¹ * ((A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))
        = (4 : ℝ≥0∞)⁻¹ * ((4 : ℝ≥0∞)⁻¹ * 4) * ((A.card : ℝ≥0∞) * (B.card : ℝ≥0∞)) := by
          rw [hinv, mul_one]
      _ = (4 : ℝ≥0∞)⁻¹ * ((A.card : ℝ≥0∞) * 2) * ((4 : ℝ≥0∞)⁻¹ * (2 * (B.card : ℝ≥0∞))) := by
          ring_nf
  have htv0 : tvDist (unifPair.map binX₁) (unifPair.map binX₂) = 0 := by
    rw [hmap_eq]
    have := Measure.isProbabilityMeasure_map hm2.aemeasurable (μ := unifPair)
    exact tvDist_self _
  have hkl0 : klDiv (unifPair.map binX₁) (unifPair.map binX₂) = 0 := by
    rw [hmap_eq]
    have := Measure.isProbabilityMeasure_map hm2.aemeasurable (μ := unifPair)
    exact klDiv_self _
  have hout1 : unifPair.map (fun ω => binDiff (binX₁ ω) (binX₂ ω)) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ) := by
    ext s hs
    rw [Measure.map_apply hmdiff hs, hunif_apply]
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s
    · have : ((fun ω : Fin 2 × Fin 2 => binDiff (binX₁ ω) (binX₂ ω)) ⁻¹' s).ncard = 4 := by
        have heq : (fun ω : Fin 2 × Fin 2 => binDiff (binX₁ ω) (binX₂ ω)) ⁻¹' s = Set.univ := by
          ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [binDiff, binX₁, binX₂, h0, h1]
        rw [heq, Set.ncard_univ, Nat.card_eq_fintype_card]; decide
      simp [this, h0, h1]
      have hh : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by simpa [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)
      rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), hh]
    · have : ((fun ω : Fin 2 × Fin 2 => binDiff (binX₁ ω) (binX₂ ω)) ⁻¹' s).ncard = 2 := by
        have heq : (fun ω : Fin 2 × Fin 2 => binDiff (binX₁ ω) (binX₂ ω)) ⁻¹' s =
            ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) := by
          ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [binDiff, binX₁, binX₂, h0, h1]
        rw [heq, Set.ncard_pair (by decide)]
      simp [this, h0, h1]
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    · have : ((fun ω : Fin 2 × Fin 2 => binDiff (binX₁ ω) (binX₂ ω)) ⁻¹' s).ncard = 2 := by
        have heq : (fun ω : Fin 2 × Fin 2 => binDiff (binX₁ ω) (binX₂ ω)) ⁻¹' s =
            ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)) := by
          ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [binDiff, binX₁, binX₂, h0, h1]
        rw [heq, Set.ncard_pair (by decide)]
      simp [this, h0, h1]
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    · have : ((fun ω : Fin 2 × Fin 2 => binDiff (binX₁ ω) (binX₂ ω)) ⁻¹' s).ncard = 0 := by
        have heq : (fun ω : Fin 2 × Fin 2 => binDiff (binX₁ ω) (binX₂ ω)) ⁻¹' s = ∅ := by
          ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [binDiff, binX₁, binX₂, h0, h1]
        simp [heq]
      simp [this, h0, h1]
  have hout2 : unifPair.map (fun ω => binDiff (binX₂ ω) (binX₂ ω)) = Measure.dirac (0 : ℝ) := by
    have : (fun ω : Fin 2 × Fin 2 => binDiff (binX₂ ω) (binX₂ ω)) = fun _ => (0 : ℝ) := by
      funext ω; simp [binDiff]
    rw [this, Measure.map_const, measure_univ, one_smul]
  have htv_half : tvDist (unifPair.map (fun ω => binDiff (binX₁ ω) (binX₂ ω)))
      (unifPair.map (fun ω => binDiff (binX₂ ω) (binX₂ ω))) = 1 / 2 := by
    have := Measure.isProbabilityMeasure_map hmdiff.aemeasurable (μ := unifPair)
    have := Measure.isProbabilityMeasure_map hmdiff2.aemeasurable (μ := unifPair)
    apply le_antisymm
    · rw [tvDist_le_iff]
      intro s hs
      rw [hout1, hout2]
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
      have hh : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by simpa [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)
      by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s <;> simp [h0, h1, hh]; norm_num
    · have hle := abs_sub_le_tvDist (unifPair.map (fun ω => binDiff (binX₁ ω) (binX₂ ω)))
        (unifPair.map (fun ω => binDiff (binX₂ ω) (binX₂ ω))) (measurableSet_singleton (1 : ℝ))
      rw [hout1, hout2] at hle
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)), Set.indicator_apply,
        Set.mem_singleton_iff] at hle
      norm_num at hle
      rw [hout1, hout2]
      exact hle
  have hkl_top : klDiv (unifPair.map (fun ω => binDiff (binX₁ ω) (binX₂ ω)))
      (unifPair.map (fun ω => binDiff (binX₂ ω) (binX₂ ω))) = ⊤ := by
    apply klDiv_of_not_ac
    intro hac
    have h0 : (unifPair.map (fun ω => binDiff (binX₂ ω) (binX₂ ω))) {(1 : ℝ)} = 0 := by
      rw [hout2, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ))]
      simp
    have h1 := hac h0
    rw [hout1] at h1
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)), Set.indicator_apply,
      Set.mem_singleton_iff] at h1
    norm_num at h1
  exact ⟨hprob, hind, hmap_eq, htv0, hkl0, htv_half, hkl_top⟩

end OMA.P_mo_252390_c2

theorem OMA.solution : type_of% @OMA.S_mo_252390_c2.main := by
  open MeasureTheory ProbabilityTheory InformationTheory Set OMA.S_mo_252390_c2 OMA.P_mo_252390_c2 in
  refine ⟨?_, ?_, ?_, ?_, ?_, unifPair_counterexample⟩
  · intro n m i z Ω _ P _ X Y hX hY hindX hindY g hg
    obtain ⟨hk, hmapX, hmapY⟩ := factor_map_eq i z P X Y hX hY hindX hindY g hg
    have : IsProbabilityMeasure (P.map (X i)) := Measure.isProbabilityMeasure_map (hX i).aemeasurable
    have : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
    have hrest : Measurable (fun ω (j : {j : Fin n // j ≠ i}) => X j.1 ω) :=
      measurable_pi_lambda _ fun j => hX j.1
    have : IsProbabilityMeasure (P.map (fun ω (j : {j : Fin n // j ≠ i}) => X j.1 ω)) :=
      Measure.isProbabilityMeasure_map hrest.aemeasurable
    refine ⟨?_, ?_, ?_⟩
    · rw [hmapX, hmapY]
      exact le_trans (tvDist_map_le _ _ hk) (tvDist_prod_le _ _ _)
    · rw [hmapX, hmapY]
      exact klDiv_prod_map_le _ _ _ hk
    · intro f hf hf_cvx hf_cont hac hint
      rw [hmapX, hmapY]
      exact fDiv_prod_map_le _ _ _ hk hf hf_cvx hf_cont hac hint
  · intro α _ lam _ p q hp0 hq0 hp hq hμ hν; exact l1_eq_two_tvDist lam p q hp0 hq0 hp hq hμ hν
  · intro n m i z Ω _ P _ X Y hX hY hindX hindY p q p_out q_out lam_in lam_out _ _ hp0 hq0 hp hq
      hpo0 hqo0 hpo hqo g hg hmi hni hmo hno
    obtain ⟨hk, hmapX, hmapY⟩ := factor_map_eq i z P X Y hX hY hindX hindY g hg
    have hpi : IsProbabilityMeasure (P.map (X i)) := Measure.isProbabilityMeasure_map (hX i).aemeasurable
    have hqi : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
    have hpo_m : IsProbabilityMeasure (P.map (fun ω => g (fun j => X j ω) z)) :=
      Measure.isProbabilityMeasure_map (hg.comp (measurable_pi_lambda _ hX)).aemeasurable
    have hqo_m : IsProbabilityMeasure (P.map (fun ω => g (replaceCoord X i Y ω) z)) :=
      Measure.isProbabilityMeasure_map (hg.comp (measurable_pi_lambda _ fun j => by
        by_cases h : j = i
        · simpa [replaceCoord, h] using hY
        · simpa [replaceCoord, h] using hX j)).aemeasurable
    have hrest : Measurable (fun ω (j : {j : Fin n // j ≠ i}) => X j.1 ω) :=
      measurable_pi_lambda _ fun j => hX j.1
    have : IsProbabilityMeasure (P.map (fun ω (j : {j : Fin n // j ≠ i}) => X j.1 ω)) :=
      Measure.isProbabilityMeasure_map hrest.aemeasurable
    have htv_le : tvDist (P.map (fun ω => g (fun j => X j ω) z))
        (P.map (fun ω => g (replaceCoord X i Y ω) z)) ≤ tvDist (P.map (X i)) (P.map Y) := by
      rw [hmapX, hmapY]
      exact le_trans (tvDist_map_le _ _ hk) (tvDist_prod_le _ _ _)
    have h1 := l1_eq_two_tvDist lam_in p q hp0 hq0 hp hq (hmi ▸ hpi) (hni ▸ hqi)
    have h2 := l1_eq_two_tvDist lam_out p_out q_out hpo0 hqo0 hpo hqo (hmo ▸ hpo_m) (hno ▸ hqo_m)
    rw [← hmi, ← hni] at h1
    rw [← hmo, ← hno] at h2
    linarith
  · intro n m i z Ω _ P _ X Y _ _
    refine ⟨fun x _ => x i, measurable_pi_apply i, ?_, ?_, ?_⟩
    · simp [replaceCoord]
    · simp [replaceCoord]
    · intro f; simp [replaceCoord]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
