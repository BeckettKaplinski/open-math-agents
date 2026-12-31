import OMAStatements.S_mo_123067_c2

open Set MeasureTheory Bornology
open scoped ENNReal

namespace OMA.S_mo_123067_c2

local instance bornMeas (X : Type) [Bornology X] : MeasurableSpace X := bornSigma X

variable {X : Type} [Bornology X] {s t : Set X}

lemma bounded_meas (hs : IsBounded s) : MeasurableSet s :=
  MeasurableSpace.measurableSet_generateFrom (s := {b : Set X | IsBounded b}) hs

lemma bounded_sigma (hs : IsBounded s) : SigmaBounded s :=
  ⟨fun _ => s, fun _ => hs, subset_iUnion (fun _ : ℕ => s) 0⟩

lemma SigmaBounded.mono (ht : SigmaBounded t) (h : s ⊆ t) : SigmaBounded s := by
  obtain ⟨u, hu, htu⟩ := ht
  exact ⟨u, hu, h.trans htu⟩

lemma SigmaBounded.meas (hs : SigmaBounded s) : MeasurableSet s := by
  obtain ⟨u, hu, hsu⟩ := hs
  have he : s = ⋃ n, s ∩ u n := by
    rw [← inter_iUnion, inter_eq_self_of_subset_left hsu]
  rw [he]
  exact MeasurableSet.iUnion fun n => bounded_meas ((hu n).subset inter_subset_right)

lemma sigma_iUnion {f : ℕ → Set X} (h : ∀ n, SigmaBounded (f n)) :
    SigmaBounded (⋃ n, f n) := by
  unfold SigmaBounded at h
  choose u hu hsub using h
  refine ⟨fun k => u k.unpair.1 k.unpair.2, fun k => hu _ _, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  obtain ⟨m, hm⟩ := mem_iUnion.mp (hsub n hn)
  exact mem_iUnion.mpr ⟨Nat.pair n m, by simpa only [Nat.unpair_pair] using hm⟩

/- 可数并中若有一项的补集是 σ-有界集，则并集的补集也是 σ-有界集。 -/
lemma measurable_cases (hs : MeasurableSet s) : SigmaBounded s ∨ SigmaBounded sᶜ := by
  change MeasurableSpace.GenerateMeasurable {b : Set X | IsBounded b} s at hs
  induction hs with
  | basic b hb => exact Or.inl (bounded_sigma hb)
  | empty => exact Or.inl (bounded_sigma isBounded_empty)
  | compl t _ ih => simpa only [compl_compl] using ih.symm
  | iUnion f _ ih =>
    by_cases h : ∀ n, SigmaBounded (f n)
    · exact Or.inl (sigma_iUnion h)
    obtain ⟨n, hn⟩ := not_forall.mp h
    exact Or.inr (((ih n).resolve_left hn).mono (compl_subset_compl.mpr (subset_iUnion f n)))

lemma measure_values (μ : Measure X) (hμ : ∀ b, IsBounded b → μ b = 0)
    (s : Set X) (hs : MeasurableSet s) :
    (SigmaBounded s → μ s = 0) ∧ (¬ SigmaBounded s → μ s = μ univ) := by
  have null : ∀ t : Set X, SigmaBounded t → μ t = 0 := by
    rintro t ⟨u, hu, htu⟩
    exact measure_mono_null htu (measure_iUnion_null fun n => hμ _ (hu n))
  refine ⟨null s, fun h => ?_⟩
  have hc := null _ ((measurable_cases hs).resolve_left h)
  simpa only [hc, add_zero] using measure_add_measure_compl (μ := μ) hs

/- 在 σ-有界集上取零，在其余可测集上取一。两两不交的可测集
   至多有一个不被可数个有界集覆盖，故可数可加性化为单项求和。 -/
lemma prob_iff (X : Type) [Bornology X] :
    (∃! μ : Measure X, μ univ = 1 ∧ ∀ b, IsBounded b → μ b = 0) ↔
      ¬ SigmaBounded (univ : Set X) := by
  classical
  constructor
  · rintro ⟨μ, ⟨h1, hμ⟩, _⟩ h
    exact one_ne_zero (h1.symm.trans ((measure_values μ hμ _ MeasurableSet.univ).1 h))
  intro hX
  let m : Set X → ℝ≥0∞ := fun s => if SigmaBounded s then 0 else 1
  have m0 : m ∅ = 0 := if_pos (bounded_sigma isBounded_empty)
  have madd : ∀ ⦃f : ℕ → Set X⦄, (∀ n, MeasurableSet (f n)) →
      Pairwise (fun i j => Disjoint (f i) (f j)) → m (⋃ n, f n) = ∑' n, m (f n) := by
    intro f hf hd
    by_cases h : ∀ n, SigmaBounded (f n)
    · simp [m, sigma_iUnion h, h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    have hc := (measurable_cases (hf i)).resolve_left hi
    have hu : ¬ SigmaBounded (⋃ n, f n) := fun h => hi (h.mono (subset_iUnion f i))
    rw [tsum_eq_single i]
    · simp only [m, if_neg hu, if_neg hi]
    intro j hj
    have sub : f j ⊆ (f i)ᶜ := fun _ hx hy => Set.disjoint_left.mp (hd hj) hx hy
    exact if_pos (hc.mono sub)
  let μ : Measure X := Measure.ofMeasurable (fun s _ => m s) m0 madd
  have hval (s : Set X) (hs : MeasurableSet s) : μ s = m s :=
    Measure.ofMeasurable_apply s hs
  refine ⟨μ, ⟨(hval _ MeasurableSet.univ).trans (if_neg hX),
    fun b hb => (hval b (bounded_meas hb)).trans (if_pos (bounded_sigma hb))⟩, ?_⟩
  rintro ν ⟨h1, hν⟩
  apply Measure.ext
  intro s hs
  rw [hval s hs]
  have hv := measure_values ν hν s hs
  by_cases h : SigmaBounded s
  · exact (hv.1 h).trans (if_pos h).symm
  · exact (hv.2 h).trans (h1.trans (if_neg h).symm)

/- 有界集的所有子集均可测。若它有正质量，就可以在它的幂集上
   限制并归一化原概率测度。 -/
lemma pointNull_on_bounded (μ : Measure X) (h1 : μ univ = 1)
    (hμ : ∀ x : X, μ {x} = 0) (b : Set X) (hb : IsBounded b) (hpos : μ b ≠ 0) :
    @HasPointNullProbability (↥b) ⊤ := by
  let _ : MeasurableSpace (↥b) := ⊤
  let _ : IsProbabilityMeasure μ := ⟨h1⟩
  let e : b → X := Subtype.val
  have he : ∀ s : Set b, MeasurableSet s → MeasurableSet (e '' s) := by
    intro s _
    apply bounded_meas
    apply hb.subset
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hv (s : Set b) : μ.comap e s = μ (e '' s) :=
    Measure.comap_apply e Subtype.val_injective he μ (show MeasurableSet s from trivial)
  refine ⟨(μ b)⁻¹ • μ.comap e, ?_, ?_⟩
  · have hu : e '' univ = b := Subtype.coe_image_univ b
    rw [Measure.smul_apply, smul_eq_mul, hv, hu, ENNReal.inv_mul_cancel hpos (measure_ne_top μ b)]
  · intro x
    rw [Measure.smul_apply, smul_eq_mul, hv, image_singleton, hμ, mul_zero]

lemma pointNull_from_bounded (b : Set X) (h : @HasPointNullProbability (↥b) ⊤) :
    HasPointNullProbability X := by
  let _ : MeasurableSpace (↥b) := ⊤
  obtain ⟨ν, h1, hν⟩ := h
  let e : b → X := Subtype.val
  have he : Measurable e := fun _ _ => trivial
  refine ⟨ν.map e, ?_, fun x => ?_⟩
  · rw [Measure.map_apply he MeasurableSet.univ, preimage_univ, h1]
  rw [Measure.map_apply he (bounded_meas isBounded_singleton)]
  by_cases hx : x ∈ b
  · apply measure_mono_null _ (hν ⟨x, hx⟩)
    intro y hy
    exact Subtype.ext (show y.val = x from hy)
  · have hne : x ∉ range e := by rwa [show range e = b from Subtype.range_val]
    rw [preimage_singleton_eq_empty.mpr hne, measure_empty]

lemma pointNull_iff (X : Type) [Bornology X] :
    HasPointNullProbability X ↔
      ¬ SigmaBounded (univ : Set X) ∨
      ∃ b : Set X, IsBounded b ∧ @HasPointNullProbability (↥b) ⊤ := by
  constructor
  · rintro ⟨μ, h1, hμ⟩
    by_cases h : ∀ b, IsBounded b → μ b = 0
    · exact Or.inl fun hX =>
        one_ne_zero (h1.symm.trans ((measure_values μ h _ MeasurableSet.univ).1 hX))
    push Not at h
    obtain ⟨b, hb, hpos⟩ := h
    exact Or.inr ⟨b, hb, pointNull_on_bounded μ h1 hμ b hb hpos⟩
  · rintro (hX | ⟨b, _, hb⟩)
    · obtain ⟨μ, ⟨h1, hμ⟩, _⟩ := (prob_iff X).2 hX
      exact ⟨μ, h1, fun _ => hμ _ isBounded_singleton⟩
    · exact pointNull_from_bounded b hb

variable {D I : Set (Set X)}

lemma LocallyIn.mono (ht : LocallyIn D t) (hst : s ⊆ t) : LocallyIn D s :=
  fun b hb => ht b (hb.trans hst)

lemma locally_of_mem (hD : IsBoundedTrace D) (hs : s ∈ D) : LocallyIn D s :=
  fun b hb hbb => hD.2.2 (fun _ => s) (fun _ => hs) b hbb
    (hb.trans (subset_iUnion (fun _ : ℕ => s) 0))

lemma locally_iUnion (hD : IsBoundedTrace D) (u : ℕ → Set X) (hu : ∀ n, LocallyIn D (u n)) :
    LocallyIn D (⋃ n, u n) := by
  intro b hb hbb
  refine hD.2.2 (fun n => b ∩ u n)
    (fun n => hu n _ inter_subset_right (hbb.subset inter_subset_left)) b hbb ?_
  rw [← inter_iUnion]
  exact subset_inter (Subset.refl _) hb

/- 每个允许的迹都给出两个（可能相同的）σ-理想。 -/
lemma small_ideal (hD : IsBoundedTrace D) :
    IsSigmaIdeal {s | SigmaBounded s ∧ LocallyIn D s} := by
  refine ⟨⟨bounded_sigma isBounded_empty, locally_of_mem hD hD.1⟩,
    fun _ hs => hs.1.meas, fun _ hs _ ht _ => ⟨hs.1.mono ht, hs.2.mono ht⟩, ?_⟩
  intro u hu
  exact ⟨sigma_iUnion (fun n => (hu n).1), locally_iUnion hD u (fun n => (hu n).2)⟩

lemma large_ideal (hD : IsBoundedTrace D) :
    IsSigmaIdeal {s | MeasurableSet s ∧ LocallyIn D s} := by
  refine ⟨⟨MeasurableSet.empty, locally_of_mem hD hD.1⟩,
    fun _ hs => hs.1, fun _ hs _ ht hm => ⟨hm, hs.2.mono ht⟩, ?_⟩
  intro u hu
  exact ⟨MeasurableSet.iUnion (fun n => (hu n).1), locally_iUnion hD u (fun n => (hu n).2)⟩

lemma trace_unique (hD : IsBoundedTrace D)
    (h : I = {s | SigmaBounded s ∧ LocallyIn D s} ∨
         I = {s | MeasurableSet s ∧ LocallyIn D s}) :
    D = {b | IsBounded b ∧ b ∈ I} := by
  ext b
  constructor
  · intro hb
    have hbb := hD.2.1 b hb
    refine ⟨hbb, ?_⟩
    rcases h with rfl | rfl
    · exact ⟨bounded_sigma hbb, locally_of_mem hD hb⟩
    · exact ⟨bounded_meas hbb, locally_of_mem hD hb⟩
  · rintro ⟨hbb, hb⟩
    rcases h with rfl | rfl
    · exact hb.2 b (Subset.refl _) hbb
    · exact hb.2 b (Subset.refl _) hbb

lemma ideal_union (hI : IsSigmaIdeal I) (hs : s ∈ I) (ht : t ∈ I) : s ∪ t ∈ I := by
  let u : ℕ → Set X := fun n => if n = 0 then s else t
  have hu : ∀ n, u n ∈ I := by
    intro n
    dsimp [u]
    split <;> assumption
  apply hI.2.2.1 _ (hI.2.2.2 u hu) _ _ ((hI.2.1 _ hs).union (hI.2.1 _ ht))
  exact union_subset (show s ⊆ ⋃ n, u n from subset_iUnion u 0)
    (show t ⊆ ⋃ n, u n from subset_iUnion u 1)

lemma ideal_of_small (hI : IsSigmaIdeal I) (hs : SigmaBounded s)
    (hl : LocallyIn {b | IsBounded b ∧ b ∈ I} s) : s ∈ I := by
  have hm := hs.meas
  obtain ⟨u, hu, hsu⟩ := hs
  have h : ∀ n, s ∩ u n ∈ I :=
    fun n => (hl _ inter_subset_left ((hu n).subset inter_subset_right)).2
  apply hI.2.2.1 _ (hI.2.2.2 _ h) _ _ hm
  rw [← inter_iUnion]
  exact subset_inter (Subset.refl _) hsu

/- 若理想中有集合 t 无法被可数个有界集覆盖，则它包含每个满足局部条件的可测集 s。
   只需检查 s 在 t 的补集内的部分，而该部分是 σ-有界集。 -/
lemma ideals_iff (I : Set (Set X)) : IsSigmaIdeal I ↔
    ∃! D : Set (Set X), IsBoundedTrace D ∧
      (I = {s | SigmaBounded s ∧ LocallyIn D s} ∨
       I = {s | MeasurableSet s ∧ LocallyIn D s}) := by
  constructor
  · intro hI
    let D := {b | IsBounded b ∧ b ∈ I}
    have hD : IsBoundedTrace D := by
      refine ⟨⟨isBounded_empty, hI.1⟩, fun _ hb => hb.1, ?_⟩
      intro u hu b hb hbu
      exact ⟨hb, hI.2.2.1 _ (hI.2.2.2 u (fun n => (hu n).2)) b hbu (bounded_meas hb)⟩
    have local_mem : ∀ s ∈ I, LocallyIn D s :=
      fun s hs b hb hbb => ⟨hbb, hI.2.2.1 s hs b hb (bounded_meas hbb)⟩
    refine ⟨D, ⟨hD, ?_⟩, fun E hE => trace_unique hE.1 hE.2⟩
    by_cases h : ∀ s ∈ I, SigmaBounded s
    · left
      ext s
      exact ⟨fun hs => ⟨h s hs, local_mem s hs⟩, fun hs => ideal_of_small hI hs.1 hs.2⟩
    right
    push Not at h
    obtain ⟨t, ht, hnt⟩ := h
    have hc := (measurable_cases (hI.2.1 t ht)).resolve_left hnt
    ext s
    refine ⟨fun hs => ⟨hI.2.1 s hs, local_mem s hs⟩, ?_⟩
    rintro ⟨hm, hl⟩
    have hp : s ∩ tᶜ ∈ I :=
      ideal_of_small hI (hc.mono inter_subset_right) (hl.mono inter_subset_left)
    apply hI.2.2.1 _ (ideal_union hI ht hp) s _ hm
    intro x hx
    by_cases hxt : x ∈ t
    · exact Or.inl hxt
    · exact Or.inr ⟨hx, hxt⟩
  · rintro ⟨D, ⟨hD, rfl | rfl⟩, _⟩
    · exact small_ideal hD
    · exact large_ideal hD

end OMA.S_mo_123067_c2

open OMA.S_mo_123067_c2

theorem OMA.solution : type_of% @OMA.S_mo_123067_c2.main := by
  intro X inst
  let _ : MeasurableSpace X := bornSigma X
  refine ⟨?_, measure_values, prob_iff X, pointNull_iff X, ideals_iff⟩
  constructor
  · rintro ⟨μ, hμ⟩
    have : NeZero μ := ⟨hμ⟩
    exact Measure.nonempty_of_neZero μ
  · rintro ⟨x⟩
    exact ⟨Measure.dirac x, Measure.dirac_ne_zero⟩
