import OMAStatements.S_mo_508014_c2

open OMA.S_mo_508014_c2 MeasureTheory Set Filter Topology
open scoped symmDiff ENNReal

namespace LocalConjugacy

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

lemma pull_isometry (T : Aut μ) : Isometry (pull T) := by
  intro A B
  change μ ((T.map ⁻¹' (A : Set X)) ∆ (T.map ⁻¹' (B : Set X))) = μ ((A : Set X) ∆ B)
  rw [← preimage_symmDiff, T.mp.measure_preimage_equiv]

lemma pull_continuous (A : MeasuredSets μ) : Continuous fun T : Aut μ => pull T A :=
  (continuous_apply A).comp (continuous_induced_dom (f := fun T : Aut μ => pull T))

lemma pull_joint : Continuous (fun p : MeasuredSets μ × Aut μ => pull p.2 p.1) :=
  continuous_prod_of_continuous_lipschitzWith _ 1 pull_continuous
    (fun T => (pull_isometry T).lipschitz)

lemma continuous_aut {Y : Type} [TopologicalSpace Y] {f : Y → Aut μ}
    (h : ∀ A, Continuous fun y => pull (f y) A) : Continuous f :=
  (continuous_induced_rng (f := fun T : Aut μ => pull T)).2 (continuous_pi h)

def inverse (T : Aut μ) : Aut μ := ⟨T.map.symm, MeasurePreserving.symm T.map T.mp⟩

lemma pull_cancel (T : Aut μ) (A : MeasuredSets μ) : pull T (pull (inverse T) A) = A := by
  apply Subtype.ext
  ext x
  change T.map.symm (T.map x) ∈ (A : Set X) ↔ _
  rw [MeasurableEquiv.symm_apply_apply]
  rfl

lemma continuous_inverse : Continuous (inverse (μ := μ)) := by
  apply continuous_aut
  intro A
  rw [continuous_iff_continuousAt]
  intro T
  apply EMetric.tendsto_nhds.2
  intro ε hε
  have h := EMetric.tendsto_nhds.1 ((pull_continuous (pull (inverse T) A)).tendsto T) ε hε
  rw [pull_cancel] at h
  filter_upwards [h] with S hS
  rw [← (pull_isometry S).edist_eq (pull (inverse S) A) (pull (inverse T) A), pull_cancel,
    edist_comm]
  exact hS

lemma continuous_conjugate (T : Aut μ) : Continuous (conjugate T) := by
  apply continuous_aut
  intro A
  exact pull_joint.comp (((pull_isometry T).continuous.comp (pull_continuous A)).prodMk
    continuous_inverse)

lemma continuous_conjugate_left (H : Aut μ) : Continuous fun T => conjugate T H := by
  apply continuous_aut
  intro A
  exact (pull_isometry (inverse H)).continuous.comp (pull_continuous (pull H A))

lemma iter_isometry (T : Aut μ) (n : ℕ) : Isometry ((pull T)^[n]) := by
  induction n with
  | zero => exact isometry_id
  | succ n ih =>
    rw [Function.iterate_succ]
    exact ih.comp (pull_isometry T)

lemma iter_continuous (A : MeasuredSets μ) (n : ℕ) :
    Continuous fun T : Aut μ => (pull T)^[n] A := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact pull_joint.comp (ih.prodMk continuous_id)

lemma full_closure (hHalmos : Halmos μ) (T : Aut μ) (hT : aperiodic T)
    {V : Set (Aut μ)} (hV : Dense V) : closure (localClass T V) = univ := by
  unfold localClass
  rw [← closure_image_closure (continuous_conjugate T), hV.closure_eq]
  exact (hHalmos T hT).closure_eq

section Estimates

variable [IsProbabilityMeasure μ]

lemma conjugate_displacement (T H : Aut μ) (A : MeasuredSets μ) (n : ℕ) :
    displacement (conjugate T H) A n = displacement T (pull H A) n := by
  have h : Function.Semiconj (pull H) (pull (conjugate T H)) (pull T) :=
    fun B => pull_cancel H (pull T (pull H B))
  unfold displacement
  rw [← (pull_isometry H).dist_eq, h.iterate_right n A]

lemma displacement_bound (T : Aut μ) (A B : MeasuredSets μ) (n : ℕ)
    {ε : ℝ} (h : dist B A ≤ ε) :
    |displacement T B n - displacement T A n| ≤ 2 * ε := by
  have hu := dist_triangle4_right ((pull T)^[n] B) B ((pull T)^[n] A) A
  have hl := dist_triangle4_left ((pull T)^[n] B) B ((pull T)^[n] A) A
  rw [(iter_isometry T n).dist_eq] at hu hl
  unfold displacement
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

lemma closure_bound (T : Aut μ) {V : Set (Aut μ)} (A : MeasuredSets μ)
    {ε : ℝ} (h : ∀ H ∈ V, dist (pull H A) A ≤ ε) :
    ∀ S ∈ closure (localClass T V), ∀ n : ℕ,
      |displacement S A n - displacement T A n| ≤ 2 * ε := by
  intro S hS n
  have hc : Continuous fun R : Aut μ => displacement R A n :=
    (iter_continuous A n).dist continuous_const
  have hclosed : IsClosed {R : Aut μ | |displacement R A n - displacement T A n| ≤ 2 * ε} :=
    isClosed_le (hc.sub continuous_const).abs continuous_const
  refine closure_minimal ?_ hclosed hS
  rintro _ ⟨H, hH, rfl⟩
  change |displacement (conjugate T H) A n - displacement T A n| ≤ 2 * ε
  rw [conjugate_displacement]
  exact displacement_bound T A (pull H A) n (h H hH)

lemma exists_moved [StandardBorelSpace X] (T : Aut μ) (hT : aperiodic T) :
    ∃ A : MeasuredSets μ, 0 < displacement T A 1 := by
  by_contra! h
  have heq : (T.map : X → X) =ᵐ[μ] id := by
    apply Filter.EventuallyEq.of_forall_separating_preimage MeasurableSet
    intro s hs
    have hz := le_antisymm (h ⟨s, hs⟩) dist_nonneg
    change (μ ((T.map ⁻¹' s) ∆ s)).toReal = 0 at hz
    exact measure_symmDiff_eq_zero_iff.mp
      (((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top μ _))
  obtain ⟨x, hx, hy⟩ := (heq.and (hT 1 one_pos)).exists
  exact hy hx

end Estimates

section Rotations

abbrev UnitTorus := AddCircle (1 : ℝ)

variable (e : X ≃ᵐ UnitTorus) (he : MeasurePreserving e μ volume)

noncomputable def rotation (a : UnitTorus) : Aut μ :=
  ⟨(e.trans (MeasurableEquiv.addLeft a)).trans e.symm,
    (MeasurePreserving.symm e he).comp ((measurePreserving_add_left volume a).comp he)⟩

lemma rotation_continuous : Continuous (rotation e he) := by
  apply continuous_aut
  intro A
  let B := e.symm ⁻¹' (A : Set X)
  let f : UnitTorus → C(UnitTorus, UnitTorus) :=
    fun a => ⟨(a + ·), continuous_const.add continuous_id⟩
  have hf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry f
    (continuous_fst.add continuous_snd)
  have hmp : ∀ a, MeasurePreserving (f a) volume volume :=
    fun a => measurePreserving_add_left volume a
  have hB : MeasurableSet B := e.symm.measurable A.2
  rw [continuous_iff_continuousAt]
  intro a
  have ht := tendsto_measure_symmDiff_preimage_nhds_zero (hf.tendsto a)
    (Eventually.of_forall hmp) (hmp a) hB.nullMeasurableSet (measure_ne_top _ _)
  apply EMetric.tendsto_nhds.2
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with b hb
  change μ ((e ⁻¹' (f b ⁻¹' B)) ∆ (e ⁻¹' (f a ⁻¹' B))) < ε
  rw [← preimage_symmDiff, he.measure_preimage_equiv]
  exact hb

lemma rotation_iterate (a : UnitTorus) (n : ℕ) (x : X) :
    e (((rotation e he a).map : X → X)^[n] x) = n • a + e x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change e (e.symm (a + e (((rotation e he a).map : X → X)^[n] x))) = _
    rw [e.apply_symm_apply, ih, succ_nsmul', add_assoc]

lemma rotation_aperiodic : aperiodic (rotation e he (↑(√2 : ℝ))) := by
  have ho : addOrderOf (↑(√2 : ℝ) : UnitTorus) = 0 := by
    apply AddCircle.denseRange_zsmul_iff.mp
    apply AddCircle.denseRange_zsmul_coe_iff.mpr
    simpa only [div_one] using irrational_sqrt_two
  intro n hn
  refine Eventually.of_forall fun x hx => ?_
  have heq := rotation_iterate e he (↑(√2 : ℝ)) n x
  rw [hx, eq_comm, add_eq_right, ← addOrderOf_dvd_iff_nsmul_eq_zero, ho,
    zero_dvd_iff] at heq
  exact hn.ne' heq

lemma rational_angle (m n : ℕ) (hn : 0 < n) :
    n • (↑((m : ℝ) / n) : UnitTorus) = 0 := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
  exact (AddCircle.coe_eq_zero_iff _).2 ⟨m, by simp⟩

lemma period_conjugate (H T : Aut μ) (n : ℕ)
    (h : ∀ x, (T.map : X → X)^[n] x = x) :
    ∀ x, ((conjugate T H).map : X → X)^[n] x = x := by
  have hc : Function.Semiconj H.map T.map (conjugate T H).map := by
    intro x
    change H.map (T.map x) = H.map (T.map (H.map.symm (H.map x)))
    rw [H.map.symm_apply_apply]
  intro x
  obtain ⟨y, rfl⟩ := H.map.surjective x
  rw [← hc.iterate_right n y, h]

/- 任一非空弱开集包含无理旋转的一个共轭。固定该共轭所用的坐标，
   以分母为 n 的有理角逼近，无需 n 与分子互素。 -/
include e he in
lemma periodic_hits (hHalmos : Halmos μ) {O : Set (Aut μ)} (ho : IsOpen O) (hne : O.Nonempty) :
    ∀ᶠ n : ℕ in atTop, ∃ S ∈ O, ∀ x, (S.map : X → X)^[n] x = x := by
  obtain ⟨_, hO, H, _, rfl⟩ := dense_iff_inter_open.1
    (hHalmos _ (rotation_aperiodic e he)) O ho hne
  let q (n : ℕ) : ℝ := (⌊√2 * (n : ℝ)⌋₊ : ℝ) / n
  have hq : Tendsto q atTop (𝓝 (√2 : ℝ)) :=
    (tendsto_nat_floor_mul_div_atTop (Real.sqrt_nonneg 2)).comp tendsto_natCast_atTop_atTop
  have hc : Continuous (fun a : ℝ => conjugate (rotation e he (↑a)) H) :=
    (continuous_conjugate_left H).comp
      ((rotation_continuous e he).comp (AddCircle.continuous_mk' (1 : ℝ)))
  have ht := (hc.tendsto _).comp hq
  filter_upwards [ht.eventually (ho.mem_nhds hO), eventually_gt_atTop 0] with n hmem hn
  refine ⟨conjugate (rotation e he (↑(q n))) H, hmem, period_conjugate H _ _ ?_⟩
  intro x
  apply e.injective
  rw [rotation_iterate, show n • (↑(q n) : UnitTorus) = 0 from rational_angle _ n hn, zero_add]

end Rotations

lemma pull_iterate (S : Aut μ) (A : MeasuredSets μ) (n : ℕ) (x : X) :
    x ∈ ((pull S)^[n] A : Set X) ↔ (S.map : X → X)^[n] x ∈ (A : Set X) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    exact ih (S.map x)

variable [IsProbabilityMeasure μ]

lemma displacement_zero (S : Aut μ) (A : MeasuredSets μ) (n : ℕ)
    (hs : ∀ x, (S.map : X → X)^[n] x = x) : displacement S A n = 0 := by
  have h : (pull S)^[n] A = A := by
    apply Subtype.ext
    ext x
    refine (pull_iterate S A n x).trans ?_
    rw [hs]
    rfl
  unfold displacement
  rw [h, dist_self]

/- 如果闭包有内点，取其中满足 S^n = id 的变换，就能控制 T 的第 n 次
   位移。分别使用 n 和 n + k，即可控制任意固定的第 k 次位移。 -/
lemma small_nowhere (e : X ≃ᵐ UnitTorus) (he : MeasurePreserving e μ volume)
    (hHalmos : Halmos μ) (T : Aut μ) {V : Set (Aut μ)} (A : MeasuredSets μ)
    {ε : ℝ} (hv : ∀ H ∈ V, dist (pull H A) A ≤ ε)
    (hk : ∃ k : ℕ, 4 * ε < displacement T A k) :
    IsNowhereDense (closure (localClass T V)) := by
  obtain ⟨k, hk⟩ := hk
  rw [IsNowhereDense, closure_closure]
  by_contra h
  have hperiod := periodic_hits e he hHalmos isOpen_interior (Set.nonempty_iff_ne_empty.mpr h)
  have hbound : ∀ᶠ n : ℕ in atTop, displacement T A n ≤ 2 * ε := by
    filter_upwards [hperiod] with n hn
    obtain ⟨S, hS, hs⟩ := hn
    have hb := closure_bound T A hv S (interior_subset hS) n
    rw [displacement_zero S A n hs, zero_sub, abs_neg] at hb
    exact (le_abs_self _).trans hb
  obtain ⟨n, hn⟩ := eventually_atTop.1 hbound
  have hdiff := dist_triangle_right ((pull T)^[n] ((pull T)^[k] A)) ((pull T)^[n] A) A
  rw [(iter_isometry T n).dist_eq, ← Function.iterate_add_apply] at hdiff
  have hle : displacement T A k ≤ displacement T A (n + k) + displacement T A n := hdiff
  exact hk.not_ge (hle.trans (by linarith [hn n le_rfl, hn (n + k) (Nat.le_add_right n k)]))

end LocalConjugacy

open LocalConjugacy

theorem OMA.solution : type_of% @OMA.S_mo_508014_c2.main := by
  intro X mX hX μ hp ha e he hHalmos T hT V hV h1
  refine ⟨full_closure hHalmos T hT, ?_, ?_⟩
  · intro A ε h
    exact ⟨closure_bound T A h, small_nowhere e he hHalmos T A h⟩
  · obtain ⟨A, hA⟩ := exists_moved T hT
    let ε := displacement T A 1 / 5
    have hε : 0 < ε := by unfold ε; positivity
    have hk : 4 * ε < displacement T A 1 := by unfold ε; linarith
    refine ⟨V ∩ {H | dist (pull H A) A < ε}, inter_subset_left,
      hV.inter (isOpen_lt ((pull_continuous A).dist continuous_const) continuous_const),
      ⟨h1, ?_⟩, ?_⟩
    · change dist A A < ε
      rwa [dist_self]
    · intro U hU
      exact small_nowhere e he hHalmos T A (fun H hH => (hU hH).2.le) ⟨1, hk⟩
