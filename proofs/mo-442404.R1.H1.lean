import OMAReductions.R_mo_442404_R1
import Mathlib

-- Credit: @charlesbreeze with OpenAI GPT-6 for the Haar embedding, proof design and Lean verification.
-- Credit: Gemini Neon drafted the selector and the forward and reverse reductions, revised by GPT-6.
-- Credit: @qixingyiguan for the compact case in #422890. Iian Smythe for the MathOverflow question.
-- Credit: S. Jackson, A. S. Kechris and A. Louveau for the countable companion problem.
-- Credit: Mathlib contributors for Lusin–Souslin and continuity of composition in Lp.
-- Source: https://mathoverflow.net/questions/442404
-- Source: https://doi.org/10.1142/S0219061302000138
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/422890
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-442404.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55e540e3fd9da4106d6aec59cbb059ef1583db01/reductions/mo-442404.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55e540e3fd9da4106d6aec59cbb059ef1583db01/statements/mo-442404.lean
-- Source: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/LpSpace/ContinuousCompMeasurePreserving.lean
-- Source: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean

open Filter Set Function Metric MeasureTheory Topology TopologicalSpace
open scoped ENNReal Classical
open OMA.S_mo_442404

namespace OrbitRepresentatives

private lemma bireducible_of_selector
    {G : Type} [Group G] (T : Type) [Group T] [mT : MeasurableSpace T]
    {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (s : X → X)
    (hs_meas : Measurable s)
    (hs_orb : ∀ x, OrbitRel G X x (s x))
    (hs_inv : ∀ (g : G) x, s (g • x) = s x) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (_ : MulAction T Y),
      Measurable (fun p : T × Y => (p.1 • p.2 : Y)) ∧
        BorelReducible (OrbitRel G X) (OrbitRel T Y) ∧
        BorelReducible (OrbitRel T Y) (OrbitRel G X) := by
  have hS_std : StandardBorelSpace {x : X // s x = x} :=
    (measurableSet_eq_fun hs_meas measurable_id).standardBorel
  have hs_idem : ∀ x, s (s x) = s x := by
    intro x
    obtain ⟨g, hg⟩ := hs_orb x
    exact (congrArg s hg.symm).trans (hs_inv g x)
  let Y : Type := {x : X // s x = x}
  let actT : MulAction T Y :=
    { smul := fun _ y => y
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  refine ⟨Y, inferInstance, hS_std, actT, measurable_snd, ?_, ?_⟩
  · -- Forward reduction via `x ↦ ⟨s x, hs_idem x⟩`
    refine ⟨fun x => ⟨s x, hs_idem x⟩, hs_meas.subtype_mk, fun x x' => ?_⟩
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨1, Subtype.ext (hs_inv g x).symm⟩
    · rintro ⟨_, h⟩
      have hseq : s x = s x' := congrArg Subtype.val h
      obtain ⟨g₁, hg₁⟩ := hs_orb x
      obtain ⟨g₂, hg₂⟩ := hs_orb x'
      refine ⟨g₂⁻¹ * g₁, ?_⟩
      rw [mul_smul, hg₁, hseq, ← hg₂, inv_smul_smul]
  · -- Reverse reduction via the subtype inclusion `Y → X`
    refine ⟨Subtype.val, measurable_subtype_coe, fun y y' => ?_⟩
    constructor
    · rintro ⟨_, h⟩
      exact ⟨1, by rw [one_smul]; exact congrArg Subtype.val h⟩
    · rintro ⟨g, hg⟩
      have hval : y.1 = y'.1 := by
        calc
          y.1 = s y.1 := y.2.symm
          _ = s (g • y.1) := (hs_inv g y.1).symm
          _ = s y'.1 := by rw [hg]
          _ = y'.1 := y'.2
      exact ⟨1, Subtype.ext hval⟩

section Selection

variable {G X Z : Type} [Group G] [TopologicalSpace G] [SeparableSpace G]
  [MeasurableSpace X] [MulAction G X] [MetricSpace Z] [MeasurableSpace Z]
  [BorelSpace Z] [SecondCountableTopology Z]

omit [TopologicalSpace G] [SeparableSpace G] [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
private lemma chooseCenter (d : ℕ → Z) (P : X → ℕ → Prop)
    (hex : ∀ x, ∃ n, P x n)
    (hmeas : ∀ n, MeasurableSet {x | P x n})
    (hinv : ∀ (g : G) x n, P (g • x) n ↔ P x n) :
    ∃ c : X → Z, Measurable c ∧ (∀ (g : G) x, c (g • x) = c x) ∧
      ∀ x, ∃ n, c x = d n ∧ P x n := by
  refine ⟨fun x => d (Nat.find (hex x)), (Measurable.of_discrete (f := d)).comp
    (measurable_find hex hmeas), ?_, fun x => ⟨_, rfl, Nat.find_spec _⟩⟩
  intro g x
  exact congrArg d (le_antisymm
    (Nat.find_min' (hex (g • x)) ((hinv g x _).2 (Nat.find_spec (hex x))))
    (Nat.find_min' (hex x) ((hinv g x _).1 (Nat.find_spec (hex (g • x))))))

/-- Choose successively closer centers from a dense sequence. The choices only
depend on the orbit. Compactness puts their limit in the embedded orbit. -/
private lemma selectOrbit [CompactSpace G] [CompleteSpace Z] [Nonempty Z]
    (F : X → Z) (hF : MeasurableEmbedding F)
    (hmeas : ∀ g : G, Measurable (fun x : X => g • x))
    (hcont : ∀ x, Continuous (fun g : G => F (g • x))) :
    ∃ s : X → X, Measurable s ∧ (∀ x, OrbitRel G X x (s x)) ∧
      ∀ (g : G) x, s (g • x) = s x := by
  obtain ⟨e, he⟩ := exists_dense_seq G
  obtain ⟨d, hd⟩ := exists_dense_seq Z
  let r (k : ℕ) := (1 / 2 : ℝ)^k
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  let near (k : ℕ) (x : X) (w : Z) := ∃ g : G, dist (F (g • x)) w < r k
  have hnear (k : ℕ) (w : Z) : MeasurableSet {x | near k x w} := by
    have hset : {x | near k x w} =
        ⋃ n, {x : X | dist (F (e n • x)) w < r k} := by
      ext x
      simp only [near, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨g, hg⟩
        exact he.exists_mem_open (isOpen_lt ((hcont x).dist (continuous_const (y := w)))
          (continuous_const (y := r k))) ⟨g, hg⟩
      · rintro ⟨n, hn⟩
        exact ⟨e n, hn⟩
    rw [hset]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_lt ((hF.measurable.comp (hmeas (e n))).dist measurable_const) measurable_const
  have hstable (k : ℕ) (h : G) (x : X) (w : Z) : near k (h • x) w ↔ near k x w := by
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g * h, by simpa only [mul_smul] using hg⟩
    · rintro ⟨g, hg⟩
      exact ⟨g * h⁻¹, by simpa only [mul_smul, inv_smul_smul] using hg⟩
  let good (k : ℕ) (c : X → Z) := Measurable c ∧
    (∀ (g : G) x, c (g • x) = c x) ∧ ∀ x, near k x (c x)
  let Stage (k : ℕ) := { c : X → Z // good k c }
  have start : Nonempty (Stage 0) := by
    have hex (x : X) : ∃ n, near 0 x (d n) := by
      obtain ⟨n, hn⟩ := denseRange_iff.mp hd (F ((1 : G) • x)) _ (hr 0)
      exact ⟨n, 1, hn⟩
    obtain ⟨c, hc, hi, hp⟩ := chooseCenter d (fun x n => near 0 x (d n)) hex
      (fun n => hnear 0 (d n)) (fun (g : G) x n => hstable 0 g x (d n))
    refine ⟨c, hc, hi, fun x => ?_⟩
    obtain ⟨n, hn, ht⟩ := hp x
    exact hn.symm ▸ ht
  have step (k : ℕ) (c : Stage k) :
      ∃ b : Stage (k+1), ∀ x, dist (c.val x) (b.val x) ≤ (3/2 : ℝ) * r k := by
    let P (x : X) (n : ℕ) := near (k+1) x (d n) ∧ dist (c.val x) (d n) < (3/2 : ℝ) * r k
    have hex (x : X) : ∃ n, P x n := by
      obtain ⟨g, hg⟩ := c.property.2.2 x
      obtain ⟨n, hn⟩ := denseRange_iff.mp hd (F (g • x)) _ (hr (k+1))
      refine ⟨n, ⟨g, hn⟩, ?_⟩
      have heq : r (k+1) = r k * (1/2) := pow_succ _ _
      rw [dist_comm] at hg
      linarith [dist_triangle (c.val x) (F (g • x)) (d n)]
    obtain ⟨b, hb, hi, hp⟩ := chooseCenter d P hex
      (fun n => (hnear (k+1) (d n)).inter
        (measurableSet_lt (c.property.1.dist measurable_const) measurable_const))
      (fun (g : G) x n => by unfold P; rw [hstable, c.property.2.1])
    refine ⟨⟨b, hb, hi, fun x => ?_⟩, fun x => ?_⟩
    · obtain ⟨n, hn, ht⟩ := hp x
      rw [hn]
      exact ht.1
    · obtain ⟨n, hn, ht⟩ := hp x
      change dist (c.val x) (b x) ≤ _
      rw [hn]
      exact ht.2.le
  let c : ∀ k, Stage k := Nat.rec (motive := Stage) (Classical.choice start)
    (fun k b => (step k b).choose)
  have hc (x : X) : CauchySeq (fun k => (c k).val x) :=
    cauchySeq_of_le_geometric (1/2) (3/2) (by norm_num)
      (fun k => (step k (c k)).choose_spec x)
  choose σ hσ using fun x => cauchySeq_tendsto_of_complete (hc x)
  have hmem (x : X) : ∃ g : G, F (g • x) = σ x := by
    choose g hg using fun k => (c k).property.2.2 x
    have ht : Tendsto (fun k => F (g k • x)) atTop (𝓝 (σ x)) := by
      refine (hσ x).congr_dist (squeeze_zero (g := r) (fun k => dist_nonneg) (fun k => ?_) ?_)
      · exact le_of_lt (by rw [dist_comm]; exact hg k : dist ((c k).val x) (F (g k • x)) < r k)
      · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact (isCompact_range (hcont x)).isClosed.mem_of_tendsto ht
      (.of_forall fun k => ⟨g k, rfl⟩)
  choose p hp using hmem
  refine ⟨fun x => p x • x, hF.measurable_comp_iff.mp ?_, fun x => ⟨p x, rfl⟩, ?_⟩
  · have hf : F ∘ (fun x => p x • x) = σ := funext hp
    rw [hf]
    exact measurable_of_tendsto_metrizable (f := fun k => (c k).val)
      (fun k => (c k).property.1) (tendsto_pi_nhds.mpr hσ)
  · intro g x
    apply hF.injective
    rw [hp, hp]
    apply tendsto_nhds_unique (hσ (g • x))
    exact (hσ x).congr' (Eventually.of_forall fun k => ((c k).property.2.1 g x).symm)

end Selection

private lemma measurable_of_dist {X Z : Type} [MeasurableSpace X] [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] (F : X → Z)
    (hm : ∀ z, Measurable (fun x => dist (F x) z)) : Measurable F := by
  apply measurable_of_isOpen
  intro U hU
  choose r hpos hsub using fun u : U => Metric.isOpen_iff.mp hU _ u.property
  let B (u : U) := ball u.val (r u)
  have hB : U = ⋃ u, B u := by
    apply Set.Subset.antisymm _ (iUnion_subset hsub)
    intro z hz
    apply mem_iUnion.mpr
    exact ⟨⟨z, hz⟩, mem_ball_self (hpos ⟨z,hz⟩)⟩
  obtain ⟨T, hT, hcov⟩ := isOpen_iUnion_countable B (fun _ => isOpen_ball)
  have h : U = ⋃ u ∈ T, B u := hB.trans hcov.symm
  rw [h, preimage_iUnion₂]
  exact MeasurableSet.biUnion hT fun u _ => measurableSet_lt (hm u.val) measurable_const

/-- The original action need only be measurable. The map sending x to the
Haar L¹ class of g ↦ f (g⁻¹ • x) turns its orbit maps into continuous maps. -/
private lemma realize (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    OrbitRelsRealizedBy G Unit (mΔ := ⊤) := by
  intro X mx sx ax ha
  let μ : Measure G := Measure.haar
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have : μ.IsHaarMeasure := by unfold μ; infer_instance
  have : NeZero μ := by unfold μ; infer_instance
  let f : X → ℝ := Real.sigmoid ∘ embeddingReal X
  have mf : Measurable f := Real.sigmoid_strictMono.monotone.measurable.comp
    (measurable_embeddingReal X)
  have inj : Injective f := Real.sigmoid_injective.comp (measurableEmbedding_embeddingReal X).injective
  let u (x : X) (g : G) := f (g⁻¹ • x)
  have mu : Measurable (uncurry u) :=
    mf.comp (ha.comp (measurable_snd.inv.prodMk measurable_fst))
  have hu (x : X) : MemLp (u x) 1 μ := by
    have mx' : Measurable (u x) := mu.comp (measurable_const.prodMk measurable_id)
    refine MemLp.of_bound mx'.aestronglyMeasurable 1 (.of_forall fun g => ?_)
    change ‖Real.sigmoid (embeddingReal X (g⁻¹ • x))‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.sigmoid_pos _)]
    exact (Real.sigmoid_lt_one _).le
  let F : X → Lp ℝ 1 μ := fun x => (hu x).toLp (u x)
  have hF (x : X) : (F x : G → ℝ) =ᵐ[μ] u x := (hu x).coeFn_toLp
  have hF_inj : Injective F := by
    intro x y heq
    have h : u x =ᵐ[μ] u y := (hF x).symm.trans (heq.symm ▸ hF y)
    obtain ⟨g, hg⟩ := h.exists
    exact MulAction.injective (g⁻¹) (inj hg)
  let : MeasurableSpace (Lp ℝ 1 μ) := borel _
  have : BorelSpace (Lp ℝ 1 μ) := ⟨rfl⟩
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have : SecondCountableTopology (Lp ℝ 1 μ) := by infer_instance
  have mF : Measurable F := by
    refine measurable_of_dist F fun z => ?_
    have m : Measurable (uncurry fun x : X => fun g : G => edist (u x g) (z g)) :=
      mu.edist ((Lp.stronglyMeasurable z).measurable.comp measurable_snd)
    have eq : (fun x => dist (F x) z) =
        fun x => (∫⁻ g, edist (u x g) (z g) ∂μ).toReal := by
      funext x
      rw [L1.dist_def]
      congr 1
      exact lintegral_congr_ae ((hF x).mono fun g hg => by simp only [hg])
    rw [eq]
    exact m.lintegral_prod_right.ennreal_toReal
  have cont (x : X) : Continuous (fun t : G => F (t • x)) := by
    let v : C(G × G, G) := ⟨fun p => p.1⁻¹ * p.2, continuous_fst.inv.mul continuous_snd⟩
    have hp (t : G) : MeasurePreserving (v.curry t) μ μ :=
      measurePreserving_mul_left μ (t⁻¹)
    have hc := (continuous_const (y := F x)).compMeasurePreservingLp v.curry.continuous hp
      (by simp)
    refine hc.congr (fun t => ?_)
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving (F x) (hp t)).trans
      (((hp t).quasiMeasurePreserving.ae_eq_comp (hF x)).trans ?_)
    refine EventuallyEq.trans ?_ (hF (t • x)).symm
    refine .of_forall fun g => ?_
    change f ((t⁻¹ * g)⁻¹ • x) = f (g⁻¹ • t • x)
    rw [mul_inv_rev, inv_inv, mul_smul]
  obtain ⟨s, ms, hs, hi⟩ := selectOrbit (G := G) F (mF.measurableEmbedding hF_inj)
    (fun _ => ha.comp (measurable_const.prodMk measurable_id)) cont
  exact bireducible_of_selector Unit (mT := ⊤) s ms hs hi

end OrbitRepresentatives

theorem OMA.solution : OMA.R_mo_442404_R1.H1 := by
  intro G _ _ _ _ _ _ _ _
  exact OrbitRepresentatives.realize G
