import OMAStatements.S_mo_247926_c2

open Topology Filter Set OMA.S_mo_247926_c2

namespace AxisLifts

variable {U X N : Type} [TopologicalSpace U] [TopologicalSpace X] [TopologicalSpace N]
  {f : U → X} {u : U} {g : N → X} {p : N} {l : N → U} {V : Set U}

omit [TopologicalSpace X] in
lemma stays (hl : Lift f u g p l) (ho : IsOpen V) (hu : u ∈ V) :
    ∀ᶠ t in 𝓝 p, l t ∈ V ∧ f (l t) = g t := by
  obtain ⟨he, W, hw, hp, hc, hfg⟩ := hl
  have hW := hw.mem_nhds hp
  have hv : ∀ᶠ t in 𝓝 p, l t ∈ V :=
    (hc.continuousAt hW).preimage_mem_nhds (ho.mem_nhds (he.symm ▸ hu))
  exact hv.and ((eventually_mem_set.mpr hW).mono fun t ht => hfg ht)

lemma unique (hf : Immersion f) (l m : N → U)
    (hl : Lift f u g p l) (hm : Lift f u g p m) : l =ᶠ[𝓝 p] m := by
  obtain ⟨V, ho, hu, he⟩ := hf u
  filter_upwards [stays hl ho hu, stays hm ho hu] with t ht ht'
  exact congrArg Subtype.val (he.injective (a₁ := ⟨l t, ht.1⟩) (a₂ := ⟨m t, ht'.1⟩)
    (ht.2.trans ht'.2.symm))

lemma criterion (hg : Continuous g) (hp : g p = f u)
    (ho : IsOpen V) (hu : u ∈ V) (he : IsEmbedding (V.domRestrict f)) :
    HasLift f u g p ↔ ∀ᶠ t in 𝓝 p, g t ∈ f '' V := by
  constructor
  · rintro ⟨l, hl⟩
    exact (stays hl ho hu).mono fun t ht => ⟨l t, ht.1, ht.2⟩
  intro h
  obtain ⟨W, hsub, hw, hpw⟩ := mem_nhds_iff.mp (show g ⁻¹' (f '' V) ∈ 𝓝 p from h)
  let : Nonempty V := ⟨⟨u, hu⟩⟩
  let k := Function.invFun (V.domRestrict f)
  have hk : Function.LeftInverse k (V.domRestrict f) :=
    Function.leftInverse_invFun he.injective
  have eq : EqOn (V.domRestrict f ∘ (k ∘ g)) g W := by
    intro t ht
    obtain ⟨v, hv, hv'⟩ := hsub ht
    change V.domRestrict f (k (g t)) = g t
    rw [← hv', show k (f v) = ⟨v, hv⟩ from hk ⟨v, hv⟩]
    rfl
  have hc : ContinuousOn (k ∘ g) W := he.continuousOn_iff.mpr (hg.continuousOn.congr eq)
  refine ⟨Subtype.val ∘ (k ∘ g), ?_, W, hw, hpw, continuous_subtype_val.comp_continuousOn hc, eq⟩
  change (k (g p)).val = u
  rw [hp, show k (f u) = ⟨u, hu⟩ from hk ⟨u, hu⟩]

lemma existence (hf : Immersion f) (hg : Continuous g) (hp : g p = f u)
    (hop : IsOpenMap f) : HasLift f u g p := by
  obtain ⟨V, ho, hu, he⟩ := hf u
  apply (criterion hg hp ho hu he).mpr
  exact hg.continuousAt.preimage_mem_nhds ((hop V ho).mem_nhds ⟨u, hu, hp.symm⟩)

lemma open_iff (hf : Immersion f) : IsOpenMap f ↔ ∀ u, HasLift f u id (f u) := by
  refine ⟨fun h u => existence hf continuous_id rfl h, ?_⟩
  intro h V ho
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨l, hl⟩ := h u
  exact (stays hl ho hu).mono fun t ht => ⟨l t, ht.1, ht.2⟩

lemma immersion (he : IsEmbedding f) : Immersion f :=
  fun u => ⟨univ, isOpen_univ, mem_univ u, he.comp IsEmbedding.subtypeVal⟩

end AxisLifts

theorem OMA.solution : type_of% @OMA.S_mo_247926_c2.main := by
  have hx : Continuous horizontal := continuous_id.prodMk continuous_const
  have hy : Continuous vertical := continuous_const.prodMk continuous_id
  have ex : IsEmbedding horizontal :=
    IsEmbedding.of_leftInverse (f := Prod.fst) (fun _ => rfl) continuous_fst hx
  have ey : IsEmbedding vertical :=
    IsEmbedding.of_leftInverse (f := Prod.snd) (fun _ => rfl) continuous_snd hy
  refine ⟨?_, ?_, AxisLifts.immersion ex, AxisLifts.immersion ey, hx, rfl,
    ⟨id, rfl, univ, isOpen_univ, mem_univ _, continuous_id.continuousOn, fun _ _ => rfl⟩, ?_⟩
  · intro U X N _ _ _ f hf u g p hg hp
    exact ⟨AxisLifts.unique hf, fun _ => AxisLifts.criterion hg hp, AxisLifts.existence hf hg hp⟩
  · intro U X _ _ f hf
    exact AxisLifts.open_iff hf
  · rintro ⟨l, hl⟩
    have h := AxisLifts.stays hl isOpen_univ (mem_univ _)
    have hn : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
    obtain ⟨t, ht, ht'⟩ := (hn.and (h.filter_mono nhdsWithin_le_nhds)).exists
    exact ht (congrArg Prod.fst ht'.2.symm)
