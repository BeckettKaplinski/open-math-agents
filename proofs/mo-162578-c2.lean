import OMAStatements.S_mo_162578_c2

open CategoryTheory CategoryTheory.Limits Diffeology Set TopologicalSpace Topology
open scoped ContDiff

namespace OMA.S_mo_162578_c2

noncomputable section

private theorem arrow_ext {M N : SmoothMfd} {f g : M ⟶ N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  suffices ∀ a b : SmoothArrow M N, a.toFun = b.toFun → a = b from this f g (funext h)
  rintro ⟨a, ha⟩ ⟨b, hb⟩ e
  change a = b at e
  cases e
  rfl

private theorem arrow_apply {M N : SmoothMfd} {f g : M ⟶ N} (h : f = g)
    (x : M.carrier) : f.toFun x = g.toFun x :=
  congrArg (fun k : M ⟶ N => k.toFun x) h

/-- Euclidean probes are themselves objects of the category. -/
private def probe (n : ℕ) : SmoothMfd where
  carrier := Eucl n
  diff := inferInstance
  hausdorff := (inferInstance : T2Space (Eucl n))
  second := (inferInstance : SecondCountableTopology (Eucl n))
  charts x := by
    refine ⟨n, id, ⟨isPlot_id, ?_, id, fun _ => rfl, ?_⟩, x, rfl⟩
    · rw [range_id]
      exact isOpen_univ
    · intro m f hf
      exact hf.contDiff.contDiffOn

variable {J : Type} [SmallCategory J] {D : J ⥤ SmoothMfd}

/-- Evaluation of all the legs of a cone at a point. -/
private def tuple (c : Cone D) (x : c.pt.carrier) : Points D :=
  ⟨fun j => (c.π.app j).toFun x, fun _ _ a => arrow_apply (c.w a) x⟩

private def coneOfMap (M : SmoothMfd) (f : M.carrier → Points D)
    (h : ∀ j, DSmooth (fun t => (f t).val j)) : Cone D where
  pt := M
  π := {
    app := fun j => ⟨fun t => (f t).val j, h j⟩
    naturality := by
      intro i j a
      exact arrow_ext fun t => ((f t).property a).symm
  }

/-- The point probe detects joint injectivity of the legs of an actual limit. -/
private theorem tuple_injective {c : Cone D} (h : IsLimit c) :
    Function.Injective (tuple c) := by
  intro x y e
  let a : probe 0 ⟶ c.pt := ⟨fun _ => x, dSmooth_const⟩
  let b : probe 0 ⟶ c.pt := ⟨fun _ => y, dSmooth_const⟩
  have hab : a = b := h.hom_ext fun j =>
    arrow_ext fun _ => congrArg (fun z : Points D => z.val j) e
  exact arrow_apply hab (0 : Eucl 0)

/-- Testing the universal property on Euclidean spaces recovers all smooth
families, not just the points. -/
private theorem lift_family {c : Cone D} (h : IsLimit c)
    {m : ℕ} {f : Eucl m → Points D} (hf : FamilyPlot D f) :
    ∃ q : Eucl m → c.pt.carrier, IsPlot q ∧ tuple c ∘ q = f := by
  let s := coneOfMap (probe m) f (fun j => (hf j).dSmooth)
  refine ⟨(h.lift s).toFun, (h.lift s).smooth.isPlot, ?_⟩
  funext t
  exact Subtype.ext (funext fun j => arrow_apply (h.fac s j) t)

private theorem tuple_surjective {c : Cone D} (h : IsLimit c) :
    Function.Surjective (tuple c) := by
  intro z
  have hf : FamilyPlot D (fun _ : Eucl 0 => z) := fun _ => isPlot_const
  obtain ⟨q, _, he⟩ := lift_family h hf
  exact ⟨q 0, congrFun he 0⟩

private theorem patch_regular {c : Cone D} (h : IsLimit c)
    {n : ℕ} {p : Eucl n → c.pt.carrier} (hp : IsPatch p) :
    RegularParam D (tuple c ∘ p) := by
  obtain ⟨hp, ho, r, hr, hs⟩ := hp
  refine ⟨(tuple_injective h).comp hr.injective,
    fun j => hp.dSmooth_comp (c.π.app j).smooth, ?_⟩
  intro m f hf x hx
  obtain ⟨q, hq, rfl⟩ := lift_family h hf
  obtain ⟨y, hy⟩ := hx
  refine ⟨q ⁻¹' range p, r ∘ q, isOpen_iff_preimages_plots.mp ho m q hq,
    ⟨y, tuple_injective h hy⟩, hs m q hq, ?_⟩
  intro t ht
  obtain ⟨z, hz⟩ := ht
  change tuple c (q t) = tuple c (p (r (q t)))
  rw [← hz, hr z]

/-- A genuine limit supplies the required countable cover, by taking a
countable subatlas and evaluating its patches coordinate by coordinate. -/
private theorem necessity (hD : HasLimit D) :
    ∃ (ι : Type) (_ : Countable ι) (d : ι → ℕ) (p : ∀ i, Eucl (d i) → Points D),
      (∀ i, RegularParam D (p i)) ∧ ∀ x : Points D, ∃ i, x ∈ range (p i) := by
  obtain ⟨⟨c, hc⟩⟩ := hD.exists_limit
  let _ : TopologicalSpace c.pt.carrier := dTopology
  let _ : SecondCountableTopology c.pt.carrier := c.pt.second
  choose n p hp using c.pt.charts
  obtain ⟨s, hcount, heq⟩ :=
    isOpen_iUnion_countable (fun x => range (p x)) (fun x => (hp x).1.2.1)
  refine ⟨s, hcount.to_subtype, fun i => n i.val, fun i => tuple c ∘ p i.val,
    fun i => patch_regular hc (hp i.val).1, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := tuple_surjective hc z
  have hx : x ∈ ⋃ y ∈ s, range (p y) := by
    rw [heq]
    exact mem_iUnion.mpr ⟨x, (hp x).2⟩
  obtain ⟨y, hy⟩ := mem_iUnion.mp hx
  obtain ⟨hys, t, ht⟩ := mem_iUnion.mp hy
  exact ⟨⟨y, hys⟩, t, congrArg (tuple c) ht⟩

/-- The initial diffeology of all projections on the set of compatible points. -/
local instance familyDiff (D : J ⥤ SmoothMfd) : DiffeologicalSpace (Points D) where
  plots _ := {p | FamilyPlot D p}
  constant_plots _ _ := isPlot_const
  plot_reparam hp hf j := isPlot_reparam (hp j) hf
  locality := by
    intro n p h j
    apply DiffeologicalSpace.locality
    intro x
    obtain ⟨u, hu, hx, hloc⟩ := h x
    exact ⟨u, hu, hx, fun hf hs => hloc hf hs j⟩

local instance familyTopology (D : J ⥤ SmoothMfd) : TopologicalSpace (Points D) :=
  dTopology

/-- The D-topology is Hausdorff since continuous projections separate points.
It need not be the topology induced by the product. -/
private theorem family_hausdorff (D : J ⥤ SmoothMfd) :
    T2Space (Points D) := by
  let _ : ∀ j, TopologicalSpace (D.obj j).carrier := fun _ => dTopology
  let _ : ∀ j, T2Space (D.obj j).carrier := fun j => (D.obj j).hausdorff
  apply T2Space.of_injective_continuous (f := fun z : Points D => z.val) Subtype.val_injective
  apply continuous_pi
  intro j
  have h : DSmooth (fun z : Points D => z.val j) := fun _ _ hp => hp j
  exact h.continuous

/-- Local smooth factorization implies openness of the image of every
Euclidean open set. Injectivity identifies the lift at the chosen point. -/
private theorem param_open {n : ℕ} {p : Eucl n → Points D} (hp : RegularParam D p) :
    IsOpenEmbedding p := by
  have hplot : IsPlot p := hp.2.1
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hplot.continuous hp.1 ?_
  intro V hV
  apply isOpen_iff_preimages_plots.mpr
  intro m f hf
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨y, hy, he⟩ := hx
  obtain ⟨U, g, hU, hxU, hg, heq⟩ := hp.2.2 m f hf x ⟨y, he⟩
  have hxy : y = g x := hp.1 (he.trans (heq hxU))
  have hgv : g ⁻¹' V ∈ 𝓝 x :=
    (hg.contDiffAt (hU.mem_nhds hxU)).continuousAt.preimage_mem_nhds
      (hV.mem_nhds (hxy ▸ hy))
  filter_upwards [hU.mem_nhds hxU, hgv] with z hz hgz
  exact ⟨g z, hgz, (heq hz).symm⟩

/-- The local factorizations agree with a single inverse wherever defined. -/
private theorem param_patch {n : ℕ} {p : Eucl n → Points D} (hp : RegularParam D p) :
    IsPatch p := by
  have hi := Function.leftInverse_invFun hp.1
  refine ⟨hp.2.1, (param_open hp).isOpen_range, Function.invFun p, hi, ?_⟩
  intro m f hf x hx
  obtain ⟨U, g, hU, hxU, hg, heq⟩ := hp.2.2 m f hf x hx
  apply ContDiffAt.contDiffWithinAt
  apply (hg.contDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hxU] with z hz
  change Function.invFun p (f z) = g z
  rw [heq hz]
  exact hi (g z)

private theorem family_second {ι : Type} [Countable ι] {d : ι → ℕ}
    {p : ∀ i, Eucl (d i) → Points D} (hp : ∀ i, RegularParam D (p i))
    (hc : ∀ x : Points D, ∃ i, x ∈ range (p i)) :
    SecondCountableTopology (Points D) := by
  let _ : ∀ i, SecondCountableTopology (range (p i)) := fun i =>
    (param_open (hp i)).toIsEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  refine secondCountableTopology_of_countable_cover (U := fun i => range (p i))
    (fun i => (param_open (hp i)).isOpen_range) ?_
  exact eq_univ_of_forall fun x => mem_iUnion.mpr (hc x)

/-- Once the family space is a manifold, evaluation gives smooth legs and
every cone factors smoothly by assembling its component maps. -/
private theorem sufficiency {ι : Type} [Countable ι] {d : ι → ℕ}
    {p : ∀ i, Eucl (d i) → Points D} (hp : ∀ i, RegularParam D (p i))
    (hc : ∀ x : Points D, ∃ i, x ∈ range (p i)) : HasLimit D := by
  let M : SmoothMfd := {
    carrier := Points D
    diff := familyDiff D
    hausdorff := family_hausdorff D
    second := family_second hp hc
    charts := fun x => by
      obtain ⟨i, hi⟩ := hc x
      exact ⟨d i, p i, param_patch (hp i), hi⟩
  }
  let c : Cone D := coneOfMap M id (fun j _ _ hf => hf j)
  let lift : ∀ s : Cone D, s.pt ⟶ c.pt := fun s =>
    ⟨tuple s, fun _ _ hf j => (s.π.app j).smooth _ _ hf⟩
  refine HasLimit.mk ⟨c, ⟨lift, fun _ _ => rfl, ?_⟩⟩
  intro s f h
  apply arrow_ext
  intro x
  exact Subtype.ext (funext fun j => arrow_apply (h j) x)

end

end OMA.S_mo_162578_c2

open OMA.S_mo_162578_c2

theorem OMA.solution : type_of% @OMA.S_mo_162578_c2.main := by
  intro J inst D
  refine ⟨necessity, ?_⟩
  rintro ⟨ι, hι, d, p, hp, hc⟩
  exact sufficiency hp hc
