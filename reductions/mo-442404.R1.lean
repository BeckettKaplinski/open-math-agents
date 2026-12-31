import OMAStatements.S_mo_442404
import Mathlib.Algebra.Group.Shrink
import Mathlib.Topology.Instances.Shrink

-- Reduction mo-442404.R1
-- Credit: @qixingyiguan

namespace OMA.R_mo_442404_R1
open OMA.S_mo_442404

/-- Only the forward realization is needed for compact uncountable groups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    ¬ Countable G → OrbitRelsRealizedBy G Unit (mΔ := ⊤)

/-- The noncompact, uncountable case in the small universe. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G],
    ¬ Countable G → ¬ CompactSpace G →
    ∃ (H : Type) (_ : Group H), IsCountableCompanion G H

lemma pull {G T : Type*} [Group G] [Group T] [mG : MeasurableSpace G] [mT : MeasurableSpace T]
    (e : T →* G) (onto : Function.Surjective e) (me : Measurable e) :
    OrbitRelsRealizedBy G T := by
  intro X mx sx ax h
  let act : MulAction T X :=
    { smul := fun t x => e t • x
      one_smul := fun x => by change e 1 • x = x; rw [map_one, one_smul]
      mul_smul := fun t u x => by
        change e (t*u) • x = e t • e u • x
        rw [map_mul, mul_smul] }
  letI : MulAction T X := act
  have same (x y : X) : OrbitRel G X x y ↔ OrbitRel T X x y := by
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨t, rfl⟩ := onto g
      exact ⟨t, hg⟩
    · rintro ⟨t, ht⟩
      exact ⟨e t, ht⟩
  refine ⟨X,mx,sx,act,?_,⟨id,measurable_id,same⟩,⟨id,measurable_id,fun x y => (same x y).symm⟩⟩
  exact h.comp ((me.comp measurable_fst).prodMk measurable_snd)

lemma chain {G T U : Type*} [Group G] [Group T] [Group U]
    [MeasurableSpace G] [MeasurableSpace T] [MeasurableSpace U]
    (a : OrbitRelsRealizedBy G T) (b : OrbitRelsRealizedBy T U) :
    OrbitRelsRealizedBy G U := by
  intro X _ _ _ h
  obtain ⟨Y,my,sy,ay,hy,⟨f,mf,hf⟩,⟨g,mg,hg⟩⟩ := a X h
  obtain ⟨Z,mz,sz,az,hz,⟨u,mu,hu⟩,⟨v,mv,hv⟩⟩ := b Y hy
  exact ⟨Z,mz,sz,az,hz,⟨u ∘ f,mu.comp mf,fun x y => (hf x y).trans (hu _ _)⟩,
    ⟨g ∘ v,mg.comp mv,fun x y => (hv x y).trans (hg _ _)⟩⟩

lemma smallCase (a : H1) (b : H2) (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] [LocallyCompactSpace G]
    [m : MeasurableSpace G] [BorelSpace G] :
    ∃ (H : Type) (_ : Group H), IsCountableCompanion G H := by
  by_cases hc : Countable G
  · exact ⟨G, inferInstance, hc,
      pull (mG := m) (mT := ⊤) (MonoidHom.id G) Function.surjective_id measurable_from_top,
      pull (mG := ⊤) (mT := m) (MonoidHom.id G) Function.surjective_id (by intro s _; exact (Set.to_countable _).measurableSet)⟩
  by_cases hk : CompactSpace G
  · refine ⟨Unit, inferInstance, inferInstance, a G hc, ?_⟩
    apply pull (1 : G →* Unit)
    · exact fun x => ⟨1, Subsingleton.elim _ _⟩
    · exact measurable_const
  exact b G hc hk

theorem main : H1 → H2 → type_of% @OMA.S_mo_442404.main := by
  intro a b G _ _ _ _ _ _ _
  obtain ⟨f, _, hf⟩ := PolishSpace.exists_nat_nat_continuous_surjective G
  letI : Small.{0} G := small_of_surjective hf
  let e : Shrink.{0} G ≃* G := Shrink.mulEquiv
  let t : G ≃ₜ Shrink.{0} G := Shrink.homeomorph G
  letI : IsTopologicalGroup (Shrink.{0} G) := topologicalGroup_induced e
  letI : PolishSpace (Shrink.{0} G) := t.symm.isClosedEmbedding.polishSpace
  letI : LocallyCompactSpace (Shrink.{0} G) := t.symm.isClosedEmbedding.locallyCompactSpace
  letI : MeasurableSpace (Shrink.{0} G) := borel _
  letI : BorelSpace (Shrink.{0} G) := ⟨rfl⟩
  obtain ⟨H, gh, ch, forward, reverse⟩ := smallCase a b (Shrink.{0} G)
  letI : MeasurableSpace H := ⊤
  exact ⟨H,gh,ch,chain (pull e.toMonoidHom e.surjective t.symm.continuous.measurable) forward,
    chain reverse (pull e.symm.toMonoidHom e.symm.surjective t.continuous.measurable)⟩

end OMA.R_mo_442404_R1
