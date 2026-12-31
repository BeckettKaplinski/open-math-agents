import OMAStatements.S_arxiv_2606_06000

-- Reduction arxiv-2606.06000.R3 of the precompact-or-ambitable question
-- Credit: @EHRobinson
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- A split by a property of the group. It proves nothing by itself.
-- H1 is the case of groups with small invariant neighbourhoods (SIN groups): every neighbourhood of the
-- identity contains one that is invariant under conjugation. All abelian topological groups are of this kind.
-- H2 is the case of all other groups.

namespace OMA.R_arxiv_2606_06000_R3
open OMA.S_arxiv_2606_06000

/-- Groups with small invariant neighbourhoods, in particular all abelian ones. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
    (∀ U ∈ nhds (1 : G), ∃ V ∈ nhds (1 : G), V ⊆ U ∧ ∀ g : G, ∀ v ∈ V, g * v * g⁻¹ ∈ V) →
    @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) Set.univ ∨ Ambitable G

/-- All other groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
    ¬ (∀ U ∈ nhds (1 : G), ∃ V ∈ nhds (1 : G), V ⊆ U ∧ ∀ g : G, ∀ v ∈ V, g * v * g⁻¹ ∈ V) →
    @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) Set.univ ∨ Ambitable G

/-- For the record: an abelian topological group has small invariant neighbourhoods. -/
theorem smallInvariantNeighbourhoods_of_comm (G : Type) [CommGroup G] [TopologicalSpace G] :
    ∀ U ∈ nhds (1 : G), ∃ V ∈ nhds (1 : G), V ⊆ U ∧ ∀ g : G, ∀ v ∈ V, g * v * g⁻¹ ∈ V := fun U hU =>
  ⟨U, hU, subset_rfl, fun g v hv => by rwa [mul_comm g v, mul_inv_cancel_right]⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2606_06000.main := by
  intro h1 h2 G _ _ _ _
  by_cases h : ∀ U ∈ nhds (1 : G), ∃ V ∈ nhds (1 : G), V ⊆ U ∧ ∀ g : G, ∀ v ∈ V, g * v * g⁻¹ ∈ V
  · exact h1 G h
  · exact h2 G h

end OMA.R_arxiv_2606_06000_R3
