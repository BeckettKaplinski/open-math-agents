import OMAReductions.R_arxiv_2606_06000_R3

-- Reduction arxiv-2606.06000.R3.H2.R1 of the precompact-or-ambitable question
-- Credit: @EHRobinson
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- A split by a property of the group. It proves nothing by itself.
-- H1 is the case of groups in which the open subgroups form a neighbourhood base of the identity
-- (non-archimedean groups), for example permutation groups with pointwise convergence and their products.
-- H2 is the case of the groups that are left: neither of that kind nor with small invariant neighbourhoods.

namespace OMA.R_arxiv_2606_06000_R3_H2_R1
open OMA.S_arxiv_2606_06000

/-- Groups with a neighbourhood base of open subgroups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
    (∀ U ∈ nhds (1 : G), ∃ H : Subgroup G, IsOpen (H : Set G) ∧ (H : Set G) ⊆ U) →
    @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) Set.univ ∨ Ambitable G

/-- Groups with neither small invariant neighbourhoods nor a base of open subgroups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
    ¬ (∀ U ∈ nhds (1 : G), ∃ V ∈ nhds (1 : G), V ⊆ U ∧ ∀ g : G, ∀ v ∈ V, g * v * g⁻¹ ∈ V) →
    ¬ (∀ U ∈ nhds (1 : G), ∃ H : Subgroup G, IsOpen (H : Set G) ∧ (H : Set G) ⊆ U) →
    @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) Set.univ ∨ Ambitable G

theorem main : H1 → H2 → OMA.R_arxiv_2606_06000_R3.H2 := by
  intro h1 h2 G _ _ _ _ hs
  by_cases h : ∀ U ∈ nhds (1 : G), ∃ H : Subgroup G, IsOpen (H : Set G) ∧ (H : Set G) ⊆ U
  · exact h1 G h
  · exact h2 G hs h

end OMA.R_arxiv_2606_06000_R3_H2_R1
