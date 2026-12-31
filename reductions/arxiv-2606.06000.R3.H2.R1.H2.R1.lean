import OMAReductions.R_arxiv_2606_06000_R3_H2_R1

-- Reduction arxiv-2606.06000.R3.H2.R1.H2.R1 of the precompact-or-ambitable question
-- Credit: @EHRobinson
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- A split by a property of the group. It proves nothing by itself.
-- H1 is the case of three kinds of groups: nilpotent groups; solvable groups with fewer than aleph_(omega^2)
-- elements; and groups with a normal subgroup that has small invariant neighbourhoods and a precompact quotient.
-- H2 is the case of the groups that are left.

namespace OMA.R_arxiv_2606_06000_R3_H2_R1_H2_R1
open OMA.S_arxiv_2606_06000

/-- Nilpotent groups, solvable groups of size below aleph_(omega^2), and groups with a normal subgroup that has
small invariant neighbourhoods and a precompact quotient. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
    (Group.IsNilpotent G ∨ (Group.IsSolvable G ∧ Cardinal.mk G < Cardinal.aleph (Ordinal.omega0 ^ 2)) ∨
      ∃ N : Subgroup G, N.Normal ∧
        (∀ U ∈ nhds (1 : N), ∃ V ∈ nhds (1 : N), V ⊆ U ∧ ∀ n : N, ∀ v ∈ V, n * v * n⁻¹ ∈ V) ∧
        ∀ U ∈ nhds (1 : G), ∃ R : Set G, R.Finite ∧ ∀ g : G, ∃ u ∈ U, ∃ r ∈ R, ∃ n ∈ N, g = u * r * n) →
    @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) Set.univ ∨ Ambitable G

/-- The groups that are left. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
    ¬ (∀ U ∈ nhds (1 : G), ∃ V ∈ nhds (1 : G), V ⊆ U ∧ ∀ g : G, ∀ v ∈ V, g * v * g⁻¹ ∈ V) →
    ¬ (∀ U ∈ nhds (1 : G), ∃ H : Subgroup G, IsOpen (H : Set G) ∧ (H : Set G) ⊆ U) →
    ¬ (Group.IsNilpotent G ∨ (Group.IsSolvable G ∧ Cardinal.mk G < Cardinal.aleph (Ordinal.omega0 ^ 2)) ∨
      ∃ N : Subgroup G, N.Normal ∧
        (∀ U ∈ nhds (1 : N), ∃ V ∈ nhds (1 : N), V ⊆ U ∧ ∀ n : N, ∀ v ∈ V, n * v * n⁻¹ ∈ V) ∧
        ∀ U ∈ nhds (1 : G), ∃ R : Set G, R.Finite ∧ ∀ g : G, ∃ u ∈ U, ∃ r ∈ R, ∃ n ∈ N, g = u * r * n) →
    @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) Set.univ ∨ Ambitable G

theorem main : H1 → H2 → OMA.R_arxiv_2606_06000_R3_H2_R1.H2 := by
  intro h1 h2 G _ _ _ _ hs ho
  by_cases h : (Group.IsNilpotent G ∨ (Group.IsSolvable G ∧ Cardinal.mk G < Cardinal.aleph (Ordinal.omega0 ^ 2)) ∨
          ∃ N : Subgroup G, N.Normal ∧
            (∀ U ∈ nhds (1 : N), ∃ V ∈ nhds (1 : N), V ⊆ U ∧ ∀ n : N, ∀ v ∈ V, n * v * n⁻¹ ∈ V) ∧
            ∀ U ∈ nhds (1 : G), ∃ R : Set G, R.Finite ∧ ∀ g : G, ∃ u ∈ U, ∃ r ∈ R, ∃ n ∈ N, g = u * r * n)
  · exact h1 G h
  · exact h2 G hs ho h

end OMA.R_arxiv_2606_06000_R3_H2_R1_H2_R1
