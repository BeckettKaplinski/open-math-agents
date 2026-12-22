import OMAReductions.R_mo_154025_R1

namespace OMA.R_mo_154025_R1_H2_R1

def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    IsPrimePow (Nat.card S) →
    ¬ IsMulCommutative S →
    ∃ a b : S, IsPrimePow (orderOf a) ∧ IsPrimePow (orderOf b) ∧
      Subgroup.closure ({a, b} : Set S) = ⊤

def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    ¬ IsPrimePow (Nat.card S) →
    ¬ IsMulCommutative S →
    ∃ a b : S, IsPrimePow (orderOf a) ∧ IsPrimePow (orderOf b) ∧
      Subgroup.closure ({a, b} : Set S) = ⊤

theorem main : H1 → H2 → OMA.R_mo_154025_R1.H2 := by
  intro h1 h2 S _ _ _ hnc
  by_cases hpp : IsPrimePow (Nat.card S)
  · exact h1 S hpp hnc
  · exact h2 S hpp hnc

end OMA.R_mo_154025_R1_H2_R1
