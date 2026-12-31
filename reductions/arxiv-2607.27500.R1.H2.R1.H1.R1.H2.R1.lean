import OMAReductions.R_arxiv_2607_27500_R1_H2_R1_H1_R1

/-!
Refine H2 at p = 300.
-/

namespace OMA.R_arxiv_2607_27500_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → p ≤ 300 → p.Prime → ∀ (G : Type) [Group G] [Finite G],
    ¬ Group.IsNilpotent G →
    ¬ ((∀ E : OMA.S_arxiv_2607_27500.Vertex p G, Nat.card E.1 ≤ p) ∨
      (∀ P Q : Sylow p G, P ≠ Q → P.toSubgroup ⊓ Q.toSubgroup = ⊥)) →
    ContractibleSpace (OMA.S_arxiv_2607_27500.realization p G) →
    ∃ P : Subgroup G, P ≠ ⊥ ∧ P.Normal ∧ IsPGroup p P

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 300 → p.Prime → ∀ (G : Type) [Group G] [Finite G],
    ¬ Group.IsNilpotent G →
    ¬ ((∀ E : OMA.S_arxiv_2607_27500.Vertex p G, Nat.card E.1 ≤ p) ∨
      (∀ P Q : Sylow p G, P ≠ Q → P.toSubgroup ⊓ Q.toSubgroup = ⊥)) →
    ContractibleSpace (OMA.S_arxiv_2607_27500.realization p G) →
    ∃ P : Subgroup G, P ≠ ⊥ ∧ P.Normal ∧ IsPGroup p P

theorem main : H1 → H2 → OMA.R_arxiv_2607_27500_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 300
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2607_27500_R1_H2_R1_H1_R1_H2_R1
