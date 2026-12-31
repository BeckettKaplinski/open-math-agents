import OMAStatements.S_arxiv_2607_27500_c2

-- Reduction arxiv-2607.27500-c2.R1 of Components in characteristic $p$ and Quillen's conjecture
-- Credit: @adavidzh

namespace OMA.R_arxiv_2607_27500_c2_R1
open OMA.S_arxiv_2607_27500_c2
open Classical in

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Nonempty G → (¬ ∃ P : Subgroup G, P ≠ ⊥ ∧ P.Normal ∧ IsPGroup 2 P) →
        ∃ (n : ℕ) (z : Chain G n), IsCycle G n z ∧
          ∀ b : Chain G (n + 1), boundary G n b ≠ z

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Nonempty G → (¬ ∃ P : Subgroup G, P ≠ ⊥ ∧ P.Normal ∧ IsPGroup 2 P) →
        ∃ (n : ℕ) (z : Chain G n), IsCycle G n z ∧
          ∀ b : Chain G (n + 1), boundary G n b ≠ z

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2607_27500_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1 _inst2
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 _inst2 hc
  · exact @h2 G _inst1 _inst2 hc

end OMA.R_arxiv_2607_27500_c2_R1
