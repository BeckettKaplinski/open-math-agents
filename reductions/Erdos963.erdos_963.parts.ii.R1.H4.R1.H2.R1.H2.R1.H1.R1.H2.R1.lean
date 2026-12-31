import OMAReductions.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at d = 300.
-/

namespace OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 150 < d → d ≤ 300 → d ≤ 300 → 8 ≤ d → ∀ P : Finset ℤ, (∀ x ∈ P, 0 < x) →
    (∀ D ⊆ P, D.card = d + 1 → ¬ AddDissociated (D : Set ℤ)) → P.card < 2 ^ d

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → d ≤ 300 → 8 ≤ d → ∀ P : Finset ℤ, (∀ x ∈ P, 0 < x) →
    (∀ D ⊆ P, D.card = d + 1 → ¬ AddDissociated (D : Set ℤ)) → P.card < 2 ^ d

theorem main : H1 → H2 → OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 300
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
