import OMAReductions.R_Erdos65_erdos_65_parts_ii_R2_H2_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_Erdos65_erdos_65_parts_ii_R2_H2_R1_H1_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ n a b : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) (A B : Type) [Fintype A] [Fintype B],
    2 ≤ a → 2 ≤ b → a + b = n → Fintype.card A = a → Fintype.card B = b →
    G.edgeSet.ncard = a * b →
    ¬ (∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) →
    (∑ᶠ c ∈ (completeBipartiteGraph A B).cycleLengths, (1 : ℝ) / c) ≤
      (∑ᶠ c ∈ G.cycleLengths, (1 : ℝ) / c)

def H2 : Prop :=
  ∀ n a b : ℕ, 300 < n → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) (A B : Type) [Fintype A] [Fintype B],
    2 ≤ a → 2 ≤ b → a + b = n → Fintype.card A = a → Fintype.card B = b →
    G.edgeSet.ncard = a * b →
    ¬ (∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) →
    (∑ᶠ c ∈ (completeBipartiteGraph A B).cycleLengths, (1 : ℝ) / c) ≤
      (∑ᶠ c ∈ G.cycleLengths, (1 : ℝ) / c)

theorem main : H1 → H2 → OMA.R_Erdos65_erdos_65_parts_ii_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 n a b hlo
  by_cases h : n ≤ 300
  · exact h1 n a b hlo h
  · exact h2 n a b (Nat.lt_of_not_ge h)

end OMA.R_Erdos65_erdos_65_parts_ii_R2_H2_R1_H1_R1_H2_R1
