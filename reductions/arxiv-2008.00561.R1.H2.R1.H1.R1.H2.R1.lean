import OMAReductions.R_arxiv_2008_00561_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 312.
-/

namespace OMA.R_arxiv_2008_00561_R1_H2_R1_H1_R1_H2_R1

open OMA.S_arxiv_2008_00561

def H1 : Prop :=
  ∀ k : ℕ, 156 < k → k ≤ 312 → k ≤ 306 → ∃ p : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ¬ HasPathPivotMinor G k →
    (∀ M : Set (Fin n), (∀ z, z ∉ M → ∀ x ∈ M, ∀ y ∈ M, G.Adj z x ↔ G.Adj z y) →
      M = Set.univ ∨ M.Subsingleton) →
    ∃ o : Equiv.Perm (Fin n), ∀ j ≤ n, cutRank G o j ≤ p

def H2 : Prop :=
  ∀ k : ℕ, 312 < k → k ≤ 306 → ∃ p : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ¬ HasPathPivotMinor G k →
    (∀ M : Set (Fin n), (∀ z, z ∉ M → ∀ x ∈ M, ∀ y ∈ M, G.Adj z x ↔ G.Adj z y) →
      M = Set.univ ∨ M.Subsingleton) →
    ∃ o : Equiv.Perm (Fin n), ∀ j ≤ n, cutRank G o j ≤ p

theorem main : H1 → H2 → OMA.R_arxiv_2008_00561_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 312
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2008_00561_R1_H2_R1_H1_R1_H2_R1
