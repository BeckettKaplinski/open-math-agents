import OMAReductions.R_arxiv_2501_07319_R1_H2_R2_H1_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_arxiv_2501_07319_R1_H2_R2_H1_R1_H1_R1_H2_R1

open OMA.S_arxiv_2501_07319 MvPolynomial Finset
open scoped Classical Pointwise

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → ∀ (K : Type) [Field K] (G : SimpleGraph (Fin n)) (i k : ℕ),
    G ≠ ⊥ → 1 ≤ i → i ≤ k →
    (∀ d : Exponent n, (∀ j, d j ≤ k) → ¬ HasKoszulHomology ((edgeIdeal K G)^k) d i) →
    ∀ d : Exponent n, (∀ j, d j ≤ k+1) → ¬ HasKoszulHomology ((edgeIdeal K G)^(k+1)) d i

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 300 → ∀ (K : Type) [Field K] (G : SimpleGraph (Fin n)) (i k : ℕ),
    G ≠ ⊥ → 1 ≤ i → i ≤ k →
    (∀ d : Exponent n, (∀ j, d j ≤ k) → ¬ HasKoszulHomology ((edgeIdeal K G)^k) d i) →
    ∀ d : Exponent n, (∀ j, d j ≤ k+1) → ¬ HasKoszulHomology ((edgeIdeal K G)^(k+1)) d i

theorem main : H1 → H2 → OMA.R_arxiv_2501_07319_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 300
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2501_07319_R1_H2_R2_H1_R1_H1_R1_H2_R1
