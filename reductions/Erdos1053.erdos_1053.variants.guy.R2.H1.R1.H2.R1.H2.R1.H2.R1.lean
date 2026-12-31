import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R2_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 2424.
-/

namespace OMA.R_Erdos1053_erdos_1053_variants_guy_R2_H1_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ k : ℕ, 1212 < k → k ≤ 2424 → ∃ B : ℕ, ∀ n : ℕ, Nat.IsPerfectFor n 1 k →
    ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p → p ≤ B

def H2 : Prop :=
  ∀ k : ℕ, 2424 < k → ∃ B : ℕ, ∀ n : ℕ, Nat.IsPerfectFor n 1 k →
    ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1053_erdos_1053_variants_guy_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 2424
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos1053_erdos_1053_variants_guy_R2_H1_R1_H2_R1_H2_R1_H2_R1
