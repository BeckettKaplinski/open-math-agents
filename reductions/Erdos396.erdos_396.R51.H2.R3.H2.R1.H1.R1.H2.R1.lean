import OMAReductions.R_Erdos396_erdos_396_R51_H2_R3_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R51_H2_R3_H2_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → let a := k + 1
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a < p ∧ p < q ∧
      (2 * a + 1) * p ≤ 2 * a * q ∧ a * q < (a + 1) * p ∧
      (2 * a - 1) * q ≤ 2 * a * p ∧
      let n := a * p * q + k
      (∏ r ∈ a.factorial.primeFactors, r ^ (a.factorial.factorization r + 1)) ∣ n + 1 ∧
      n.descFactorial k ∣ n.centralBinom

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 300 → let a := k + 1
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a < p ∧ p < q ∧
      (2 * a + 1) * p ≤ 2 * a * q ∧ a * q < (a + 1) * p ∧
      (2 * a - 1) * q ≤ 2 * a * p ∧
      let n := a * p * q + k
      (∏ r ∈ a.factorial.primeFactors, r ^ (a.factorial.factorization r + 1)) ∣ n + 1 ∧
      n.descFactorial k ∣ n.centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R51_H2_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 300
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R51_H2_R3_H2_R1_H1_R1_H2_R1
