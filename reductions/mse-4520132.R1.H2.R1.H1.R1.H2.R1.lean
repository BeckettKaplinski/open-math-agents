import OMAReductions.R_mse_4520132_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 500.
-/

namespace OMA.R_mse_4520132_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 250 < k → k ≤ 500 → k ≤ 400 → ∃ m n : ℕ, k ^ (2 ^ m) ≤ Nat.factorial^[n] 4 ∧ Nat.factorial^[n] 4 < (k + 1) ^ (2 ^ m)

def H2 : Prop :=
  ∀ k : ℕ, 500 < k → k ≤ 400 → ∃ m n : ℕ, k ^ (2 ^ m) ≤ Nat.factorial^[n] 4 ∧ Nat.factorial^[n] 4 < (k + 1) ^ (2 ^ m)

theorem main : H1 → H2 → OMA.R_mse_4520132_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 500
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_mse_4520132_R1_H2_R1_H1_R1_H2_R1
