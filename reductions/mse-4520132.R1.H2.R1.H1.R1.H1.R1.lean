import OMAReductions.R_mse_4520132_R1_H2_R1_H1_R1

/-!
Bisect H1 band (100, 250] at k = 175.
-/

namespace OMA.R_mse_4520132_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 100 < k → k ≤ 175 → ∃ m n : ℕ, k ^ (2 ^ m) ≤ Nat.factorial^[n] 4 ∧ Nat.factorial^[n] 4 < (k + 1) ^ (2 ^ m)

def H2 : Prop :=
  ∀ k : ℕ, 175 < k → k ≤ 250 → ∃ m n : ℕ, k ^ (2 ^ m) ≤ Nat.factorial^[n] 4 ∧ Nat.factorial^[n] 4 < (k + 1) ^ (2 ^ m)

theorem main : H1 → H2 → OMA.R_mse_4520132_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 175
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_mse_4520132_R1_H2_R1_H1_R1_H1_R1
