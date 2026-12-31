import OMAReductions.R_Erdos410_erdos_410_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (11, 22] at n = 16.
-/

namespace OMA.R_Erdos410_erdos_410_R2_H2_R1_H2_R1_H2_R1_H1_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ n : ℕ, 11 < n → n ≤ 16 → ∃ c : ℕ, ∀ r : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    k ≤ c * ((range k).filter fun i => r.factorial ∣ (sigma 1)^[i] n).card

def H2 : Prop :=
  ∀ n : ℕ, 16 < n → n ≤ 22 → ∃ c : ℕ, ∀ r : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    k ≤ c * ((range k).filter fun i => r.factorial ∣ (sigma 1)^[i] n).card

theorem main : H1 → H2 → OMA.R_Erdos410_erdos_410_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 16
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos410_erdos_410_R2_H2_R1_H2_R1_H2_R1_H1_R1
