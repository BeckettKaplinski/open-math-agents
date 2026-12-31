import OMAReductions.R_Erdos683_erdos_683_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at m = 302.
-/

namespace OMA.R_Erdos683_erdos_683_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 151 < m → m ≤ 302 → m ≤ 301 → ∀ n k : ℕ, 2 ≤ k → 2 * k ≤ n → n < k ^ 3 →
    ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧
      (n - k + 1 ≤ p ∨ k ^ (m + 1) ≤ p ^ m)

def H2 : Prop :=
  ∀ m : ℕ, 302 < m → m ≤ 301 → ∀ n k : ℕ, 2 ≤ k → 2 * k ≤ n → n < k ^ 3 →
    ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧
      (n - k + 1 ≤ p ∨ k ^ (m + 1) ≤ p ^ m)

theorem main : H1 → H2 → OMA.R_Erdos683_erdos_683_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 302
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_Erdos683_erdos_683_R1_H2_R1_H2_R1_H1_R1_H2_R1
