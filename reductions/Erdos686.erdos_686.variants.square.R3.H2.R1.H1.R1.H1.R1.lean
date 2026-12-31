import OMAReductions.R_Erdos686_erdos_686_variants_square_R3_H2_R1_H1_R1

/-!
Bisect H1 band [3, 153] at r = 78.
-/

namespace OMA.R_Erdos686_erdos_686_variants_square_R3_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → r ≤ 78 → r % 2 = 1 →
    ∃ k : ℕ, 2 ≤ k ∧ ∃ n m : ℕ, n + k ≤ m ∧
      ((r^2 : ℕ) : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) /
        (∏ i ∈ Finset.Icc 1 k, (n + i))

def H2 : Prop :=
  ∀ r : ℕ, 78 < r → r ≤ 153 → r % 2 = 1 →
    ∃ k : ℕ, 2 ≤ k ∧ ∃ n m : ℕ, n + k ≤ m ∧
      ((r^2 : ℕ) : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) /
        (∏ i ∈ Finset.Icc 1 k, (n + i))

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_square_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 r hlo hhi
  by_cases h : r ≤ 78
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos686_erdos_686_variants_square_R3_H2_R1_H1_R1_H1_R1
