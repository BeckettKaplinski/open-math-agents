import OMAReductions.R_Erdos264_erdos_264_parts_ii_R2_H1_R1_H1_R1

/-!
Refine H2 at N0 = 300.
-/

namespace OMA.R_Erdos264_erdos_264_parts_ii_R2_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ N0 : ℕ, 150 < N0 → N0 ≤ 300 → N0 ≤ 300 → ∀ (b : ℕ → ℤ),
    1 < N0.factorial →
    (∀ n : ℕ, b n ≠ 0 ∧ |b n| ≤ (1 : ℤ)) →
    Irrational (∑' n : ℕ, (1 : ℝ) / ((((n + N0).factorial : ℤ) + b n : ℤ) : ℝ))

def H2 : Prop :=
  ∀ N0 : ℕ, 300 < N0 → N0 ≤ 300 → ∀ (b : ℕ → ℤ),
    1 < N0.factorial →
    (∀ n : ℕ, b n ≠ 0 ∧ |b n| ≤ (1 : ℤ)) →
    Irrational (∑' n : ℕ, (1 : ℝ) / ((((n + N0).factorial : ℤ) + b n : ℤ) : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos264_erdos_264_parts_ii_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 N0 hlo
  by_cases h : N0 ≤ 300
  · exact h1 N0 hlo h
  · exact h2 N0 (Nat.lt_of_not_ge h)

end OMA.R_Erdos264_erdos_264_parts_ii_R2_H1_R1_H1_R1_H2_R1
