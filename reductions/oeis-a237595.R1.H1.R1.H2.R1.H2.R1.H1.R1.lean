import OMAReductions.R_oeis_a237595_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (608, 1216] at n = 912.
-/

namespace OMA.R_oeis_a237595_R1_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 608 < n → n ≤ 912 → ¬ n.Prime →
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ (n + Nat.primeCounting (k ^ 2)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 912 < n → n ≤ 1216 → ¬ n.Prime →
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ (n + Nat.primeCounting (k ^ 2)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a237595_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 912
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a237595_R1_H1_R1_H2_R1_H2_R1_H1_R1
