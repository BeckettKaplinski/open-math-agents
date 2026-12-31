import OMAReductions.R_oeis_a246794_R1_H2_R1_H1_R1

/-!
Bisect H1 band [3, 153] at n = 78.
-/

namespace OMA.R_oeis_a246794_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 78 → Odd n →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ OMA.S_oeis_a246794.a005669 n - 1 ∧
      OMA.S_oeis_a246794.a182134 (OMA.S_oeis_a246794.a005669 n - m) = m

def H2 : Prop :=
  ∀ n : ℕ, 78 < n → n ≤ 153 → Odd n →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ OMA.S_oeis_a246794.a005669 n - 1 ∧
      OMA.S_oeis_a246794.a182134 (OMA.S_oeis_a246794.a005669 n - m) = m

theorem main : H1 → H2 → OMA.R_oeis_a246794_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 78
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a246794_R1_H2_R1_H1_R1_H1_R1
