import OMAReductions.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (62000, 124000] at n = 93000.
-/

namespace OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 62000 < n → n ≤ 93000 → Even n → n % 6 = 0 →
    ∃ p q : ℕ, DubnerConjecture.IsTwinPrime p ∧ DubnerConjecture.IsTwinPrime q ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 93000 < n → n ≤ 124000 → Even n → n % 6 = 0 →
    ∃ p q : ℕ, DubnerConjecture.IsTwinPrime p ∧ DubnerConjecture.IsTwinPrime q ∧ p + q = n

theorem main : H1 → H2 → OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 93000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
