import OMAReductions.R_oeis_a280074_R1_H1_R1_H1_R1

/-!
Bisect H1 band [1, 1953713341051012930171] at m = 976856670525506465086.
-/

namespace OMA.R_oeis_a280074_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a280074
open ArithmeticFunction in

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 976856670525506465086 → m ≤ 7814853364204051720684 → ¬ ∀ i < 8,
    (∃ p, (m + i).factorization p = 2) ∧ (∃ q, 3 ≤ (m + i).factorization q)

def H2 : Prop :=
  ∀ m : ℕ, 976856670525506465086 < m → m ≤ 1953713341051012930171 → m ≤ 7814853364204051720684 → ¬ ∀ i < 8,
    (∃ p, (m + i).factorization p = 2) ∧ (∃ q, 3 ≤ (m + i).factorization q)

theorem main : H1 → H2 → OMA.R_oeis_a280074_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 976856670525506465086
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a280074_R1_H1_R1_H1_R1_H1_R1
