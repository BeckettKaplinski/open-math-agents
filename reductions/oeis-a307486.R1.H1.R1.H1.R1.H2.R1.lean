import OMAReductions.R_oeis_a307486_R1_H1_R1_H1_R1

/-!
Refine H2 at c = 300.
-/

namespace OMA.R_oeis_a307486_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a307486

def H1 : Prop :=
  ∀ c : ℕ, 150 < c → c ≤ 300 → c ≤ 300 → ∃ D N : ℕ, 0 < D ∧ ∀ n : ℕ, N ≤ n →
    ∃ u v : ℕ, prod c n = D * 2 ^ u * 3 ^ v ∧ v * v ≤ u ∧ n ≤ 2 * u

def H2 : Prop :=
  ∀ c : ℕ, 300 < c → c ≤ 300 → ∃ D N : ℕ, 0 < D ∧ ∀ n : ℕ, N ≤ n →
    ∃ u v : ℕ, prod c n = D * 2 ^ u * 3 ^ v ∧ v * v ≤ u ∧ n ≤ 2 * u

theorem main : H1 → H2 → OMA.R_oeis_a307486_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 c hlo
  by_cases h : c ≤ 300
  · exact h1 c hlo h
  · exact h2 c (Nat.lt_of_not_ge h)

end OMA.R_oeis_a307486_R1_H1_R1_H1_R1_H2_R1
