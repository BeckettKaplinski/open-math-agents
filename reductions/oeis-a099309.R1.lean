import OMAStatements.S_oeis_a099309

-- Reduction oeis-a099309.R1 of A099309: Numbers n whose k-th arithmetic derivative is nonzero for all k. Complement of A099308.
-- Credit: @adavidzh

namespace OMA.R_oeis_a099309_R1
open OMA.S_oeis_a099309

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → (∀ k : ℕ, arithDeriv^[k] n ≠ 0) →
      ∃ k m p : ℕ, Nat.Prime p ∧ 1 ≤ m ∧ arithDeriv^[k] n = m * p ^ p

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → (∀ k : ℕ, arithDeriv^[k] n ≠ 0) →
      ∃ k m p : ℕ, Nat.Prime p ∧ 1 ≤ m ∧ arithDeriv^[k] n = m * p ^ p

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a099309.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a099309_R1
