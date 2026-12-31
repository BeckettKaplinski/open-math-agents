import OMAStatements.S_oeis_a330547

-- Reduction oeis-a330547.R1 of A330547: a(1)=2; thereafter a(n) = a(n-1) + (-1)^(n+1)*(prime(n)-prime(n-1)) (where prime(k) denotes the k-th prime).
-- Credit: @adavidzh

namespace OMA.R_oeis_a330547_R1
open OMA.S_oeis_a330547

/-- First half. -/
def H1 : Prop :=
  ∀ (k a b : ℤ), k < 0 → a ≠ 0 →
      Set.Infinite {n : ℕ | 1 ≤ n ∧ (-1 : ℤ) ^ n * s n = 2 * k - 1 ∧
        ∃ m : ℤ, (n : ℤ) = a * m + b}

/-- Second half. -/
def H2 : Prop :=
  ∀ (k a b : ℤ), ¬ (k < 0) → a ≠ 0 →
      Set.Infinite {n : ℕ | 1 ≤ n ∧ (-1 : ℤ) ^ n * s n = 2 * k - 1 ∧
        ∃ m : ℤ, (n : ℤ) = a * m + b}

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a330547.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k a b
  by_cases hc : k < 0
  · exact @h1 k a b hc
  · exact @h2 k a b hc

end OMA.R_oeis_a330547_R1
