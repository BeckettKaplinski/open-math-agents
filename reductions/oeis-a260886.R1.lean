import OMAStatements.S_oeis_a260886
import Mathlib

/-!
# Reduction R1 for oeis-a260886

Credit: @svengeboers

Eliminates the redundant first conjunct via the `a = 5, b = 4, c = 3` specialization (`H1`)
of Zhi-Wei Sun's general conjecture (`H2`).
-/

namespace OMA.R_oeis_a260886_R1

open OMA.S_oeis_a260886

def H1 : Prop :=
  (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c →
    Even (a + b + c) → a ≠ b → ∀ n : ℕ, 1 ≤ n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (a : ℤ) * prime (p * n) - b * prime (q * n) = c) →
  ∀ n : ℕ, 1 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 + 4 * prime (p * n) = 5 * prime (q * n)

def H2 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c →
    Even (a + b + c) → a ≠ b → ∀ n : ℕ, 1 ≤ n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (a : ℤ) * prime (p * n) - b * prime (q * n) = c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260886.main :=
  fun h1 h2 => ⟨h1 h2, h2⟩

end OMA.R_oeis_a260886_R1
