import OMAStatements.S_oeis_a260882
import Mathlib

/-!
# Reduction R1 for oeis-a260882

Credit: @svengeboers

Eliminates the redundant first conjunct via the `a = 2, b = 1` specialization (`H1`)
and casts the positive integer parameter `1 < (a : ℤ)` to `2 ≤ (a : ℕ)` (`H2`).
-/

namespace OMA.R_oeis_a260882_R1

open OMA.S_oeis_a260882

def H1 : Prop :=
  (∀ a b : ℤ, 1 < a → Odd (a + b) → Int.gcd a b = 1 → ∀ n : ℕ, 1 ≤ n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a * prime (p * n) + b = prime (q * n)) →
  ∀ n : ℕ, 1 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * prime (p * n) + 1 = prime (q * n)

def H2 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, Odd ((a : ℤ) + b) → Int.gcd (a : ℤ) b = 1 → ∀ n : ℕ, 1 ≤ n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (a : ℤ) * prime (p * n) + b = prime (q * n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260882.main := by
  intro h1 h2
  have h2' : ∀ a b : ℤ, 1 < a → Odd (a + b) → Int.gcd a b = 1 → ∀ n : ℕ, 1 ≤ n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a * prime (p * n) + b = prime (q * n) := by
    intro a b ha hodd hgcd n hn
    have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
    have ha2 : 2 ≤ a.toNat := by omega
    rw [← ha_eq] at hodd hgcd ⊢
    exact h2 a.toNat ha2 b hodd hgcd n hn
  exact ⟨h1 h2', h2'⟩

end OMA.R_oeis_a260882_R1
