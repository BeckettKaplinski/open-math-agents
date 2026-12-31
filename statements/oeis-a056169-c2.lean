-- corrects: oeis-a056169
import Mathlib

/-!
# OEIS A056169

Charlie Neder's interval bound (January 3, 2019) on https://oeis.org/A056169.
The block length is A002110(k) times A048670(k).
-/

namespace OMA.S_oeis_a056169_c2

/-- Number of prime divisors occurring to exponent exactly one. -/
def a (n : ℕ) : ℕ :=
  (n.divisors.filter fun p => p.Prime ∧ ¬ p ^ 2 ∣ n).card

/-- Product of the first k primes, with the first prime indexed by zero. -/
noncomputable def P (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

/-- Least block length guaranteeing an integer coprime to m in every
block of consecutive positive integers. -/
noncomputable def jacobsthal (m : ℕ) : ℕ :=
  sInf {L : ℕ | ∀ b : ℕ, ∃ t : ℕ, b < t ∧ t ≤ b + L ∧ Nat.Coprime t m}

theorem main : ∀ k : ℕ, 0 < k → ∀ b : ℕ,
    ∃ n : ℕ, b < n ∧ n ≤ b + P k * jacobsthal (P k) ∧ k ≤ a n := by
  sorry

end OMA.S_oeis_a056169_c2
