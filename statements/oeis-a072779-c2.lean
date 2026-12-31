-- corrects: oeis-a072779
import Mathlib

/-!
OEIS A072779, https://oeis.org/A072779, Comments.
The first two properties are stated as facts. The last two clauses are the
pointwise tests in the twin-prime and Goldbach notes. Neither asserts a
prime-existence conjecture. We take positive m and r with positive sequence
index. The entry gives no lower bound greater than one on m - r.
-/

namespace OMA.S_oeis_a072779_c2

def sigma (k n : ℕ) : ℕ :=
  n.divisors.sum fun d => d ^ k

def a (n : ℕ) : ℕ :=
  sigma 2 n + Nat.totient n * sigma 1 n

def IsProductOfTwoDistinctPrimes (n : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ n = p * q

theorem main :
    (∀ n : ℕ, 0 < n →
      2 * n ^ 2 ≤ a n ∧ (a n = 2 * n ^ 2 ↔ n = 1 ∨ Nat.Prime n)) ∧
    (∀ n : ℕ, 0 < n →
      (a n = 2 + 2 * n ^ 2 ↔ IsProductOfTwoDistinctPrimes n)) ∧
    (∀ m : ℕ, 1 < m →
      let n := m ^ 2 - 1
      (Nat.Prime (m - 1) ∧ Nat.Prime (m + 1) ↔ a n = 2 + 2 * n ^ 2)) ∧
    (∀ m r : ℕ, 0 < r → r < m →
      let n := m ^ 2 - r ^ 2
      (Nat.Prime (m - r) ∧ Nat.Prime (m + r) ∧ (m - r) + (m + r) = 2 * m ↔
        a n = 2 + 2 * n ^ 2)) := by sorry

end OMA.S_oeis_a072779_c2
