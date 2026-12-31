-- corrects: oeis-a309285
import Mathlib

/-!
OEIS A309285, Thomas Ordowski, https://oeis.org/A309285 (CC BY-SA 4.0).
The index starts at 1. The congruence to -1 is written by adding 1
to the power and requiring the result to vanish modulo k.
-/

namespace OMA.S_oeis_a309285_c2

def IsCandidate (n k : ℕ) : Prop :=
  let p := Nat.nth Nat.Prime (n - 1)
  1 < k ∧ Odd k ∧ ¬ k.Prime ∧
    p ^ ((k - 1) / 2) % k = 1 ∧
    ∀ q : ℕ, q.Prime → q < p → (q ^ ((k - 1) / 2) + 1) % k = 0

/-- The least prime quadratic residue modulo the least candidate a(n)
is the n-th prime, for every positive index. -/
theorem main :
    ∀ n k : ℕ, 1 ≤ n → IsLeast {m : ℕ | IsCandidate n m} k →
      IsLeast {q : ℕ | q.Prime ∧ ∃ x : ℕ, x ^ 2 % k = q % k}
        (Nat.nth Nat.Prime (n - 1)) := by
  sorry

end OMA.S_oeis_a309285_c2
