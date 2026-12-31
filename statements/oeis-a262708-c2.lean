-- corrects: oeis-a262708
import Mathlib

/-!
OEIS A262708 starts at n = 4. The Wall–Sun–Sun condition is expressed
at the rank of apparition, independently of the proposed index a(n).
-/
namespace OMA.S_oeis_a262708_c2

noncomputable def nthPrime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

noncomputable def a (n : ℕ) : ℕ :=
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  ((nthPrime n : ℤ) - legendreSym 5 (nthPrime n)).toNat

/-- At the first positive index where p divides a Fibonacci number,
its square already divides that number. -/
def FibonacciWieferich (p : ℕ) : Prop :=
  p.Prime ∧ ∃ r : ℕ, IsLeast {k : ℕ | 0 < k ∧ p ∣ Nat.fib k} r ∧
    p ^ 2 ∣ Nat.fib r

theorem main : ∀ n : ℕ, 4 ≤ n → FibonacciWieferich (nthPrime n) →
    nthPrime n ^ 2 ∣ Nat.fib (a n) := by
  sorry

end OMA.S_oeis_a262708_c2
