-- corrects: oeis-a194828
import Mathlib

/-!
OEIS A194828 and its record values A194829.
https://oeis.org/A194828

Both the record positions and the corresponding least primes are unbounded.
The comparison ranges over earlier odd numbers having a representation,
so the claim does not assume Lemoine's conjecture.
-/
namespace OMA.S_oeis_a194828_c2

def Admissible (n q : ℕ) : Prop :=
  Nat.Prime q ∧ ∃ p : ℕ, Nat.Prime p ∧ n = 2 * p + q

def Least (n q : ℕ) : Prop :=
  Admissible n q ∧ ∀ r, Admissible n r → q ≤ r

def Record (n q : ℕ) : Prop :=
  5 < n ∧ n % 2 = 1 ∧ Least n q ∧
    ∀ m, 5 < m → m < n → m % 2 = 1 → ∀ r, Least m r → r < q

theorem main : ∀ B : ℕ, ∃ n q : ℕ, B < n ∧ B < q ∧ Record n q := by sorry

end OMA.S_oeis_a194828_c2
