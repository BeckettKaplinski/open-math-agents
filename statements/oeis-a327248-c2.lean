-- corrects: oeis-a327248
import Mathlib

/-!
OEIS A327248 and A078522, after P. G. Walsh.
Starting with 1 + √2, multiplication by 3 + 2√2 gives the coefficients
(z,x) of (1 + √2)^(2n+1). We store them in the order (x,z).
For n ≥ 1 the input to the squarefree part is A078522(n+1) = x² - 1.
The abc hypothesis uses exponents 1 + 1/m with denominators cleared.
-/

namespace OMA.S_oeis_a327248_c2

def pellPair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 =>
    let p := pellPair n
    (3 * p.1 + 2 * p.2, 4 * p.1 + 3 * p.2)

noncomputable def a (n : ℕ) : ℕ :=
  Classical.choose (Nat.sq_mul_squarefree ((pellPair n).1 ^ 2 - 1))

def ABC : Prop :=
  ∀ m : ℕ, 0 < m → ∃ C : ℕ, ∀ u v w : ℕ, 0 < u → 0 < v →
    Nat.Coprime u v → u + v = w →
    w ^ m ≤ C * UniqueFactorizationMonoid.radical (u * v * w) ^ (m + 1)

theorem main :
    (∀ n : ℕ, 0 < n → Squarefree (a n)) ∧
    (∀ d : ℕ, 0 < d → Squarefree d →
      ((∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        x ^ 2 = 1 + d * y ^ 2 ∧ z ^ 2 = 1 + 2 * d * y ^ 2) ↔
       ∃ n : ℕ, 0 < n ∧ a n = d)) ∧
    (ABC → ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      2 ^ n ≤ C * a n ∧ a n ≤ 64 ^ n) := by
  sorry

end OMA.S_oeis_a327248_c2
