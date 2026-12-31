-- corrects: oeis-a271914
import Mathlib

/-!
# OEIS A271914, isosceles-free rectangular grids

https://oeis.org/A271914 (Sudharsan Rajendiran, with conjectures by Chai Wah Wu).
We retain the three explicit conjectures. The entry itself retracts the
earlier observation about the diagonal at (12,12).
-/

namespace OMA.S_oeis_a271914_c2

/-- Squared Euclidean distance in grid units. -/
def d2 {n k : ℕ} (p q : Fin n × Fin k) : ℤ :=
  ((p.1 : ℤ) - q.1) ^ 2 + ((p.2 : ℤ) - q.2) ^ 2

/-- The signed double area vanishes. -/
def collinear {n k : ℕ} (p q r : Fin n × Fin k) : Prop :=
  ((q.1 : ℤ) - p.1) * ((r.2 : ℤ) - p.2) = ((r.1 : ℤ) - p.1) * ((q.2 : ℤ) - p.2)

/-- Every equal-legged triple has zero area. Repeated points automatically
have zero area, and each of the three points can be the apex. -/
def Good {n k : ℕ} (S : Finset (Fin n × Fin k)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, d2 p q = d2 p r → collinear p q r

open Classical in
/-- Maximum size of an isosceles-free subset of the grid. -/
noncomputable def T (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n × Fin k))).filter Good).sup Finset.card

theorem main :
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → T n k ≤ n + k - 1) ∧
    (∀ n : ℕ, 4 < n → (Odd n → T n 3 = n + 1) ∧ (Even n → T n 3 = n + 2)) ∧
    (∀ n k : ℕ, 1 ≤ n → Even n → 2 * n ≤ k → T n k ≤ n + k - 2) := by
  sorry

end OMA.S_oeis_a271914_c2
