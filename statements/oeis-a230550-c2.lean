-- corrects: oeis-a230550
import Mathlib

/-!
# A230550 — Voids left after packing twin hearts into an n × n array of coins

Kival Ngaokrajang, https://oeis.org/A230550 and the diagram
https://oeis.org/A230550/a230550.pdf. The generating function is Ralf Stephan's
conjecture (2013). We interpret packing optimally, minimizing uncovered voids.
Each copy fills two voids, so this also maximizes the number of copies.

Coordinates increase to the right and down. In the illustrated 6c4a orientation,
the red heart takes the top two coins and the gap below them, and the green
heart takes the lower two left coins and the gap to their right. A gap is
indexed by the upper left coin of its surrounding square. The two remaining
coins of the bounding rectangle are outside the shape. Copies can interlock
but cannot share occupied coins or gaps. Only translations are allowed.
-/

namespace OMA.S_oeis_a230550_c2

def coins (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {p, (p.1 + 1, p.2), (p.1, p.2 + 1), (p.1, p.2 + 2)}

def gaps (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {p, (p.1, p.2 + 1)}

def Packing (n : ℕ) (s : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ s, p.1 + 1 < n ∧ p.2 + 2 < n) ∧
  ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
    Disjoint (coins p) (coins q) ∧ Disjoint (gaps p) (gaps q)

/-- Count actual uncovered interstices, including the empty boards at indices 0 and 1. -/
def remaining (n : ℕ) (s : Finset (ℕ × ℕ)) : ℕ :=
  let r := Finset.range (n - 1)
  (r ×ˢ r \ s.biUnion gaps).card

noncomputable def a (n : ℕ) : ℕ :=
  sInf {v | ∃ s, Packing n s ∧ remaining n s = v}

open PowerSeries in
theorem main :
    PowerSeries.mk (fun n => (a n : ℚ)) =
      X ^ 2 * (-2 * X ^ 10 + X ^ 9 + 2 * X ^ 8 + 8 * X ^ 7 + 11 * X ^ 6 + 8 * X ^ 5 +
          6 * X ^ 4 + 7 * X ^ 3 + 4 * X ^ 2 + 2 * X + 1) *
        ((1 + X ^ 3) * (1 - X ^ 3) ^ 2 * (1 - X ^ 2))⁻¹ := by sorry

end OMA.S_oeis_a230550_c2
