-- corrects: oeis-a230548
import Mathlib

/-!
OEIS A230548, Kival Ngaokrajang, and the generating function conjectured by
Ralf Stephan. See https://oeis.org/A230548/a230548.pdf for pattern 6c4a.
Coordinates increase rightwards and downwards. The six arcs enclose four
coin interiors and both interstices of the 2-column, 3-row window. Each
interstice is indexed by its upper left coin. These elementary regions
have disjoint interiors, so testing the two kinds of overlap separately
allows boundary contact and interlocking. Only translations are allowed.
-/

namespace OMA.S_oeis_a230548_c2

def coins (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {p, (p.1 + 1, p.2), (p.1, p.2 + 1), (p.1, p.2 + 2)}

def gaps (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {p, (p.1, p.2 + 1)}

def anchors (n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (n - 1) ×ˢ Finset.range (n - 2)

def packing (s : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
    coins p ∩ coins q = ∅ ∧ gaps p ∩ gaps q = ∅

instance (s : Finset (ℕ × ℕ)) : Decidable (packing s) := by
  unfold packing
  infer_instance

/-- Maximum number of nonoverlapping copies, zero also for n = 0, 1. -/
def a (n : ℕ) : ℕ :=
  ((anchors n).powerset.filter packing).sup Finset.card

open PowerSeries in
theorem main :
    PowerSeries.mk (fun n => (a n : ℚ)) =
      X ^ 2 * (X ^ 10 + X ^ 8 + 2 * X ^ 5 + 3 * X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X) *
        ((1 + X ^ 3) * (1 - X ^ 3) ^ 2 * (1 - X ^ 2))⁻¹ := by sorry

end OMA.S_oeis_a230548_c2
