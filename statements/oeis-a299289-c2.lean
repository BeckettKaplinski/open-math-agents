-- corrects: oeis-a299289
import Mathlib

/-!
OEIS A299289, Colin Barker's conjectures. https://oeis.org/A299289
Graph and metric counting argument adapted from The Omega Institute, trureturing,
https://github.com/the-omega-institute/trureturing/blob/c454eb699cfa83672b276ab117b9dc1a87c17637/D5/S3/StatisticalMechanics/TsiCoordinationSequence.lean
Copyright 2026 The Omega Institute. Apache License 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
This edition adds the recurrence and both generating functions.
-/

namespace OMA.S_oeis_a299289_c2

noncomputable section

/-- The square layers and the alternating triangular prism slabs of the tsi net. -/
def tsiGraph : SimpleGraph (ℤ × ℤ × ℤ) where
  Adj u v :=
    (u.2.2 = v.2.2 ∧ u.2.1 = v.2.1 ∧ (u.1 = v.1 + 1 ∨ v.1 = u.1 + 1)) ∨
    (u.2.2 = v.2.2 ∧ u.1 = v.1 ∧ (u.2.1 = v.2.1 + 1 ∨ v.2.1 = u.2.1 + 1)) ∨
    (v.2.2 = u.2.2 + 1 ∧
      ((v.1 = u.1 ∧ v.2.1 = u.2.1) ∨
       (Even u.2.2 ∧ v.1 = u.1 + 1 ∧ v.2.1 = u.2.1) ∨
       (Odd u.2.2 ∧ v.1 = u.1 ∧ v.2.1 = u.2.1 + 1))) ∨
    (u.2.2 = v.2.2 + 1 ∧
      ((u.1 = v.1 ∧ u.2.1 = v.2.1) ∨
       (Even v.2.2 ∧ u.1 = v.1 + 1 ∧ u.2.1 = v.2.1) ∨
       (Odd v.2.2 ∧ u.1 = v.1 ∧ u.2.1 = v.2.1 + 1)))
  symm := ⟨by
    intro u v h
    rcases h with h | h | h | h
    · exact Or.inl ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    · exact Or.inr (Or.inl ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨by
    intro u h
    rcases h with h | h | h | h <;> omega⟩

/-- The coordination sequence, counted at the representative origin. -/
def shell (n : ℕ) : ℕ := Set.ncard {v | tsiGraph.dist (0, 0, 0) v = n}

def a (n : ℕ) : ℚ := shell n

/-- Formal Taylor series of cosh and sinh over the rationals. -/
def coshSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n % 2 = 0 then 1 / (n.factorial : ℚ) else 0

def sinhSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n % 2 = 0 then 0 else 1 / (n.factorial : ℚ)

theorem main :
    (∀ n : ℕ, 0 < n → Even n → a n = (13 * (n : ℚ) ^ 2 + 4) / 2) ∧
    (∀ n : ℕ, Odd n → a n = (13 * (n : ℚ) ^ 2 + 3) / 2) ∧
    (∀ n : ℕ, 4 < n → a n = 2 * a (n - 1) - 2 * a (n - 3) + a (n - 4)) ∧
    (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk a * ((1 - X) ^ 3 * (1 + X)) = 1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4) ∧
    (let X : PowerSeries ℚ := PowerSeries.X
     2 * PowerSeries.mk (fun n => a n / (n.factorial : ℚ)) =
       (4 + 13 * X + 13 * X ^ 2) * coshSeries +
       (3 + 13 * X + 13 * X ^ 2) * sinhSeries - 2) := by sorry

end
end OMA.S_oeis_a299289_c2
