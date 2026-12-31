-- corrects: oeis-a299641
import Mathlib

/-!
# OEIS A299641 — Chai Wah Wu's recurrence and generating function (2025-09-07)

Source: https://oeis.org/A299641 (OEIS Foundation, CC BY-SA 4.0).
The entry's formula uses a(n) for the fourth selection d(n) of Kimberling's
system. Starting with the empty set gives 1, 2, 3, 4 in row zero. Each row
also reserves the sum of its four selections. We retain the parent's
least-new definitions and isolate Wu's two formulas from the separate
inequalities in the comments. The denominator has constant term one,
so clearing it in the formal series ring uniquely specifies the series.
-/

namespace OMA.S_oeis_a299641_c2
open PowerSeries

/-- "Least new": the least positive integer not in the set S of the numbers placed so far. -/
noncomputable def leastNew (S : Finset ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ k ∉ S}

/-- a of a step that starts with the placed set S: the least new number. -/
noncomputable def stepA (S : Finset ℕ) : ℕ := leastNew S

/-- b of that step: the least new number once a is placed. -/
noncomputable def stepB (S : Finset ℕ) : ℕ := leastNew (insert (stepA S) S)

/-- c of that step: the least new number once a and b are placed. -/
noncomputable def stepC (S : Finset ℕ) : ℕ := leastNew (insert (stepB S) (insert (stepA S) S))

/-- d of that step: the least new number once a, b and c are placed. -/
noncomputable def stepD (S : Finset ℕ) : ℕ :=
  leastNew (insert (stepC S) (insert (stepB S) (insert (stepA S) S)))

/-- The numbers placed before step n: every step places its a, b, c, d and then
e = a + b + c + d. -/
noncomputable def placed : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 =>
    insert (stepA (placed n) + stepB (placed n) + stepC (placed n) + stepD (placed n))
      (insert (stepD (placed n)) (insert (stepC (placed n)) (insert (stepB (placed n))
        (insert (stepA (placed n)) (placed n)))))

/-- a(n) of the system (offset 0). -/
noncomputable def a (n : ℕ) : ℕ := stepA (placed n)

/-- b(n) of the system (offset 0). -/
noncomputable def b (n : ℕ) : ℕ := stepB (placed n)

/-- c(n) of the system (offset 0). -/
noncomputable def c (n : ℕ) : ℕ := stepC (placed n)

/-- A299641: the sequence d(n) of the system (offset 0). -/
noncomputable def d (n : ℕ) : ℕ := stepD (placed n)

/-- e(n) = a(n) + b(n) + c(n) + d(n) of the system (offset 0). -/
noncomputable def e (n : ℕ) : ℕ := a n + b n + c n + d n

/-- Wu's two formulas for the fourth selection, with offset zero. -/
theorem main :
    (∀ n : ℕ, 4 < n → (d n : ℤ) = d (n - 1) + d (n - 4) - d (n - 5)) ∧
    PowerSeries.mk (fun n => (d n : ℤ)) * (X ^ 5 - X ^ 4 - X + 1 : PowerSeries ℤ) =
      4 * X ^ 3 + 5 * X ^ 2 + 4 * X + 4 := by sorry

end OMA.S_oeis_a299641_c2
