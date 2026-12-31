-- corrects: oeis-a249596
import Mathlib

/-!
# OEIS A249596: moving the leading binary digit to the units place, index of A165781 shifted

Source: https://oeis.org/A249596 (OEIS Foundation, CC BY-SA 4.0); see also
https://oeis.org/A165781 and https://oeis.org/A002326.
Credit: corrected version by @Masquer; the definitions are those of the former edition
(formalization by @Solitude1312).

A249596 (R. J. Mathar, offset 1): "Analog of A097717 in base 2." Data: 1, 2, 9, 4, 35, 558,
2205, 8, 135, 137970, ... The term a(n) is the least positive integer m such that moving the
leading binary digit of m to the units place gives m/n.
Comment: "Conjecture: a(n) = n*A165781(n). - R. J. Mathar, Nov 11 2014".
A165781 has offset 0: A165781(k) = (2^d - 1)/(2k + 1), with d the multiplicative order of 2
modulo 2k + 1 (1, 1, 3, 1, 7, 93, 315, 1, 15, ...).

What changed. The former edition kept the index as printed, a(n) = n * A165781(n). With the
offset 0 of A165781 that is false at n = 2: a(2) = 2, while 2 * A165781(2) = 2 * 3 = 6. The
data match a(n) = n * A165781(n - 1): 1 = 1 * 1, 2 = 2 * 1, 9 = 3 * 3, 4 = 4 * 1, 35 = 5 * 7,
558 = 6 * 93, 2205 = 7 * 315. This is the form named by the project's review of the former
edition, and this edition states it for every n >= 1. Nothing else changes.
-/

namespace OMA.S_oeis_a249596_c2

/-- Remove the leading binary 1 from a positive integer and append it on the right. -/
def rotate (m : ℕ) : ℕ := 2 * (m - 2 ^ Nat.log 2 m) + 1

/-- The least positive integer whose exact quotient by n is its rotation. -/
noncomputable def a249596 (n : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ m = n * rotate m}

/-- Least positive d with 2^d congruent to 1 modulo 2k+1, including d = 1 at k = 0. -/
noncomputable def period (k : ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ 2 * k + 1 ∣ 2 ^ d - 1}

noncomputable def a165781 (k : ℕ) : ℕ := (2 ^ period k - 1) / (2 * k + 1)

/-- Mathar's conjecture with A165781 read at its own offset 0: a(n) = n * A165781(n - 1). -/
theorem main : ∀ n : ℕ, 1 ≤ n → a249596 n = n * a165781 (n - 1) := by
  sorry

end OMA.S_oeis_a249596_c2
