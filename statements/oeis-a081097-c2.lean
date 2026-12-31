-- corrects: oeis-a081097
import Mathlib

/-!
Benoit Cloitre's conjecture in OEIS A081097 (https://oeis.org/A081097).
The residue classes in the m = 6 example motivate periodic affine rules.
Following Sarvesh Kapre, *Periodic recurrences for Cloitre's floor equation*,
we allow a common positive period depending on m and rational coefficients.
Order m means the lag m coefficient never vanishes, without asserting minimality.
In fact only lags 1 and m are needed. The sequence starts at index zero
and enumerates all positive solutions in strictly increasing order.
-/

namespace OMA.S_oeis_a081097_c2

def IsSolution (m n : ℤ) : Prop :=
  0 < n ∧ (n : ℝ) ^ 2 = (1 / (m : ℝ)) *
    ((n : ℝ) + ⌊(n : ℝ) * Real.sqrt m * ⌊(n : ℝ) * Real.sqrt m⌋⌋)

theorem main :
    ∀ m : ℤ, Irrational (Real.sqrt m) →
      ∃ (a : ℕ → ℤ) (L : ℕ) (b c d : ℕ → ℚ),
        StrictMono a ∧ (∀ n : ℤ, n ∈ Set.range a ↔ IsSolution m n) ∧
        0 < L ∧ Function.Periodic b L ∧ Function.Periodic c L ∧ Function.Periodic d L ∧
        ∀ k : ℕ, c k ≠ 0 ∧ (a (k + m.toNat) : ℚ) =
          b k * (a (k + m.toNat - 1) : ℚ) + c k * (a k : ℚ) + d k := by
  sorry

end OMA.S_oeis_a081097_c2
