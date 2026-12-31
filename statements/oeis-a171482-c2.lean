-- corrects: oeis-a171482
import Mathlib

/-!
# OEIS A171482

https://oeis.org/A171482 asks two questions about the same recurrence.
The sequence exists, its successive increments are zero or one (Conjecture 1),
and its ratio to the index does not tend to one third (Conjecture 2 is false).
-/

namespace OMA.S_oeis_a171482_c2

open Filter Topology

def IsA171482 (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 1 ∧
    ∀ n : ℕ, 3 ≤ n → a n = a (a (n - 1)) + a (n - a (n - 1) - 2)

theorem main : (∃ a, IsA171482 a) ∧
    ∀ a, IsA171482 a →
      (∀ n : ℕ, 1 ≤ n → a n = a (n - 1) ∨ a n = a (n - 1) + 1) ∧
      ¬ Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (1 / 3)) := by sorry

end OMA.S_oeis_a171482_c2
