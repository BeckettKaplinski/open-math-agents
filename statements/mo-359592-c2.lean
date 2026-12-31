-- corrects: mo-359592
import Mathlib

/-!
# Double Diophantine approximation (corrected edition)

Source: https://mathoverflow.net/questions/359592, Q2.

For 0 < α < 1 let D_n(α) be the largest product (p₁/q₁)(p₂/q₂) ≤ α with integers 0 ≤ p_i < q_i ≤ n, and let
Δ(α, n) = α − D_n(α). Q2 asks for a bound Δ(α, n) = O(n^(−c)): "A natural guess that c = 4 is sharp. Is it true, and how can one prove
this?"

What was wrong with the former edition: it computed, for each fixed n, the supremum of Δ(α, n) over all α. That is an effect of α close
to 1. The post sets the maximum over α for fixed n aside in its last note, and in the comments the asker says that there are two
different bounds to speak of (site review, issue 193511).

What changed in this edition: `main` treats the other bound, for a fixed α and n → ∞. The guess is not true: there is an irrational
α in (0, 1) for which Δ(α, n) = O(n^(−c)) fails for every exponent c > 2, in particular for c = 4.

Not stated here: whether c = 2 is possible for every fixed α, what holds for almost all α, and Q1 (algorithms).
-/

namespace OMA.S_mo_359592_c2

/-- `z` is a product of two fractions `p / q`, `r / s` with `0 ≤ p < q ≤ n` and `0 ≤ r < s ≤ n`. -/
def ProductAt (n : ℕ) (z : ℝ) : Prop :=
  ∃ p q r s : ℕ, p < q ∧ q ≤ n ∧ r < s ∧ s ≤ n ∧
    z = ((p : ℝ) / q) * ((r : ℝ) / s)

/-- The best lower double approximation `D_n(α)`. (For `n ≥ 1` and `α > 0` the set is finite and contains `0`.) -/
noncomputable def D (n : ℕ) (α : ℝ) : ℝ := sSup {x | ProductAt n x ∧ x ≤ α}

theorem main :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ Irrational α ∧
      ∀ c : ℝ, 2 < c →
        ¬ (fun n : ℕ => α - D n α) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (-c)) := by
  sorry

end OMA.S_mo_359592_c2
