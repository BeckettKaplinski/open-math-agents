-- corrects: mo-356183
import Mathlib

/-!
MathOverflow 356183, Maximum of sum of exponential function.
Following DSM's proposed starting point, normalize each coefficient by the
total weight. Maximizing the concave surrogate improves the certified lower
bound whenever the surrogate increases. The upper bound applies even to
a different feasible competitor, without assuming a maximum is attained.
-/

namespace OMA.S_mo_356183_c2

variable {n d : ℕ}

def feasible (n d : ℕ) : Set (Fin n → Fin d → ℝ) := {w | 0 ≤ w}

noncomputable def score (x w : Fin n → Fin d → ℝ) (i j : Fin n) : ℝ :=
  ∑ k, w j k * x i k

noncomputable def partition (x w : Fin n → Fin d → ℝ) (i : Fin n) : ℝ :=
  ∑ j, Real.exp (score x w i j)

noncomputable def objective (x : Fin n → Fin d → ℝ) (c : Fin n → ℝ)
    (w : Fin n → Fin d → ℝ) : ℝ :=
  ∑ i, c i * (Real.exp (score x w i i) / partition x w i)

noncomputable def surrogate (x : Fin n → Fin d → ℝ) (c : Fin n → ℝ)
    (w : Fin n → Fin d → ℝ) : ℝ :=
  ∑ i, (c i / ∑ k, c k) * (score x w i i - Real.log (partition x w i))

theorem main : ∀ (n d : ℕ) [NeZero n] (x : Fin n → Fin d → ℝ) (c : Fin n → ℝ),
    0 ≤ x → (∀ i, 0 < c i) →
    ConcaveOn ℝ (feasible n d) (surrogate x c) ∧
    ∀ w ∈ feasible n d, (∑ i, c i) * Real.exp (surrogate x c w) ≤ objective x c w ∧
      objective x c w ≤ ∑ i, c i := by sorry

end OMA.S_mo_356183_c2
