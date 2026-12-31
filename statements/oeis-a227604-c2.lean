-- corrects: oeis-a227604
import Mathlib

/-!
# Asymptotic formula for monotone lattice paths from {7}^n to {0}^n with arbitrary positive decrements

Source: https://oeis.org/A227604
路径定义改编自 @IamSteveV 的 oeis-a227604-asymptotic（Apache-2.0）。
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a227604-asymptotic.lean
本版保留父题的渐近等价表述。路径长度可变，每步允许任意正整数降幅。
例如一维路径对应 7 的有序分拆，共有 64 条。
-/

namespace OMA.S_oeis_a227604_c2

open Filter

/-- One step: decrease a single coordinate by a positive amount, leaving the rest unchanged. -/
def Step {n : ℕ} (p q : Fin n → ℕ) : Prop :=
  ∃ i : Fin n, q i < p i ∧ ∀ j : Fin n, j ≠ i → q j = p j

/-- A monotone lattice path from `(7,…,7)` to `(0,…,0)` in `ℕⁿ`: a nonempty list of states,
starting at `(7,…,7)`, ending at `(0,…,0)`, consecutive states related by `Step`, with every
state along the path coordinatewise nondecreasing. -/
def IsMonoPath {n : ℕ} (l : List (Fin n → ℕ)) : Prop :=
  l.head? = some (fun _ => 7) ∧ l.getLast? = some (fun _ => 0) ∧
    List.IsChain Step l ∧ ∀ p ∈ l, Monotone p

/-- A227604(n): the number of such monotone lattice paths in `ℕⁿ`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {l : List (Fin n → ℕ) // IsMonoPath l}

/-- Kotesovec's asymptotic conjecture:
`a(n) ~ 2⁴·5²·7^(7n+85/2) / (6³⁷·π³·n²⁴)` as `n → ∞`. -/
theorem main : Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => (2 : ℝ) ^ 4 * 5 ^ 2 * (7 : ℝ) ^ (7 * (n : ℝ) + 85 / 2) /
      ((6 : ℝ) ^ 37 * Real.pi ^ 3 * (n : ℝ) ^ 24)) := by
  sorry

end OMA.S_oeis_a227604_c2
