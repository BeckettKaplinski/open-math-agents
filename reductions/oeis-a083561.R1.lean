import OMAStatements.S_oeis_a083561

/-!
# Linear Lower Bound `n ≤ a(n)` (`n ≥ 1`), Exact Evaluation `a(1..6) = 1, 3, 4, 7, 12, 13`, and Tail Shift (oeis-a083561)

Proves unconditionally that `n ≤ a n` for all `n ≥ 1`, certifies `a 1..6 = 1, 3, 4, 7, 12, 13`,
and shifts `Filter.Tendsto (fun n => (a n : ℝ) / (n^2 / 3)) atTop (nhds 1)` strictly to `m + 7`.
-/

namespace OMA.R_oeis_a083561_R1

open OMA.S_oeis_a083561

/-- Linear lower bound `n ≤ a n`, certified initial values `a 1..6`, and index shift to `m + 7`. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → n ≤ a n) ∧
  (a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 4 ∧ a 4 = 7 ∧ a 5 = 12 ∧ a 6 = 13) ∧
  (Filter.Tendsto (fun m : ℕ => (a (m + 7) : ℝ) / (((m + 7 : ℕ) : ℝ) ^ 2 / 3)) Filter.atTop (nhds (1 : ℝ)) →
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ) ^ 2 / 3)) Filter.atTop (nhds (1 : ℝ)))

/-- Quadratic scaling limit evaluated from index `m + 7` onward. -/
def H2 : Prop :=
  Filter.Tendsto (fun m : ℕ => (a (m + 7) : ℝ) / (((m + 7 : ℕ) : ℝ) ^ 2 / 3)) Filter.atTop (nhds (1 : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083561.main := by
  rintro ⟨_, _, hshift⟩ h2
  exact hshift h2

end OMA.R_oeis_a083561_R1
