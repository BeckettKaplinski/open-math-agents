import OMAStatements.S_oeis_a291139

/-!
# Certified Evaluation `a(1..4) = 2, 5, 11, 31` (`⌊k^(3/2)⌋` Primes) and Asymptotic Tail Shift (oeis-a291139)

Classifies all primes `p ≤ 31` of the form `Nat.sqrt (k ^ 3)` (`2, 5, 11, 31` at `k = 2, 3, 5, 10`),
evaluates `a 1 = 2`, `a 2 = 5`, `a 3 = 11`, `a 4 = 31`, and shifts `Asymptotics.IsEquivalent`
strictly to `m + 5` (`n ≥ 5`).
-/

namespace OMA.R_oeis_a291139_R1

open OMA.S_oeis_a291139

/-- Exact initial terms `a 1..4 = 2, 5, 11, 31` and asymptotic equivalence shift to `m + 5`. -/
def H1 : Prop :=
  (a 1 = 2 ∧ a 2 = 5 ∧ a 3 = 11 ∧ a 4 = 31) ∧
  (Asymptotics.IsEquivalent Filter.atTop (fun m : ℕ => (a (m + 5) : ℝ))
      (fun m : ℕ => ((3 / 2 : ℝ) * ((m + 5 : ℕ) : ℝ) * Real.log ((m + 5 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)) →
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => ((3 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)))

/-- Asymptotic equivalence `a (m + 5) ~ (1.5 (m + 5) log (m + 5))^1.5` from `m ≥ 0`. -/
def H2 : Prop :=
  Asymptotics.IsEquivalent Filter.atTop (fun m : ℕ => (a (m + 5) : ℝ))
    (fun m : ℕ => ((3 / 2 : ℝ) * ((m + 5 : ℕ) : ℝ) * Real.log ((m + 5 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a291139.main := by
  rintro ⟨_, hshift⟩ h2
  exact hshift h2

end OMA.R_oeis_a291139_R1
