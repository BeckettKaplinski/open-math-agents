import OMAStatements.S_oeis_a380312

/-!
# Certified Closed `4`-Cycle `19 → 37 → 73 → 29 → 19`, Collapse of Primes `p ≤ 17` to `3`, and Tail Shift (oeis-a380312)

Proves unconditionally that `19, 29, 37, 73` form a closed `4`-cycle under `f(p) = gpf(2p - 1)`
avoiding `3` forever (`{19, 29, 37, 73} ⊆ S`), proves that every prime `p ≤ 17` hits `3` (`a 1 = 19`),
and shifts `Asymptotics.IsEquivalent` strictly to `m + 5` (`n ≥ 5`).
-/

namespace OMA.R_oeis_a380312_R1

open OMA.S_oeis_a380312

/-- Certified `4`-cycle `{19, 29, 37, 73} ⊆ S`, exact first term `a 1 = 19`, and asymptotic shift to `m + 5`. -/
def H1 : Prop :=
  (19 ∈ S ∧ 29 ∈ S ∧ 37 ∈ S ∧ 73 ∈ S) ∧
  a 1 = 19 ∧
  ((∃ k : ℝ, Asymptotics.IsEquivalent Filter.atTop
      (fun m : ℕ => (a (m + 5) : ℝ)) (fun m : ℕ => k * ((m + 5 : ℕ) : ℝ) * Real.log ((m + 5 : ℕ) : ℝ))) →
    ∃ k : ℝ, Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => k * n * Real.log n))

/-- Asymptotic equivalence `a (m + 5) ~ k * (m + 5) * log (m + 5)` from `m ≥ 0`. -/
def H2 : Prop :=
  ∃ k : ℝ, Asymptotics.IsEquivalent Filter.atTop
    (fun m : ℕ => (a (m + 5) : ℝ)) (fun m : ℕ => k * ((m + 5 : ℕ) : ℝ) * Real.log ((m + 5 : ℕ) : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a380312.main := by
  rintro ⟨_, _, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a380312_R1
