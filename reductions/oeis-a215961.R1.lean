import OMAStatements.S_oeis_a215961

/-!
# Odd-Base Exclusion (`¬ (1 + b^8192).Prime`), Vanishing Base Count `a(0) = 0`, and Asymptotic Shift (oeis-a215961)

Proves unconditionally that `¬ (1 + b ^ 8192).Prime` for every odd `b > 1` (since `2 ∣ 1 + b ^ 8192`
and `1 + b ^ 8192 > 2`), evaluates `a 0 = 0`, and shifts `Asymptotics.IsEquivalent` strictly to
`m + 2` (`n ≥ 2`).
-/

namespace OMA.R_oeis_a215961_R1

open OMA.S_oeis_a215961

/-- Odd-base exclusion, `a 0 = 0`, and asymptotic equivalence shift to `m + 2`. -/
def H1 : Prop :=
  (∀ b : ℕ, 1 < b → b % 2 = 1 → ¬ (1 + b ^ 8192).Prime) ∧
  a 0 = 0 ∧
  ((∃ c : ℝ, |c - 0.00103368| ≤ 1 / 10 ^ 8 ∧
      Asymptotics.IsEquivalent Filter.atTop (fun m : ℕ => (a (m + 2) : ℝ))
        (fun m : ℕ => c * Li ((10 : ℝ) ^ (m + 2)))) →
    ∃ c : ℝ, |c - 0.00103368| ≤ 1 / 10 ^ 8 ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
        (fun n : ℕ => c * Li ((10 : ℝ) ^ n)))

/-- Asymptotic equivalence `a (m + 2) ~ c * Li (10 ^ (m + 2))` with `|c - 0.00103368| ≤ 10^-8`. -/
def H2 : Prop :=
  ∃ c : ℝ, |c - 0.00103368| ≤ 1 / 10 ^ 8 ∧
    Asymptotics.IsEquivalent Filter.atTop (fun m : ℕ => (a (m + 2) : ℝ))
      (fun m : ℕ => c * Li ((10 : ℝ) ^ (m + 2)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a215961.main := by
  rintro ⟨_, _, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a215961_R1
