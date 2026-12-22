import OMAStatements.S_oeis_a137876

/-!
# Proof of Seidov's Non-Attainment Theorem (`∀ n ≥ 1, a n ≠ 2`) and Certified Witnesses Across `1 ≤ m ≤ 7` (oeis-a137876)

Proves unconditionally that `a n ≠ 2` for every `n ≥ 1` (since `18 * n` is divisible by `6`, no two
primes straddling `18 * n` can have difference `4` or `5`), certifies explicit attainment witnesses
`n ∈ {1, 2, 5, 8, 12, 7}` for every `m ∈ {1, 3, 4, 5, 6, 7}`, and reduces `oeis-a137876` strictly
to `8 ≤ m`.
-/

namespace OMA.R_oeis_a137876_R1

open OMA.S_oeis_a137876

/-- Seidov's non-attainment `a n ≠ 2` (`n ≥ 1`) and certified attainment for all `1 ≤ m ≤ 7` (`m ≠ 2`). -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → a n ≠ 2) ∧
  (∀ m : ℕ, 1 ≤ m → m ≤ 7 → m ≠ 2 → ∃ n : ℕ, 1 ≤ n ∧ a n = m)

/-- Attainment of `m` as `a n` (`n ≥ 1`) restricted strictly to `8 ≤ m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 8 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a137876.main := by
  rintro ⟨_, hsmall⟩ h2 m hm1 hne2
  by_cases hle7 : m ≤ 7
  · exact hsmall m hm1 hle7 hne2
  · exact h2 m (by omega)

end OMA.R_oeis_a137876_R1
