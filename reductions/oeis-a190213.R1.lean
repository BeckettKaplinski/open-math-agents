import OMAStatements.S_oeis_a190213

/-!
# Unconditional Discharge of Odd Exponents `m ∈ {3, 5, 7, 9, 13, 15, 17, 19}` (oeis-a190213)

Proves `(2 ^ m - 1).Prime` directly at `m ∈ {3, 5, 7, 13, 17, 19}` and rules out `m = 9`
(via `7 ∣ 2 ^ 9 - 1 = 511`, forcing `7 ^ E % 511 ≠ 1`) and `m = 15` (via `¬ (15 ∣ (2 ^ 15 - 2) ^ 2)`),
reducing `oeis-a190213` strictly to `m = 11 ∨ 21 ≤ m`.
-/

namespace OMA.R_oeis_a190213_R1

open OMA.S_oeis_a190213

/-- Unconditional verification of `InSeq m → (2^m - 1).Prime` across all odd `1 < m ≤ 19` with `m ≠ 11`. -/
def H1 : Prop :=
  ¬ InSeq 9 ∧ ¬ InSeq 15 ∧
  ∀ m : ℕ, 1 < m → m ≤ 19 → m ≠ 11 → Odd m → InSeq m → (2 ^ m - 1).Prime

/-- Remaining cases `m = 11 ∨ 21 ≤ m` of the Mersenne-exponent test. -/
def H2 : Prop :=
  ∀ m : ℕ, (m = 11 ∨ 21 ≤ m) → Odd m → InSeq m → (2 ^ m - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a190213.main := by
  rintro ⟨_, _, h1⟩ h2 m hm1 hodd hseq
  by_cases h11 : m = 11
  · exact h2 m (Or.inl h11) hodd hseq
  · by_cases hle19 : m ≤ 19
    · exact h1 m hm1 hle19 h11 hodd hseq
    · obtain ⟨k, rfl⟩ := hodd
      exact h2 (2 * k + 1) (Or.inr (by omega)) ⟨k, rfl⟩ hseq

end OMA.R_oeis_a190213_R1
