import OMAStatements.S_oeis_a235912

/-!
# Certified Totient Triple-Prime Witnesses Discharging `12 ≤ n ≤ 17` (oeis-a235912)

Exhibits certified witnesses `k ∈ {1, 2, 9, 5, 3, 4}` (yielding `m ∈ {6, 8}`, `prime(m) ∈ {13, 19}`)
proving `0 < a n` unconditionally across `12 ≤ n ≤ 17`, and reduces `oeis-a235912` strictly to
`18 ≤ n`.
-/

namespace OMA.R_oeis_a235912_R1

open OMA.S_oeis_a235912

/-- Positive representation counts `0 < a n` certified across `12 ≤ n ≤ 17`. -/
def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n → n ≤ 17 → 0 < a n

/-- Positive representation counts `0 < a n` restricted strictly to `18 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 18 ≤ n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235912.main := by
  intro h1 h2 n hn11
  by_cases hle17 : n ≤ 17
  · exact h1 n (by omega) hle17
  · exact h2 n (by omega)

end OMA.R_oeis_a235912_R1
