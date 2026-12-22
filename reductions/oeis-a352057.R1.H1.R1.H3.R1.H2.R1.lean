import OMAReductions.R_oeis_a352057_R1_H1_R1_H3_R1

namespace OMA.R_oeis_a352057_R1_H1_R1_H3_R1_H2_R1

open OMA.S_oeis_a352057

def H1 : Prop :=
  ∀ k u : ℕ, 10 ^ 7 ≤ u → u < 3 * 10 ^ 7 → u % 10 = 3 → NonzeroDigitsAre u 3 →
    (5 ^ (k + 1) - 1) ^ 2 ≤ 320 * (10 ^ k * u) + 1 →
    ∀ y : ℕ, y ^ 2 ≠ 320 * (10 ^ k * u) + 1

def H2 : Prop :=
  ∀ k u : ℕ, 3 * 10 ^ 7 ≤ u → u % 10 = 3 → NonzeroDigitsAre u 3 →
    (5 ^ (k + 1) - 1) ^ 2 ≤ 320 * (10 ^ k * u) + 1 →
    ∀ y : ℕ, y ^ 2 ≠ 320 * (10 ^ k * u) + 1

theorem main : H1 → H2 → OMA.R_oeis_a352057_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 k u hu hmod hdig hlo y
  by_cases hlt : u < 3 * 10 ^ 7
  · exact h1 k u hu hlt hmod hdig hlo y
  · exact h2 k u (by omega) hmod hdig hlo y

end OMA.R_oeis_a352057_R1_H1_R1_H3_R1_H2_R1
