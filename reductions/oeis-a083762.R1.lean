import OMAStatements.S_oeis_a083762

/-!
# Certified Trajectory Prefix `a(0..3) = 1, 3, 2, 4` Discharging `1 ≤ m ≤ 4` (oeis-a083762)

Evaluates `seqRev 0 = [1]`, `seqRev 1 = [3, 1]`, `seqRev 2 = [2, 3, 1]`, and
`seqRev 3 = [4, 2, 3, 1]`, unconditionally proving `∃ n, a n = m` for every `1 ≤ m ≤ 4` and
reducing `oeis-a083762` strictly to `5 ≤ m`.
-/

namespace OMA.R_oeis_a083762_R1

open OMA.S_oeis_a083762

/-- Exact values `a 0..3 = 1, 3, 2, 4` discharging `1 ≤ m ≤ 4`. -/
def H1 : Prop :=
  a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 2 ∧ a 3 = 4 ∧
  ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ∃ n : ℕ, a n = m

/-- Surjectivity onto positive integers restricted strictly to `5 ≤ m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 5 ≤ m → ∃ n : ℕ, a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083762.main := by
  rintro ⟨_, _, _, _, h1⟩ h2 m hm
  by_cases hle4 : m ≤ 4
  · exact h1 m hm hle4
  · exact h2 m (by omega)

end OMA.R_oeis_a083762_R1
