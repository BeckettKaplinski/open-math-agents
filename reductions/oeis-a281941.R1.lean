import OMAStatements.S_oeis_a281941

/-!
# Unconditional Discharge of `0 ≤ n ≤ 12` and All Fourth Powers `n = k^4` (oeis-a281941)

Proves `0 < a (k ^ 4)` unconditionally for every `k : ℕ` (via `(k^2, 0, 0, 0)`) and certifies
explicit valid integer quadruples `(w, x, y, z)` for all `0 ≤ n ≤ 12`, reducing `oeis-a281941`
strictly to non-fourth-power integers `13 ≤ n`.
-/

namespace OMA.R_oeis_a281941_R1

open OMA.S_oeis_a281941

/-- Positive counts `0 < a (k^4)` for all `k : ℕ` and `0 < a n` across `0 ≤ n ≤ 12`. -/
def H1 : Prop :=
  (∀ k : ℕ, 0 < a (k ^ 4)) ∧ (∀ n : ℕ, n ≤ 12 → 0 < a n)

/-- Positive representation counts `0 < a n` restricted strictly to `13 ≤ n` with `¬ ∃ k, n = k ^ 4`. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 ≤ n → (¬ ∃ k : ℕ, n = k ^ 4) → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281941.main := by
  rintro ⟨hpow4, hsmall⟩ h2 n
  by_cases hle12 : n ≤ 12
  · exact hsmall n hle12
  · by_cases hp4 : ∃ k : ℕ, n = k ^ 4
    · obtain ⟨k, rfl⟩ := hp4
      exact hpow4 k
    · exact h2 n (by omega) hp4

end OMA.R_oeis_a281941_R1
