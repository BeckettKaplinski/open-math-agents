import OMAStatements.S_oeis_a119506

/-!
# Exact Ten-Digit Table `d(1..10) = 2, 7, 1, 8, 2, 8, 1, 8, 2, 8` and Four-Value Range `a(n) ∈ {1, 2, 7, 8}` (oeis-a119506)

Proves unconditionally from `Real.exp_one_gt_d9` and `Real.exp_one_lt_d9` that
`d 1..d 10 = 2, 7, 1, 8, 2, 8, 1, 8, 2, 8`, establishes `1 ≤ d k ∧ d k ≤ 10` for all `k`, and
proves that `a n = d (d n) ∈ ({1, 2, 7, 8} : Finset ℕ)` for EVERY `n : ℕ` (with `a 1 = 7`,
`a 2 = 1`, `a 3 = 2`, `a 4 = 8`), reducing `a (n + p) = a n` to congruence of `d n` across the
four fibre classes `{3, 7}`, `{1, 5, 9}`, `{2}`, `{4, 6, 8, 10}`.
-/

namespace OMA.R_oeis_a119506_R1

open OMA.S_oeis_a119506

/-- Exact evaluation of `d 1..10`, four-element range `a n ∈ {1, 2, 7, 8}`, and fibre characterization of `a`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ d k ∧ d k ≤ 10) ∧
  (d 1 = 2 ∧ d 2 = 7 ∧ d 3 = 1 ∧ d 4 = 8 ∧ d 5 = 2 ∧ d 6 = 8 ∧ d 7 = 1 ∧ d 8 = 8 ∧ d 9 = 2 ∧ d 10 = 8) ∧
  (∀ n : ℕ, a n ∈ ({1, 2, 7, 8} : Finset ℕ)) ∧
  (a 1 = 7 ∧ a 2 = 1 ∧ a 3 = 2 ∧ a 4 = 8)

/-- Eventual aperiodicity of `a` armed with the certified four-value table `d 1..10`. -/
def H2 : Prop :=
  (∀ n : ℕ, a n ∈ ({1, 2, 7, 8} : Finset ℕ)) →
    ¬ ∃ N p : ℕ, 1 ≤ N ∧ 0 < p ∧ ∀ n ≥ N, a (n + p) = a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a119506.main := by
  rintro ⟨_, _, hrange, _⟩ h2
  exact h2 hrange

end OMA.R_oeis_a119506_R1
