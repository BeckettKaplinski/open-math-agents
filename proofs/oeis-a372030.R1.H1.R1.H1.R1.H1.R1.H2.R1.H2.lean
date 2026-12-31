import OMAReductions.R_oeis_a372030_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a372030.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a372030.R1.H1.R1.H1.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- H2 := ∀ v : ℕ, 300 < v → v ≤ 300 → (∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) →     (∀ n : ℕ, 0 < n → a n ≠ v) →     ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ ∃ m : ℕ, v < m ∧ m ≤ a k + v ∧ m ∉ terms (k - 1)

theorem OMA.solution : OMA.R_oeis_a372030_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro v lower upper
  exact (Nat.not_lt_of_ge upper lower).elim
