import OMAStatements.S_oeis_a290837

open OMA.S_oeis_a290837 PowerSeries Finset

lemma alive (n : ℕ) (hn : 5 ≤ n) : ∀ x y, state n (x,y) := by
  have h1 : ∀ x y, state 1 (x,y) ↔ ¬ (x = 0 ∧ (y = 1 ∨ y = -1) ∨ (x = 1 ∨ x = -1) ∧ y = 0 ∨ x = 0 ∧ y = 0) := by
    simp [state, rule, nbrs]
    grind
  have h2 : ∀ x y, state 2 (x,y) ↔ ¬ ((x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1)) := by
    intro x y; rw [state]; simp [rule, nbrs]
    grind (splits := 16)
  have h3 : ∀ x y, state 3 (x,y) ↔ ¬ (x = 0 ∧ (y = 1 ∨ y = -1) ∨ (x = 1 ∨ x = -1) ∧ y = 0) := by
    intro x y; rw [state]; simp [rule, nbrs]
    grind (splits := 16)
  have h4 : ∀ x y, state 4 (x,y) ↔ ¬ ((x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1) ∨ x = 0 ∧ y = 0) := by
    intro x y; rw [state]; simp [rule, nbrs]
    grind (splits := 16)
  have h5 : ∀ x y, state 5 (x,y) := by
    intro x y; rw [state]; simp [rule, nbrs]
    grind (splits := 16)
  induction n, hn using Nat.le_induction with
  | base => exact h5
  | succ n _ ih =>
    intro x y; rw [state]; simp [rule, nbrs]
    grind (splits := 16)

lemma value (n : ℕ) (hn : 5 ≤ n) : (a n : ℚ) = 2^(n+1)-1 := by
  have s m : ∑ k∈range (m+1), (2:ℚ)^(m-k) = 2^(m+1)-1 := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ']
      simp [ih]
      grind
  simp (disch := omega) [a, alive, s]

lemma v : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 5 ∧ a 3 = 15 ∧ a 4 = 7 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a290837.main := by
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  and_intros
  · ext (_|_|_|_|_|_|_|n) <;> simp (disch := omega) [A, v, value, coeff_X, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
  · intro n hn
    simpa [Nat.add_comm] using value n hn
  · intro n hn
    obtain ⟨m,rfl⟩ : ∃ m, n=m+7 := ⟨n-7, by omega⟩
    qify
    simp (disch := omega) [value]
    grind
