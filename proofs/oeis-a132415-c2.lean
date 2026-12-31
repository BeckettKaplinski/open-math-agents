import OMAStatements.S_oeis_a132415_c2

open Finset OMA.S_oeis_a132415_c2

private theorem count_eq (k n : ℕ) :
    (∑ s ∈ (Icc 1 k).powerset, if ∑ i ∈ s, i ^ 2 = n then 1 else 0) = b k n := by
  induction k generalizing n with
  | zero =>
    have empty : Icc 1 (0 : ℕ) = ∅ := by simp
    rw [empty, powerset_empty, sum_singleton, sum_empty, b]
    cases n <;> rfl
  | succ k ih =>
    have fresh : k + 1 ∉ Icc 1 k := by simp
    have step : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    -- 按是否使用最大平方拆分，第二组去掉该平方后计数。
    rw [step, sum_powerset_insert fresh, ih n, b]
    congr 1
    by_cases h : (k + 1)^2 ≤ n
    · rw [if_pos h, ← ih (n - (k + 1)^2)]
      refine sum_congr rfl ?_
      intro s hs
      have ht : k + 1 ∉ s := fun hm => fresh (mem_powerset.mp hs hm)
      rw [sum_insert ht]
      simp only [show ((k + 1)^2 + ∑ i ∈ s, i ^ 2 = n) ↔
        (∑ i ∈ s, i ^ 2 = n - (k + 1)^2) by omega]
    · rw [if_neg h]
      apply sum_eq_zero
      intro s hs
      have ht : k + 1 ∉ s := fun hm => fresh (mem_powerset.mp hs hm)
      rw [sum_insert ht, if_neg (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a132415_c2.main := by
  have eqn : ∀ n, ways n = A033461 n := by
    intro n
    unfold ways A033461
    rw [card_filter, count_eq]
  refine ⟨eqn, ?_, ?_⟩
  · intro n
    rw [eqn]
    cases n with
    | zero => decide
    | succ n => simp
  · simp only [eqn]
    set_option maxHeartbeats 4000000 in
      decide +kernel
