import OMAStatements.S_oeis_a206332_c2

/-!
Proof for oeis-a206332-c2.

Known result: @chalu72 published a proof, https://github.com/lefttosolve2/open-math-agents/issues/354213. This proof was written
independently.

Idea: the word of `m` starts with the second binary digit of `N = m + 1`. Passing from `N` to `N / 2` changes neither this digit
(for `N >= 4`) nor the property of being `A092754(n) + 1`, because `A(2n) + 1 = 2 (A(n) + 1)` and `A(2n+1) + 1 = 2 (A(n) + 1) + 1`.
-/

open OMA.S_oeis_a206332_c2

namespace OMA.P_oeis_a206332_c2

lemma A_rec (n : ℕ) (hn : 2 ≤ n) : A092754 n = if n % 2 = 0 then 2 * A092754 (n / 2) + 1 else 2 * A092754 (n / 2) + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [A092754]

lemma A_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ A092754 n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [A092754]
  · rw [A_rec n h]; split_ifs <;> omega

/-- The second binary digit of `N` is 0 exactly for `N = A092754(n) + 1`. -/
lemma key (N : ℕ) : 2 ≤ N → ((Nat.digits 2 N).reverse.tail.head? = some 1 ↔ ¬ ∃ n, 1 ≤ n ∧ A092754 n + 1 = N) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    by_cases h4 : N < 4
    · obtain rfl | rfl : N = 2 ∨ N = 3 := by omega
      · refine iff_of_false (by norm_num) (not_not.mpr ⟨1, le_rfl, by rw [A092754]⟩)
      · refine iff_of_true (by norm_num) ?_
        rintro ⟨n, h1, h2⟩
        rcases Nat.lt_or_ge n 2 with h | h
        · obtain rfl : n = 1 := by omega
          rw [A092754] at h2; omega
        · have := A_pos (n / 2) (by omega)
          rw [A_rec n h] at h2; split_ifs at h2 <;> omega
    · have e : (Nat.digits 2 N).reverse.tail.head? = (Nat.digits 2 (N / 2)).reverse.tail.head? := by
        have l : 2 ≤ (Nat.digits 2 (N / 2)).reverse.length := by
          rw [List.length_reverse, Nat.digits_def' (by norm_num) (show 0 < N / 2 by omega),
            Nat.digits_def' (by norm_num) (show 0 < N / 2 / 2 by omega)]
          simp
        rw [Nat.digits_def' (by norm_num) (show 0 < N by omega), List.reverse_cons]
        generalize (Nat.digits 2 (N / 2)).reverse = L at l ⊢
        rcases L with _ | ⟨x, _ | ⟨y, t⟩⟩
        · simp at l
        · simp at l
        · rfl
      rw [e, ih (N / 2) (by omega) (by omega)]
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨n, h1, h2⟩
        refine ⟨2 * n + N % 2, by omega, ?_⟩
        rw [A_rec _ (by omega), show (2 * n + N % 2) / 2 = n by omega]
        split_ifs <;> omega
      · rintro ⟨n, h1, h2⟩
        have g : 2 ≤ n := by
          by_contra q
          obtain rfl : n = 1 := by omega
          rw [A092754] at h2; omega
        refine ⟨n / 2, by omega, ?_⟩
        rw [A_rec n g] at h2
        split_ifs at h2 <;> omega

theorem result : A206332 = {m : ℕ | 0 < m ∧ (word m).head? = some 1} := by
  ext m
  simp only [A206332, Set.mem_setOf_eq, word]
  refine and_congr_right fun hm => ?_
  rw [key (m + 1) (by omega)]
  constructor
  · rintro h ⟨n, h1, h2⟩; exact h n h1 (by omega)
  · intro h n h1 h2; exact h ⟨n, h1, by rw [h2]⟩

end OMA.P_oeis_a206332_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a206332_c2.main :=
  OMA.P_oeis_a206332_c2.result
