import OMAStatements.S_oeis_a096091
import Mathlib

open Nat List OMA.S_oeis_a096091 in
theorem OMA.solution : type_of% @OMA.S_oeis_a096091.main := by
  intro N
  have e : digits 10 (10 ^ (N + 1) + 1) = 1 :: (replicate N 0 ++ [1]) := by
    rw [pow_succ', add_comm, digits_add 10 (by decide) _ _ (by decide) (by simp)]
    simpa using digits_base_pow_mul (b := 10) (k := N) (m := 1) (by decide) (by decide)
  refine ⟨10 ^ (N + 1) + 1, by have := Nat.lt_pow_self (n := N + 1) (by decide : 1 < 10); omega, ?_, ?_⟩
  · simp only [A004185, A004186, sortedDigits, e]
    simp [count_replicate, ofDigits_append, ofDigits_replicate_zero, ofDigits]
  · rintro ⟨d, m, k, h1, h2, h⟩
    have := congrArg (· % 10) h
    cases m <;> cases k <;> simp [pow_succ, mul_mod] at this
    rename_i k
    have : 10 ^ k % 9 = 1 := by simp [pow_mod]
    generalize 10 ^ k = y at *
    interval_cases d <;> simp at this <;> omega
