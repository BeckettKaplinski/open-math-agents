import OMAReductions.R_oeis_a031932_R1_H2_R1

-- Step oeis-a031932.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a031932.R1.H2.R1
-- Credit: @Qnia28
-- The first two entries of https://oeis.org/A031932 are checked from the gap definition.

open OMA.S_oeis_a031932

local instance : DecidablePred IsTerm := by
  intro p
  apply decidable_of_iff (p.Prime ∧ (p + 14).Prime ∧ ∀ j : Fin 13, ¬ (p + j.val + 1).Prime)
  unfold IsTerm
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h q hp hq
    obtain ⟨j, hj, rfl⟩ : ∃ j < 13, q = p + j + 1 := ⟨q - p - 1, by omega, by omega⟩
    exact h ⟨j, hj⟩
  · intro h j
    exact h _ (by omega) (by omega)

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a031932_R1_H2_R1.H1 := by
  rintro n _ rfl
  have first := Nat.nth_count (show IsTerm 113 by decide +kernel)
  have second := Nat.nth_count (show IsTerm 293 by decide +kernel)
  rw [show Nat.count IsTerm 113 = 0 by decide +kernel] at first
  rw [show Nat.count IsTerm 293 = 1 by decide +kernel] at second
  rw [Nat.sub_self, first, second]
  norm_num [Real.rpow_ofNat]

