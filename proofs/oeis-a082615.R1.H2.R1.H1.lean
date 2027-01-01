import OMAReductions.R_oeis_a082615_R1_H2_R1
import Mathlib

open OMA.S_oeis_a082615 (IsPal IsPalPrime next)
open OMA.A082615 (next_eq_of o_2)

theorem OMA.solution :
    OMA.R_oeis_a082615_R1_H2_R1.H1 := by
  have he99 : next 99 = 111 := by
    refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
    intro z h1 h2 h3 h4
    interval_cases z <;> first
      | exact absurd h3 (by unfold IsPal; decide)
      | exact absurd h4 (by unfold IsPalPrime IsPal; decide)
  have he111 : next 111 = 141 := by
    refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
    intro z h1 h2 h3 h4
    interval_cases z <;> first
      | exact absurd h3 (by unfold IsPal; decide)
      | exact absurd h4 (by unfold IsPalPrime IsPal; decide)
  have he141 : next 141 = 171 := by
    refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
    intro z h1 h2 h3 h4
    interval_cases z <;> first
      | exact absurd h3 (by unfold IsPal; decide)
      | exact absurd h4 (by unfold IsPalPrime IsPal; decide)
  have he171 : next 171 = 222 := by
    refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
    intro z h1 h2 h3 h4
    interval_cases z <;> first
      | exact absurd h3 (by unfold IsPal; decide)
      | exact absurd h4 (by unfold IsPalPrime IsPal; decide)
  have he101 : next 101 = 202 := by
    refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
    intro z h1 h2 h3 h4
    interval_cases z <;> first
      | exact absurd h3 (by unfold IsPal; decide)
      | exact absurd h4 (by unfold IsPalPrime IsPal; decide)
  have he202 : next 202 = 212 := by
    refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
    intro z h1 h2 h3 h4
    interval_cases z <;> first
      | exact absurd h3 (by unfold IsPal; decide)
      | exact absurd h4 (by unfold IsPalPrime IsPal; decide)
  have he212 : next 212 = 222 := by
    refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
    intro z h1 h2 h3 h4
    interval_cases z <;> first
      | exact absurd h3 (by unfold IsPal; decide)
      | exact absurd h4 (by unfold IsPalPrime IsPal; decide)
  intro x hx100 hx110 hpal _
  have hx101 : x = 101 := by
    interval_cases x <;> first
      | rfl
      | exact absurd hpal (by unfold IsPal; decide)
  subst hx101
  refine ⟨3, 15, ?_⟩
  have hleft : next^[3] 101 = 222 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, he101, he202, he212]
  have hright : next^[15] 2 = 222 := by
    have h15 : (15 : ℕ) = 4 + 11 := rfl
    rw [h15, Function.iterate_add_apply, o_2]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, he99, he111, he141, he171]
  exact hleft.trans hright.symm
