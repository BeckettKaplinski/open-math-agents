import OMAReductions.R_mo_39801_R1_H1_R1
import Mathlib

theorem OMA.solution :
    OMA.R_mo_39801_R1_H1_R1.H1 := by
  intro D _ _ _ _ _ u v _ _ hzero _ _ _
  dsimp only
  rcases hzero with huim | hvim | hure | hvre
  · refine ⟨!![1, 0; 0, 0], ?_, ?_⟩
    · intro h0
      have := congrFun (congrFun h0 0) 0
      norm_num at this
    · simp [huim]
  · refine ⟨!![0, 0; 1, 0], ?_, ?_⟩
    · intro h0
      have := congrFun (congrFun h0 1) 0
      norm_num at this
    · simp [hvim]
  · refine ⟨!![0, 1; 0, 0], ?_, ?_⟩
    · intro h0
      have := congrFun (congrFun h0 0) 1
      norm_num at this
    · simp [hure]
  · refine ⟨!![0, 0; 0, 1], ?_, ?_⟩
    · intro h0
      have := congrFun (congrFun h0 1) 1
      norm_num at this
    · simp [hvre]
