import OMAReductions.R_oeis_a276141_R1

-- Credit: @PaulClark4AWC

open OMA.S_oeis_a276141

theorem OMA.solution : OMA.R_oeis_a276141_R1.H1 := by
  -- the only even prime is 2, whose sequence trivially meets itself at index 0
  intro p hev hp
  have h2 : p = 2 := (hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hev)).resolve_left
    (by norm_num) |>.symm
  subst h2
  refine ⟨0, 0, rfl, ?_, ?_⟩ <;>
  · intro k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp [s]
