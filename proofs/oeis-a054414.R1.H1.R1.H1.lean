import OMAReductions.R_oeis_a054414_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- The digit in the nines place is zero even without the residue filter. -/

theorem OMA.solution : OMA.R_oeis_a054414_R1_H1_R1.H1 := by
  intro k _ _ hk
  subst k
  have h : 2 < (Nat.digits 3 (2 ^ 1024)).length :=
    (Nat.lt_digits_length_iff (by decide) _).mpr (by decide +kernel)
  have hz : (Nat.digits 3 (2 ^ 1024))[2] = 0 := by
    rw [← List.getD_eq_getElem _ 0 h, Nat.getD_digits _ _ (by decide)]
    decide +kernel
  exact hz ▸ List.getElem_mem h
