import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio

-- A056777. The factorization alone gives the sharp size obstruction:
-- j=d=1, r=7, s=11 attain the lower bound before imposing the other tests.
theorem shift_twelve_lower {u r s j d : ℕ} (hr : 7 ≤ r) (hs : 11 ≤ s)
    (hj : 1 ≤ j) (hd : d % 4 = 1) (e : u+12 = r^(2*j) * s^d) : 527 ≤ u := by
  have hd' : 1 ≤ d := by omega
  have h : 7^(2*1) * 11^1 ≤ u+12 := by
    rw [e]
    gcongr <;> omega
  norm_num at h
  omega

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2_H2_R1.H1 := by
  intro u r s j d hu _ _ _ _ _ hr hs _ _ hj hd e
  have := shift_twelve_lower hr hs hj hd e
  omega
