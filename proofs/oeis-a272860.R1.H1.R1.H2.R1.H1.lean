import OMAReductions.R_oeis_a272860_R1_H1_R1_H2_R1
import Mathlib

set_option maxRecDepth 50000 in
theorem OMA.solution :
    OMA.R_oeis_a272860_R1_H1_R1_H2_R1.H1 := by
  have hpi7 : Nat.primeCounting 7 = 4 := by decide +kernel
  have hpi113 : Nat.primeCounting 113 = 30 := by decide +kernel
  have hp113 : Nat.Prime 113 := by norm_num
  intro bound hlt
  refine ⟨7, 113, 113, by norm_num, by omega, le_rfl, by omega, ?_, ?_, ?_⟩
  · rw [hpi7, hpi113]
  · rw [hpi7, hpi113]
  · intro j ℓ hlo hhi hℓ _ hsq hdvd
    rw [hpi7] at hlo hhi hsq hdvd
    have hj : j = 30 := by omega
    rw [hj] at hsq hdvd
    change ℓ ∣ 113 at hdvd
    rcases (hp113.dvd_iff_eq hℓ.ne_one).mp hdvd with rfl
    nlinarith
