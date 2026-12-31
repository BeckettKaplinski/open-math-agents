import OMAReductions.R_oeis_a383047_R1_H1_R1_H1_R1

/-!
Bisect H1 band [2, 152] at d = 77.
-/

namespace OMA.R_oeis_a383047_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 77 → Squarefree d →
    (∃ X Y : OMA.S_oeis_a383047.quadraticField d, Y ^ 2 = X ^ 3 - 432 ∧ X ≠ 12) →
      OMA.S_oeis_a383047.CountsAgree d

def H2 : Prop :=
  ∀ d : ℕ, 77 < d → d ≤ 152 → Squarefree d →
    (∃ X Y : OMA.S_oeis_a383047.quadraticField d, Y ^ 2 = X ^ 3 - 432 ∧ X ≠ 12) →
      OMA.S_oeis_a383047.CountsAgree d

theorem main : H1 → H2 → OMA.R_oeis_a383047_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 77
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a383047_R1_H1_R1_H1_R1_H1_R1
