import OMAReductions.R_oeis_a176547_R1_H2_R1_H3_R1_H1_R1

/-!
Refine H2 at p = 38617958.
-/

namespace OMA.R_oeis_a176547_R1_H2_R1_H3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 19308979 < p → p ≤ 38617958 → p ≤ 38616958 → p ≤ 77232917 → p.Prime → p % 36 = 1 → (mersenne p).Prime →
    p = 44497 ∨ p = 132049 ∨ p = 13466917 ∨ p = 42643801

def H2 : Prop :=
  ∀ p : ℕ, 38617958 < p → p ≤ 38616958 → p ≤ 77232917 → p.Prime → p % 36 = 1 → (mersenne p).Prime →
    p = 44497 ∨ p = 132049 ∨ p = 13466917 ∨ p = 42643801

theorem main : H1 → H2 → OMA.R_oeis_a176547_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 38617958
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a176547_R1_H2_R1_H3_R1_H1_R1_H2_R1
