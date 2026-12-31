import OMAReductions.R_oeis_a176547_R1_H2_R1_H3_R1_H1_R1

/-!
Bisect H1 band (1000, 19308979] at p = 9654989.
-/

namespace OMA.R_oeis_a176547_R1_H2_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, 1000 < p → p ≤ 9654989 → p ≤ 77232917 → p.Prime → p % 36 = 1 → (mersenne p).Prime →
    p = 44497 ∨ p = 132049 ∨ p = 13466917 ∨ p = 42643801

def H2 : Prop :=
  ∀ p : ℕ, 9654989 < p → p ≤ 19308979 → p ≤ 77232917 → p.Prime → p % 36 = 1 → (mersenne p).Prime →
    p = 44497 ∨ p = 132049 ∨ p = 13466917 ∨ p = 42643801

theorem main : H1 → H2 → OMA.R_oeis_a176547_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 p hlo hhi
  by_cases h : p ≤ 9654989
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a176547_R1_H2_R1_H3_R1_H1_R1_H1_R1
