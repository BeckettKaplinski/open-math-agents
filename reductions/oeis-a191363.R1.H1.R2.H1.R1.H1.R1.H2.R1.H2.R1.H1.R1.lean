import OMAReductions.R_oeis_a191363_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (600, 1200] at m = 900.
-/

namespace OMA.R_oeis_a191363_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ m p : ℕ, 600 < m → m ≤ 900 → 1 < m → Odd m → p.Prime → p%16 = 3 → p.Coprime m →
    IsSquare m → (2*m-sigma 1 m)%4 = 1 →
    (¬ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ m = q^e) →
    (p+1)*sigma 1 m+2 ≠ 2*(p*m)

def H2 : Prop :=
  ∀ m p : ℕ, 900 < m → m ≤ 1200 → 1 < m → Odd m → p.Prime → p%16 = 3 → p.Coprime m →
    IsSquare m → (2*m-sigma 1 m)%4 = 1 →
    (¬ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ m = q^e) →
    (p+1)*sigma 1 m+2 ≠ 2*(p*m)

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m p hlo hhi
  by_cases h : m ≤ 900
  · exact h1 m p hlo h
  · exact h2 m p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a191363_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
