import OMAReductions.R_oeis_a249112_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 66936.
-/

namespace OMA.R_oeis_a249112_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 33468 < n → n ≤ 66936 → let d := n.sqrt.factorial
    let f := fun k : ℕ => n + k*(k+1)/2
    let C := ((Finset.range (2*d)).filter fun k => (f k).Coprime d).card
    let S := ((Finset.Icc 1 n).filter fun k => (f k).Coprime d).card
    4*n*C ≤ 5*(2*d)*(S-2)

def H2 : Prop :=
  ∀ n : ℕ, 66936 < n → let d := n.sqrt.factorial
    let f := fun k : ℕ => n + k*(k+1)/2
    let C := ((Finset.range (2*d)).filter fun k => (f k).Coprime d).card
    let S := ((Finset.Icc 1 n).filter fun k => (f k).Coprime d).card
    4*n*C ≤ 5*(2*d)*(S-2)

theorem main : H1 → H2 → OMA.R_oeis_a249112_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 66936
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a249112_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
