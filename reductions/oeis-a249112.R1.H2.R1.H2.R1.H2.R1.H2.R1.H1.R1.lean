import OMAReductions.R_oeis_a249112_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (16734, 33468] at n = 25101.
-/

namespace OMA.R_oeis_a249112_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 16734 < n → n ≤ 25101 → let d := n.sqrt.factorial
    let f := fun k : ℕ => n + k*(k+1)/2
    let C := ((Finset.range (2*d)).filter fun k => (f k).Coprime d).card
    let P := (Finset.Ioc n.sqrt n).filter Nat.Prime
    let B := ∑ p ∈ P, ((Finset.Icc 1 n).filter fun k =>
      (f k).Coprime d ∧ p*p ≤ f k ∧ p ∣ f k).card
    5*(2*d)*B ≤ 4*n*C

def H2 : Prop :=
  ∀ n : ℕ, 25101 < n → n ≤ 33468 → let d := n.sqrt.factorial
    let f := fun k : ℕ => n + k*(k+1)/2
    let C := ((Finset.range (2*d)).filter fun k => (f k).Coprime d).card
    let P := (Finset.Ioc n.sqrt n).filter Nat.Prime
    let B := ∑ p ∈ P, ((Finset.Icc 1 n).filter fun k =>
      (f k).Coprime d ∧ p*p ≤ f k ∧ p ∣ f k).card
    5*(2*d)*B ≤ 4*n*C

theorem main : H1 → H2 → OMA.R_oeis_a249112_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 25101
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a249112_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
