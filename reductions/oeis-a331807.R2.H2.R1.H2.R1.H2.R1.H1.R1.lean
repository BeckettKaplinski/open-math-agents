import OMAReductions.R_oeis_a331807_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (648, 1296] at n = 972.
-/

namespace OMA.R_oeis_a331807_R2_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a331807

def H1 : Prop :=
  ∀ n : ℕ, 648 < n → n ≤ 972 → n - 1 ≤ ((Finset.range (n ^ 3)).filter fun p =>
      (Nat.digits n p).reverse = Nat.digits n p ∧ n < p ∧ p.Prime).card

def H2 : Prop :=
  ∀ n : ℕ, 972 < n → n ≤ 1296 → n - 1 ≤ ((Finset.range (n ^ 3)).filter fun p =>
      (Nat.digits n p).reverse = Nat.digits n p ∧ n < p ∧ p.Prime).card

theorem main : H1 → H2 → OMA.R_oeis_a331807_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 972
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a331807_R2_H2_R1_H2_R1_H2_R1_H1_R1
