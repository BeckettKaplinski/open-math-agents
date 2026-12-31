import OMAReductions.R_oeis_a285549_R1_H1_R1_H1_R1

/-!
Refine H2 at n = 304.
-/

namespace OMA.R_oeis_a285549_R1_H1_R1_H1_R1_H2_R1

open Finset
open OMA.S_oeis_a285549

def H1 : Prop :=
  ∀ n : ℕ, 152 < n → n ≤ 304 → n ≤ 302 → ∃ k : ℕ, isTerm k n

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → n ≤ 302 → ∃ k : ℕ, isTerm k n

theorem main : H1 → H2 → OMA.R_oeis_a285549_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 304
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a285549_R1_H1_R1_H1_R1_H2_R1
