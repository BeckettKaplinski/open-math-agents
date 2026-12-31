import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 band (300, 450] at n = 375.
-/

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1

open Mathoverflow75792

def H1 : Prop :=
  ∀ n x u v a b c : ℕ, 300 < n → n ≤ 375 → 3 ≤ n → 2 ≤ x → 2 ≤ u → u ≤ v →
    x + u*v = 2^n → 2*x < u*v → (x*(u*v))^3 ≤ 3^(2*n-1) →
    Reachable x a → Reachable u b → Reachable v c → 2*n ≤ a+b+c

def H2 : Prop :=
  ∀ n x u v a b c : ℕ, 375 < n → n ≤ 450 → 3 ≤ n → 2 ≤ x → 2 ≤ u → u ≤ v →
    x + u*v = 2^n → 2*x < u*v → (x*(u*v))^3 ≤ 3^(2*n-1) →
    Reachable x a → Reachable u b → Reachable v c → 2*n ≤ a+b+c

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n x u v a b c hlo hhi
  by_cases h : n ≤ 375
  · exact h1 n x u v a b c hlo h
  · exact h2 n x u v a b c (Nat.lt_of_not_ge h) hhi

end OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1
