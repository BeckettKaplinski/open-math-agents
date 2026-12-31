import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H1_R1_H2_R1_H2_R1_H1_R1

open Mathoverflow75792

def H1 : Prop :=
  ∀ n a x d y z i j k l e : ℕ, 300 < n → n ≤ 450 → 1 ≤ a → a < x → 1 ≤ d → d < y →
    ((a+x)%8 = 5 ∨ (a+x)%8 = 7) → 5 ≤ d+y → 1+(a+x)*(d+y)*z = 2^n →
    8*(i+k+2) < n → Reachable a i → Reachable x j → Reachable d k → Reachable y l →
    (Reachable z e ∨ (z=1 ∧ e=0)) → 2*n ≤ 1+i+j+k+l+e

def H2 : Prop :=
  ∀ n a x d y z i j k l e : ℕ, 450 < n → n ≤ 600 → 1 ≤ a → a < x → 1 ≤ d → d < y →
    ((a+x)%8 = 5 ∨ (a+x)%8 = 7) → 5 ≤ d+y → 1+(a+x)*(d+y)*z = 2^n →
    8*(i+k+2) < n → Reachable a i → Reachable x j → Reachable d k → Reachable y l →
    (Reachable z e ∨ (z=1 ∧ e=0)) → 2*n ≤ 1+i+j+k+l+e

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n a x d y z i j k l e hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n a x d y z i j k l e hlo h
  · exact h2 n a x d y z i j k l e (Nat.lt_of_not_ge h) hhi

end OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H1_R1_H2_R1_H2_R1_H1_R1
