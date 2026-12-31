import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1

open Mathoverflow75792

def H1 : Prop :=
  ∀ n a x d y z i j k l e : ℕ, 600 < n → n ≤ 1200 → 1 ≤ a → a < x → 1 ≤ d → d < y →
    ((a+x)%8 = 5 ∨ (a+x)%8 = 7) → 5 ≤ d+y → 1+(a+x)*(d+y)*z = 2^n →
    8*(i+k+2) < n → Reachable a i → Reachable x j → Reachable d k → Reachable y l →
    (Reachable z e ∨ (z=1 ∧ e=0)) → 2*n ≤ 1+i+j+k+l+e

def H2 : Prop :=
  ∀ n a x d y z i j k l e : ℕ, 1200 < n → 1 ≤ a → a < x → 1 ≤ d → d < y →
    ((a+x)%8 = 5 ∨ (a+x)%8 = 7) → 5 ≤ d+y → 1+(a+x)*(d+y)*z = 2^n →
    8*(i+k+2) < n → Reachable a i → Reachable x j → Reachable d k → Reachable y l →
    (Reachable z e ∨ (z=1 ∧ e=0)) → 2*n ≤ 1+i+j+k+l+e

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n a x d y z i j k l e hlo
  by_cases h : n ≤ 1200
  · exact h1 n a x d y z i j k l e hlo h
  · exact h2 n a x d y z i j k l e (Nat.lt_of_not_ge h)

end OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1
