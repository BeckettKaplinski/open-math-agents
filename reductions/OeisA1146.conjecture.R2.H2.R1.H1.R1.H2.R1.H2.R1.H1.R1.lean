import OMAReductions.R_OeisA1146_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (600, 1200] at k = 900.
-/

namespace OMA.R_OeisA1146_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Finset
open OMA.R_OeisA1146_conjecture_R2

def H1 : Prop :=
  ∀ k t : ℕ, 600 < k → k ≤ 900 → 7 ≤ t → 1 < k →
    orderOf (2 : ZMod (k - 1)) = 2 ^ t →
    2 ^ t ∣ k →
    255 ∣ k - 1 →
    ¬ 257 ∣ k - 1 →
    k - 1 ∣ 2 ^ 2 ^ t - 1 →
    k - 1 < 2 ^ 2 ^ t - 1 →
    (∃ q : ℕ, q.Prime ∧ q ∣ k - 1 ∧ q ∣ 2 ^ 2 ^ (t - 1) + 1 ∧ 2 ^ (t + 1) ∣ q - 1) →
    orderOf (2 : ZMod (k + 1)) ∣ k →
    orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k →
    False

def H2 : Prop :=
  ∀ k t : ℕ, 900 < k → k ≤ 1200 → 7 ≤ t → 1 < k →
    orderOf (2 : ZMod (k - 1)) = 2 ^ t →
    2 ^ t ∣ k →
    255 ∣ k - 1 →
    ¬ 257 ∣ k - 1 →
    k - 1 ∣ 2 ^ 2 ^ t - 1 →
    k - 1 < 2 ^ 2 ^ t - 1 →
    (∃ q : ℕ, q.Prime ∧ q ∣ k - 1 ∧ q ∣ 2 ^ 2 ^ (t - 1) + 1 ∧ 2 ^ (t + 1) ∣ q - 1) →
    orderOf (2 : ZMod (k + 1)) ∣ k →
    orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k →
    False

theorem main : H1 → H2 → OMA.R_OeisA1146_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k t hlo hhi
  by_cases h : k ≤ 900
  · exact h1 k t hlo h
  · exact h2 k t (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA1146_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
