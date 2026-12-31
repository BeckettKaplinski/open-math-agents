import OMAReductions.R_oeis_a337366_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 444.
-/

namespace OMA.R_oeis_a337366_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a337366
open OMA.R_oeis_a337366_R1

def H1 : Prop :=
  ∀ n : ℕ, 222 < n → n ≤ 444 → n ≤ 372 → (∀ i < n, i ≠ 1 → ∀ t : ℕ, cp n ≠ cp i * t^3) →
    ∃ t B : ℕ, cp n = B*t^3 ∧ ∃ d : ℕ, B ≤ d^3 ∧ d^3 ≤ 4*B ∧
      ∃ z : ℕ, 2*z ≤ d ∧ d^3 + 4*z^3 ≤ 4*B ∧ 3*z^3 ≤ B ∧ z^3 ≡ B [MOD d] ∧
        let q := (B-z^3) / d
        let w := Nat.sqrt ((4*q - d^2) / 3)
        w + 2*z ≤ d ∧ d^2 + 3*w^2 = 4*q

def H2 : Prop :=
  ∀ n : ℕ, 444 < n → n ≤ 372 → (∀ i < n, i ≠ 1 → ∀ t : ℕ, cp n ≠ cp i * t^3) →
    ∃ t B : ℕ, cp n = B*t^3 ∧ ∃ d : ℕ, B ≤ d^3 ∧ d^3 ≤ 4*B ∧
      ∃ z : ℕ, 2*z ≤ d ∧ d^3 + 4*z^3 ≤ 4*B ∧ 3*z^3 ≤ B ∧ z^3 ≡ B [MOD d] ∧
        let q := (B-z^3) / d
        let w := Nat.sqrt ((4*q - d^2) / 3)
        w + 2*z ≤ d ∧ d^2 + 3*w^2 = 4*q

theorem main : H1 → H2 → OMA.R_oeis_a337366_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 444
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a337366_R1_H2_R1_H2_R1_H1_R1_H2_R1
