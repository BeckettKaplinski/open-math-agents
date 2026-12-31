import OMAReductions.R_oeis_a053695_R2_H1_R1_H1_R1

/-!
Refine H2 at m = 342.
-/

namespace OMA.R_oeis_a053695_R2_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a053695

def H1 : Prop :=
  ∀ m : ℕ, 171 < m → m ≤ 342 → m ≤ 321 → ∀ x : ℕ, 2 ^ (m + 3) ≤ x → x < 2 ^ (m + 4) →
    ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 2 * ((m ^ 2 + 2) / 3)

def H2 : Prop :=
  ∀ m : ℕ, 342 < m → m ≤ 321 → ∀ x : ℕ, 2 ^ (m + 3) ≤ x → x < 2 ^ (m + 4) →
    ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 2 * ((m ^ 2 + 2) / 3)

theorem main : H1 → H2 → OMA.R_oeis_a053695_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 342
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a053695_R2_H1_R1_H1_R1_H2_R1
