import OMAReductions.R_OeisA228425_conjecture_3_R1_H3_R1_H1_R1

/-!
Bisect H1 band (6, 156] at m = 81.
-/

namespace OMA.R_OeisA228425_conjecture_3_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 6 < m → m ≤ 81 → ¬ m ≡ 6 [MOD 2] →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber 6 x + Nat.polygonalNumber m y)

def H2 : Prop :=
  ∀ m : ℕ, 81 < m → m ≤ 156 → ¬ m ≡ 6 [MOD 2] →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber 6 x + Nat.polygonalNumber m y)

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_3_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 81
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA228425_conjecture_3_R1_H3_R1_H1_R1_H1_R1
