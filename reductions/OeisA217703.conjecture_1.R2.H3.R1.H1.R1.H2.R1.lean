import OMAReductions.R_OeisA217703_conjecture_1_R2_H3_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_OeisA217703_conjecture_1_R2_H3_R1_H1_R1_H2_R1

open Polynomial OeisA217703

def H1 : Prop :=
  ∀ n d : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → ∀ (a : ℤ), 2 ≤ d → 2 * d ≤ n → a ∣ (n.factorial : ℤ) ^ 2 →
    (∀ m : ℕ, 1 < m → ∃ g : Polynomial (ZMod m),
      g.Monic ∧ g.natDegree = d ∧ g.eval 1 = (a : ZMod m) ∧
        g ∣ (polyS n).map (Int.castRingHom (ZMod m))) →
    ∀ f : Polynomial ℤ, f.Monic → f.natDegree = d → f.eval 1 = a →
      ¬ f ∣ polyS n

def H2 : Prop :=
  ∀ n d : ℕ, 300 < n → n ≤ 300 → ∀ (a : ℤ), 2 ≤ d → 2 * d ≤ n → a ∣ (n.factorial : ℤ) ^ 2 →
    (∀ m : ℕ, 1 < m → ∃ g : Polynomial (ZMod m),
      g.Monic ∧ g.natDegree = d ∧ g.eval 1 = (a : ZMod m) ∧
        g ∣ (polyS n).map (Int.castRingHom (ZMod m))) →
    ∀ f : Polynomial ℤ, f.Monic → f.natDegree = d → f.eval 1 = a →
      ¬ f ∣ polyS n

theorem main : H1 → H2 → OMA.R_OeisA217703_conjecture_1_R2_H3_R1_H1_R1.H2 := by
  intro h1 h2 n d hlo
  by_cases h : n ≤ 300
  · exact h1 n d hlo h
  · exact h2 n d (Nat.lt_of_not_ge h)

end OMA.R_OeisA217703_conjecture_1_R2_H3_R1_H1_R1_H2_R1
