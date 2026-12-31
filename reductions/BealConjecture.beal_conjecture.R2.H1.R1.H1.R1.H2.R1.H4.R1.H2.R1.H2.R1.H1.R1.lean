import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-!
Bisect H1 band (600, 1200] at a = 900.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a b c x y z : ℕ, 600 < a → a ≤ 900 → 0 < a → 0 < b → 6 ≤ c → Odd a →
    a.Coprime b → a.Coprime c → b.Coprime c →
    x.Prime → Odd x → y.Prime → Odd y → z.Prime → Odd z →
    ¬ (x = y ∧ y = z) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ c ∧ q ∣ c) →
    ((Even b ∧ Odd c) ∨ (Odd b ∧ Even c)) →
    (2 ∣ b → 6 ≤ b ∧ (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ b) ∧ a % 8 = c % 8) →
    (2 ∣ c → 8 ∣ a + b) →
    a ^ x + b ^ y ≠ c ^ z

def H2 : Prop :=
  ∀ a b c x y z : ℕ, 900 < a → a ≤ 1200 → 0 < a → 0 < b → 6 ≤ c → Odd a →
    a.Coprime b → a.Coprime c → b.Coprime c →
    x.Prime → Odd x → y.Prime → Odd y → z.Prime → Odd z →
    ¬ (x = y ∧ y = z) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ c ∧ q ∣ c) →
    ((Even b ∧ Odd c) ∨ (Odd b ∧ Even c)) →
    (2 ∣ b → 6 ≤ b ∧ (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ b) ∧ a % 8 = c % 8) →
    (2 ∣ c → 8 ∣ a + b) →
    a ^ x + b ^ y ≠ c ^ z

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 a b c x y z hlo hhi
  by_cases h : a ≤ 900
  · exact h1 a b c x y z hlo h
  · exact h2 a b c x y z (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
