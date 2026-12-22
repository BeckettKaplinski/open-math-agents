import OMAReductions.R_oeis_a272860_R1_H1_R1

namespace OMA.R_oeis_a272860_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ bound : ℕ, bound < 120 → ∃ p a b : ℕ, p.Prime ∧ p ≤ a ∧ a ≤ b ∧ bound < p + a ∧
    p + a ≤ Nat.primeCounting p * Nat.primeCounting a ∧
    Nat.primeCounting p * Nat.primeCounting b ≤ p + b ∧
    ∀ j ℓ : ℕ, p + a ≤ Nat.primeCounting p * j → Nat.primeCounting p * j ≤ p + b →
      ℓ.Prime → ¬ ℓ ∣ Nat.primeCounting p →
      ℓ ^ 2 + p ≤ Nat.primeCounting p * j → ¬ ℓ ∣ (Nat.primeCounting p * j - p)

def H2 : Prop :=
  ∀ bound : ℕ, 120 ≤ bound → ∃ p a b : ℕ, p.Prime ∧ p ≤ a ∧ a ≤ b ∧ bound < p + a ∧
    p + a ≤ Nat.primeCounting p * Nat.primeCounting a ∧
    Nat.primeCounting p * Nat.primeCounting b ≤ p + b ∧
    ∀ j ℓ : ℕ, p + a ≤ Nat.primeCounting p * j → Nat.primeCounting p * j ≤ p + b →
      ℓ.Prime → ¬ ℓ ∣ Nat.primeCounting p →
      ℓ ^ 2 + p ≤ Nat.primeCounting p * j → ¬ ℓ ∣ (Nat.primeCounting p * j - p)

theorem main : H1 → H2 → OMA.R_oeis_a272860_R1_H1_R1.H2 := by
  intro h1 h2 bound
  by_cases hlt : bound < 120
  · exact h1 bound hlt
  · exact h2 bound (by omega)

end OMA.R_oeis_a272860_R1_H1_R1_H2_R1
