import OMAReductions.R_oeis_a231635_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (700, 1400] at n = 1050.
-/

namespace OMA.R_oeis_a231635_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 700 < n → n ≤ 1050 → (∀ d : ℕ, d ∣ n → d < n → ¬ Nat.Prime (2 * (n - d) - 1)) →
    ∃ m : ℕ, m ∣ n ∧ ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ m ∧ k.Coprime m ∧
      Nat.Prime (2 * (n / m * k * (m - k)) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 1050 < n → n ≤ 1400 → (∀ d : ℕ, d ∣ n → d < n → ¬ Nat.Prime (2 * (n - d) - 1)) →
    ∃ m : ℕ, m ∣ n ∧ ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ m ∧ k.Coprime m ∧
      Nat.Prime (2 * (n / m * k * (m - k)) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a231635_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 1050
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a231635_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
