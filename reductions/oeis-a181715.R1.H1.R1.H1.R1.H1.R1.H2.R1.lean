import OMAReductions.R_oeis_a181715_R1_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at s = 300.
-/

namespace OMA.R_oeis_a181715_R1_H1_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ s : ℕ, 150 < s → s ≤ 300 → s ≤ 300 → ∀ (a b : Fin s → ℕ), (∀ i : Fin s, 0 < a i) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ∀ i : Fin s, ¬ q ∣ a i * n + b i) →
    Set.Infinite {n : ℕ | ∀ i : Fin s, Nat.Prime (a i * n + b i)}

def H2 : Prop :=
  ∀ s : ℕ, 300 < s → s ≤ 300 → ∀ (a b : Fin s → ℕ), (∀ i : Fin s, 0 < a i) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ∀ i : Fin s, ¬ q ∣ a i * n + b i) →
    Set.Infinite {n : ℕ | ∀ i : Fin s, Nat.Prime (a i * n + b i)}

theorem main : H1 → H2 → OMA.R_oeis_a181715_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 s hlo
  by_cases h : s ≤ 300
  · exact h1 s hlo h
  · exact h2 s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a181715_R1_H1_R1_H1_R1_H1_R1_H2_R1
