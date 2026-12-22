import OMAReductions.R_oeis_a377178_R1

namespace OMA.R_oeis_a377178_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ ε : ℝ, 1 ≤ ε → ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ᶠ N : ℕ in atTop,
    (Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ u : ZMod p,
      2 * u = ((9 : ℤ) : ZMod p) ∧ orderOf u ∣ p - 1 ∧
      ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (p - 1) / orderOf u} : ℝ) /
    (Nat.primeCounting N : ℝ) ≤ ε

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ᶠ N : ℕ in atTop,
    (Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ u : ZMod p,
      2 * u = ((9 : ℤ) : ZMod p) ∧ orderOf u ∣ p - 1 ∧
      ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (p - 1) / orderOf u} : ℝ) /
    (Nat.primeCounting N : ℝ) ≤ ε

theorem main : H1 → H2 → OMA.R_oeis_a377178_R1.H2 := by
  intro h1 h2 ε hε
  by_cases hge : 1 ≤ ε
  · exact h1 ε hge
  · exact h2 ε hε (by linarith)

end OMA.R_oeis_a377178_R1_H2_R1
