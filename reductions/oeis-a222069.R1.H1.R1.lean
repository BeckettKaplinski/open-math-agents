import OMAReductions.R_oeis_a222069_R1

namespace OMA.R_oeis_a222069_R1_H1_R1

def H1 : Prop :=
  ∀ δ : ℝ, 32 ≤ δ → ∃ L : ℝ, 0 < L ∧ ∃ m : ℕ, 6 ≤ m ∧
    ∀ F : Finset (EuclideanSpace ℝ (Fin 5)),
      (∀ y ∈ F, ∀ i, y i ∈ Set.Icc 0 L ∧ ∃ z : ℤ, y i = z / (m : ℝ)) →
      (∀ y ∈ F, ∀ w ∈ F, y ≠ w → 2 - 10 / (m : ℝ) ≤ dist y w) →
      (F.card : ℝ) ≤ (Real.sqrt 2 / 16 + δ) * L ^ 5

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 32 → ∃ L : ℝ, 0 < L ∧ ∃ m : ℕ, 6 ≤ m ∧
    ∀ F : Finset (EuclideanSpace ℝ (Fin 5)),
      (∀ y ∈ F, ∀ i, y i ∈ Set.Icc 0 L ∧ ∃ z : ℤ, y i = z / (m : ℝ)) →
      (∀ y ∈ F, ∀ w ∈ F, y ≠ w → 2 - 10 / (m : ℝ) ≤ dist y w) →
      (F.card : ℝ) ≤ (Real.sqrt 2 / 16 + δ) * L ^ 5

theorem main : H1 → H2 → OMA.R_oeis_a222069_R1.H1 := by
  intro h1 h2 δ hδ
  by_cases hge : 32 ≤ δ
  · exact h1 δ hge
  · exact h2 δ hδ (by linarith)

end OMA.R_oeis_a222069_R1_H1_R1
