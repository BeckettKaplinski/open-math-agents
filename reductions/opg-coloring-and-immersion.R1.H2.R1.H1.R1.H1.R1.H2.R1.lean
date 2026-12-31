import OMAReductions.R_opg_coloring_and_immersion_R1_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at t = 300.
-/

namespace OMA.R_opg_coloring_and_immersion_R1_H2_R1_H1_R1_H1_R1_H2_R1

open SimpleGraph OMA.S_opg_coloring_and_immersion

def H1 : Prop :=
  ∀ t : ℕ, 150 < t → t ≤ 300 → t ≤ 300 → 8 ≤ t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (t : ℕ∞) ≤ G.chromaticNumber → t + 2 ≤ Fintype.card V →
    G.CliqueFree t → ¬ G.CliqueFree (t - 1) → ImmersesComplete G t

def H2 : Prop :=
  ∀ t : ℕ, 300 < t → t ≤ 300 → 8 ≤ t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (t : ℕ∞) ≤ G.chromaticNumber → t + 2 ≤ Fintype.card V →
    G.CliqueFree t → ¬ G.CliqueFree (t - 1) → ImmersesComplete G t

theorem main : H1 → H2 → OMA.R_opg_coloring_and_immersion_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 t hlo
  by_cases h : t ≤ 300
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_opg_coloring_and_immersion_R1_H2_R1_H1_R1_H1_R1_H2_R1
