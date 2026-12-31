import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (600, 1200] at n = 900.
-/

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

open Arxiv.«1601.03081»

def H1 : Prop :=
  ∀ n a b c e : ℕ, 600 < n → n ≤ 900 → IsCrystalWithComponents n a b → IsCrystalWithComponents n c e →
    a ≤ b → c ≤ e → ¬ a.Coprime c →
    ∃ t : ℕ, ((a+1)*(b+1))*((c+1)*(e+1)) = t^2

def H2 : Prop :=
  ∀ n a b c e : ℕ, 900 < n → n ≤ 1200 → IsCrystalWithComponents n a b → IsCrystalWithComponents n c e →
    a ≤ b → c ≤ e → ¬ a.Coprime c →
    ∃ t : ℕ, ((a+1)*(b+1))*((c+1)*(e+1)) = t^2

theorem main : H1 → H2 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n a b c e hlo hhi
  by_cases h : n ≤ 900
  · exact h1 n a b c e hlo h
  · exact h2 n a b c e (Nat.lt_of_not_ge h) hhi

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
