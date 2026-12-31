import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2_H1_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1

open WeierstrassCurve

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → ∀ (v : VariableChange ℚ) (L : ℂ → ℂ), Squarefree n →
    HasseWeil.HasMeromorphicContinuation
      (v • (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ)) L →
    meromorphicOrderAt L 1 = 0 →
    ∀ P : ((v • (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ)).toAffine).Point,
      IsOfFinAddOrder P

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 300 → ∀ (v : VariableChange ℚ) (L : ℂ → ℂ), Squarefree n →
    HasseWeil.HasMeromorphicContinuation
      (v • (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ)) L →
    meromorphicOrderAt L 1 = 0 →
    ∀ P : ((v • (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ)).toAffine).Point,
      IsOfFinAddOrder P

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 300
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1
