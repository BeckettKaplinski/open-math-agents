import OMAReductions.R_mo_38356_R1_H2_R1_H1_R1

/-!
Refine H2 at B = 304.
-/

namespace OMA.R_mo_38356_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ B : ℕ, 152 < B → B ≤ 304 → B ≤ 302 → (∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic),
      (B : Cardinal) ≤ OMA.S_mo_38356.mordellWeilRank E h) →
    ∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic),
      ((B + 1 : ℕ) : Cardinal) ≤ OMA.S_mo_38356.mordellWeilRank E h

def H2 : Prop :=
  ∀ B : ℕ, 304 < B → B ≤ 302 → (∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic),
      (B : Cardinal) ≤ OMA.S_mo_38356.mordellWeilRank E h) →
    ∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic),
      ((B + 1 : ℕ) : Cardinal) ≤ OMA.S_mo_38356.mordellWeilRank E h

theorem main : H1 → H2 → OMA.R_mo_38356_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 B hlo
  by_cases h : B ≤ 304
  · exact h1 B hlo h
  · exact h2 B (Nat.lt_of_not_ge h)

end OMA.R_mo_38356_R1_H2_R1_H1_R1_H2_R1
