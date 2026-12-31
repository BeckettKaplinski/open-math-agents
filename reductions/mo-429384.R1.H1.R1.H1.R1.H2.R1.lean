import OMAReductions.R_mo_429384_R1_H1_R1_H1_R1

/-!
Refine H2 at p = 300.
-/

namespace OMA.R_mo_429384_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → p ≤ 300 → ∀ [Fact p.Prime], 2 < p →
    ∀ (ρ : OMA.S_mo_429384.PadicRepresentation p),
      OMA.S_mo_429384.IsContinuous ρ →
      OMA.S_mo_429384.IsAbsolutelyIrreducible ρ →
      (OMA.S_mo_429384.ramifiedPrimes ρ).Infinite →
      ∀ k : ℕ, ∃ σ : OMA.S_mo_429384.PadicRepresentation p,
        OMA.S_mo_429384.IsContinuous σ ∧
        (OMA.S_mo_429384.ramifiedPrimes σ).Finite ∧
        OMA.S_mo_429384.ramifiedPrimes σ ⊆ OMA.S_mo_429384.ramifiedPrimes ρ ∧
        ∀ g : OMA.S_mo_429384.GaloisGroup,
          ‖OMA.S_mo_429384.trace σ g - OMA.S_mo_429384.trace ρ g‖ ≤ 1 / ((p : ℝ) ^ k)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 300 → ∀ [Fact p.Prime], 2 < p →
    ∀ (ρ : OMA.S_mo_429384.PadicRepresentation p),
      OMA.S_mo_429384.IsContinuous ρ →
      OMA.S_mo_429384.IsAbsolutelyIrreducible ρ →
      (OMA.S_mo_429384.ramifiedPrimes ρ).Infinite →
      ∀ k : ℕ, ∃ σ : OMA.S_mo_429384.PadicRepresentation p,
        OMA.S_mo_429384.IsContinuous σ ∧
        (OMA.S_mo_429384.ramifiedPrimes σ).Finite ∧
        OMA.S_mo_429384.ramifiedPrimes σ ⊆ OMA.S_mo_429384.ramifiedPrimes ρ ∧
        ∀ g : OMA.S_mo_429384.GaloisGroup,
          ‖OMA.S_mo_429384.trace σ g - OMA.S_mo_429384.trace ρ g‖ ≤ 1 / ((p : ℝ) ^ k)

theorem main : H1 → H2 → OMA.R_mo_429384_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 300
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_mo_429384_R1_H1_R1_H1_R1_H2_R1
