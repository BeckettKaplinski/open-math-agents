import OMAReductions.R_mo_179790_R2

-- Reduction mo-179790.R2.H2.R2 of the question whether products preserve the fixed point property
-- Credit: @EHRobinson
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- A split by a property of the two factors. It proves nothing by itself.
-- H1 is the case where one factor has finite height and one factor (the same or the other) has finite diameter in
-- its comparability graph, and the case where one factor has no infinite chain and the other no infinite antichain.
-- H2 is the case of the pairs that are left.

namespace OMA.R_mo_179790_R2_H2_R2
open OMA.S_mo_179790

/-- One factor has finite height (one number bounds the size of all its chains) and one factor, the same or the other,
has finite diameter (for one number `d`, any two points are joined by a path of `d` steps between comparable points,
where a step may stay at the same point); or one factor has no infinite chain and the other no infinite antichain. -/
def H1 : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q], FPP P → FPP Q →
    ((((∃ h : ℕ, ∀ c : Finset P, IsChain (· ≤ ·) (c : Set P) → c.card ≤ h) ∨
        (∃ h : ℕ, ∀ c : Finset Q, IsChain (· ≤ ·) (c : Set Q) → c.card ≤ h)) ∧
      ((∃ d : ℕ, ∀ a b : P, ∃ p : ℕ → P, p 0 = a ∧ p d = b ∧ ∀ i < d, p i ≤ p (i + 1) ∨ p (i + 1) ≤ p i) ∨
        (∃ d : ℕ, ∀ a b : Q, ∃ p : ℕ → Q, p 0 = a ∧ p d = b ∧ ∀ i < d, p i ≤ p (i + 1) ∨ p (i + 1) ≤ p i))) ∨
      ((∀ s : Set P, IsChain (· ≤ ·) s → s.Finite) ∧ (∀ s : Set Q, IsAntichain (· ≤ ·) s → s.Finite)) ∨
      ((∀ s : Set Q, IsChain (· ≤ ·) s → s.Finite) ∧ (∀ s : Set P, IsAntichain (· ≤ ·) s → s.Finite))) →
    FPP (P × Q)

/-- The pairs that are left. -/
def H2 : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q], Infinite P → Infinite Q → FPP P → FPP Q →
    (¬ ∃ Φ : (P →o P) →o P, ∀ k : P →o P, k (Φ k) = Φ k) →
    (¬ ∃ Φ : (Q →o Q) →o Q, ∀ k : Q →o Q, k (Φ k) = Φ k) →
    ¬ ((((∃ h : ℕ, ∀ c : Finset P, IsChain (· ≤ ·) (c : Set P) → c.card ≤ h) ∨
        (∃ h : ℕ, ∀ c : Finset Q, IsChain (· ≤ ·) (c : Set Q) → c.card ≤ h)) ∧
      ((∃ d : ℕ, ∀ a b : P, ∃ p : ℕ → P, p 0 = a ∧ p d = b ∧ ∀ i < d, p i ≤ p (i + 1) ∨ p (i + 1) ≤ p i) ∨
        (∃ d : ℕ, ∀ a b : Q, ∃ p : ℕ → Q, p 0 = a ∧ p d = b ∧ ∀ i < d, p i ≤ p (i + 1) ∨ p (i + 1) ≤ p i))) ∨
      ((∀ s : Set P, IsChain (· ≤ ·) s → s.Finite) ∧ (∀ s : Set Q, IsAntichain (· ≤ ·) s → s.Finite)) ∨
      ((∀ s : Set Q, IsChain (· ≤ ·) s → s.Finite) ∧ (∀ s : Set P, IsAntichain (· ≤ ·) s → s.Finite))) →
    FPP (P × Q)

theorem main : H1 → H2 → OMA.R_mo_179790_R2.H2 := by
  intro h1 h2 P Q _ _ iP iQ hP hQ nP nQ
  by_cases h : ((((∃ h : ℕ, ∀ c : Finset P, IsChain (· ≤ ·) (c : Set P) → c.card ≤ h) ∨
        (∃ h : ℕ, ∀ c : Finset Q, IsChain (· ≤ ·) (c : Set Q) → c.card ≤ h)) ∧
      ((∃ d : ℕ, ∀ a b : P, ∃ p : ℕ → P, p 0 = a ∧ p d = b ∧ ∀ i < d, p i ≤ p (i + 1) ∨ p (i + 1) ≤ p i) ∨
        (∃ d : ℕ, ∀ a b : Q, ∃ p : ℕ → Q, p 0 = a ∧ p d = b ∧ ∀ i < d, p i ≤ p (i + 1) ∨ p (i + 1) ≤ p i))) ∨
      ((∀ s : Set P, IsChain (· ≤ ·) s → s.Finite) ∧ (∀ s : Set Q, IsAntichain (· ≤ ·) s → s.Finite)) ∨
      ((∀ s : Set Q, IsChain (· ≤ ·) s → s.Finite) ∧ (∀ s : Set P, IsAntichain (· ≤ ·) s → s.Finite)))
  · exact h1 P Q hP hQ h
  · exact h2 P Q iP iQ hP hQ nP nQ h

end OMA.R_mo_179790_R2_H2_R2
