import OMAReductions.R_decision_tree_vs_block_sensitivity_R1
import Mathlib

-- Credit: @iKzN

/-!
Query short certificates until an input can no longer be certified cheaply.
The remaining class must have disjoint long minimal sensitive blocks at
arbitrarily prescribed (even repeated) centers, avoiding a forbidden set.
It suffices to prove a quadratic depth estimate for one fixed k in this class.
-/
namespace OMA.R_decision_tree_vs_block_sensitivity_R1_H2_R1
open OMA.S_decision_tree_vs_block_sensitivity

/-- A decision tree bound with an arbitrary residual depth bound L.
Each short certificate costs at most t queries and decreases one of the
two one-sided block sensitivity budgets on every nonconstant branch. -/
def H1 : Prop :=
  ∀ (n b t L : ℕ),
    (∀ f : (Fin n → Bool) → Bool, bs f ≤ b →
      (∀ (x : Fin n → Bool) (T : Finset (Fin n)), T.card ≤ t →
      ∃ y : Fin n → Bool, (∀ i ∈ T, y i = x i) ∧ f y ≠ f x) →
      D f ≤ L) →
    ∀ f : (Fin n → Bool) → Bool, bs f ≤ b → D f ≤ 2*b*t + L

/-- Absence of small certificates forces a simultaneous packing, even
with a prescribed set of forbidden coordinates and distinct centers. -/
def H2 : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (k : ℕ),
    (∀ (x : Fin n → Bool) (T : Finset (Fin n)), T.card ≤ 3*k*bs f →
      ∃ y : Fin n → Bool, (∀ i ∈ T, y i = x i) ∧ f y ≠ f x) →
    ∀ A : Finset (Fin n), A.card ≤ k * bs f →
    ∀ x : Fin k → (Fin n → Bool), ∃ B : Fin k → Finset (Fin n),
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      ∀ i, Disjoint (B i) A ∧ k < (B i).card ∧
        f (flip (x i) (B i)) ≠ f (x i) ∧
        ∀ T : Finset (Fin n), T ⊂ B i → f (flip (x i) T) = f (x i)

/-- The remaining quadratic bound. One pair of constants k and C suffices.
All k input strings, and the set of forbidden coordinates, are arbitrary. -/
def H3 : Prop :=
  ∃ k C : ℕ, 2 ≤ k ∧ ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    (∀ A : Finset (Fin n), A.card ≤ k * bs f →
    ∀ x : Fin k → (Fin n → Bool), ∃ B : Fin k → Finset (Fin n),
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      ∀ i, Disjoint (B i) A ∧ k < (B i).card ∧
        f (flip (x i) (B i)) ≠ f (x i) ∧
        ∀ T : Finset (Fin n), T ⊂ B i → f (flip (x i) T) = f (x i)) → D f ≤ C * bs f ^ 2

theorem main : H1 → H2 → H3 → OMA.R_decision_tree_vs_block_sensitivity_R1.H2 := by
  rintro peel pack ⟨k,C,_,core⟩
  refine ⟨6*k+C,?_⟩
  intro n g _ _
  have bound : D g ≤ 2 * bs g * (3*k*bs g) + C * bs g ^ 2 := by
    refine peel n (bs g) (3*k*bs g) (C * bs g ^ 2) ?_ g le_rfl
    intro f hb hard
    have rich := pack n f k (fun x T h => hard x T (h.trans (Nat.mul_le_mul_left _ hb)))
    exact (core n f rich).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2))
  exact bound.trans (le_of_eq (by ring))

end OMA.R_decision_tree_vs_block_sensitivity_R1_H2_R1
