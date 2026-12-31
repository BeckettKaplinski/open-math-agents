import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → 6 ≤ n → Even n → n % 4 = 2 → ∀ (L : LatinSquare n),
    (¬ ∃ f g h : Equiv.Perm (Fin n), ∀ i j, h (L.mat i j) = f i + g j) →
    (¬ ∃ (K : Type) (_ : Field K) (f g h : Fin n ≃ K), ∀ i j, h (L.mat i j) = f i + g j) →
    ∃ ρ σ, IsNearTransversal L ρ σ

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 300 → 6 ≤ n → Even n → n % 4 = 2 → ∀ (L : LatinSquare n),
    (¬ ∃ f g h : Equiv.Perm (Fin n), ∀ i j, h (L.mat i j) = f i + g j) →
    (¬ ∃ (K : Type) (_ : Field K) (f g h : Fin n ≃ K), ∀ i j, h (L.mat i j) = f i + g j) →
    ∃ ρ σ, IsNearTransversal L ρ σ

theorem main : H1 → H2 → OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 300
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
