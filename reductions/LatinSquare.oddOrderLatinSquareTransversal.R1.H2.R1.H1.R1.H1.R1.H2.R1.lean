import OMAReductions.R_LatinSquare_oddOrderLatinSquareTransversal_R1_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1_H2_R1_H1_R1_H1_R1_H2_R1

open LatinSquare

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → Odd n → ∀ (L : LatinSquare n),
    (¬ ∃ (G : Type) (_ : Group G) (α β : Fin n ≃ G) (γ : G ≃ Fin n), ∀ i j, L.mat i j = γ (α i * β j)) →
    (¬ ∃ rows cols : Equiv.Perm (Fin n), ∀ i j, L.mat (rows i) (cols j) = L.mat (rows j) (cols i)) →
    (¬ ∃ M : LatinSquare n, L.Orthogonal M) → ∃ ρ σ, IsNearTransversal L ρ σ

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 300 → Odd n → ∀ (L : LatinSquare n),
    (¬ ∃ (G : Type) (_ : Group G) (α β : Fin n ≃ G) (γ : G ≃ Fin n), ∀ i j, L.mat i j = γ (α i * β j)) →
    (¬ ∃ rows cols : Equiv.Perm (Fin n), ∀ i j, L.mat (rows i) (cols j) = L.mat (rows j) (cols i)) →
    (¬ ∃ M : LatinSquare n, L.Orthogonal M) → ∃ ρ σ, IsNearTransversal L ρ σ

theorem main : H1 → H2 → OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 300
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1_H2_R1_H1_R1_H1_R1_H2_R1
