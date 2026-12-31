import OMAReductions.R_Erdos770_erdos_770_parts_iii_R2_H1_R1_H1_R1

/-!
Refine H2 at N = 300.
-/

namespace OMA.R_Erdos770_erdos_770_parts_iii_R2_H1_R1_H1_R1_H2_R1

open Filter Finset Erdos770

def H1 : Prop :=
  ∀ N : ℕ, 150 < N → N ≤ 300 → N ≤ 300 → ∀ [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → N ≤ 300 → ∀ [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

theorem main : H1 → H2 → OMA.R_Erdos770_erdos_770_parts_iii_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 300
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_Erdos770_erdos_770_parts_iii_R2_H1_R1_H1_R1_H2_R1
