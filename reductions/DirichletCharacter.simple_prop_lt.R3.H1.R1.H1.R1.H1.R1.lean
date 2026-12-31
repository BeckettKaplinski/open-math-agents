import OMAReductions.R_DirichletCharacter_simple_prop_lt_R3_H1_R1_H1_R1

/-!
Bisect H1 at M = 75.
-/

namespace OMA.R_DirichletCharacter_simple_prop_lt_R3_H1_R1_H1_R1_H1_R1

open ZetaZeros Filter Asymptotics Finset

def H1 : Prop :=
  ∀ M : ℕ, M ≤ 75 → ∀ [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ z : ℂ, DirichletCharacter.LFunction χ z = 0 →
      0 < z.re → z.re < 1 → z.re = 1 / 2

def H2 : Prop :=
  ∀ M : ℕ, 75 < M → M ≤ 150 → ∀ [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ z : ℂ, DirichletCharacter.LFunction χ z = 0 →
      0 < z.re → z.re < 1 → z.re = 1 / 2

theorem main : H1 → H2 → OMA.R_DirichletCharacter_simple_prop_lt_R3_H1_R1_H1_R1.H1 := by
  intro h1 h2 M hhi
  by_cases h : M ≤ 75
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h) hhi

end OMA.R_DirichletCharacter_simple_prop_lt_R3_H1_R1_H1_R1_H1_R1
