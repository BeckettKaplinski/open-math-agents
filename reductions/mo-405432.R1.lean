import OMAStatements.S_mo_405432

-- Reduction mo-405432.R1 of Computation of the 3-dimensional $\mathbb{Z}/m$-equivariant spin cobordism group (with possibly non-empty fixed-point set)?
-- Credit: @adavidzh

namespace OMA.R_mo_405432_R1
open OMA.S_mo_405432
open scoped Manifold ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 2 ≤ m → ∀ (ε : Parity) (A B : SpinAction m ε), Cobordant A B

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 2 ≤ m → ∀ (ε : Parity) (A B : SpinAction m ε), Cobordant A B

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_405432.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_mo_405432_R1
