import OMAStatements.S_mo_514959

-- Reduction mo-514959.R1 of For a formal group over Z when are the [n] algebraic?
-- Credit: @adavidzh

namespace OMA.R_mo_514959_R1
open OMA.S_mo_514959
open CongruenceSubgroup Matrix.SpecialLinearGroup MeasureTheory UpperHalfPlane
open scoped BigOperators MatrixGroups ModularForm

/-- First half. -/
def H1 : Prop :=
  ∀ (N k : ℕ) (f : LevelCuspForm N k) (a : ℕ → ℤ), N % 2 = 0 → 0 < N → 2 < k →
      (∀ j, (UpperHalfPlane.qExpansion 1 f).coeff j = (a j : ℂ)) →
      HasNormalizedHeckeCoefficients N k a →
      IsOrthogonalToOldforms f →
      HasAlgebraicMultiplicationInNewCoordinates a

/-- Second half. -/
def H2 : Prop :=
  ∀ (N k : ℕ) (f : LevelCuspForm N k) (a : ℕ → ℤ), N % 2 ≠ 0 → 0 < N → 2 < k →
      (∀ j, (UpperHalfPlane.qExpansion 1 f).coeff j = (a j : ℂ)) →
      HasNormalizedHeckeCoefficients N k a →
      IsOrthogonalToOldforms f →
      HasAlgebraicMultiplicationInNewCoordinates a

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_514959.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N k f a
  by_cases hc : N % 2 = 0
  · exact @h1 N k f a hc
  · exact @h2 N k f a hc

end OMA.R_mo_514959_R1
