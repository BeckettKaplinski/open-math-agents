-- corrects: mo-231627
import Mathlib

/-!
MathOverflow 231627. Use lattice coordinates on spacetime modulo a full lattice.
A takes physical coordinates to lattice coordinates, so the periods are
A⁻¹ ℤ⁴. Fourier indices are covectors (for the unit lattice the Lorentzian
pairing in the question just reverses the time index). In natural units the
eigenvalue is the signed invariant mass squared, E² - |p|².

We use the L² weak equation, transferring the two derivatives to test waves.
Testing all characters is testing the trigonometric polynomials by linearity,
a dense test family in the smooth periodic topology. The series converge in L².
-/
noncomputable section
namespace OMA.S_mo_231627_c2
open MeasureTheory UnitAddTorus

abbrev V := Fin 4 → ℝ
abbrev Frame := V ≃ₗ[ℝ] V
abbrev Mode := Fin 4 → ℤ
abbrev Torus := UnitAddTorus (Fin 4)

local instance circleVolume : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
abbrev FieldL2 := Lp ℂ 2 (volume : Measure Torus)

def axis (A : Frame) (j : Fin 4) : V := A (Pi.single j 1)

def second (v : V) (f : Torus → ℂ) (x : Torus) : ℂ :=
  deriv (deriv (fun t : ℝ => f (x + fun i => ((t * v i : ℝ) : UnitAddCircle)))) 0

def box (A : Frame) (f : Torus → ℂ) (x : Torus) : ℂ :=
  -second (axis A 0) f x + second (axis A 1) f x +
    second (axis A 2) f x + second (axis A 3) f x

def freq (A : Frame) (n : Mode) (j : Fin 4) : ℝ :=
  2 * Real.pi * ∑ i, (n i : ℝ) * axis A j i

def momentumSq (A : Frame) (n : Mode) : ℝ :=
  freq A n 1 ^ 2 + freq A n 2 ^ 2 + freq A n 3 ^ 2

def weakWave (A : Frame) (u : FieldL2) : Prop :=
  ∀ n : Mode, (∫ x : Torus, box A (mFourier n) x * u x) = 0

theorem main : ∀ A : Frame,
    (∀ (n : Mode) (x : Torus), box A (mFourier n) x =
      ((freq A n 0 ^ 2 - momentumSq A n : ℝ) : ℂ) * mFourier n x) ∧
    (∀ u : FieldL2, weakWave A u ↔
      ∀ n : Mode, freq A n 0 ^ 2 ≠ momentumSq A n → mFourierCoeff u n = 0) ∧
    (∀ u : FieldL2, weakWave A u ↔
      ∃ c : Mode → ℂ, (∀ n, c n ≠ 0 → freq A n 0 ^ 2 = momentumSq A n) ∧
        HasSum (fun n => c n • mFourierLp 2 n) u) := by sorry

end OMA.S_mo_231627_c2
