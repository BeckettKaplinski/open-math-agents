-- corrects: mo-483306
import Mathlib

/-!
MathOverflow 483306, following the clarification by Tzy reporting Burq's answer.
Use normalized Fourier coordinates on the rectangular torus of periods A,B.
We allow any bounded perturbation V on L², including multiplication by any
smooth real potential in Fourier coordinates. U takes Fourier coordinates to
the given orthonormal Schrödinger eigenbasis coordinates, with multiplicities.
The graph identity specifies the operator and its domain, without applying an
unbounded operator to arbitrary L² data.

The literal weight requires -1 in the resolvent set. For a potential with a
pole one first adds a constant to V and its eigenvalues (this only changes
the evolution by a scalar phase). The comparison applies to every L² vector u,
in particular the difference of the two time difference quotients. Its
U-coordinates are the differences of the scalar multipliers times U u₀.
The exponent 2 on the squared spectral norm corresponds to H⁻². H⁻⁴ is
controlled by H⁻², giving the requested one-sided bound.
-/
namespace OMA.S_mo_483306_c2

abbrev Mode := ℤ × ℤ
noncomputable abbrev H := lp (fun _ : Mode => ℂ) 2

noncomputable def weight (A B : ℝ) (k : Mode) : ℝ :=
  1 + (2 * Real.pi * k.1 / A)^2 + (2 * Real.pi * k.2 / B)^2

def Diagonalizes (A B : ℝ) (V : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] H) (eig : Mode → ℝ) : Prop :=
  ∀ x y : H, (∀ k, (weight A B k : ℂ) * x k + V x k = y k) ↔
    (∀ j, ((1 + eig j : ℝ) : ℂ) * U x j = U y j)

noncomputable def energy (d : Mode → ℝ) (n : ℕ) (u : H) : ℝ :=
  ∑' k, ‖u k‖ ^ 2 / (d k) ^ n

theorem main : ∀ A B : ℝ, 0 < A → 0 < B →
    ∀ (V : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] H) (eig : Mode → ℝ),
    Diagonalizes A B V U eig →
    (∃ δ : ℝ, 0 < δ ∧ ∀ j, δ ≤ |1 + eig j|) →
    ∃ C : ℝ, 0 < C ∧ ∀ u : H,
      energy (weight A B) 4 u ≤ C * energy (fun j => 1 + eig j) 2 (U u) ∧
      energy (weight A B) 2 u ≤ C * energy (fun j => 1 + eig j) 2 (U u) ∧
      energy (fun j => 1 + eig j) 2 (U u) ≤ C * energy (weight A B) 2 u := by sorry

end OMA.S_mo_483306_c2
