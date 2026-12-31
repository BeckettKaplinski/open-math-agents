-- corrects: mo-13805
import Mathlib

/-!
MathOverflow 13805, Question 2 (the author withdrew Question 1).
For Λ = ℤτ + ℤ, subgroups of Λ/NΛ parametrize the whole interval
[NΛ, Λ] by inverse image. On any subinterval [A,B], incidence inversion
of the ambient-primitive Eisenstein sums extracts the vectors generating
B modulo A. Both the restricted sums and the extracted sums are holomorphic
modular forms on Γ(N). Primitivity is always measured in Λ.
-/

namespace OMA.S_mo_13805_c2
noncomputable section
open scoped UpperHalfPlane
open EisensteinSeries

abbrev Vec := Fin 2 → ℤ
abbrev Res (N : ℕ) := Fin 2 → ZMod N
abbrev Lat (N : ℕ) := Submodule ℤ (Res N)

variable {N : ℕ} [NeZero N]

open Classical in
scoped instance latOrder : LocallyFiniteOrder (Lat N) :=
  letI : Finite (Lat N) := Finite.of_injective (fun L : Lat N => (L : Set (Res N)))
    SetLike.coe_injective
  letI := Fintype.ofFinite (Lat N)
  Fintype.toLocallyFiniteOrder

def red (N : ℕ) (v : Vec) : Res N := fun i => v i

def point (τ : ℍ) (v : Vec) : ℂ := v 0 * (τ : ℂ) + v 1

def lattice (τ : ℍ) (L : Lat N) : Set ℂ :=
  point τ '' {v | red N v ∈ L}

def generated (A : Lat N) (a : Res N) : Lat N :=
  A ⊔ Submodule.span ℤ {a}

open Classical in
def series (k : ℤ) (P : Res N → Prop) (τ : ℍ) : ℂ :=
  ∑' v : Vec, if P (red N v) ∧ (v 0).gcd (v 1) = 1 then point τ v ^ (-k) else 0

def restricted (k : ℤ) (L : Lat N) := series k (fun a => a ∈ L)

def exactSum (k : ℤ) (A B : Lat N) := series k (fun a => generated A a = B)

open Classical in
theorem main :
    ∀ (N : ℕ) [NeZero N] (k : ℤ), 3 ≤ k →
      (∀ (τ : ℍ) (L M : Lat N), lattice τ L ⊆ lattice τ M ↔ L ≤ M) ∧
      (∀ L : Lat N, ∃ F : ModularForm (CongruenceSubgroup.Gamma N) k,
        ∀ τ, F τ = restricted k L τ) ∧
      ∀ A B : Lat N, A ≤ B →
        (∃ F : ModularForm (CongruenceSubgroup.Gamma N) k, ∀ τ, F τ = exactSum k A B τ) ∧
        ∀ τ, exactSum k A B τ = ∑ L ∈ Finset.Icc A B,
          IncidenceAlgebra.mu ℂ L B * restricted k L τ := by
  sorry

end
end OMA.S_mo_13805_c2
