-- corrects: mo-3699
import Mathlib

/-!
The written problem only requires the denominators to be defined. Even for
a smooth nonconstant current, the constrained values can be unbounded below.
For forward swimming we also give a parametric solution for variable currents.
The multiplier k must solve the single displacement equation. No elementary
inversion of this equation for arbitrary prescribed y is asserted.
-/
namespace OMA.S_mo_3699_c2

noncomputable section
open Real

def T (L s : ℝ) (θ : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, 1 / (s * cos (θ x))

def C (L s : ℝ) (v θ : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (s * sin (θ x) + v x) / (s * cos (θ x))

def W (L s : ℝ) (v : ℝ → ℝ) (y : ℝ) : Set (ℝ → ℝ) :=
  {θ | ContDiffOn ℝ 1 θ (Set.Icc 0 L) ∧
    (∀ x ∈ Set.Icc 0 L, s * cos (θ x) ≠ 0) ∧ C L s v θ = y}

def forward (L s : ℝ) (v : ℝ → ℝ) (y : ℝ) : Set (ℝ → ℝ) :=
  {θ ∈ W L s v y | ∀ x ∈ Set.Icc 0 L, 0 < cos (θ x)}

def angle (s k : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  arcsin (k * s / (1 - k * v x))

theorem main :
    (∀ B : ℝ, ∃ θ ∈ W 2 2 (fun x => x - 1) 0, T 2 2 θ < B) ∧
    (∀ (L s y k : ℝ) (v : ℝ → ℝ), 0 < L → 0 < s →
      ContDiffOn ℝ 1 v (Set.Icc 0 L) →
      (∀ x ∈ Set.Icc 0 L, |k * s| < 1 - k * v x) →
      C L s v (angle s k v) = y →
      angle s k v ∈ forward L s v y ∧
      IsMinOn (T L s) (forward L s v y) (angle s k v)) := by sorry

end
end OMA.S_mo_3699_c2
