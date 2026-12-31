import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R1_H1_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R1.H1.R1.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R1.H1.R1.H1
-- Credit: @vince-gonzalez

/-!
# The decay of the stress tensor on one line

The step asks for an exponential bound on the two-point functions of the stress tensor at all pairs of
points, with a power of the distance in front. This split asks for it on one line only.

H1 (open): some stress tensor of the hierarchy, with the symmetry, the unit, the trace and the Ward
identity of the problem, is not changed as a label by translations, and its two-point functions with
its adjoint converge to constants at one exponential rate when one point is the origin and the other is
the point of the time axis at Euclidean time at least one. So each component is a function of one
number. No bound is asked at other positions.

H2: this gives the bound at all positions. Reflection positivity makes the two-point function largest
when the two points have the same place in space, so the decay on the line gives an energy gap for each
component, and the gap gives the decay at all positions.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R1_H1_R1_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills Set MeasureTheory

/-- Some stress tensor has two-point functions which decay exponentially on the time axis. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    ∃ (stress : Axis → Axis → T.Field 4) (unit : T.Field 4) (traceMean : ℂ),
      ((∀ a b, stress a b = stress b a) ∧
       (∀ f : YangMills.TestFunction,
         T.theory.fields.field (T.toLabel 4 unit) f = (∫ x : Spacetime, f x) • LinearMap.id) ∧
       (∑ a : Axis, stress a a) = T.centeredTrace + traceMean • unit ∧
       ∀ (phase : Option T.Character) (n : ℕ) (fields : Fin (n + 1) → T.Tag)
         (x : Points (n + 1)), x ∈ WilsonFamily.separated (n + 1) →
         ∀ (χ : Spacetime → ℝ), TranslationWindow x χ → ∀ b : Axis,
           (∀ a : Axis, Integrable (fun y : Spacetime =>
             ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T phase stress fields x a b y)) ∧
           -(∑ a : Axis, ∫ y : Spacetime,
             ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T phase stress fields x a b y) =
           fderiv ℝ (T.correlation phase fields) x (PiLp.single 2 0 (EuclideanSpace.single b 1))) ∧
      (∀ (y : Spacetime) (a b : Axis),
        T.theory.poincare.onLabels (T.theory.poincare.pureTranslation y) (T.toLabel 4 (stress a b)) =
          T.toLabel 4 (stress a b)) ∧
      ∃ κ : ℝ, 0 < κ ∧ ∀ a b : Axis, ∃ c : T.Tag,
        T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel 4 (stress a b)) ∧
        ∃ (m : ℂ) (B : ℝ), ∀ τ : ℝ, 1 ≤ τ →
          ‖T.correlation (some T.selected) ![c, ⟨4, stress a b⟩]
              (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis τ]) - m‖ ≤ B * Real.exp (-(κ * τ))

/-- Decay on the time axis gives decay at all positions. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C), T.Reconstructed →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    ∀ (stress : Axis → Axis → T.Field 4) (unit : T.Field 4),
      (∀ f : YangMills.TestFunction,
        T.theory.fields.field (T.toLabel 4 unit) f = (∫ x : Spacetime, f x) • LinearMap.id) →
      (∀ (n : ℕ) (fields : Fin (n + 1) → T.Tag) (x : Points (n + 1)), x ∈ WilsonFamily.separated (n + 1) →
        ∀ χ : Spacetime → ℝ, TranslationWindow x χ → ∀ b : Axis,
          (∀ a, Integrable fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ) *
            stressCorrelation T (some T.selected) stress fields x a b y) ∧
          -(∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) *
            stressCorrelation T (some T.selected) stress fields x a b y) =
          fderiv ℝ (T.correlation (some T.selected) fields) x (PiLp.single 2 0 (EuclideanSpace.single b 1))) →
      (∀ (y : Spacetime) (a b : Axis),
        T.theory.poincare.onLabels (T.theory.poincare.pureTranslation y) (T.toLabel 4 (stress a b)) =
          T.toLabel 4 (stress a b)) →
      (∃ κ : ℝ, 0 < κ ∧ ∀ a b : Axis, ∃ c : T.Tag,
        T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel 4 (stress a b)) ∧
        ∃ (m : ℂ) (B : ℝ), ∀ τ : ℝ, 1 ≤ τ →
          ‖T.correlation (some T.selected) ![c, ⟨4, stress a b⟩]
              (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis τ]) - m‖ ≤ B * Real.exp (-(κ * τ))) →
      ∃ κ : ℝ, 0 < κ ∧ ∀ a b : Axis, ∃ c : T.Tag,
        T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel 4 (stress a b)) ∧
        ∃ (m : ℂ) (A : ℝ) (K : ℕ), ∀ x : Points 2, time (x 0) = 0 → 1 ≤ time (x 1) →
          ‖T.correlation (some T.selected) ![c, ⟨4, stress a b⟩] x - m‖ ≤
            A * (1 + ‖x‖) ^ K * Real.exp (-(κ * time (x 1)))

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 g C o T hn hs hr ho hp hc hw hG
  obtain ⟨s, e, m, hS, hf, hd⟩ := h1 g C o T hn hs hr ho hp hc hw hG
  exact ⟨s, e, m, hS, fun t a b => hf _ a b, h2 g C T hp.reconstruction hG s e hS.2.1 (hS.2.2.2 (some T.selected)) hf hd⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R1_H1_R1_H1_R1
