-- corrects: mo-384689
import Mathlib

/-!
# Stability in coefficients for the rescaled radiative transport equation (corrected edition)

Source: https://mathoverflow.net/questions/384689

For x in a domain X ⊂ ℝⁿ and v in the unit sphere, let u solve the radiative transport equation
  v · ∇ₓu + (ε σ_a(x) + σ_s(x)/ε) u − (1/ε) σ_s(x) ∫ p(v · v') u(x, v') dv' = 0,   ∫ p(v · v') dv' = 1,
where σ_a is the absorption and σ_s the scattering coefficient, and let w solve the same equation with the term ε σ_a dropped, with the
same inflow data. The question: is ‖u − w‖_∞ = o(ε)?

What was wrong with the former edition: it kept a misprint of the post, σ_a instead of σ_s in front of the scattering integral. Then
scattering can create mass, and the accepted proof uses the exponential growth which that causes.

What changed in this edition: the scattering integral has the coefficient σ_s, and `main` states the answer, which is no.
* In every dimension n ≥ 1, for bounded weak solutions u_ε, w_ε with w_ε ≥ c > 0 (for example w_ε = 1, for inflow data 1), and
  σ_a ≥ 0 not almost everywhere 0: the difference u_ε − w_ε is not o(ε) in the supremum norm. No assumption on the inflow data of u_ε
  is needed.
* Already for n = 1, X = (0, 1), constant coefficients and inflow data 1 the difference does not even tend to 0. Here the solutions are
  explicit and smooth, and the sphere S⁰ consists of the two directions 1 and −1 (`true` and `false`).

Conventions: the measure on the sphere is the surface measure `toSphere`. Weak solutions are tested with φ(x) ψ(v), φ being C¹ with
compact support in X and ψ continuous. Functions in L^∞ are given by bounded measurable representatives.

Not stated here: existence of solutions for n ≥ 2 (the post recalls it as known), and the size of the difference for n ≥ 2.
-/

open MeasureTheory Filter Topology

namespace OMA.S_mo_384689_c2

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := Metric.sphere (0 : E n) 1

/-- Surface measure on the unit sphere. -/
noncomputable abbrev sph (n : ℕ) : Measure (S n) := (volume : Measure (E n)).toSphere

/-- `u` is a bounded weak solution on `X` of `v · ∇u + loss(x) u - gain(x) ∫ p(v · v') u(x, v') dv' = 0`. -/
structure IsSolution {n : ℕ} (X : Set (E n)) (loss gain : E n → ℝ) (p : ℝ → ℝ) (u : E n → S n → ℝ) : Prop where
  meas : Measurable (Function.uncurry u)
  bdd : ∃ K : ℝ, ∀ x v, |u x v| ≤ K
  eq : ∀ (φ : E n → ℝ) (ψ : S n → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ X → Continuous ψ →
    ∫ z, (-(fderiv ℝ φ z.1 (z.2 : E n)) * u z.1 z.2 +
        (loss z.1 * u z.1 z.2 - gain z.1 * ∫ v', p (inner ℝ (z.2 : E n) (v' : E n)) * u z.1 v' ∂(sph n)) * φ z.1) * ψ z.2
      ∂((volume.restrict X).prod (sph n)) = 0

theorem main :
    (∀ (n : ℕ), 1 ≤ n → ∀ (X : Set (E n)), IsOpen X → Bornology.IsBounded X →
      ∀ (σa σs : E n → ℝ) (p : ℝ → ℝ), Measurable σa → Measurable σs → (∃ K : ℝ, ∀ x, |σa x| ≤ K ∧ |σs x| ≤ K) →
        (∀ x, 0 ≤ σa x) → ¬ (∀ᵐ x ∂(volume.restrict X), σa x = 0) →
        Continuous p → (∀ v : S n, ∫ v', p (inner ℝ (v : E n) (v' : E n)) ∂(sph n) = 1) →
      ∀ (u w : ℝ → E n → S n → ℝ) (c : ℝ), 0 < c →
        (∀ ε : ℝ, 0 < ε →
          IsSolution X (fun x => ε * σa x + σs x / ε) (fun x => σs x / ε) p (u ε) ∧
          IsSolution X (fun x => σs x / ε) (fun x => σs x / ε) p (w ε) ∧ ∀ x v, c ≤ w ε x v) →
        ¬ ∀ κ : ℝ, 0 < κ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ∀ᵐ z ∂((volume.restrict X).prod (sph n)), |u ε z.1 z.2 - w ε z.1 z.2| ≤ κ * ε) ∧
    (∃ (a s : ℝ) (p : ℝ → ℝ) (u w : ℝ → Bool → ℝ → ℝ),
      0 < a ∧ 0 < s ∧ (∀ t, 0 ≤ p t) ∧ p 1 + p (-1) = 1 ∧
      (∀ ε : ℝ, 0 < ε → ∀ b : Bool,
        let speed : ℝ := if b then 1 else -1
        let inflow : ℝ := if b then 0 else 1
        ContDiff ℝ ⊤ (u ε b) ∧ ContDiff ℝ ⊤ (w ε b) ∧
        u ε b inflow = 1 ∧ w ε b inflow = 1 ∧
        ∀ x ∈ Set.Ioo (0 : ℝ) 1,
          speed * deriv (u ε b) x + (ε * a + s / ε) * u ε b x -
            (s / ε) * (p 1 * u ε b x + p (-1) * u ε (!b) x) = 0 ∧
          speed * deriv (w ε b) x + (s / ε) * w ε b x -
            (s / ε) * (p 1 * w ε b x + p (-1) * w ε (!b) x) = 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ x ∈ Set.Ioo (0 : ℝ) 1, c ≤ |u ε true x - w ε true x|) := by
  sorry

end OMA.S_mo_384689_c2
