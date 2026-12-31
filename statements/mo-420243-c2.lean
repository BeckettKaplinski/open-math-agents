-- corrects: mo-420243
import Mathlib

/-!
# Birationally equivalent elliptic curves, points at infinity, and elliptic integrals

This is a corrected edition of `mo-420243`.

Source: https://mathoverflow.net/questions/420243
Parent formalization: `statements/mo-420243.lean` (no author handle recorded in the parent file).
Thread status: question (score 3, 0 answers, 2 comments).

Given real parameters `a, b, c` (with `G_2 = 3 a^2 + c`, `G_3 = a^3 - a c - b^2`), the cubic
`E_c : w^2 = 4 z^3 - G_2 z - G_3` is birationally equivalent to the quartic
`E_q : y^2 = x^4 - 6 a x^2 + 4 b x + c` via `x = (w - b) / (2 (z - a))`,
`y = x^2 - 2 z - a`, with inverse `z = (x^2 - y - a) / 2`, `w = x^3 - x y - 3 x a + b`.
The parent statement (flagged on 2026-12-13) verifies only the algebraic rational maps,
differential identity `dz/w = -dx/y`, chart substitution `u = 1/x, v = y/x^2`, and vanishing
partials of the projective quartic at `[0:1:0]`, without stating any integral identity or
resolving the shift observed as `z → a` (`x → ∞`).

This corrected edition preserves all six parent clauses verbatim and states the complete
curve-level and integral-level resolution (confirming Francois Brunault's comment about the
two places at infinity on the smooth model of `E_q`):
1. Smooth regularization at the two places at infinity `∞_+ = (u = 0, v = +1)` and
   `∞_- = (u = 0, v = -1)` of `v^2 = p(u) = 1 - 6 a u^2 + 4 b u^3 + c u^4`:
   - Rationalized formulas `zReg a b c u v` and `wReg a b c u v` agree with `Z(a, 1/u, v/u^2)`
     and `W(a, b, 1/u, v/u^2)` for all `u ≠ 0` on `v^2 = p(u)`, remain smooth at `(0, +1)`, and
     send `∞_+ = (0, +1)` to `(a, -b)` on `E_c`.
   - Along `∞_- = (0, -1)` (`v = -√p(u)`), `Z(a, 1/u, v/u^2) → +∞`, `W(a, b, 1/u, v/u^2) → +∞`,
     and in the Weierstrass uniformizer `(t, s) = (1/z, -2z/w)` at `∞_c` (satisfying
     `s^2 = 4 t / (4 - G_2 t^2 - G_3 t^3)`), `(t, s) → (0, 0)` as `u → 0⁺`.
   - On `u ∈ (0, u₀]` with `p(u) > 0`, both sheets satisfy the exact ODE
     `d/du z_±(u) = w_±(u) / (±√p(u))`, realizing the everywhere-regular differential
     `dz / w = du / v = -dx / y` across both points at infinity.
2. Exact regularized `intervalIntegral` identity on `[0, u₂]` (zero singularity) and exact
   change of variables to the quartic integral `∫ x in (1/u₂)..R, (√q(x))⁻¹`:
   `∫ x in (1/u₂)..R, (√q(x))⁻¹ → ∫ t in 0..u₂, (√p(t))⁻¹` as `R → +∞`, which vanishes as
   `u₂ → 0⁺`.
3. Exact global improper-integral resolution on both sheets at infinity:
   - On `∞_-` (`v = -√p(u)`): whenever `w_-(t) > 0` on `(0, u₂]`,
     `∫ z in (z_-(u₂))..(z_-(u₁)), (√q_c(z))⁻¹ = ∫ x in (1/u₂)..(1/u₁), (√q(x))⁻¹` for all
     `0 < u₁ ≤ u₂`, and both converge as `u₁ → 0⁺` to the same finite limit
     `∫ t in 0..u₂, (√p(t))⁻¹` (zero shift!).
   - On `∞_+` (`v = +√p(u)`): whenever `w_+(t) < 0` on `[0, u₂]` (e.g. for `b > 0` near
     `u = 0`), `∫ z in (z_+(u₂))..a, (√q_c(z))⁻¹ = ∫ t in 0..u₂, (√p(t))⁻¹ = lim_{R→+∞} ∫ x in (1/u₂)..R, (√q(x))⁻¹`;
     if moreover `q_c(z) > 0` for all `z ≥ a`, then the cubic integral from `z_+(u₂)` to `+∞`
     equals the quartic integral from `1/u₂` to `+∞` plus the strictly positive constant
     `∫_a^∞ (√q_c(z))⁻¹ dz` (so as `u₂ → 0⁺`, i.e., `z → a⁻`, `x → +∞`, the quartic integral
     tends to `0` while the cubic integral tends to `∫_a^∞ (√q_c(z))⁻¹ dz > 0`).
   - Symmetrically, whenever `w_+(t) > 0` on `[0, u₂]` (e.g. for `b < 0` near `u = 0`),
     `∫ z in a..(z_+(u₂)), (√q_c(z))⁻¹ = ∫ t in 0..u₂, (√p(t))⁻¹ = lim_{R→+∞} ∫ x in (1/u₂)..R, (√q(x))⁻¹`.
4. All six clauses of parent `mo-420243` verbatim.

Not covered: complex contour integrals with full period-lattice classification on `E_c(ℂ)`.

Credit: @yhay81
-/

namespace OMA.S_mo_420243_c2

noncomputable def cubic (a b c z w : ℂ) : Prop :=
  w ^ 2 = 4 * z ^ 3 - z * (3 * a ^ 2 + c) - (a ^ 3 - a * c - b ^ 2)

noncomputable def quartic (a b c x y : ℂ) : Prop :=
  y ^ 2 = x ^ 4 - 6 * a * x ^ 2 + 4 * b * x + c

noncomputable def X (a b z w : ℂ) : ℂ := (w - b) / (2 * (z - a))
noncomputable def Y (a b z w : ℂ) : ℂ := (w - b) ^ 2 / (4 * (z - a) ^ 2) - 2 * z - a
noncomputable def Z (a x y : ℂ) : ℂ := (x ^ 2 - y - a) / 2
noncomputable def W (a b x y : ℂ) : ℂ := x ^ 3 - x * y - 3 * x * a + b
noncomputable def H (a b c u v t : ℂ) : ℂ :=
  v ^ 2 * t ^ 2 - u ^ 4 + 6 * a * u ^ 2 * t ^ 2 - 4 * b * u * t ^ 3 - c * t ^ 4

/-- Real cubic polynomial `4 z^3 - (3 a^2 + c) z - (a^3 - a c - b^2)`. -/
def qc (a b c z : ℝ) : ℝ :=
  4 * z ^ 3 - z * (3 * a ^ 2 + c) - (a ^ 3 - a * c - b ^ 2)

/-- Real quartic polynomial `x^4 - 6 a x^2 + 4 b x + c`. -/
def qq (a b c x : ℝ) : ℝ :=
  x ^ 4 - 6 * a * x ^ 2 + 4 * b * x + c

/-- Desingularized quartic polynomial at infinity `p(u) = 1 - 6 a u^2 + 4 b u^3 + c u^4`. -/
def pu (a b c u : ℝ) : ℝ :=
  1 - 6 * a * u ^ 2 + 4 * b * u ^ 3 + c * u ^ 4

/-- Regularized `z`-coordinate near `∞_+ = (u = 0, v = +1)`, sending `(0, +1)` to `a`. -/
noncomputable def zReg (a b c u v : ℝ) : ℝ :=
  (6 * a - 4 * b * u - c * u ^ 2) / (2 * (1 + v)) - a / 2

/-- Regularized `w`-coordinate near `∞_+ = (u = 0, v = +1)`, sending `(0, +1)` to `-b`. -/
noncomputable def wReg (a b c u v : ℝ) : ℝ :=
  (3 * a * u * (6 * a - 4 * b * u - c * u ^ 2) / (1 + v) - 4 * b - c * u) / (1 + v) + b

/-- Real `z`-coordinate on the `∞_+` sheet (`v = +√p(u)`). -/
noncomputable def zPlus (a b c u : ℝ) : ℝ := zReg a b c u (Real.sqrt (pu a b c u))

/-- Real `w`-coordinate on the `∞_+` sheet (`v = +√p(u)`). -/
noncomputable def wPlus (a b c u : ℝ) : ℝ := wReg a b c u (Real.sqrt (pu a b c u))

/-- Real `z`-coordinate on the `∞_-` sheet (`v = -√p(u)`). -/
noncomputable def zMinus (a b c u : ℝ) : ℝ := (1 + Real.sqrt (pu a b c u)) / (2 * u ^ 2) - a / 2

/-- Real `w`-coordinate on the `∞_-` sheet (`v = -√p(u)`). -/
noncomputable def wMinus (a b c u : ℝ) : ℝ := (1 + Real.sqrt (pu a b c u)) / u ^ 3 - 3 * a / u + b

theorem main :
    -- 1. Regularization at ∞_+ = (0, +1) -> (a, -b) and ∞_- = (0, -1) -> ∞_c, plus exact ODE
    (∀ a b c : ℝ,
      zReg a b c 0 1 = a ∧ wReg a b c 0 1 = -b ∧
      zPlus a b c 0 = a ∧ wPlus a b c 0 = -b ∧
      (∀ u v : ℝ, u ≠ 0 → 1 + v ≠ 0 → v ^ 2 = pu a b c u →
        zReg a b c u v = ((1 / u) ^ 2 - (v / u ^ 2) - a) / 2 ∧
        wReg a b c u v = (1 / u) ^ 3 - (1 / u) * (v / u ^ 2) - 3 * (1 / u) * a + b) ∧
      (∀ u : ℝ, 0 < pu a b c u →
        (wPlus a b c u) ^ 2 = qc a b c (zPlus a b c u) ∧
        HasDerivAt (zPlus a b c) (wPlus a b c u / Real.sqrt (pu a b c u)) u) ∧
      (∀ u : ℝ, u ≠ 0 → 0 < pu a b c u →
        (wMinus a b c u) ^ 2 = qc a b c (zMinus a b c u) ∧
        HasDerivAt (zMinus a b c) (-(wMinus a b c u / Real.sqrt (pu a b c u))) u) ∧
      Filter.Tendsto (zMinus a b c) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      Filter.Tendsto (wMinus a b c) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      Filter.Tendsto (fun u => (zMinus a b c u)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (fun u => -2 * zMinus a b c u / wMinus a b c u)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    -- 2. Exact quartic-to-u-chart integral equivalence and vanishing as u₂ → 0⁺
    (∀ a b c u₂ : ℝ, 0 < u₂ → (∀ t ∈ Set.Icc 0 u₂, 0 < pu a b c t) →
      (∀ u₁ : ℝ, 0 < u₁ → u₁ ≤ u₂ →
        ∫ x in (1 / u₂)..(1 / u₁), (Real.sqrt (qq a b c x))⁻¹ =
          ∫ t in u₁..u₂, (Real.sqrt (pu a b c t))⁻¹) ∧
      Filter.Tendsto (fun R : ℝ => ∫ x in (1 / u₂)..R, (Real.sqrt (qq a b c x))⁻¹)
        Filter.atTop (nhds (∫ t in (0 : ℝ)..u₂, (Real.sqrt (pu a b c t))⁻¹))) ∧
    (∀ a b c u₀ : ℝ, 0 < u₀ → (∀ t ∈ Set.Icc 0 u₀, 0 < pu a b c t) →
      Filter.Tendsto (fun u₂ : ℝ => ∫ t in (0 : ℝ)..u₂, (Real.sqrt (pu a b c t))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    -- 3. Sheet infinity-minus has exact equality of improper integrals with zero shift
    (∀ a b c u₂ : ℝ, 0 < u₂ → (∀ t ∈ Set.Icc 0 u₂, 0 < pu a b c t) →
      (∀ t ∈ Set.Ioc 0 u₂, 0 < wMinus a b c t) →
      (∀ u₁ : ℝ, 0 < u₁ → u₁ ≤ u₂ →
        ∫ z in (zMinus a b c u₂)..(zMinus a b c u₁), (Real.sqrt (qc a b c z))⁻¹ =
          ∫ x in (1 / u₂)..(1 / u₁), (Real.sqrt (qq a b c x))⁻¹) ∧
      Filter.Tendsto (fun S : ℝ => ∫ z in (zMinus a b c u₂)..S, (Real.sqrt (qc a b c z))⁻¹)
        Filter.atTop (nhds (∫ t in (0 : ℝ)..u₂, (Real.sqrt (pu a b c t))⁻¹))) ∧
    -- 4. Sheet infinity-plus has exact equality to integral from a to z (or z to a) and positive shift C0
    (∀ a b c u₂ : ℝ, 0 < u₂ → (∀ t ∈ Set.Icc 0 u₂, 0 < pu a b c t) →
      (∀ t ∈ Set.Icc 0 u₂, wPlus a b c t < 0) →
      (∫ z in (zPlus a b c u₂)..a, (Real.sqrt (qc a b c z))⁻¹ =
        ∫ t in (0 : ℝ)..u₂, (Real.sqrt (pu a b c t))⁻¹) ∧
      ((∀ z : ℝ, a ≤ z → 0 < qc a b c z) →
        ∃ C₀ : ℝ, 0 < C₀ ∧
          Filter.Tendsto (fun S : ℝ => ∫ z in a..S, (Real.sqrt (qc a b c z))⁻¹)
            Filter.atTop (nhds C₀) ∧
          Filter.Tendsto (fun S : ℝ => ∫ z in (zPlus a b c u₂)..S, (Real.sqrt (qc a b c z))⁻¹)
            Filter.atTop (nhds (C₀ + ∫ t in (0 : ℝ)..u₂, (Real.sqrt (pu a b c t))⁻¹)))) ∧
    (∀ a b c u₂ : ℝ, 0 < u₂ → (∀ t ∈ Set.Icc 0 u₂, 0 < pu a b c t) →
      (∀ t ∈ Set.Icc 0 u₂, 0 < wPlus a b c t) →
      ∫ z in a..(zPlus a b c u₂), (Real.sqrt (qc a b c z))⁻¹ =
        ∫ t in (0 : ℝ)..u₂, (Real.sqrt (pu a b c t))⁻¹) ∧
    -- 5. All six clauses of parent mo-420243 verbatim
    ((∀ a b c z w : ℂ, cubic a b c z w → z ≠ a →
        quartic a b c (X a b z w) (Y a b z w) ∧
        Z a (X a b z w) (Y a b z w) = z ∧
        W a b (X a b z w) (Y a b z w) = w) ∧
     (∀ a b c x y : ℂ, quartic a b c x y → x ^ 2 - y - 3 * a ≠ 0 →
        cubic a b c (Z a x y) (W a b x y) ∧ Z a x y ≠ a ∧
        X a b (Z a x y) (W a b x y) = x ∧
        Y a b (Z a x y) (W a b x y) = y) ∧
     (∀ a b c z w dz dw : ℂ, cubic a b c z w → z ≠ a →
        2 * w * dw = (12 * z ^ 2 - (3 * a ^ 2 + c)) * dz →
        w * ((dw * (z - a) - (w - b) * dz) / (2 * (z - a) ^ 2)) = -Y a b z w * dz) ∧
     (∀ a b c z w : ℂ, cubic a b c z w → z ≠ a → w + b ≠ 0 →
        X a b z w = (4 * z ^ 2 + 4 * a * z + a ^ 2 - c) / (2 * (w + b))) ∧
     (∀ a b c x y : ℂ, quartic a b c x y → x ≠ 0 →
        let u := 1 / x; let v := y / x ^ 2
        v ^ 2 = 1 - 6 * a * u ^ 2 + 4 * b * u ^ 3 + c * u ^ 4 ∧
          ∀ dx : ℂ, dx / y = -((-dx / x ^ 2) / v)) ∧
     (∀ a b c : ℂ, H a b c 0 1 0 = 0 ∧
        deriv (fun u => H a b c u 1 0) 0 = 0 ∧
        deriv (fun v => H a b c 0 v 0) 1 = 0 ∧
        deriv (fun t => H a b c 0 1 t) 0 = 0)) := by
  sorry

end OMA.S_mo_420243_c2
