-- corrects: mo-461736
import Mathlib

/-!
# Integrality of torsion points and injectivity of reduction on elliptic curves

This is a corrected edition of `mo-461736`.

Source: https://mathoverflow.net/questions/461736
Parent formalization: `statements/mo-461736.lean` (AI-generated with Codex (model GPT-6), submitted by @Genbox).
Thread status: question (score 2, 0 answers, 2 comments).

The parent statement (flagged on 2026-12-13) formalizes only the algebraic doubling-formula
identity `(3 x^2 / (2 y))^2 = 3 x ↔ 3 x (x^3 + 4 B) = 0` on `y^2 = x^3 + B` with no
elliptic-curve group law, no valuation ring, and no reduction map.

This corrected edition preserves the parent theorem verbatim and states the complete
answers to the question and its comments (including Wojowu's remark on Silverman VIII.7.1):

1. General elementary reduction-injectivity criterion (the argument proposed in the post):
   over any discrete valuation ring `O` with fraction field `K` and residue field `k`, for
   any integral Weierstrass curve `W_int : WeierstrassCurve O` with good reduction
   (`(W_int.baseChange k).IsElliptic`), define the projective reduction map
   `redPt : (W_int.baseChange K).toAffine.Point → (W_int.baseChange k).toAffine.Point`
   sending `0 ↦ 0`, `O`-integral affine points `(x, y)` to `(x̄, ȳ)`, and non-integral
   affine points to `0`. Every non-integral affine point genuinely reduces projectively to
   `[0 : 1 : 0] = Õ` (there exists `s ≠ 0` in the maximal ideal with `s x` in the maximal
   ideal and `s y` a unit), `redPt` preserves `0` and negation, and `redPt` is injective on
   any additive subgroup `H ≤ E(K)` all of whose affine points have `O`-integral coordinates.
2. Case `m = 2`: if `IsUnit (2 : O)` or `W_int.a₁ = 0 ∧ W_int.a₃ = 0`, then every
   2-torsion point has `O`-integral coordinates and `redPt` is injective on `E(K)[2]`.
3. Case `m = 3` (general integral curve): if `IsUnit (3 : O)`, then every 3-torsion point
   satisfies `W.Ψ₃.eval x = 0`, has `O`-integral coordinates, and `redPt` is injective on
   `E(K)[3]`.
4. Highlighted case `E_B : y^2 = x^3 + B`, `m = 3`: for any `B : O`, every affine 3-torsion
   point satisfies `x = 0 ∨ x^3 = -4 B` and has `O`-integral coordinates; whenever
   `IsUnit (6 * B : O)` (primes not dividing `6 B`), `E_B` has good reduction and `redPt` is
   injective on `E_B(K)[3]`.
5. Over `ℚ` in short Weierstrass form `y^2 = x^3 + A x + B` (`A, B : ℤ`), every affine
   3-torsion point has integer coordinates `x, y ∈ ℤ` (even at `p = 2` and `p = 3`).
6. Failure of both integrality and reduction-injectivity at primes dividing `m`:
   - Over `ℚ` at `p = 2` (for any DVR `O ≤ ℚ` with fraction field `ℚ` and `¬ IsUnit (2 : O)`,
     i.e., `ℤ_(2)`, whose existence is also stated), the minimal integral curve
     `y^2 + x y = x^3 - 4 x - 1` (`Δ = 3969`, odd, good reduction at `2`) has the 2-torsion
     point `P = (-1/4, 1/8)` with non-integral coordinates in `O` and `redPt P = 0 = redPt 0`
     (projectively `[-2 : 1 : 8] ≡ [0 : 1 : 0] mod 2`).
   - Over a number field `K` at a finite place `v ∣ 3` (a DVR `O ≤ K` containing `𝒪_K` with
     fraction field `K` and `¬ IsUnit (3 : O)`), the short Weierstrass curve
     `y^2 = x^3 + x + 1` (`Δ = -496 ≡ 2 mod 3`, good reduction at `3`) has a nontrivial
     3-torsion point `(α, β)` with `3 α^4 + 6 α^2 + 12 α - 1 = 0`, non-integral coordinates
     in `O`, and `redPt (α, β) = 0 = redPt 0` (projectively `[α/β : 1 : 1/β] ≡ [0 : 1 : 0]`).
7. Parent `mo-461736` verbatim.

Not covered: general `m`-torsion for `m ≥ 4` (division-polynomial root characterization and
formal-group injectivity for `v ∤ m` or ramification index `e < p - 1`), and showing that
`redPt` is an additive group homomorphism on all of `E(K)` including non-integral points.

Credit: @yhay81
-/

namespace OMA.S_mo_461736_c2

open scoped Classical

/-- A point `(x, y)` on `W` over `K` has `O`-integral coordinates. -/
def IsIntegralCoords (O : Type*) [CommRing O] {K : Type*} [Field K] [Algebra O K]
    (x y : K) : Prop :=
  ∃ ox oy : O, algebraMap O K ox = x ∧ algebraMap O K oy = y

/-- A point `(x, y)` over `K` reduces projectively to `[0 : 1 : 0]` modulo the maximal ideal
of the discrete valuation ring `O`. -/
def ReducesToInfty (O : Type*) [CommRing O] [IsLocalRing O] {K : Type*} [Field K] [Algebra O K]
    (x y : K) : Prop :=
  ∃ s : K, s ≠ 0 ∧
    (∃ ms ∈ IsLocalRing.maximalIdeal O, algebraMap O K ms = s) ∧
    (∃ mx ∈ IsLocalRing.maximalIdeal O, algebraMap O K mx = s * x) ∧
    (∃ uy : O, IsUnit uy ∧ algebraMap O K uy = s * y)

/-- Affine reduction map from `W_int.baseChange K` to `W_int.baseChange k` where `k` is the
residue field of the discrete valuation ring `O`. Sends `0` to `0`, `O`-integral affine points
`(x, y)` to `(x̄, ȳ)`, and non-integral affine points to `0`. -/
noncomputable def redPt (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
    (W_int : WeierstrassCurve O)
    [(W_int.baseChange (IsLocalRing.ResidueField O)).IsElliptic] :
    (W_int.baseChange K).toAffine.Point →
      (W_int.baseChange (IsLocalRing.ResidueField O)).toAffine.Point
  | .zero => .zero
  | .some x y h =>
    if hI : IsIntegralCoords O x y then
      let ox : O := hI.choose
      let oy : O := hI.choose_spec.choose
      .some (IsLocalRing.residue O ox) (IsLocalRing.residue O oy) (by
        have hspec : algebraMap O K ox = x ∧ algebraMap O K oy = y := hI.choose_spec.choose_spec
        have hEqO : W_int.toAffine.Equation ox oy := by
          have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
          have hEqK : (W_int.baseChange K).toAffine.Equation
              (algebraMap O K ox) (algebraMap O K oy) := by
            rw [hspec.1, hspec.2]
            exact h.1
          rw [WeierstrassCurve.Affine.equation_iff] at hEqK ⊢
          apply hinj
          simpa [WeierstrassCurve.baseChange, map_add, map_sub, map_mul, map_pow] using hEqK
        have hEqk : (W_int.baseChange (IsLocalRing.ResidueField O)).toAffine.Equation
            (IsLocalRing.residue O ox) (IsLocalRing.residue O oy) := by
          simpa [WeierstrassCurve.baseChange] using hEqO.map (IsLocalRing.residue O)
        exact (WeierstrassCurve.Affine.equation_iff_nonsingular
          (W := (W_int.baseChange (IsLocalRing.ResidueField O)).toAffine)).mp hEqk)
    else
      .zero

theorem main :
    -- 1. General elementary reduction-injectivity theorem over any DVR O
    (∀ (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
      (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
      (W_int : WeierstrassCurve O)
      [(W_int.baseChange K).IsElliptic]
      [(W_int.baseChange (IsLocalRing.ResidueField O)).IsElliptic],
      (∀ x y : K, (W_int.baseChange K).toAffine.Equation x y →
        ¬ IsIntegralCoords O x y → ReducesToInfty O x y) ∧
      redPt O K W_int 0 = 0 ∧
      (∀ P : (W_int.baseChange K).toAffine.Point,
        redPt O K W_int (-P) = -(redPt O K W_int P)) ∧
      (∀ H : AddSubgroup (W_int.baseChange K).toAffine.Point,
        (∀ x y h, WeierstrassCurve.Affine.Point.some x y h ∈ H → IsIntegralCoords O x y) →
        ∀ P ∈ H, ∀ Q ∈ H, redPt O K W_int P = redPt O K W_int Q → P = Q)) ∧
    -- 2. Case m = 2 when 2 is a unit in O or a1 = a3 = 0
    (∀ (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
      (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
      (W_int : WeierstrassCurve O)
      [(W_int.baseChange K).IsElliptic]
      [(W_int.baseChange (IsLocalRing.ResidueField O)).IsElliptic],
      (IsUnit (2 : O) ∨ (W_int.a₁ = 0 ∧ W_int.a₃ = 0)) →
      (∀ x y h, 2 • (WeierstrassCurve.Affine.Point.some x y h :
          (W_int.baseChange K).toAffine.Point) = 0 → IsIntegralCoords O x y) ∧
      (∀ P Q : (W_int.baseChange K).toAffine.Point,
        2 • P = 0 → 2 • Q = 0 → redPt O K W_int P = redPt O K W_int Q → P = Q)) ∧
    -- 3. Case m = 3 for any integral curve when 3 is a unit in O
    (∀ (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
      (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
      (W_int : WeierstrassCurve O)
      [(W_int.baseChange K).IsElliptic]
      [(W_int.baseChange (IsLocalRing.ResidueField O)).IsElliptic],
      IsUnit (3 : O) →
      (∀ x y h, 3 • (WeierstrassCurve.Affine.Point.some x y h :
          (W_int.baseChange K).toAffine.Point) = 0 →
        (W_int.baseChange K).Ψ₃.eval x = 0 ∧ IsIntegralCoords O x y) ∧
      (∀ P Q : (W_int.baseChange K).toAffine.Point,
        3 • P = 0 → 3 • Q = 0 → redPt O K W_int P = redPt O K W_int Q → P = Q)) ∧
    -- 4. Highlighted case E_B with y^2 = x^3 + B and m = 3
    (∀ (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
      (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] [CharZero K]
      (B : O),
      let W_B : WeierstrassCurve O := ⟨0, 0, 0, 0, B⟩
      (∀ x y h, 3 • (WeierstrassCurve.Affine.Point.some x y h :
          (W_B.baseChange K).toAffine.Point) = 0 →
        (x = 0 ∨ x ^ 3 = -4 * algebraMap O K B) ∧ IsIntegralCoords O x y) ∧
      (IsUnit (6 * B : O) →
        ∃ (_ : (W_B.baseChange K).IsElliptic)
          (hred : (W_B.baseChange (IsLocalRing.ResidueField O)).IsElliptic),
          ∀ P Q : (W_B.baseChange K).toAffine.Point,
            3 • P = 0 → 3 • Q = 0 →
            @redPt O _ _ _ K _ _ _ W_B hred P = @redPt O _ _ _ K _ _ _ W_B hred Q → P = Q)) ∧
    -- 5. Short Weierstrass 3-torsion integrality over Q at every prime (including 2 and 3)
    (∀ (A B : ℤ),
      let W : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩
      ∀ x y h, 3 • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = 0 →
        ∃ nx ny : ℤ, (nx : ℚ) = x ∧ (ny : ℚ) = y) ∧
    -- 6a. Rational counterexample at p = 2 for m = 2 (y^2 + x y = x^3 - 4 x - 1, Delta = 3969)
    (∃ (O : Subring ℚ) (_ : IsDiscreteValuationRing O) (_ : IsFractionRing O ℚ),
      ¬ IsUnit (2 : O) ∧
      let W_int : WeierstrassCurve O := ⟨1, 0, 0, -4, -1⟩
      ∃ (_ : (W_int.baseChange ℚ).IsElliptic)
        (hred : (W_int.baseChange (IsLocalRing.ResidueField O)).IsElliptic)
        (hP : (W_int.baseChange ℚ).toAffine.Nonsingular (-1 / 4 : ℚ) (1 / 8 : ℚ)),
        (WeierstrassCurve.Affine.Point.some (-1 / 4 : ℚ) (1 / 8 : ℚ) hP :
          (W_int.baseChange ℚ).toAffine.Point) ≠ 0 ∧
        2 • (WeierstrassCurve.Affine.Point.some (-1 / 4 : ℚ) (1 / 8 : ℚ) hP :
          (W_int.baseChange ℚ).toAffine.Point) = 0 ∧
        ¬ IsIntegralCoords O (-1 / 4 : ℚ) (1 / 8 : ℚ) ∧
        ReducesToInfty O (-1 / 4 : ℚ) (1 / 8 : ℚ) ∧
        @redPt O _ _ _ ℚ _ _ _ W_int hred (.some (-1 / 4 : ℚ) (1 / 8 : ℚ) hP) =
          @redPt O _ _ _ ℚ _ _ _ W_int hred 0) ∧
    -- 6b. Number-field counterexample at v dividing 3 for m = 3 (y^2 = x^3 + x + 1, Delta = -496)
    (∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (O : Subring K) (_ : IsDiscreteValuationRing O) (_ : IsFractionRing O K),
      (∀ z : NumberField.RingOfIntegers K, (z : K) ∈ O) ∧
      ¬ IsUnit (3 : O) ∧
      let W_int : WeierstrassCurve O := ⟨0, 0, 0, 1, 1⟩
      ∃ (_ : (W_int.baseChange K).IsElliptic)
        (hred : (W_int.baseChange (IsLocalRing.ResidueField O)).IsElliptic)
        (α β : K) (hP : (W_int.baseChange K).toAffine.Nonsingular α β),
        3 * α ^ 4 + 6 * α ^ 2 + 12 * α - 1 = 0 ∧
        (WeierstrassCurve.Affine.Point.some α β hP : (W_int.baseChange K).toAffine.Point) ≠ 0 ∧
        3 • (WeierstrassCurve.Affine.Point.some α β hP : (W_int.baseChange K).toAffine.Point) = 0 ∧
        ¬ IsIntegralCoords O α β ∧
        ReducesToInfty O α β ∧
        @redPt O _ _ _ K _ _ _ W_int hred (.some α β hP) =
          @redPt O _ _ _ K _ _ _ W_int hred 0) ∧
    -- 7. Parent mo-461736 verbatim
    (∀ {K : Type*} [Field K] [CharZero K] (x y B : K) (hy : y ≠ 0) (hcurve : y ^ 2 = x ^ 3 + B),
      (3 * x ^ 2 / (2 * y)) ^ 2 = 3 * x ↔ 3 * x * (x ^ 3 + 4 * B) = 0) := by
  sorry

end OMA.S_mo_461736_c2
