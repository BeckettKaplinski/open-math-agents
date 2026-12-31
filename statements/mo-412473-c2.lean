-- corrects: mo-412473
import Mathlib

/-!
# Equianharmonic 2-torsion y-coordinate orbits on elliptic curves `y^2 = x^3 + B`

This is a corrected edition of `mo-412473`.

Source: https://mathoverflow.net/questions/412473
Parent formalization: `statements/mo-412473.lean` (AI-generated with Claude Code, model
`claude-sonnet-5-5`, submitted by `@Genbox`).
Thread status: question (score 11, 0 answers, 1 comment).

MathOverflow question 412473 observes that on the complex elliptic curve `E : y^2 = x^3 + 1`,
for a generic point `P = (a, b)`, the `y`-coordinates of the four translates `P + T`
(`T ∈ E[2]`) are distinct and have constant cross-ratio `1 / (1 + ω)` (so the four-point
subsets of `ℂℙ¹` are all Möbius-equivalent), and asks whether there is an explanation for
this observation and whether it is a special case of a more general phenomenon. The post also
remarks that the property fails for `y^2 = x^3 - x`, and notes the motivation from the rigid
Lattès map `f(z) = -z (z - 2)^3 / (2 z - 1)^3` semiconjugate to `[-2]` via
`π(x, y) = (y + 1) / 2`.

The parent statement (flagged on 2026-12-01) states only the algebraic chord identity for
adding `(-λ, 0)` on `y^2 = x^3 + 1`.

This corrected edition states:
1. The parent algebraic addition identity on `y^2 = x^3 + 1` verbatim.
2. Actual `WeierstrassCurve.Affine.Point` group-law addition on `y^2 = x^3 + B` (`B ≠ 0`,
   `c^3 = B`) for every nontrivial 2-torsion point `(-λ c, 0)` (`λ^3 = 1`), showing each
   `(-λ c, 0)` has order 2 and matches the displayed formula.
3. For `y^2 = x^3 + B` (`B ≠ 0`, `c^3 = B`, primitive cube root of unity `ω` with
   `ω^2 + ω + 1 = 0`) and `b^2 = a^3 + B`, `b ≠ 0`: the four `y`-coordinates of `P + E[2]`
   are pairwise distinct iff `a ≠ 0` and `a^3 ≠ 8 B` (equivalently `b^2 ≠ B` and `b^2 ≠ 9 B`).
4. For every such regular point on `y^2 = x^3 + B`, the cross-ratio of the four
   `y`-coordinates equals `1 / (1 + ω)` (independent of `a, b, B`), equals the cross-ratio
   `(-ω^2 c - (-ω c)) / (-c - (-ω c))` of the `x`-coordinates `(∞, -c, -ω^2 c, -ω c)` of
   `E[2]`, and has equianharmonic `j`-invariant `crJ = 0`; moreover any two regular 4-tuples
   are mapped to each other by an invertible Möbius transformation of `ℂℙ¹`.
5. The order-3 automorphism explanation: `(x, y) ↦ (ω x, y)` fixes `y` and cycles the three
   nontrivial 2-torsion points, inducing the 3-cycle `t ↦ 1 / (1 - t)` on the cross-ratio,
   whose fixed points satisfy `t^2 - t + 1 = 0` (`crJ t = 0`).
6. Complete characterization among all smooth short Weierstrass curves
   `y^2 = x^3 + A x + B` over `ℂ` (`4 A^3 + 27 B^2 ≠ 0`): the group-law `y`-coordinate of
   `(a, b) + (e, 0)` is `-b (3 e^2 + A) / (a - e)^2`, and all regular 4-element sets
   `{y(P + T) : T ∈ E[2]}` are pairwise Möbius-equivalent (even as unordered sets) iff
   `A = 0` (equivalently `j = 0`).
7. The remark on `y^2 = x^3 - x`: exact group-law formula `-b (3 λ^2 - 1) / (a - λ)^2` for
   `λ ∈ {0, 1, -1}` (with the sign-negated convention giving the cross-ratio displayed in the
   post, and a note that the post drops the overall minus sign in its displayed `y`-formula),
   plus non-equivalence of regular fibers.
8. The rigid Lattès map motivation on `y^2 = x^3 + 1`: `π(-2 P) = f(π(P))` in
   `WeierstrassCurve.Affine.Point`, all four points of `P + E[2]` map to `f(π(P))` and
   exhaust the finite roots of `f(z) = f(π(P))` for every regular point `P`, so all regular
   fibers of `f` are pairwise Möbius-equivalent.

Not covered: `n`-torsion generalizations for `n ≥ 3`, positive-characteristic curves, and
the geometric/Belyi-cover classification of rigid Lattès maps.

Credit: @yhay81
-/

namespace OMA.S_mo_412473_c2

/-- Short Weierstrass curve `y^2 = x^3 + A x + B` over `ℂ`. -/
def shortCurve (A B : ℂ) : WeierstrassCurve ℂ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := A
  a₆ := B

/-- Cross-ratio `T(z₁, z₂, z₃, z₄) = ((z₁ - z₂)(z₃ - z₄)) / ((z₁ - z₃)(z₂ - z₄))`. -/
noncomputable def crossRatio (z₁ z₂ z₃ z₄ : ℂ) : ℂ :=
  ((z₁ - z₂) * (z₃ - z₄)) / ((z₁ - z₃) * (z₂ - z₄))

/-- `S₄`-invariant `j`-invariant of a cross-ratio. -/
noncomputable def crJ (t : ℂ) : ℂ :=
  256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2)

/-- Two finite 4-tuples in `ℂ` are Möbius-equivalent in `ℂℙ¹` (up to permutation). -/
def MobiusEquiv4 (u v : Fin 4 → ℂ) : Prop :=
  ∃ α β γ δ : ℂ, α * δ - β * γ ≠ 0 ∧
    ∃ σ : Equiv.Perm (Fin 4), ∀ i : Fin 4,
      γ * u i + δ ≠ 0 ∧ (α * u i + β) / (γ * u i + δ) = v (σ i)

/-- The four `y`-coordinates of `(a, b) + E[2]` for roots `e₁, e₂, e₃` of `x^3 + A x + B`. -/
noncomputable def yTuple (A a b e₁ e₂ e₃ : ℂ) : Fin 4 → ℂ :=
  ![b,
    -b * (3 * e₁ ^ 2 + A) / (a - e₁) ^ 2,
    -b * (3 * e₂ ^ 2 + A) / (a - e₂) ^ 2,
    -b * (3 * e₃ ^ 2 + A) / (a - e₃) ^ 2]

/-- The rigid Lattès map `f(z) = -z (z - 2)^3 / (2 z - 1)^3`. -/
noncomputable def lattesF (z : ℂ) : ℂ :=
  -z * (z - 2) ^ 3 / (2 * z - 1) ^ 3

theorem main :
    (∀ a b l : ℂ, b ^ 2 = a ^ 3 + 1 → l ^ 3 = 1 → a + l ≠ 0 →
      (let x : ℂ := (b / (a + l)) ^ 2 - a + l
       let y : ℂ := -3 * l ^ 2 * b / (a + l) ^ 2
       y ^ 2 = x ^ 3 + 1 ∧ y * (a + l) = -b * (x + l))) ∧
    (∀ B c a b l : ℂ, B ≠ 0 → c ^ 3 = B → l ^ 3 = 1 → b ^ 2 = a ^ 3 + B → a + l * c ≠ 0 →
      ∃ (hP : (shortCurve 0 B).toAffine.Nonsingular a b)
        (hT : (shortCurve 0 B).toAffine.Nonsingular (-(l * c)) 0)
        (hS : (shortCurve 0 B).toAffine.Nonsingular
          ((b / (a + l * c)) ^ 2 - a + l * c)
          (-3 * l ^ 2 * c ^ 2 * b / (a + l * c) ^ 2)),
        WeierstrassCurve.Affine.Point.some _ _ hT +
          WeierstrassCurve.Affine.Point.some _ _ hT = 0 ∧
        WeierstrassCurve.Affine.Point.some _ _ hP +
          WeierstrassCurve.Affine.Point.some _ _ hT =
          WeierstrassCurve.Affine.Point.some _ _ hS) ∧
    (∀ B c ω a b : ℂ, B ≠ 0 → c ^ 3 = B → ω ^ 2 + ω + 1 = 0 → b ^ 2 = a ^ 3 + B → b ≠ 0 →
      (Function.Injective (yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c))) ↔
        a ≠ 0 ∧ a ^ 3 ≠ 8 * B)) ∧
    (∀ B c ω a b : ℂ, B ≠ 0 → c ^ 3 = B → ω ^ 2 + ω + 1 = 0 →
      b ^ 2 = a ^ 3 + B → b ≠ 0 → a ≠ 0 → a ^ 3 ≠ 8 * B →
      let u := yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c))
      crossRatio (u 0) (u 1) (u 2) (u 3) = 1 / (1 + ω) ∧
      (-(ω ^ 2 * c) - (-(ω * c))) / (-c - (-(ω * c))) = 1 / (1 + ω) ∧
      crJ (crossRatio (u 0) (u 1) (u 2) (u 3)) = 0) ∧
    (∀ B c ω a₁ b₁ a₂ b₂ : ℂ, B ≠ 0 → c ^ 3 = B → ω ^ 2 + ω + 1 = 0 →
      b₁ ^ 2 = a₁ ^ 3 + B → b₁ ≠ 0 → a₁ ≠ 0 → a₁ ^ 3 ≠ 8 * B →
      b₂ ^ 2 = a₂ ^ 3 + B → b₂ ≠ 0 → a₂ ≠ 0 → a₂ ^ 3 ≠ 8 * B →
      MobiusEquiv4
        (yTuple 0 a₁ b₁ (-c) (-(ω * c)) (-(ω ^ 2 * c)))
        (yTuple 0 a₂ b₂ (-c) (-(ω * c)) (-(ω ^ 2 * c)))) ∧
    (∀ B c ω a b : ℂ, B ≠ 0 → c ^ 3 = B → ω ^ 2 + ω + 1 = 0 →
      b ^ 2 = a ^ 3 + B → b ≠ 0 → a ≠ 0 → a ^ 3 ≠ 8 * B →
      let u := yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c))
      yTuple 0 (ω * a) b (-c) (-(ω * c)) (-(ω ^ 2 * c)) = ![u 0, u 3, u 1, u 2] ∧
      crossRatio (u 0) (u 2) (u 3) (u 1) = 1 / (1 - crossRatio (u 0) (u 1) (u 2) (u 3)) ∧
      (∀ t : ℂ, t ≠ 1 → t = 1 / (1 - t) → t ^ 2 - t + 1 = 0 ∧ crJ t = 0)) ∧
    (∀ A B e₁ e₂ e₃ : ℂ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
      (∀ x : ℂ, x ^ 3 + A * x + B = (x - e₁) * (x - e₂) * (x - e₃)) →
      (∀ a b e : ℂ, e ^ 3 + A * e + B = 0 → b ^ 2 = a ^ 3 + A * a + B → a ≠ e →
        ∃ (hP : (shortCurve A B).toAffine.Nonsingular a b)
          (hT : (shortCurve A B).toAffine.Nonsingular e 0)
          (hS : (shortCurve A B).toAffine.Nonsingular
            ((b / (a - e)) ^ 2 - a - e) (-b * (3 * e ^ 2 + A) / (a - e) ^ 2)),
          WeierstrassCurve.Affine.Point.some _ _ hP +
            WeierstrassCurve.Affine.Point.some _ _ hT =
            WeierstrassCurve.Affine.Point.some _ _ hS) ∧
      (∃ hE : (shortCurve A B).IsElliptic, (letI := hE; (shortCurve A B).j = 0) ↔ A = 0) ∧
      ((∀ a₁ b₁ a₂ b₂ : ℂ,
          b₁ ^ 2 = a₁ ^ 3 + A * a₁ + B →
          Function.Injective (yTuple A a₁ b₁ e₁ e₂ e₃) →
          b₂ ^ 2 = a₂ ^ 3 + A * a₂ + B →
          Function.Injective (yTuple A a₂ b₂ e₁ e₂ e₃) →
          MobiusEquiv4 (yTuple A a₁ b₁ e₁ e₂ e₃) (yTuple A a₂ b₂ e₁ e₂ e₃)) ↔
        A = 0)) ∧
    ((∀ a b l : ℂ, l ^ 3 = l → b ^ 2 = a ^ 3 - a → a ≠ l →
        ∃ (hP : (shortCurve (-1) 0).toAffine.Nonsingular a b)
          (hT : (shortCurve (-1) 0).toAffine.Nonsingular l 0)
          (hS : (shortCurve (-1) 0).toAffine.Nonsingular
            ((b / (a - l)) ^ 2 - a - l) (-b * (3 * l ^ 2 - 1) / (a - l) ^ 2)),
          WeierstrassCurve.Affine.Point.some _ _ hP +
            WeierstrassCurve.Affine.Point.some _ _ hT =
            WeierstrassCurve.Affine.Point.some _ _ hS ∧
          -b * (3 * l ^ 2 - 1) / (a - l) ^ 2 =
            -b * ((3 * l ^ 2 - 1) * a - 2 * l ^ 3) / (a - l) ^ 3) ∧
     (∀ a b : ℂ, b ≠ 0 → a ≠ 0 → a ≠ 1 → a ≠ -1 →
        a ^ 2 - 2 * a - 1 ≠ 0 → 3 * a ^ 2 + 2 * a + 1 ≠ 0 →
        crossRatio b (-b / a ^ 2) (2 * b / (a - 1) ^ 2) (2 * b / (a + 1) ^ 2) =
          (2 * (1 + a ^ 2) * (-4 * a)) / ((a ^ 2 - 2 * a - 1) * (3 * a ^ 2 + 2 * a + 1))) ∧
     (∀ ω a b : ℂ, ω ^ 2 + ω + 1 = 0 → b ^ 2 = a ^ 3 + 1 → b ≠ 0 →
        let u := yTuple 0 a b (-1) (-ω) (-(ω ^ 2))
        let w := lattesF ((b + 1) / 2)
        (∃ (hP : (shortCurve 0 1).toAffine.Nonsingular a b) (x' y' : ℂ)
            (hQ : (shortCurve 0 1).toAffine.Nonsingular x' y'),
            -(WeierstrassCurve.Affine.Point.some _ _ hP +
              WeierstrassCurve.Affine.Point.some _ _ hP) =
              WeierstrassCurve.Affine.Point.some _ _ hQ ∧
            (y' + 1) / 2 = w) ∧
        (a ≠ 0 → a ^ 3 ≠ 8 →
          ∀ z : ℂ, 2 * z - 1 ≠ 0 →
            (lattesF z = w ↔ ∃ i : Fin 4, z = (u i + 1) / 2)))) := by
  sorry

end OMA.S_mo_412473_c2
