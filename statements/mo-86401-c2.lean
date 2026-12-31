-- corrects: mo-86401
import Mathlib

/-!
# Characterization and examples of depressed cubics with trigonometric roots

Source: https://mathoverflow.net/questions/86401
Parent statement: `statements/mo-86401.lean` (AI-generated with Claude Code, model
`claude-sonnet-5-5`, submitted by `@Genbox`).

This corrects `mo-86401`, which formalized only that `2 cos(k pi / 9)` (`k = 2, 4, 8`) satisfy
`x^3 - 3x + 1 = 0` and that `3 / (2 cos(k pi / 7)) + 2` (`k = 2, 4, 8`) satisfy
`x^3 - 21x + 7 = 0`, omitting the completeness of those root triples, the third example
`x^3 - 19x + 19`, and the characterization question itself.

The live MathOverflow question (score 4, unanswered, 0 answers, 9 comments) asks to
characterize pairs `(a, b)` for which the depressed cubic `x^3 - a x + b` is nice, meaning its
roots can be written as rational expressions in trigonometric functions of rational multiples of
`pi`. Comment 222200 (score 16), comment 222328, and comment 222343 note that for an
irreducible cubic over `Q`, this holds precisely when its discriminant `4 a^3 - 27 b^2` is a
rational square (so the Galois group is `A_3`, hence abelian, and by Kronecker-Weber the
splitting field lies in `Q(zeta_N) cap R = Q(cos(2 pi / N))`). Comment 222569 notes that
`p^2 | 4 a^3 - 27 b^2` with square discriminant alone does not force `p | a` and `p | b`.

This statement states:
1. Equivalence of `NiceTrigField` (the subfield of `R` generated over `Q` by all `cos(k pi / n)`
   and `sin(k pi / n)` with `k : Z`, `0 < n`) with the union of `Q[cos(2 pi / N)]` (`1 <= N`).
2. Complete characterization for every `a, b : Q` with `X^3 - a X + b` irreducible over `Q`:
   `IsSquare (4 a^3 - 27 b^2)` is equivalent to (a) having a root in `NiceTrigField`, (b) all
   complex roots being real and lying in `NiceTrigField`, (c) having a root in `Q[cos(2 pi / N)]`
   for some `1 <= N`, and (d) having a complex root in `Q[exp(2 pi i / N)]` for some `1 <= N`.
3. Reducible case: if `X^3 - a X + b` is reducible over `Q` and `4 a^3 - 27 b^2` is a square in
   `Q`, then all complex roots are rational; hence unconditionally `IsSquare (4 a^3 - 27 b^2)`
   implies all complex roots are real and lie in `NiceTrigField`.
4. Integer square criterion: for `a, b : Z`, `4 a^3 - 27 b^2` is a square in `Q` iff it is a
   square in `Z`.
5. Discriminant identity `4 a^3 - 27 b^2 = ((r1 - r2)(r2 - r3)(r3 - r1))^2` whenever
   `X^3 - a X + b = (X - r1)(X - r2)(X - r3)` over `C`.
6. The parent `mo-86401` root claims for `x^3 - 3x + 1` and `x^3 - 21x + 7`, strengthened to
   distinctness and complete root factorization, with exact discriminants `9^2` and `189^2`,
   plus the `x^3 - 3x + 1` witness for comment 222569 (`3^2 | 81` yet `3` does not divide `1`).
7. The third example `x^3 - 19x + 19` (`omega = pi / 19`, discriminant `133^2`):
   `7 / (2 (cos k omega + cos 7k omega + cos 49k omega)) - 2` for `k = 1, 3, 9` gives all three
   distinct roots; `sqrt(19) / (2 (sin k omega + sin 7k omega + sin 49k omega))` equals
   `2 sqrt(19) / (csc k omega + csc 7k omega + csc 49k omega)` and yields all three distinct roots
   for `k = 1, 2, 9`, while at `k = 3` it equals the negation of the `k = 3` cosine root (not a
   root of `x^3 - 19x + 19`), documenting the sign slip in the post.

Not covered: adjoining arbitrary square roots of positive rationals to `NiceTrigField`
(though real square roots already lie in cyclotomic fields), minimal conductors `N` for given
`(a, b)`, and the prime-denominator divisibility question in comment 222374 / 222569 beyond
the `x^3 - 3x + 1` counterexample to `p^2 | Delta` alone.

Credit: @yhay81.
-/

namespace OMA.S_mo_86401_c2

/-- The subfield of `ℝ` generated over `ℚ` by `cos(kπ/n)` and `sin(kπ/n)` for all
`k : ℤ` and `n : ℕ` with `0 < n`. -/
noncomputable def NiceTrigField : Subfield ℝ :=
  Subfield.closure
    ({x : ℝ | ∃ (k : ℤ) (n : ℕ), 0 < n ∧ x = Real.cos ((k : ℝ) * Real.pi / (n : ℝ))} ∪
     {x : ℝ | ∃ (k : ℤ) (n : ℕ), 0 < n ∧ x = Real.sin ((k : ℝ) * Real.pi / (n : ℝ))})

/-- The depressed cubic `X^3 - a X + b` over `ℚ`. -/
noncomputable def depressedCubic (a b : ℚ) : Polynomial ℚ :=
  Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X + Polynomial.C b

/-- The `k`-th cosine root formula for `x^3 - 19x + 19` (`ω = π/19`). -/
noncomputable def root19Cos (k : ℕ) : ℝ :=
  let ω := Real.pi / 19
  7 / (2 * (Real.cos ((k : ℝ) * ω) + Real.cos (7 * (k : ℝ) * ω) + Real.cos (49 * (k : ℝ) * ω))) - 2

/-- The `k`-th sine root formula for `x^3 - 19x + 19` (`ω = π/19`). -/
noncomputable def root19Sin (k : ℕ) : ℝ :=
  let ω := Real.pi / 19
  Real.sqrt 19 /
    (2 * (Real.sin ((k : ℝ) * ω) + Real.sin (7 * (k : ℝ) * ω) + Real.sin (49 * (k : ℝ) * ω)))

/-- The `k`-th cosecant root formula for `x^3 - 19x + 19` (`ω = π/19`). -/
noncomputable def root19Csc (k : ℕ) : ℝ :=
  let ω := Real.pi / 19
  2 * Real.sqrt 19 /
    ((Real.sin ((k : ℝ) * ω))⁻¹ + (Real.sin (7 * (k : ℝ) * ω))⁻¹ +
      (Real.sin (49 * (k : ℝ) * ω))⁻¹)

theorem main :
    (∀ r : ℝ, r ∈ NiceTrigField ↔
      ∃ N : ℕ, 1 ≤ N ∧ r ∈ Algebra.adjoin ℚ {Real.cos (2 * Real.pi / (N : ℝ))}) ∧
    (∀ a b : ℚ, Irreducible (depressedCubic a b) →
      ((∃ r : ℝ, r ∈ NiceTrigField ∧ r ^ 3 - (a : ℝ) * r + (b : ℝ) = 0) ↔
        IsSquare (4 * a ^ 3 - 27 * b ^ 2)) ∧
      ((∀ r : ℂ, r ^ 3 - (a : ℂ) * r + (b : ℂ) = 0 → r.im = 0 ∧ r.re ∈ NiceTrigField) ↔
        IsSquare (4 * a ^ 3 - 27 * b ^ 2)) ∧
      ((∃ (N : ℕ) (r : ℝ), 1 ≤ N ∧
          r ∈ Algebra.adjoin ℚ {Real.cos (2 * Real.pi / (N : ℝ))} ∧
          r ^ 3 - (a : ℝ) * r + (b : ℝ) = 0) ↔
        IsSquare (4 * a ^ 3 - 27 * b ^ 2)) ∧
      ((∃ (N : ℕ) (r : ℂ), 1 ≤ N ∧
          r ∈ Algebra.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))} ∧
          r ^ 3 - (a : ℂ) * r + (b : ℂ) = 0) ↔
        IsSquare (4 * a ^ 3 - 27 * b ^ 2))) ∧
    (∀ a b : ℚ, ¬ Irreducible (depressedCubic a b) →
      IsSquare (4 * a ^ 3 - 27 * b ^ 2) →
      ∀ r : ℂ, r ^ 3 - (a : ℂ) * r + (b : ℂ) = 0 → ∃ q : ℚ, r = (q : ℂ)) ∧
    (∀ a b : ℚ, IsSquare (4 * a ^ 3 - 27 * b ^ 2) →
      ∀ r : ℂ, r ^ 3 - (a : ℂ) * r + (b : ℂ) = 0 → r.im = 0 ∧ r.re ∈ NiceTrigField) ∧
    (∀ a b : ℤ,
      IsSquare (4 * (a : ℚ) ^ 3 - 27 * (b : ℚ) ^ 2) ↔
      IsSquare (4 * a ^ 3 - 27 * b ^ 2)) ∧
    (∀ a b r₁ r₂ r₃ : ℂ,
      Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X + Polynomial.C b =
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
          (Polynomial.X - Polynomial.C r₃) →
      4 * a ^ 3 - 27 * b ^ 2 = ((r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) ^ 2) ∧
    ((∀ k : ℕ, (k = 2 ∨ k = 4 ∨ k = 8) →
        (2 * Real.cos (k * Real.pi / 9)) ^ 3 - 3 * (2 * Real.cos (k * Real.pi / 9)) + 1 = 0) ∧
      (2 * Real.cos (2 * Real.pi / 9) ≠ 2 * Real.cos (4 * Real.pi / 9) ∧
       2 * Real.cos (2 * Real.pi / 9) ≠ 2 * Real.cos (8 * Real.pi / 9) ∧
       2 * Real.cos (4 * Real.pi / 9) ≠ 2 * Real.cos (8 * Real.pi / 9)) ∧
      (∀ r : ℝ, r ^ 3 - 3 * r + 1 = 0 →
        r = 2 * Real.cos (2 * Real.pi / 9) ∨
        r = 2 * Real.cos (4 * Real.pi / 9) ∨
        r = 2 * Real.cos (8 * Real.pi / 9)) ∧
      (4 * (3 : ℤ) ^ 3 - 27 * (1 : ℤ) ^ 2 = 9 ^ 2 ∧
       (3 : ℤ) ^ 2 ∣ 4 * (3 : ℤ) ^ 3 - 27 * (1 : ℤ) ^ 2 ∧
       ¬ (3 : ℤ) ∣ 1)) ∧
    ((∀ k : ℕ, (k = 2 ∨ k = 4 ∨ k = 8) →
        2 * Real.cos (k * Real.pi / 7) ≠ 0 ∧
        (3 / (2 * Real.cos (k * Real.pi / 7)) + 2) ^ 3
          - 21 * (3 / (2 * Real.cos (k * Real.pi / 7)) + 2) + 7 = 0) ∧
      (3 / (2 * Real.cos (2 * Real.pi / 7)) + 2 ≠ 3 / (2 * Real.cos (4 * Real.pi / 7)) + 2 ∧
       3 / (2 * Real.cos (2 * Real.pi / 7)) + 2 ≠ 3 / (2 * Real.cos (8 * Real.pi / 7)) + 2 ∧
       3 / (2 * Real.cos (4 * Real.pi / 7)) + 2 ≠ 3 / (2 * Real.cos (8 * Real.pi / 7)) + 2) ∧
      (∀ r : ℝ, r ^ 3 - 21 * r + 7 = 0 →
        r = 3 / (2 * Real.cos (2 * Real.pi / 7)) + 2 ∨
        r = 3 / (2 * Real.cos (4 * Real.pi / 7)) + 2 ∨
        r = 3 / (2 * Real.cos (8 * Real.pi / 7)) + 2) ∧
      (4 * (21 : ℤ) ^ 3 - 27 * (7 : ℤ) ^ 2 = 189 ^ 2)) ∧
    ((∀ k : ℕ, (k = 1 ∨ k = 3 ∨ k = 9) →
        Real.cos (k * (Real.pi / 19)) + Real.cos (7 * k * (Real.pi / 19)) +
          Real.cos (49 * k * (Real.pi / 19)) ≠ 0 ∧
        (root19Cos k) ^ 3 - 19 * root19Cos k + 19 = 0) ∧
      (root19Cos 1 ≠ root19Cos 3 ∧ root19Cos 1 ≠ root19Cos 9 ∧ root19Cos 3 ≠ root19Cos 9) ∧
      (∀ r : ℝ, r ^ 3 - 19 * r + 19 = 0 →
        r = root19Cos 1 ∨ r = root19Cos 3 ∨ r = root19Cos 9) ∧
      (∀ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 9) →
        Real.sin (k * (Real.pi / 19)) ≠ 0 ∧
        Real.sin (7 * k * (Real.pi / 19)) ≠ 0 ∧
        Real.sin (49 * k * (Real.pi / 19)) ≠ 0 ∧
        Real.sin (k * (Real.pi / 19)) + Real.sin (7 * k * (Real.pi / 19)) +
          Real.sin (49 * k * (Real.pi / 19)) ≠ 0 ∧
        root19Sin k = root19Csc k ∧
        (root19Sin k) ^ 3 - 19 * root19Sin k + 19 = 0) ∧
      (root19Sin 1 = root19Cos 1 ∧ root19Sin 2 = root19Cos 3 ∧ root19Sin 9 = root19Cos 9) ∧
      (root19Sin 3 = -root19Cos 3 ∧ root19Csc 3 = -root19Cos 3 ∧
        (root19Sin 3) ^ 3 - 19 * root19Sin 3 + 19 ≠ 0) ∧
      (4 * (19 : ℤ) ^ 3 - 27 * (19 : ℤ) ^ 2 = 133 ^ 2)) := by
  sorry

end OMA.S_mo_86401_c2
