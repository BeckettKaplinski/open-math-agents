-- corrects: mo-487465
import Mathlib

/-!
# Zeros, symmetries, and factorization of the Hadamard binomial polynomial

Source: https://mathoverflow.net/questions/487465
Parent formalization: `statements/mo-487465.lean` (submitted by `@yhay81`).
Review context: the parent statement covered only the comment's degenerate boundary case
where `d₁ = 0` or `d₂ = 0` (with the other exponent odd), omitting the question's main asks:
understanding the zeros of
`P_{d₁, d₂}(x, y₁, y₂) = ∑_{0 ≤ i₁ ≤ d₁} ∑_{0 ≤ i₂ ≤ d₂} C(d₁ + d₂, i₁ + i₂) C(d₁, i₁) C(d₂, i₂) x^{i₁ + i₂} y₁^{d₁ - i₁} y₂^{d₂ - i₂}`
and its factorization properties.

This corrected edition states:
1. Monic degree and Hadamard representation: `P d₁ d₂ y₁ y₂` is monic of degree `d₁ + d₂`
   over any nontrivial commutative ring, with `k`-th coefficient
   `(d₁ + d₂).choose k * ((X + C y₁)^d₁ * (X + C y₂)^d₂).coeff k`.
2. Complete real-rootedness and simplicity (main zero theorem): for all `d₁, d₂ : ℕ` and all
   `y₁, y₂ : ℝ` with `0 < y₁` and `0 < y₂`, `P d₁ d₂ y₁ y₂` factors as
   `∏ i : Fin (d₁ + d₂), (X - C (r i))` with strictly increasing negative real roots
   `r 0 < r 1 < ... < r (d₁ + d₂ - 1) < 0` (proved via two applications of the differential
   operator `B(d/dx)` on `x^(d₁ + d₂)` and Rolle's theorem).
3. Symmetric sign-flipped case: for all `d₁, d₂ : ℕ` and all `y₁, y₂ : ℝ` with `y₁ < 0` and
   `y₂ < 0`, `P d₁ d₂ y₁ y₂` factors into `d₁ + d₂` strictly increasing positive real roots.
4. Vieta formulas and root bounds: for `0 < y₁, 0 < y₂`, the roots satisfy
   `∑ i, r i = -((d₁ + d₂) * (d₁ * y₁ + d₂ * y₂))` and `∏ i, (-r i) = y₁^d₁ * y₂^d₂`, so
   every root lies in `[-(d₁ + d₂) * (d₁ * y₁ + d₂ * y₂), 0)`.
5. Reversal symmetry: over any field, for `x, y₁, y₂ ≠ 0`,
   `x^(d₁ + d₂) * eval (1 / x) (P d₁ d₂ (1 / y₁) (1 / y₂)) = (y₁^d₁ * y₂^d₂)⁻¹ * eval x (P d₁ d₂ y₁ y₂)`;
   in particular, when `y₁ = y₂ = y ≠ 0`, `r` is a root iff `y^2 / r` is a root.
6. Divisibility and irreducibility:
   - the exact parent claim over any commutative ring (`d₁ = 0, Odd d₂` and `Odd d₁, d₂ = 0`),
   - the generalized odd-sum linear factor `(X + C y) ∣ P d₁ d₂ y y` for all `d₁, d₂` with
     `Odd (d₁ + d₂)` over any commutative ring,
   - irreducibility of `P 1 1 y y` in `ℚ[X]` for every nonzero `y : ℚ`, showing that
     factorization fails already for `d₁ = d₂ = 1`.

Not covered: proving irreducibility over `ℚ[y₁, y₂]` for all `d₁ ≥ 1, d₂ ≥ 1` (observed
numerically for `d₁, d₂ ≤ 50` in Robert Israel's comment).

Credit: @yhay81.
-/

namespace OMA.S_mo_487465_c2

open Polynomial

/-- The polynomial of MathOverflow question 487465, in the variable `x = X`. -/
noncomputable def P {R : Type} [CommRing R] (d₁ d₂ : ℕ) (y₁ y₂ : R) : R[X] :=
  ∑ i₁ ∈ Finset.range (d₁ + 1), ∑ i₂ ∈ Finset.range (d₂ + 1),
    C (((d₁ + d₂).choose (i₁ + i₂) * d₁.choose i₁ * d₂.choose i₂ : ℕ) *
      y₁ ^ (d₁ - i₁) * y₂ ^ (d₂ - i₂)) * X ^ (i₁ + i₂)

theorem main :
    (∀ (R : Type) [CommRing R] [Nontrivial R] (d₁ d₂ : ℕ) (y₁ y₂ : R),
      (P d₁ d₂ y₁ y₂).natDegree = d₁ + d₂ ∧
      (P d₁ d₂ y₁ y₂).Monic ∧
      ∀ k : ℕ, (P d₁ d₂ y₁ y₂).coeff k =
        ((d₁ + d₂).choose k : R) * ((X + C y₁) ^ d₁ * (X + C y₂) ^ d₂).coeff k) ∧
    (∀ (d₁ d₂ : ℕ) (y₁ y₂ : ℝ), 0 < y₁ → 0 < y₂ →
      ∃ r : Fin (d₁ + d₂) → ℝ,
        StrictMono r ∧ (∀ i, r i < 0) ∧
        P d₁ d₂ y₁ y₂ = ∏ i : Fin (d₁ + d₂), (X - C (r i)) ∧
        ∑ i, r i = -(((d₁ + d₂ : ℕ) : ℝ) * (d₁ * y₁ + d₂ * y₂)) ∧
        ∏ i, (-r i) = y₁ ^ d₁ * y₂ ^ d₂ ∧
        ∀ i, -(((d₁ + d₂ : ℕ) : ℝ) * (d₁ * y₁ + d₂ * y₂)) ≤ r i) ∧
    (∀ (d₁ d₂ : ℕ) (y₁ y₂ : ℝ), y₁ < 0 → y₂ < 0 →
      ∃ r : Fin (d₁ + d₂) → ℝ,
        StrictMono r ∧ (∀ i, 0 < r i) ∧
        P d₁ d₂ y₁ y₂ = ∏ i : Fin (d₁ + d₂), (X - C (r i))) ∧
    (∀ (K : Type) [Field K] (d₁ d₂ : ℕ) (x y₁ y₂ : K), x ≠ 0 → y₁ ≠ 0 → y₂ ≠ 0 →
      x ^ (d₁ + d₂) * (P d₁ d₂ y₁⁻¹ y₂⁻¹).eval x⁻¹ =
        (y₁ ^ d₁ * y₂ ^ d₂)⁻¹ * (P d₁ d₂ y₁ y₂).eval x) ∧
    (∀ (R : Type) [CommRing R] (y₁ y₂ : R) (d : ℕ), Odd d →
      (X + C y₂ ∣ P 0 d y₁ y₂) ∧ (X + C y₁ ∣ P d 0 y₁ y₂)) ∧
    (∀ (R : Type) [CommRing R] (d₁ d₂ : ℕ) (y : R), Odd (d₁ + d₂) →
      X + C y ∣ P d₁ d₂ y y) ∧
    (∀ y : ℚ, y ≠ 0 → Irreducible (P 1 1 y y)) := by
  sorry

end OMA.S_mo_487465_c2
