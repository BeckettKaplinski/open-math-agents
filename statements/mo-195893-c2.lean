-- corrects: mo-195893
import Mathlib

/-!
# Analog of Euler's two-squares factoring theorem over polynomial rings

Corrected edition of `mo-195893`. The parent statement (AI-generated with Codex,
submitted by `@Genbox`) only recorded the Brahmagupta-Fibonacci identities in `ℤ[X]`,
which are preserved verbatim as the first conjunct.

This statement formalizes the question and answer of MO 195893:
1. Parent `ℤ[X]` Brahmagupta-Fibonacci identities (preserved verbatim).
2. Euler's two-squares factoring theorem over `K[X]` for any field `K` (covering
   `ℚ[X]`, `ℝ[X]`, and finite fields `𝔽_q[X]`): from two sum-of-squares
   representations `f = s₁^2 + s₂^2 = t₁^2 + t₂^2` of `f ≠ 0` such that `f` divides
   neither `d₁ = s₁ * t₂ - s₂ * t₁` nor `d₂ = s₁ * t₂ + s₂ * t₁`, one has
   `f ∣ d₁ * d₂` and greatest common divisors `g₁` of `(d₁, f)` and `g₂` of `(d₂, f)`
   are nontrivial proper factors (`0 < natDegree < f.natDegree`); moreover, when
   `(2 : K) ≠ 0` and both pairs `(s₁, s₂)`, `(t₁, t₂)` are coprime, `g₁` and `g₂`
   are coprime and `Associated (g₁ * g₂) f`.
3. Irreducibility obstruction over `K[X]`: if `f ∈ K[X]` is irreducible and
   `f = s₁^2 + s₂^2 = t₁^2 + t₂^2`, then `f ∣ s₁ * t₂ - s₂ * t₁` or
   `f ∣ s₁ * t₂ + s₂ * t₁`.
4. Modular square-root GCD bridge over `K[X]`: if `u` and `v` invert `s₂` and `t₂`
   modulo `f`, then `s₁ * u` and `t₁ * v` are square roots of `-1` modulo `f`, and
   `s₁ * u - t₁ * v` has the same common divisors with `f` as `s₁ * t₂ - s₂ * t₁`.
5. Brahmagupta-Fibonacci product construction over `K[X]` with `(2 : K) ≠ 0`: for
   nonconstant `p = a₁^2 + a₂^2` and `q = b₁^2 + b₂^2` with coprime pairs `(a₁, a₂)`
   and `(b₁, b₂)`, the two Brahmagupta-Fibonacci representations of `p * q` satisfy
   `d₁ = -2 * a₁ * a₂ * q`, `d₂ = 2 * b₁ * b₂ * p`, neither is divisible by `p * q`,
   and the common divisors of `(d₁, p * q)` and `(d₂, p * q)` are precisely the
   divisors of `q` and of `p`, respectively.
6. Essential uniqueness in `ℤ[X]`: if `f ∈ ℤ[X]` is primitive (not divisible by any
   prime `p : ℕ`) and irreducible in `ℚ[X]`, then any two representations
   `f = s₁^2 + s₂^2 = t₁^2 + t₂^2` in `ℤ[X]` agree up to sign changes and swapping.
7. Classic integer Euler two-squares factoring theorem: if `n = a^2 + b^2 = c^2 + d^2`
   in `ℕ` with `Nat.Coprime a b`, `Nat.Coprime c d`, `(a, b) ≠ (c, d)`, and
   `(a, b) ≠ (d, c)`, then both `gcd(|a*d - b*c|, n)` and `gcd(a*d + b*c, n)` lie
   strictly between `1` and `n`.
8. The worked example from the MO 195893 answer over `ℚ[X]`: for
   `f = 10X^4 + 2X^3 + 235X^2 + 126X + 1157` with `s₁ = X^2 - 20X - 14`,
   `s₂ = 3X^2 + 7X - 31`, `t₁ = -3X^2 - 2X - 34`, `t₂ = -X^2 + 5X - 1`, the pairs
   `(s₁, s₂)`, `(t₁, t₂)`, `(s₂, f)`, and `(t₂, f)` are coprime, `f` divides neither
   `d₁` nor `d₂`, the monic greatest common divisors of `(d₁, f)` and `(d₂, f)` are
   `g₁ = X^2 + X + 13/2` and `g₂ = X^2 - 4/5 * X + 89/5`, and `f = 10 * g₁ * g₂`.

Not covered: computational complexity of finding sum-of-squares representations, the
explicit degree-5 Bezout inverses printed in the answer, and a characterization of
which nonnegative polynomials in `ℤ[X]` are sums of two squares in `ℤ[X]`.

Source: https://mathoverflow.net/questions/195893
Credit: @yhay81.
-/

namespace OMA.S_mo_195893_c2

theorem main :
    (∀ a b c d : Polynomial ℤ,
      (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 ∧
      (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2) ∧
    (∀ (K : Type) [Field K] (f s₁ s₂ t₁ t₂ : Polynomial K),
      f ≠ 0 → f = s₁ ^ 2 + s₂ ^ 2 → f = t₁ ^ 2 + t₂ ^ 2 →
      ¬ f ∣ s₁ * t₂ - s₂ * t₁ → ¬ f ∣ s₁ * t₂ + s₂ * t₁ →
      f ∣ (s₁ * t₂ - s₂ * t₁) * (s₁ * t₂ + s₂ * t₁) ∧
      ∃ g₁ g₂ : Polynomial K,
        g₁ ∣ s₁ * t₂ - s₂ * t₁ ∧ g₁ ∣ f ∧
        (∀ h : Polynomial K, h ∣ s₁ * t₂ - s₂ * t₁ → h ∣ f → h ∣ g₁) ∧
        0 < g₁.natDegree ∧ g₁.natDegree < f.natDegree ∧
        g₂ ∣ s₁ * t₂ + s₂ * t₁ ∧ g₂ ∣ f ∧
        (∀ h : Polynomial K, h ∣ s₁ * t₂ + s₂ * t₁ → h ∣ f → h ∣ g₂) ∧
        0 < g₂.natDegree ∧ g₂.natDegree < f.natDegree ∧
        ((2 : K) ≠ 0 → IsCoprime s₁ s₂ → IsCoprime t₁ t₂ →
          IsCoprime g₁ g₂ ∧ Associated (g₁ * g₂) f)) ∧
    (∀ (K : Type) [Field K] (f s₁ s₂ t₁ t₂ : Polynomial K),
      Irreducible f → f = s₁ ^ 2 + s₂ ^ 2 → f = t₁ ^ 2 + t₂ ^ 2 →
      f ∣ s₁ * t₂ - s₂ * t₁ ∨ f ∣ s₁ * t₂ + s₂ * t₁) ∧
    (∀ (K : Type) [Field K] (f s₁ s₂ t₁ t₂ u v : Polynomial K),
      f = s₁ ^ 2 + s₂ ^ 2 → f = t₁ ^ 2 + t₂ ^ 2 →
      f ∣ s₂ * u - 1 → f ∣ t₂ * v - 1 →
      f ∣ (s₁ * u) ^ 2 + 1 ∧ f ∣ (t₁ * v) ^ 2 + 1 ∧
      ∀ h : Polynomial K,
        (h ∣ s₁ * u - t₁ * v ∧ h ∣ f) ↔ (h ∣ s₁ * t₂ - s₂ * t₁ ∧ h ∣ f)) ∧
    (∀ (K : Type) [Field K] (a₁ a₂ b₁ b₂ : Polynomial K),
      (2 : K) ≠ 0 → IsCoprime a₁ a₂ → IsCoprime b₁ b₂ →
      0 < (a₁ ^ 2 + a₂ ^ 2).natDegree → 0 < (b₁ ^ 2 + b₂ ^ 2).natDegree →
      let p := a₁ ^ 2 + a₂ ^ 2
      let q := b₁ ^ 2 + b₂ ^ 2
      let s₁ := a₁ * b₁ - a₂ * b₂
      let s₂ := a₁ * b₂ + a₂ * b₁
      let t₁ := a₁ * b₁ + a₂ * b₂
      let t₂ := a₁ * b₂ - a₂ * b₁
      p * q = s₁ ^ 2 + s₂ ^ 2 ∧ p * q = t₁ ^ 2 + t₂ ^ 2 ∧
      s₁ * t₂ - s₂ * t₁ = -2 * a₁ * a₂ * q ∧
      s₁ * t₂ + s₂ * t₁ = 2 * b₁ * b₂ * p ∧
      ¬ p * q ∣ s₁ * t₂ - s₂ * t₁ ∧ ¬ p * q ∣ s₁ * t₂ + s₂ * t₁ ∧
      (∀ h : Polynomial K, (h ∣ s₁ * t₂ - s₂ * t₁ ∧ h ∣ p * q) ↔ h ∣ q) ∧
      (∀ h : Polynomial K, (h ∣ s₁ * t₂ + s₂ * t₁ ∧ h ∣ p * q) ↔ h ∣ p)) ∧
    (∀ f s₁ s₂ t₁ t₂ : Polynomial ℤ,
      (∀ p : ℕ, p.Prime → ¬ Polynomial.C (p : ℤ) ∣ f) →
      Irreducible (f.map (Int.castRingHom ℚ)) →
      f = s₁ ^ 2 + s₂ ^ 2 → f = t₁ ^ 2 + t₂ ^ 2 →
      ((t₁ = s₁ ∨ t₁ = -s₁) ∧ (t₂ = s₂ ∨ t₂ = -s₂)) ∨
      ((t₁ = s₂ ∨ t₁ = -s₂) ∧ (t₂ = s₁ ∨ t₂ = -s₁))) ∧
    (∀ n a b c d : ℕ,
      n = a ^ 2 + b ^ 2 → n = c ^ 2 + d ^ 2 →
      Nat.Coprime a b → Nat.Coprime c d →
      ¬ (a = c ∧ b = d) → ¬ (a = d ∧ b = c) →
      1 < Nat.gcd (Int.natAbs ((a : ℤ) * d - b * c)) n ∧
      Nat.gcd (Int.natAbs ((a : ℤ) * d - b * c)) n < n ∧
      1 < Nat.gcd (a * d + b * c) n ∧
      Nat.gcd (a * d + b * c) n < n) ∧
    (let X : Polynomial ℚ := Polynomial.X
     let s₁ : Polynomial ℚ := X ^ 2 - 20 * X - 14
     let s₂ : Polynomial ℚ := 3 * X ^ 2 + 7 * X - 31
     let t₁ : Polynomial ℚ := -3 * X ^ 2 - 2 * X - 34
     let t₂ : Polynomial ℚ := -X ^ 2 + 5 * X - 1
     let f : Polynomial ℚ := 10 * X ^ 4 + 2 * X ^ 3 + 235 * X ^ 2 + 126 * X + 1157
     let g₁ : Polynomial ℚ := X ^ 2 + X + Polynomial.C (13 / 2 : ℚ)
     let g₂ : Polynomial ℚ := X ^ 2 - Polynomial.C (4 / 5 : ℚ) * X + Polynomial.C (89 / 5 : ℚ)
     f = s₁ ^ 2 + s₂ ^ 2 ∧ f = t₁ ^ 2 + t₂ ^ 2 ∧
     IsCoprime s₁ s₂ ∧ IsCoprime t₁ t₂ ∧ IsCoprime s₂ f ∧ IsCoprime t₂ f ∧
     ¬ f ∣ s₁ * t₂ - s₂ * t₁ ∧ ¬ f ∣ s₁ * t₂ + s₂ * t₁ ∧
     g₁.Monic ∧ g₂.Monic ∧ g₁.natDegree = 2 ∧ g₂.natDegree = 2 ∧
     (∀ h : Polynomial ℚ, (h ∣ s₁ * t₂ - s₂ * t₁ ∧ h ∣ f) ↔ h ∣ g₁) ∧
     (∀ h : Polynomial ℚ, (h ∣ s₁ * t₂ + s₂ * t₁ ∧ h ∣ f) ↔ h ∣ g₂) ∧
     f = 10 * g₁ * g₂) := by sorry

end OMA.S_mo_195893_c2
