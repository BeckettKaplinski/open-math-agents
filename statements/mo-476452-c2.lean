-- corrects: mo-476452
import Mathlib

/-!
# Doubling, addition, and ratio formulas for `a(n) = (b₁ n + b₂) a(n-1) + (b₃ n + b₄) a(n-2)`

Source: https://mathoverflow.net/questions/476452
Parent formalization: `statements/mo-476452.lean`.
Thread status: question (score 2, 0 answers, 0 comments).

For the linear recurrence `a(n) = (b₁ n + b₂) a(n - 1) + (b₃ n + b₄) a(n - 2)` with ratio
`b(n) = a(n + 1) / a(n)`, the parent statement (flagged on 2026-12-13) covers only the
one-parameter family `b₁ = 1, b₂ = 2 - c, b₃ = c - 1, b₄ = 1 - c` where `a(n) = (n + c) n!`.

This corrected edition preserves the parent family verbatim and states:
1. **Parent family verbatim**: for every `c ≥ 2`, `seq c n = (n + c) n!` and
   `ratio c k = (k + 1)(k + c + 1)/(k + c)` at `k = n + u` and `k = 2n`.
2. **Constant-coefficient case (`b₁ = b₃ = 0`) over any commutative ring `R` and field `K`**:
   exact companion-matrix powering `![a(n + 1), a(n)] = M ^ n *ᵥ ![a₁, a₀]` (yielding `O(log n)`
   ring operations via binary exponentiation), exact addition formula
   `a(n + u + 1) = U(u + 1) a(n + 1) + b₄ U(u) a(n)`, doubling formulas for the fundamental
   solution `U`, and pure rational Möbius addition and doubling formulas for `b_U(n) = U(n+1)/U(n)`:
   `b_U(n + u) = (b_U(n) b_U(u) + b₄) / (b_U(n) + b_U(u) - b₂)` and
   `b_U(2n) = (b_U(n)^2 + b₄) / (2 b_U(n) - b₂)`.
3. **General four-parameter hypergeometric family (answering Q1 over any commutative ring `R`
   and field `K`, including finite fields `𝔽_q`)**: for arbitrary `r, s, p, q : R`, letting
   `t = p (s - r) - q`, `b₁ = r p`, `b₂ = p (2r - s) + 2q`, `b₃ = r p t`, `b₄ = (q - r p) t`,
   the sequence `hypSeq r s p q n = (r n + s) ∏_{j<n} (r p (j + 1) + q)` satisfies the recurrence
   and has the constant-cost rational ratio formula
   `hypSeq(n + 1) / hypSeq(n) = (r(n + 1) + s)(r p (n + 1) + q) / (r n + s)` wherever
   denominators are nonzero, specializing to the parent family at `(1, c, 1, 0)` and to the
   odd double factorial `(2n + 1)!!` at `(2, 1, 1, -1)`.
4. **General three-parameter d'Alembert-factorable family (answering Q1, including
   derangements)**: for any `α, β, γ : R`, setting `b₁ = α`, `b₂ = β - γ`, `b₃ = γ α`,
   `b₄ = γ (β - α)` gives the exact reduction
   `a(n + 1) - (α(n + 1) + β) a(n) = (-γ)^n (a₁ - (α + β) a₀)`. When `a₁ = (α + β) a₀`,
   the ratio `b(n) = α(n + 1) + β` obeys the linear addition and doubling formulas
   `b(n + u) = b(n) + b(u) - (α + β)` and `b(2n) = 2 b(n) - (α + β)`. At
   `(α, β, γ, a₀, a₁) = (1, 0, 1, 1, 0)` this gives the derangement recurrence
   `D(n + 1) = (n + 1) D(n) + (-1)^(n + 1)` and ratio `D(n + 1) / D(n) = (n + 1) + (-1)^(n+1)/D(n)`.
5. **Super-factorial growth and non-existence of rational doubling for `a(n)`**: when
   `b₁ ≥ 1`, `b₂, b₃, b₄, a₀ ≥ 0`, `a₁ ≥ 1` in `ℤ`, we have `a(n) ≥ n!` for all `n ≥ 1`; and
   for `a(n) = n!`, no rational function `P(n, a(n), ..., a(n+k)) / Q(n, a(n), ..., a(n+k))`
   with `P, Q ∈ ℚ[n, X₀, ..., X_k]` (of any degree and any window size `k`) can agree with
   `a(2n) = (2n)!` for all sufficiently large `n` (with `Q` eventually nonzero along the
   trajectory).

Not covered: a complete classification of all parameters `(b₁, b₂, b₃, b₄)` admitting
`O((log n)^m)` doubling formulas for `b(n)` beyond the constant-coefficient, four-parameter
hypergeometric, and three-parameter d'Alembert families (for instance, non-factorable
confluent hypergeometric / Bessel cases), or a formal Turing-machine bit-complexity model.

Credit: @yhay81
-/

open scoped BigOperators Matrix

namespace OMA.S_mo_476452_c2

/-- Parent sequence with `b₁ = 1, b₂ = 2 - c, b₃ = c - 1, b₄ = 1 - c`. -/
def seq (c : ℕ) : ℕ → ℤ
  | 0 => c
  | 1 => (c : ℤ) + 1
  | n + 2 => ((n : ℤ) + 4 - c) * seq c (n + 1) + ((c : ℤ) - 1) * ((n : ℤ) + 1) * seq c n

def ratio (c n : ℕ) : ℚ := (seq c (n + 1) : ℚ) / (seq c n : ℚ)

def formula (c k : ℕ) : ℚ := ((k : ℚ) + 1) * ((k : ℚ) + c + 1) / ((k : ℚ) + c)

/-- General recurrence `a(n) = (b₁ n + b₂) a(n - 1) + (b₃ n + b₄) a(n - 2)` over a ring. -/
def linRec {R : Type*} [CommRing R] (b₁ b₂ b₃ b₄ a₀ a₁ : R) : ℕ → R
  | 0 => a₀
  | 1 => a₁
  | n + 2 =>
    (b₁ * ((n + 2 : ℕ) : R) + b₂) * linRec b₁ b₂ b₃ b₄ a₀ a₁ (n + 1) +
    (b₃ * ((n + 2 : ℕ) : R) + b₄) * linRec b₁ b₂ b₃ b₄ a₀ a₁ n

/-- Companion matrix for the constant-coefficient case `b₁ = b₃ = 0`. -/
def compMat {R : Type*} [CommRing R] (b₂ b₄ : R) : Matrix (Fin 2) (Fin 2) R :=
  !![b₂, b₄; 1, 0]

/-- Four-parameter hypergeometric family `(r n + s) * ∏_{j<n} (r p (j + 1) + q)`. -/
def hypSeq {R : Type*} [CommRing R] (r s p q : R) (n : ℕ) : R :=
  (r * (n : R) + s) * ∏ j ∈ Finset.range n, (r * p * ((j + 1 : ℕ) : R) + q)

/-- Trajectory evaluation of a multivariate polynomial at `(n, n!, (n+1)!, ..., (n+k)!)`. -/
noncomputable def evalFactWindow (k : ℕ) (P : MvPolynomial (Option (Fin (k + 1))) ℚ) (n : ℕ) : ℚ :=
  MvPolynomial.eval (fun v =>
    match v with
    | none => (n : ℚ)
    | some j => ((n + j.val).factorial : ℚ)) P

theorem main :
    (∀ c : ℕ, 2 ≤ c →
      (∀ n, seq c n = ((n : ℤ) + c) * (n.factorial : ℤ)) ∧
      (∀ n u, ratio c (n + u) = formula c (n + u)) ∧
      (∀ n, ratio c (2 * n) = formula c (2 * n))) ∧
    (∀ (R : Type*) [CommRing R] (b₂ b₄ a₀ a₁ : R),
      let a := linRec 0 b₂ 0 b₄ a₀ a₁
      let U := linRec 0 b₂ 0 b₄ 0 1
      (∀ n : ℕ, ![a (n + 1), a n] = (compMat b₂ b₄ ^ n) *ᵥ ![a₁, a₀]) ∧
      (∀ n u : ℕ, a (n + u + 1) = U (u + 1) * a (n + 1) + b₄ * U u * a n) ∧
      (∀ n : ℕ, U (2 * n) = U n * (2 * U (n + 1) - b₂ * U n)) ∧
      (∀ n : ℕ, U (2 * n + 1) = U (n + 1) ^ 2 + b₄ * U n ^ 2)) ∧
    (∀ (K : Type*) [Field K] (b₂ b₄ : K),
      let U := linRec 0 b₂ 0 b₄ 0 1
      (∀ n u : ℕ, U n ≠ 0 → U u ≠ 0 → U (n + u) ≠ 0 →
        U (n + u + 1) / U (n + u) =
          ((U (n + 1) / U n) * (U (u + 1) / U u) + b₄) /
          ((U (n + 1) / U n) + (U (u + 1) / U u) - b₂)) ∧
      (∀ n : ℕ, U n ≠ 0 → U (2 * n) ≠ 0 →
        U (2 * n + 1) / U (2 * n) =
          ((U (n + 1) / U n) ^ 2 + b₄) / (2 * (U (n + 1) / U n) - b₂))) ∧
    (∀ (R : Type*) [CommRing R] (r s p q : R),
      let t := p * (s - r) - q
      let b₁ := r * p
      let b₂ := p * (2 * r - s) + 2 * q
      let b₃ := r * p * t
      let b₄ := (q - r * p) * t
      (∀ n : ℕ, hypSeq r s p q n =
        linRec b₁ b₂ b₃ b₄ s (s * (r * p + q) + r * (r * p + q)) n) ∧
      (∀ n : ℕ, hypSeq r s p q (n + 2) =
        (b₁ * ((n + 2 : ℕ) : R) + b₂) * hypSeq r s p q (n + 1) +
        (b₃ * ((n + 2 : ℕ) : R) + b₄) * hypSeq r s p q n)) ∧
    (∀ (K : Type*) [Field K] (r s p q : K) (n : ℕ),
      hypSeq r s p q n ≠ 0 →
      hypSeq r s p q (n + 1) / hypSeq r s p q n =
        (r * ((n + 1 : ℕ) : K) + s) * (r * p * ((n + 1 : ℕ) : K) + q) /
          (r * (n : K) + s)) ∧
    (∀ n : ℕ, hypSeq (2 : ℤ) 1 1 (-1) n = ((2 * n + 1).doubleFactorial : ℤ)) ∧
    (∀ (R : Type*) [CommRing R] (α β γ a₀ a₁ : R),
      let a := linRec α (β - γ) (γ * α) (γ * (β - α)) a₀ a₁
      ∀ n : ℕ, a (n + 1) - (α * ((n + 1 : ℕ) : R) + β) * a n =
        (-γ) ^ n * (a₁ - (α + β) * a₀)) ∧
    (∀ (K : Type*) [Field K] (α β γ a₀ : K),
      let a := linRec α (β - γ) (γ * α) (γ * (β - α)) a₀ ((α + β) * a₀)
      (∀ n : ℕ, a n ≠ 0 → a (n + 1) / a n = α * ((n + 1 : ℕ) : K) + β) ∧
      (∀ n u : ℕ, a n ≠ 0 → a u ≠ 0 → a (n + u) ≠ 0 →
        a (n + u + 1) / a (n + u) =
          a (n + 1) / a n + a (u + 1) / a u - (α + β)) ∧
      (∀ n : ℕ, a n ≠ 0 → a (2 * n) ≠ 0 →
        a (2 * n + 1) / a (2 * n) = 2 * (a (n + 1) / a n) - (α + β))) ∧
    (let D := linRec (1 : ℤ) (-1) 1 (-1) 1 0;
      (∀ n : ℕ, D (n + 1) = ((n + 1 : ℕ) : ℤ) * D n + (-1) ^ (n + 1)) ∧
      (∀ n : ℕ, 2 ≤ n → 1 ≤ D n ∧
        (D (n + 1) : ℚ) / (D n : ℚ) = ((n + 1 : ℕ) : ℚ) + (-1) ^ (n + 1) / (D n : ℚ))) ∧
    (∀ (b₁ b₂ b₃ b₄ a₀ a₁ : ℤ),
      1 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → 0 ≤ b₄ → 0 ≤ a₀ → 1 ≤ a₁ →
      ∀ n : ℕ, 1 ≤ n → (n.factorial : ℤ) ≤ linRec b₁ b₂ b₃ b₄ a₀ a₁ n) ∧
    (∀ (k : ℕ) (P Q : MvPolynomial (Option (Fin (k + 1))) ℚ) (N : ℕ),
      (∀ n : ℕ, N ≤ n → evalFactWindow k Q n ≠ 0) →
      ∃ n : ℕ, N ≤ n ∧ evalFactWindow k P n ≠ ((2 * n).factorial : ℚ) * evalFactWindow k Q n) := by
  sorry

end OMA.S_mo_476452_c2
