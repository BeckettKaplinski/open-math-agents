-- corrects: mo-455042
import Mathlib

/-!
# Maximum size of square-sum-free subsets of {1, ..., n}

The MathOverflow question asks for the maximum size of a subset `A` of `{1, ..., n}` such that
for any distinct `x, y ∈ A`, `x + y` is not a perfect square, and asks whether this maximum can
be estimated. It also reports greedy algorithm outputs for `n = 20, 100, 1000, 4000, 10000, 20000`.

The parent statement `mo-455042` only formalized the greedy algorithm on `n = 20, 100, 1000`
(which does not equal the maximum size). This corrected edition retains `sqSum`, `greedy`, and
the `n = 20, 100, 1000` greedy assertions verbatim, and states:
1. Universal lower bound (Massias's 11-class mod-32 construction):
   `∀ n : ℕ, 11 * (n / 32) ≤ maxSize n`.
2. Universal upper bound (by the involution `x ↦ (Nat.sqrt n + 1)^2 - x`):
   `∀ n : ℕ, 2 * maxSize n ≤ n + 2 * Nat.sqrt n + 1`.
3. Asymptotic density sandwich: for every `ε > 0`, eventually
   `11 / 32 - ε ≤ (maxSize n : ℝ) / n ≤ 1 / 2 + ε`.
4. Exact modular maximum at modulus `32`: the largest subset `A ⊆ ZMod 32` with `a + b` never a
   square (for all `a, b ∈ A`, including `a = b`) has cardinality `11`.
5. The parent greedy evaluations for `n = 20, 100, 1000` together with strict suboptimality
   `(greedy 100).length < maxSize 100`.

Source: https://mathoverflow.net/questions/455042
Parent formalization: @Genbox (AI-generated with Claude Code, model claude-sonnet-5-5).
Credit: @yhay81

Not covered: an exact formula for `maxSize n`, tighter upper bounds such as `0.475` for `[1, n]`
(Lagarias-Odlyzko-Shearer) or `11/32` for arbitrary moduli `q`, and the greedy values for
`n = 4000, 10000, 20000`.
-/

namespace OMA.S_mo_455042_c2

/-- `sqSum x y` holds when `x + y` is a perfect square. -/
def sqSum (x y : ℕ) : Bool := Nat.sqrt (x + y) * Nat.sqrt (x + y) == x + y

/-- Greedy list: process `1, ..., n` in order; keep `k` if `k + x` is not a square for any
already kept `x`. -/
def greedy (n : ℕ) : List ℕ :=
  (List.range n).foldl
    (fun L i => if L.all (fun x => !sqSum x (i + 1)) then L ++ [i + 1] else L) []

/-- A finite set of natural numbers is square-sum-free if no two distinct elements sum to a
perfect square. -/
def IsSquareSumFree (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ IsSquare (x + y)

/-- Maximum cardinality of a square-sum-free subset of `{1, ..., n}`. -/
noncomputable def maxSize (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ IsSquareSumFree A ∧ A.card = k}

/-- Modular square-sum-free condition on `ZMod 32`: no sum `a + b` (including `a = b`) is a
square in `ZMod 32`. -/
def IsMod32SquareSumFree (A : Finset (ZMod 32)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ¬ IsSquare (a + b)

theorem main :
    (∀ n : ℕ, 11 * (n / 32) ≤ maxSize n) ∧
    (∀ n : ℕ, 2 * maxSize n ≤ n + 2 * Nat.sqrt n + 1) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (11 : ℝ) / 32 - ε ≤ (maxSize n : ℝ) / (n : ℝ) ∧
      (maxSize n : ℝ) / (n : ℝ) ≤ 1 / 2 + ε) ∧
    IsGreatest {k : ℕ | ∃ A : Finset (ZMod 32), IsMod32SquareSumFree A ∧ A.card = k} 11 ∧
    ((greedy 20 = [1, 2, 4, 6, 9, 11, 13, 17, 18, 20]) ∧
      (greedy 100).length = 31 ∧ (greedy 1000).length = 221 ∧
      (greedy 100).length < maxSize 100) := by
  sorry

end OMA.S_mo_455042_c2
