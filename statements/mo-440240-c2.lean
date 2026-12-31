-- corrects: mo-440240
import Mathlib

/-! # Missing-column Wronskians and bialternant formulas
Source: https://mathoverflow.net/questions/440240

This corrects `mo-440240`, which formalized only the `n = 2`, `k = 1` special case
`f g'' - g f'' = (f g' - g f')'`. The question (score 4, 1 answer, 1 question comment)
asks whether there exists an alternant-type formula analogous to the missing-power
Vandermonde identity for the Wronskian `W_k(f_1, ..., f_n)` with the `k`-th derivative
column omitted (0-indexed `k : Fin n`, columns `0, ..., k - 1, k + 1, ..., n`).

What is stated here for general `n`:
1. The exact missing-power Vandermonde (bialternant) identity over every commutative
   ring `R : Type`: for all `n : ℕ`, `k : Fin n`, and `x : Fin n → R`,
   `missingVandermonde k x = elemSym (n - k.val) x * vandermonde x`.
2. The general `n`-function last-omitted-column identity (MO comment [1]): for all
   `n > 0` and `f : Fin n → ℝ → ℝ` with the required pointwise derivatives at `t`,
   `HasDerivAt (wronskian f) (missingWronskian ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ f t) t`.
3. The general monic linear ODE reduction: if each `f i` satisfies
   `f_i^(n)(t) + ∑_{m < n} a_m f_i^(m)(t) = 0` at `t`, then
   `missingWronskian k f t = (-1)^(n - k.val) * a k * wronskian f t` for every `k : Fin n`.
4. The Gatto-Shcherbak elementary-symmetric bialternant formula for constant-coefficient
   linear ODEs (MO answer): for any real roots `lam : Fin n → ℝ` (including repeated roots),
   every tuple of solutions `f : Fin n → ℝ → ℝ` of the operator with characteristic
   polynomial `∏ j, (X - C (lam j))` satisfies
   `missingWronskian k f t = elemSym (n - k.val) lam * wronskian f t`, and in particular
   this holds for the exponential family `f i s = Real.exp (lam i * s)`.
5. The `n = 3` second-derivative splitting identity from the MO answer:
   `W_2'(f, g, h) = W_1(f, g, h) + det(f, f', f'''')` at `t`.
6. The parent `n = 2`, `k = 1` identity verbatim.

Not stated: any non-ODE bialternant expression for `W_k(f_1, ..., f_n)` for arbitrary
functions when `k < n - 1` (as the MO answer notes, none is expected in general beyond
the linear-ODE setting; for `W ≠ 0` the ODE coefficients recover `a_k = (-1)^(n - k) W_k / W`).

Formalization notes: parent `mo-440240` was AI-generated with Codex and submitted by @Genbox.
Credit: @Genbox, @yhay81
-/

namespace OMA.S_mo_440240_c2

/-- Column derivative orders `(0, ..., k - 1, k + 1, ..., n)` omitting `k`. -/
def colIdx {n : ℕ} (k j : Fin n) : ℕ :=
  if j.val < k.val then j.val else j.val + 1

/-- Ordinary Wronskian of `n` real functions at `t`. -/
noncomputable def wronskian {n : ℕ} (f : Fin n → ℝ → ℝ) (t : ℝ) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin n => iteratedDeriv j.val (f i) t)

/-- Wronskian with the `k`-th derivative column omitted (columns `0..n` minus `k`). -/
noncomputable def missingWronskian {n : ℕ} (k : Fin n) (f : Fin n → ℝ → ℝ) (t : ℝ) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin n => iteratedDeriv (colIdx k j) (f i) t)

/-- Ordinary Vandermonde determinant `det (x_i ^ j)`. -/
def vandermonde {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R) : R :=
  Matrix.det (Matrix.of fun i j : Fin n => (x i) ^ j.val)

/-- Missing-power Vandermonde determinant `det (x_i ^ (colIdx k j))`. -/
def missingVandermonde {R : Type} [CommRing R] {n : ℕ} (k : Fin n) (x : Fin n → R) : R :=
  Matrix.det (Matrix.of fun i j : Fin n => (x i) ^ colIdx k j)

/-- The `m`-th elementary symmetric polynomial in `x_0, ..., x_{n-1}`. -/
def elemSym {R : Type} [CommRing R] {n : ℕ} (m : ℕ) (x : Fin n → R) : R :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m, ∏ i ∈ s, x i

/-- Missing-power Vandermonde bialternant identity, general `n` formula `W_{n-1} = W'`,
linear-ODE missing-column reduction, Gatto-Shcherbak elementary-symmetric formula for
constant-coefficient ODE solutions and exponentials, the `n = 3` answer identity, and
the parent `n = 2` special case. -/
theorem main :
    (∀ (R : Type) [CommRing R] (n : ℕ) (k : Fin n) (x : Fin n → R),
      missingVandermonde k x = elemSym (n - k.val) x * vandermonde x) ∧
    (∀ (n : ℕ) (hn : 0 < n) (f : Fin n → ℝ → ℝ) (t : ℝ),
      (∀ i j : Fin n,
        HasDerivAt (iteratedDeriv j.val (f i)) (iteratedDeriv (j.val + 1) (f i) t) t) →
      HasDerivAt (wronskian f) (missingWronskian ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ f t) t) ∧
    (∀ (n : ℕ) (k : Fin n) (a : Fin n → ℝ) (f : Fin n → ℝ → ℝ) (t : ℝ),
      (∀ i : Fin n,
        iteratedDeriv n (f i) t + ∑ m : Fin n, a m * iteratedDeriv m.val (f i) t = 0) →
      missingWronskian k f t = (-1 : ℝ) ^ (n - k.val) * a k * wronskian f t) ∧
    (∀ (n : ℕ) (k : Fin n) (lam : Fin n → ℝ) (f : Fin n → ℝ → ℝ) (t : ℝ),
      (∀ i : Fin n,
        iteratedDeriv n (f i) t +
          ∑ m : Fin n,
            (∏ j : Fin n, (Polynomial.X - Polynomial.C (lam j))).coeff m.val *
              iteratedDeriv m.val (f i) t = 0) →
      missingWronskian k f t = elemSym (n - k.val) lam * wronskian f t) ∧
    (∀ (n : ℕ) (k : Fin n) (lam : Fin n → ℝ) (t : ℝ),
      missingWronskian k (fun i s => Real.exp (lam i * s)) t =
        elemSym (n - k.val) lam * wronskian (fun i s => Real.exp (lam i * s)) t) ∧
    (∀ (f g h : ℝ → ℝ) (t : ℝ),
      (∀ i : Fin 3, ∀ j ∈ ({0, 1, 3} : Finset ℕ),
        HasDerivAt (iteratedDeriv j (![f, g, h] i))
          (iteratedDeriv (j + 1) (![f, g, h] i) t) t) →
      HasDerivAt (missingWronskian ⟨2, by decide⟩ ![f, g, h])
        (missingWronskian ⟨1, by decide⟩ ![f, g, h] t +
          Matrix.det (Matrix.of fun i j : Fin 3 =>
            iteratedDeriv (![0, 1, 4] j) (![f, g, h] i) t)) t) ∧
    (∀ (f g : ℝ → ℝ) (x f1 f2 g1 g2 : ℝ),
      HasDerivAt f f1 x → HasDerivAt (deriv f) f2 x →
      HasDerivAt g g1 x → HasDerivAt (deriv g) g2 x →
      HasDerivAt (fun t => f t * deriv g t - g t * deriv f t)
        (f x * g2 - g x * f2) x) := by
  sorry

end OMA.S_mo_440240_c2
