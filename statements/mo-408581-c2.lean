-- corrects: mo-408581
import Mathlib

/-!
# Combinatorial LGV proof and general determinant formula for plane partitions in a box

For `k >= 1`, let `r_k(x) = ∏_{j=1}^k ((x + j) / j)^{min(j, k - j)}`, which equals MacMahon's
count of plane partitions in a `⌊k/2⌋ × ⌈k/2⌉ × x` box, and let
`D_k(x) = det (C(x + ⌊k/2⌋ + i + j, ⌊k/2⌋ + j))_{i,j=0}^{⌊(k-1)/2⌋}`.

The MathOverflow question notes that `r_k(x) = D_k(x)` and asks whether there is a combinatorial
reason for this determinant identity; Sam Hopkins comments that it comes from representing plane
partitions as nonintersecting lattice paths and applying the Lindström–Gessel–Viennot lemma.

The parent statement `mo-408581` formalized only the finite range `1 <= k <= 7`, `x <= 8`.

This corrected statement retains the parent assertion verbatim and states:
1. For all `a, b : ℕ` and `x : ℚ`, the general binomial determinant (expressed via rising
   factorials) equals `boxProd a b x = ∏_{i < b} ∏_{t = 1..a} (x + i + t) / (i + t)`
   (proved by column operations reducing to the Vandermonde determinant).
2. For all `a, b, x : ℕ`, the binomial determinant `det (C(x + a + i + j, a + j))_{i,j < b}`
   equals the number of nonintersecting tuples of East-North lattice paths from `A_i = (0, -i)`
   to `B_i = (a + i, x)` (`0 <= i < b`) via the Lindström–Gessel–Viennot tail-swapping involution,
   and these tuples are in bijection with plane partitions in an `a × b × x` box (so MacMahon's
   box formula holds for all `a, b, x : ℕ`).
3. For all `k >= 1` and `x : ℕ`, `r_k(x) = D_k(x)`, and both equal the number of plane partitions
   in a `⌊k/2⌋ × ⌈k/2⌉ × x` box and the number of nonintersecting East-North lattice path tuples
   for `a = ⌊k/2⌋`, `b = ⌈k/2⌉`.
4. The parent finite-range statement `∀ k x : ℕ, 1 ≤ k → k ≤ 7 → x ≤ 8 → r k x = D k x` verbatim.

Source: https://mathoverflow.net/questions/408581 (question body by @Johann Cigler and comments
by @Sam Hopkins).
Parent statement mo-408581 submitted by @Genbox (AI-generated with Claude Code, model claude-sonnet-5-5).
Credit: @yhay81

Not covered: the historical/subjective discussion of how two-dimensional lattice-path methods
interact with general P-partition theory.
-/

namespace OMA.S_mo_408581_c2

/-- `r_k(x) = prod_{j=1}^k ((x+j)/j)^(min j (k-j))`. -/
def r (k x : ℕ) : ℚ :=
  ∏ j ∈ Finset.Icc 1 k, (((x : ℚ) + j) / j) ^ (min j (k - j))

/-- The determinant of the matrix `(binom(x + floor(k/2) + i + j, floor(k/2) + j))`,
`0 <= i, j <= floor((k-1)/2)`. -/
def D (k x : ℕ) : ℚ :=
  Matrix.det (Matrix.of fun i j : Fin ((k - 1) / 2 + 1) =>
    ((Nat.choose (x + k / 2 + (i : ℕ) + (j : ℕ)) (k / 2 + (j : ℕ)) : ℕ) : ℚ))

/-- MacMahon's box plane-partition product for an `a × b × x` box over `ℚ`. -/
def boxProd (a b : ℕ) (x : ℚ) : ℚ :=
  ∏ i ∈ Finset.range b, ∏ t ∈ Finset.Icc 1 a, (x + (i : ℚ) + (t : ℚ)) / ((i : ℚ) + (t : ℚ))

/-- Plane partitions inside an `a × b × x` box: weakly decreasing `a × b` arrays
with entries in `{0, 1, ..., x}`. -/
def BoxPlanePartition (a b x : ℕ) : Type :=
  { P : Fin a → Fin b → Fin (x + 1) //
    (∀ (i₁ i₂ : Fin a) (j : Fin b), i₁ ≤ i₂ → P i₂ j ≤ P i₁ j) ∧
    (∀ (i : Fin a) (j₁ j₂ : Fin b), j₁ ≤ j₂ → P i j₂ ≤ P i j₁) }

/-- An East-North lattice path from `(sx, sy)` to `(ex, ey)` (`sx ≤ ex`, `sy ≤ ey`),
encoded by the weakly increasing heights of its unit East steps. -/
def ENPath (sx sy ex ey : ℤ) : Type :=
  { h : Fin (ex - sx).toNat → ℤ // Monotone h ∧ ∀ t, sy ≤ h t ∧ h t ≤ ey }

/-- Lower y-coordinate of the vertical segment of an East-North path at x-offset `u`. -/
def enLo {sx sy ex ey : ℤ} (p : ENPath sx sy ex ey) (u : ℕ) : ℤ :=
  if u = 0 then sy
  else if hlt : u - 1 < (ex - sx).toNat then p.1 ⟨u - 1, hlt⟩
  else ey

/-- Upper y-coordinate of the vertical segment of an East-North path at x-offset `u`. -/
def enHi {sx sy ex ey : ℤ} (p : ENPath sx sy ex ey) (u : ℕ) : ℤ :=
  if hlt : u < (ex - sx).toNat then p.1 ⟨u, hlt⟩
  else ey

/-- Whether an East-North path visits the lattice point `v`. -/
def enVisits {sx sy ex ey : ℤ} (p : ENPath sx sy ex ey) (v : ℤ × ℤ) : Prop :=
  sx ≤ v.1 ∧ v.1 ≤ ex ∧
    enLo p (v.1 - sx).toNat ≤ v.2 ∧ v.2 ≤ enHi p (v.1 - sx).toNat

/-- Pairwise vertex-disjoint tuples of East-North lattice paths from `A_i = (0, -i)` to
`B_i = (a + i, x)` for `0 ≤ i < b`. -/
def NonIntersectingPaths (a b x : ℕ) : Type :=
  { ps : (i : Fin b) → ENPath 0 (-(i : ℤ)) ((a : ℤ) + (i : ℤ)) (x : ℤ) //
    ∀ i j : Fin b, i ≠ j → ∀ v : ℤ × ℤ, ¬ (enVisits (ps i) v ∧ enVisits (ps j) v) }

theorem main :
    (∀ a b : ℕ, ∀ x : ℚ,
      Matrix.det (Matrix.of fun i j : Fin b =>
        (∏ t ∈ Finset.range (a + (j : ℕ)), (x + (i : ℚ) + 1 + (t : ℚ))) /
          ((a + (j : ℕ)).factorial : ℚ)) = boxProd a b x) ∧
    (∀ a b x : ℕ,
      Matrix.det (Matrix.of fun i j : Fin b =>
        ((Nat.choose (x + a + (i : ℕ) + (j : ℕ)) (a + (j : ℕ)) : ℕ) : ℚ)) =
          boxProd a b (x : ℚ) ∧
      Matrix.det (Matrix.of fun i j : Fin b =>
        ((Nat.choose (x + a + (i : ℕ) + (j : ℕ)) (a + (j : ℕ)) : ℕ) : ℚ)) =
          (Nat.card (NonIntersectingPaths a b x) : ℚ) ∧
      Nonempty (BoxPlanePartition a b x ≃ NonIntersectingPaths a b x) ∧
      (Nat.card (BoxPlanePartition a b x) : ℚ) = boxProd a b (x : ℚ)) ∧
    (∀ k x : ℕ, 1 ≤ k →
      r k x = D k x ∧
      (Nat.card (BoxPlanePartition (k / 2) ((k + 1) / 2) x) : ℚ) = r k x ∧
      (Nat.card (NonIntersectingPaths (k / 2) ((k + 1) / 2) x) : ℚ) = D k x) ∧
    (∀ k x : ℕ, 1 ≤ k → k ≤ 7 → x ≤ 8 → r k x = D k x) := by
  sorry

end OMA.S_mo_408581_c2
