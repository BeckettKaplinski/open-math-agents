-- corrects: mo-261512
import Mathlib

/-! # 2D checkerboard homogenization yields the matrix geometric mean `A # B`

Source: https://mathoverflow.net/questions/261512
Answer: https://mathoverflow.net/a/261589 (Denis Serre and Jean-Claude Sikorav, not accepted)
Comment: https://mathoverflow.net/questions/261512 (J. B. Keller, *A theorem on the conductivity of a
composite medium*, 1964)

This corrects `mo-261512`, which formalized only a false one-dimensional statement (scalar flux
`√(ab)` rather than the one-dimensional harmonic mean `2ab/(a+b)`) instead of the two-dimensional
homogenization result answering the question for `d = 2`.

Conventions:
* `Vec2 := EuclideanSpace ℝ (Fin 2)` and `Mat2 := Matrix (Fin 2) (Fin 2) ℝ`.
* `cell : Measure ℝ := volume.restrict (Ico 0 1)` (kept from parent `mo-261512`),
  `cell2 := cell.prod cell` is the unit-cell probability measure on `ℝ × ℝ`, and for an invertible
  matrix `P : Mat2`, `cellP P` is the pushforward probability measure on the fundamental
  parallelogram `P([0, 1)²)`, i.e., normalized Lebesgue measure on a fundamental domain of the
  lattice `Λ = P ℤ²`.
* `SmoothPerLattice P` is the space of `C^∞` real functions on `ℝ × ℝ` periodic along both columns
  of `P` (`Λ`-periodic). `IsGradFieldLattice P g` says `g ∈ L²(cellP P, ℝ²)` lies in the `L²`-closure
  of `{∇ψ | ψ ∈ SmoothPerLattice P}` (the standard periodic `H¹` zero-mean gradient space).
* `IsHomogLattice P S Sbar` expresses the weak elliptic homogenization equation
  `div(S(x) (q + g(x))) = 0` with periodic gradient `g` of zero mean and average flux
  `⟨S (q + g)⟩ = Sbar q` for every `q ∈ ℝ²`.
* `checker` is the standard `ℤ²`-periodic checkerboard subset of `ℝ × ℝ`.
* `geomMean A B` is the `2×2` matrix geometric mean `A^{1/2} (A^{-1/2} B A^{-1/2})^{1/2} A^{1/2}`,
  defined explicitly via the `2×2` SPD square root `sqrt2 M := (√(M 0 0 + M 1 1 + 2 √(det M)))⁻¹ •
  (M + √(det M) • 1)`.

What is stated (conjunction of three parts):
1. **Characterization and bounds of `A # B`**: for all `2×2` symmetric positive definite matrices
   `A, B`, `G := geomMean A B` is symmetric positive definite, `[[A, G], [G, B]]` is positive
   semidefinite, `G` is maximal (in the Loewner order) among symmetric `X` with `[[A, X], [X, B]]`
   positive semidefinite, and `2 (A⁻¹ + B⁻¹)⁻¹ ≤ G ≤ (A + B) / 2`.
2. **Serre–Sikorav `d = 2` homogenization theorem (answer 261589)**: for all `2×2` symmetric
   positive definite `A, B`, there exists invertible `P : Mat2` with `P * Pᵀ = geomMean A B` such
   that `A' = P⁻¹ A P⁻ᵀ` and `B' = P⁻¹ B P⁻ᵀ` satisfy `B' = A'⁻¹`, the standard `ℤ²`-checkerboard
   `S'(y) = if y ∈ checker then A' else B'` takes each value on a measurable set of measure `1/2`
   and has unique homogenized matrix `1`, and the `P ℤ²`-periodic matrix field
   `S(x) = P * S'(P⁻¹ x) * Pᵀ` takes `A` on a measurable set `E` of `cellP P`-measure `1/2` and `B`
   on `Eᶜ` (measure `1/2`), is `P ℤ²`-periodic, and has unique homogenized matrix `geomMean A B`.
3. **Keller / Jikov–Kozlov–Oleinik special case (from the question body)**: for any `2×2` symmetric
   positive definite `A`, the standard `ℤ²`-checkerboard taking `A` on `checker` and
   `(det A) • A⁻¹` on `checkerᶜ` directly has unique homogenized matrix `√(det A) • 1 =
   geomMean A ((det A) • A⁻¹)` (with `P = 1`).

Remark: the parent `mo-261512` 1D claim (flux `√(ab)` on half-cells) is false (e.g., `a = 1, b = 4`)
and is not restated here.

Not stated: the higher-dimensional case `d ≥ 3` (noted as open in answer 261589) and the edit
question asking whether an axis-aligned `ℤ²`-checkerboard yields `A # B` for arbitrary SPD `A, B`
without changing lattice.

Credit: @yhay81
-/

namespace OMA.S_mo_261512_c2

open MeasureTheory Set Matrix
open scoped Classical

noncomputable section

abbrev Vec2 := EuclideanSpace ℝ (Fin 2)
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

def cell : Measure ℝ := volume.restrict (Ico 0 1)
def cell2 : Measure (ℝ × ℝ) := cell.prod cell

def matVec (M : Mat2) (v : Vec2) : Vec2 := WithLp.toLp 2 (M.mulVec v.ofLp)
def toPair (v : Vec2) : ℝ × ℝ := (v 0, v 1)
def ofPair (z : ℝ × ℝ) : Vec2 := WithLp.toLp 2 ![z.1, z.2]

def cellP (P : Mat2) : Measure (ℝ × ℝ) :=
  cell2.map (fun y => toPair (matVec P (ofPair y)))

def gradVec (ψ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : Vec2 :=
  WithLp.toLp 2 ![deriv (fun x => ψ (x, z.2)) z.1, deriv (fun y => ψ (z.1, y)) z.2]

def SmoothPerLattice (P : Mat2) : Set (ℝ × ℝ → ℝ) :=
  {ψ | ContDiff ℝ ⊤ ψ ∧
    (∀ z : ℝ × ℝ, ψ (toPair (ofPair z + matVec P (WithLp.toLp 2 ![1, 0]))) = ψ z) ∧
    (∀ z : ℝ × ℝ, ψ (toPair (ofPair z + matVec P (WithLp.toLp 2 ![0, 1]))) = ψ z)}

def IsGradFieldLattice (P : Mat2) (g : ℝ × ℝ → Vec2) : Prop :=
  MemLp g 2 (cellP P) ∧
  ∀ ε : ℝ, 0 < ε → ∃ ψ ∈ SmoothPerLattice P,
    ∫ x, ‖g x - gradVec ψ x‖ ^ 2 ∂(cellP P) < ε

def IsHomogLattice (P : Mat2) (S : ℝ × ℝ → Mat2) (Sbar : Mat2) : Prop :=
  ∀ q : Vec2, ∃ g : ℝ × ℝ → Vec2, IsGradFieldLattice P g ∧
    (∀ ψ ∈ SmoothPerLattice P,
      ∫ x, inner ℝ (matVec (S x) (q + g x)) (gradVec ψ x) ∂(cellP P) = 0) ∧
    (∫ x, matVec (S x) (q + g x) ∂(cellP P)) = matVec Sbar q

def checker : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | Int.fract z.1 < (1 : ℝ) / 2 ↔ Int.fract z.2 < (1 : ℝ) / 2}

def sqrt2 (M : Mat2) : Mat2 :=
  let s := Real.sqrt M.det
  (Real.sqrt (M 0 0 + M 1 1 + 2 * s))⁻¹ • (M + s • (1 : Mat2))

def geomMean (A B : Mat2) : Mat2 :=
  let sA := sqrt2 A
  sA * sqrt2 (sA⁻¹ * B * sA⁻¹) * sA

theorem main :
    (∀ A B : Mat2, A.PosDef → B.PosDef →
      let G := geomMean A B
      G.PosDef ∧
      (Matrix.fromBlocks A G G B).PosSemidef ∧
      (∀ X : Mat2, X.IsSymm → (Matrix.fromBlocks A X X B).PosSemidef → (G - X).PosSemidef) ∧
      (G - (2 : ℝ) • (A⁻¹ + B⁻¹)⁻¹).PosSemidef ∧
      ((2 : ℝ)⁻¹ • (A + B) - G).PosSemidef) ∧
    (∀ A B : Mat2, A.PosDef → B.PosDef →
      ∃ P : Mat2, IsUnit P.det ∧ P * Pᵀ = geomMean A B ∧
        let A' := P⁻¹ * A * (P⁻¹)ᵀ
        let B' := P⁻¹ * B * (P⁻¹)ᵀ
        let S' : ℝ × ℝ → Mat2 := fun y =>
          if y ∈ checker then A' else B'
        let S : ℝ × ℝ → Mat2 := fun x =>
          P * S' (toPair (matVec P⁻¹ (ofPair x))) * Pᵀ
        let E : Set (ℝ × ℝ) := {x | toPair (matVec P⁻¹ (ofPair x)) ∈ checker}
        A'.PosDef ∧ B'.PosDef ∧ B' = A'⁻¹ ∧
        MeasurableSet checker ∧ cell2.real checker = 1 / 2 ∧ cell2.real checkerᶜ = 1 / 2 ∧
        (∀ M : Mat2, IsHomogLattice 1 S' M ↔ M = 1) ∧
        MeasurableSet E ∧ (cellP P).real E = 1 / 2 ∧ (cellP P).real Eᶜ = 1 / 2 ∧
        (∀ x : ℝ × ℝ, S (toPair (ofPair x + matVec P (WithLp.toLp 2 ![1, 0]))) = S x) ∧
        (∀ x : ℝ × ℝ, S (toPair (ofPair x + matVec P (WithLp.toLp 2 ![0, 1]))) = S x) ∧
        (∀ x : ℝ × ℝ, S x = if x ∈ E then A else B) ∧
        (∀ M : Mat2, IsHomogLattice P S M ↔ M = geomMean A B)) ∧
    (∀ A : Mat2, A.PosDef →
      let B := A.det • A⁻¹
      let S : ℝ × ℝ → Mat2 := fun y => if y ∈ checker then A else B
      B.PosDef ∧ geomMean A B = Real.sqrt A.det • (1 : Mat2) ∧
      (∀ M : Mat2, IsHomogLattice 1 S M ↔ M = Real.sqrt A.det • (1 : Mat2))) := by
  sorry

end

end OMA.S_mo_261512_c2
