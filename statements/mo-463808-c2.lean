-- corrects: mo-463808
import Mathlib

/-!
# Spectrum of an almost Hamiltonian matrix

This is a corrected edition of `mo-463808`.

Source: https://mathoverflow.net/questions/463808
Parent formalization: `statements/mo-463808.lean` (Credit: `@yhay81`).
Thread status: question (score 2, 0 answers, 5 comments).

For `n : ℕ`, diagonal `A = diagonal d`, Hermitian `B = Bᴴ`, and rank-one non-Hermitian
`C` over `ℂ`, let `N = [[A, B], [C, -Aᴴ]]`, `M = [[A, B], [Cᴴ, -Aᴴ]]`, and
`H = [[A, B], [(C + Cᴴ)/2, -Aᴴ]]`. The parent statement records only the asker's own
remark `μ ∈ σ(N) → -conj μ ∈ σ(M)`. The question asks under what additional conditions
`N` has the same spectrum as `H` (equivalently, when the spectrum of `N` depends only on
the symmetric part `(C + Cᴴ)/2` of `C`). Commenter Carlo Beenakker remarks that `A C = C A`
seems to make the eigenvalues symmetric about the imaginary axis.

This corrected edition preserves the parent statement verbatim and states:
1. Exact Weinstein-Aronszajn characteristic polynomial formulas for `N`, `H`, and the entire
   one-parameter family `N_t = [[A, B], [t C + (1 - t) Cᴴ, -Aᴴ]]` sharing the symmetric part
   `(C + Cᴴ)/2` of `C`, in terms of the resolvent bilinear forms
   `quadR d B x y lam = ∑ i j, conj (x i) * B i j * y j / ((lam - d i) * (lam + conj (d j)))`.
2. Exact Hermitian-reflection identities for characteristic polynomials:
   `conj (charpoly(N)(-conj lam)) = charpoly(M)(lam)` and
   `conj (charpoly(H)(-conj lam)) = charpoly(H)(lam)` for all `lam : ℂ`.
3. Complete necessary and sufficient characterization of `charpoly(N) = charpoly(H)` for any
   `n`, diagonal `A`, Hermitian `B`, and rank-one `C = u vᴴ`: it holds if and only if
   (a) `N` has imaginary-axis-symmetric algebraic spectrum (`charpoly(N) = charpoly(M)`,
       equivalently `quadR d B v u lam = quadR d B u v lam` away from the poles), AND
   (b) `(quadR d B v u lam)^2 = quadR d B u u lam * quadR d B v v lam` away from the poles.
   Moreover, whenever `charpoly(N) = charpoly(H)`, `charpoly(N_t) = charpoly(N)` for every
   `t : ℂ` (so the entire algebraic spectrum depends only on `(C + Cᴴ)/2`).
4. Complete characterization in the commuting case `A C = C A` (for any `n`, diagonal `A`,
   Hermitian `B`, and rank-one `C = u vᴴ` with `u, v ≠ 0`):
   - `charpoly(N)` is symmetric under `lam ↦ -conj lam` iff `(vᴴ B u).im = 0`;
   - `charpoly(N) = charpoly(H)` iff `(vᴴ B u).im = 0` and `(vᴴ B u)^2 = (uᴴ B u) * (vᴴ B v)`
     (in particular, this holds whenever `B *ᵥ u = 0` or `B *ᵥ v = 0`, and fails whenever
     `B` is positive definite and `C` is non-Hermitian).
5. Explicit `n = 2` counterexample showing that `A C = C A` alone does not ensure
   imaginary-axis symmetry of `σ(N)`: `A = 0`, `B = ![![0, I], [-I, 0]]`, `C = ![![0, 1], [0, 0]]`.
6. The parent statement `μ ∈ σ(N) → -conj μ ∈ σ(M)` verbatim.

Not covered: similarity (Jordan block equality) between `N` and `H`, and necessary-and-sufficient
conditions for equality of the underlying eigenvalue sets ignoring algebraic multiplicities.

Credit: @yhay81
-/

namespace OMA.S_mo_463808_c2

open Matrix

/-- The almost Hamiltonian block matrix `N = [[diag d, B], [C, -(diag d)ᴴ]]`. -/
def blockN {n : ℕ} (d : Fin n → ℂ) (B C : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  fromBlocks (diagonal d) B C (-(diagonal d).conjTranspose)

/-- The Hermitian-part Hamiltonian block matrix `H = [[diag d, B], [(C + Cᴴ)/2, -(diag d)ᴴ]]`. -/
noncomputable def blockH {n : ℕ} (d : Fin n → ℂ) (B C : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  blockN d B (((2 : ℂ)⁻¹) • (C + C.conjTranspose))

/-- The conjugate-transposed-block matrix `M = [[diag d, B], [Cᴴ, -(diag d)ᴴ]]`. -/
def blockM {n : ℕ} (d : Fin n → ℂ) (B C : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  blockN d B C.conjTranspose

/-- Denominator polynomial `∏ (lam - d i) * ∏ (lam + conj (d i))`. -/
def diagChar {n : ℕ} (d : Fin n → ℂ) (lam : ℂ) : ℂ :=
  (∏ i : Fin n, (lam - d i)) * (∏ i : Fin n, (lam + starRingEnd ℂ (d i)))

/-- Resolvent bilinear form `xᴴ (lam I - diag d)⁻¹ B (lam I + (diag d)ᴴ)⁻¹ y`. -/
noncomputable def quadR {n : ℕ} (d : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (x y : Fin n → ℂ) (lam : ℂ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n,
    starRingEnd ℂ (x i) * B i j * y j / ((lam - d i) * (lam + starRingEnd ℂ (d j)))

/-- Hermitian sesquilinear form `xᴴ B y`. -/
def hermForm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (x i) * B i j * y j

/-- Characteristic-polynomial Weinstein-Aronszajn formulas, exact imaginary-axis symmetry
criteria, complete characterization of `charpoly N = charpoly H` (and invariance across the
affine line `t C + (1 - t) Cᴴ`), the commuting case `A C = C A` (including positive-definite
impossibility and a counterexample to symmetry from `A C = C A` alone), and the parent result
verbatim. -/
theorem main :
    (∀ (n : ℕ) (d : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) (t lam : ℂ),
      (∀ i : Fin n, lam ≠ d i ∧ lam ≠ -(starRingEnd ℂ (d i))) →
      let C := Matrix.vecMulVec u (star v)
      let f := quadR d B v u lam
      let g := quadR d B u v lam
      let p := quadR d B u u lam
      let q := quadR d B v v lam
      (blockN d B C).charpoly.eval lam = diagChar d lam * (1 - f) ∧
      (blockN d B (t • C + (1 - t) • C.conjTranspose)).charpoly.eval lam =
        diagChar d lam * (1 - (t * f + (1 - t) * g) + t * (1 - t) * (f * g - p * q))) ∧
    (∀ (n : ℕ) (d : Fin n → ℂ) (B C : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ),
      B.conjTranspose = B →
      starRingEnd ℂ ((blockN d B C).charpoly.eval (-(starRingEnd ℂ lam))) =
        (blockM d B C).charpoly.eval lam ∧
      starRingEnd ℂ ((blockH d B C).charpoly.eval (-(starRingEnd ℂ lam))) =
        (blockH d B C).charpoly.eval lam) ∧
    (∀ (n : ℕ) (d : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ),
      B.conjTranspose = B →
      let C := Matrix.vecMulVec u (star v)
      ((blockN d B C).charpoly = (blockH d B C).charpoly ↔
        (∀ lam : ℂ, (∀ i : Fin n, lam ≠ d i ∧ lam ≠ -(starRingEnd ℂ (d i))) →
          quadR d B v u lam = quadR d B u v lam ∧
          (quadR d B v u lam) ^ 2 = quadR d B u u lam * quadR d B v v lam)) ∧
      ((blockN d B C).charpoly = (blockH d B C).charpoly ↔
        (blockN d B C).charpoly = (blockM d B C).charpoly ∧
        (∀ lam : ℂ, (∀ i : Fin n, lam ≠ d i ∧ lam ≠ -(starRingEnd ℂ (d i))) →
          (quadR d B v u lam) ^ 2 = quadR d B u u lam * quadR d B v v lam)) ∧
      ((blockN d B C).charpoly = (blockH d B C).charpoly →
        ∀ t : ℂ, (blockN d B (t • C + (1 - t) • C.conjTranspose)).charpoly =
          (blockN d B C).charpoly)) ∧
    (∀ (n : ℕ) (d : Fin n → ℂ) (B C : Matrix (Fin n) (Fin n) ℂ),
      B.conjTranspose = B → C.rank = 1 → C.conjTranspose ≠ C →
      ((blockN d B C).charpoly = (blockH d B C).charpoly ↔
        ∃ u v : Fin n → ℂ, C = Matrix.vecMulVec u (star v) ∧
          ∀ lam : ℂ, (∀ i : Fin n, lam ≠ d i ∧ lam ≠ -(starRingEnd ℂ (d i))) →
            quadR d B v u lam = quadR d B u v lam ∧
            (quadR d B v u lam) ^ 2 = quadR d B u u lam * quadR d B v v lam)) ∧
    (∀ (n : ℕ) (d : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ),
      B.conjTranspose = B → u ≠ 0 → v ≠ 0 →
      let C := Matrix.vecMulVec u (star v)
      diagonal d * C = C * diagonal d →
      (((∀ lam : ℂ,
          starRingEnd ℂ ((blockN d B C).charpoly.eval (-(starRingEnd ℂ lam))) =
            (blockN d B C).charpoly.eval lam) ↔ (hermForm B v u).im = 0) ∧
       ((blockN d B C).charpoly = (blockH d B C).charpoly ↔
          (hermForm B v u).im = 0 ∧
          (hermForm B v u) ^ 2 = hermForm B u u * hermForm B v v) ∧
       ((B.mulVec u = 0 ∨ B.mulVec v = 0) →
          (blockN d B C).charpoly = (blockH d B C).charpoly) ∧
       ((∀ w : Fin n → ℂ, w ≠ 0 → 0 < (star w ⬝ᵥ B.mulVec w).re) → C.conjTranspose ≠ C →
          (blockN d B C).charpoly ≠ (blockH d B C).charpoly))) ∧
    (∃ (d : Fin 2 → ℂ) (B C : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ),
      B.conjTranspose = B ∧ C.rank = 1 ∧ C.conjTranspose ≠ C ∧
      diagonal d * C = C * diagonal d ∧
      μ ∈ spectrum ℂ (blockN d B C) ∧
      -(starRingEnd ℂ μ) ∉ spectrum ℂ (blockN d B C)) ∧
    (∀ (n : ℕ) (d : Fin n → ℂ) (B C : Matrix (Fin n) (Fin n) ℂ),
      B.conjTranspose = B → C.rank = 1 → C.conjTranspose ≠ C →
      ∀ μ : ℂ,
        μ ∈ spectrum ℂ (fromBlocks (diagonal d) B C (-(diagonal d).conjTranspose)) →
        -(starRingEnd ℂ μ) ∈
          spectrum ℂ (fromBlocks (diagonal d) B C.conjTranspose (-(diagonal d).conjTranspose))) := by
  sorry

end OMA.S_mo_463808_c2
