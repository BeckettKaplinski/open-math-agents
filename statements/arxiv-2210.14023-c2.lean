-- corrects: arxiv-2210.14023
import Mathlib

/-! # Unitarily invariant norm inequalities for sums of matrix geometric means

Source: https://arxiv.org/abs/2210.14023
Shaima'a Freewan and Mostafa Hayajneh, *On norm inequalities related to the geometric mean*.

This corrects `arxiv-2210.14023`, which formalized only Lemma 2.3 (the unitary factorization
`A ♯ B = A^{1/2} U B^{1/2}`), a classical auxiliary lemma, and omitted the paper's main
theorem and its motivating unitarily invariant norm conjecture (generalizing Dinh, Ahsani, and
Tam).

What is stated here:
1. **Parent Lemma 2.3 verbatim:** for positive definite complex matrices `A, B`, there exists
   a unitary `U` such that `A ♯ B = A^{1/2} U B^{1/2}` (using `CFC.sqrt`).
2. **Main Theorem (Theorem 3.4 / `ASAS1`) generalized to all `m ≥ 1` and all `p > 0, r ≥ 1`
   with `p * r ≥ 1` (in particular all `p ≥ 1, r ≥ 1`, including `m = 2`):** for any
   `A_1, ..., A_m, B_1, ..., B_m ∈ P_n(ℂ)`, setting
   `X = ∑_i (A_i² ♯ B_i²)^r` and
   `Y = ((∑_i A_i)^{rp/2} (∑_i B_i)^{rp} (∑_i A_i)^{rp/2})^{1/p}`,
   every Ky Fan singular-value sum satisfies `∑_{i < k} s_i(X) ≤ ∑_{i < k} s_i(Y)` (weak
   majorization `s(X) ≺_w s(Y)`), and hence `ν X ≤ ν Y` for every unitarily invariant norm `ν`
   on `M_n(ℂ)`. (This resolves the paper's general-`m` unitarily invariant norm conjecture for
   all `p > 0, r ≥ 1` with `p * r ≥ 1`, including `p ≥ 1, r ≥ 1`, and implies the trace-norm
   inequality in that range.)
3. **Theorem 4.1 (`A340`) generalized to all `m ≥ 1`:** for `A_i, B_i ∈ P_n(ℂ)`,
   `s(∑_i (A_i ♯ B_i)) ≺_w s(((∑_i A_i)^{1/2} (∑_i B_i) (∑_i A_i)^{1/2})^{1/2})` and
   `ν (∑_i (A_i ♯ B_i)) ≤ ν (((∑_i A_i)^{1/2} (∑_i B_i) (∑_i A_i)^{1/2})^{1/2})` for every
   unitarily invariant norm `ν`.

Not covered: the regime `0 < p < 1` with `p * r < 1` (both the general-`m` unitarily invariant
norm conjecture and Dinh's trace-norm inequality `(\ref{A2})` for `p * r < 1`).

Formalization notes: parent `statements/arxiv-2210.14023.lean` carries no `@handle` credit line.
Credit: @yhay81
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator BigOperators

namespace OMA.S_arxiv_2210_14023_c2

/-- The matrix geometric mean `A ♯ B = A^{1/2} (A^{-1/2} B A^{-1/2})^{1/2} A^{1/2}`. -/
noncomputable def geometricMean {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  let P := CFC.sqrt A
  P * CFC.sqrt (P⁻¹ * B * P⁻¹) * P

/-- Singular values of an `n × n` complex matrix, ordered nonincreasingly. -/
noncomputable def singularValues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℝ :=
  Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues₀
    (i.cast (Fintype.card_fin n).symm))

/-- A unitarily invariant norm on `M_n(ℂ)`. -/
def IsUnitarilyInvariantNorm {n : ℕ} (ν : Matrix (Fin n) (Fin n) ℂ → ℝ) : Prop :=
  (∀ A, 0 ≤ ν A) ∧
  (∀ A, ν A = 0 ↔ A = 0) ∧
  (∀ (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ), ν (c • A) = ‖c‖ * ν A) ∧
  (∀ A B, ν (A + B) ≤ ν A + ν B) ∧
  (∀ U V A, U ∈ unitary (Matrix (Fin n) (Fin n) ℂ) →
    V ∈ unitary (Matrix (Fin n) (Fin n) ℂ) → ν (U * A * V) = ν A)

/-- Lemma 2.3 verbatim, Theorem 3.4 generalized to all `m ≥ 1` and `p > 0, r ≥ 1, p * r ≥ 1`
(both weak majorization and all unitarily invariant norms), and Theorem 4.1 generalized to all
`m ≥ 1`. -/
theorem main :
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (A B : Matrix ι ι ℂ), A.PosDef → B.PosDef →
      ∃ U ∈ unitary (Matrix ι ι ℂ),
        geometricMean A B = CFC.sqrt A * U * CFC.sqrt B) ∧
    (∀ (m n : ℕ), 1 ≤ m → ∀ (A B : Fin m → Matrix (Fin n) (Fin n) ℂ),
      (∀ i, (A i).PosDef) → (∀ i, (B i).PosDef) →
      ∀ (p r : ℝ), 0 < p → 1 ≤ r → 1 ≤ p * r →
        let X := ∑ i : Fin m, CFC.rpow (geometricMean (A i ^ 2) (B i ^ 2)) r
        let SA := ∑ i : Fin m, A i
        let SB := ∑ i : Fin m, B i
        let Y := CFC.rpow (CFC.rpow SA (r * p / 2) * CFC.rpow SB (r * p) *
          CFC.rpow SA (r * p / 2)) (1 / p)
        (∀ k : Fin (n + 1),
          ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), singularValues X i ≤
          ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), singularValues Y i) ∧
        (∀ ν : Matrix (Fin n) (Fin n) ℂ → ℝ, IsUnitarilyInvariantNorm ν → ν X ≤ ν Y)) ∧
    (∀ (m n : ℕ), 1 ≤ m → ∀ (A B : Fin m → Matrix (Fin n) (Fin n) ℂ),
      (∀ i, (A i).PosDef) → (∀ i, (B i).PosDef) →
        let X := ∑ i : Fin m, geometricMean (A i) (B i)
        let SA := ∑ i : Fin m, A i
        let SB := ∑ i : Fin m, B i
        let Y := CFC.sqrt (CFC.sqrt SA * SB * CFC.sqrt SA)
        (∀ k : Fin (n + 1),
          ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), singularValues X i ≤
          ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), singularValues Y i) ∧
        (∀ ν : Matrix (Fin n) (Fin n) ℂ → ℝ, IsUnitarilyInvariantNorm ν → ν X ≤ ν Y)) := by
  sorry

end OMA.S_arxiv_2210_14023_c2
