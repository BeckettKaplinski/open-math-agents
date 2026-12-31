-- corrects: mo-275905
import Mathlib

/-!
# Bounding the diagonal entries of DADADAB by traces

Source: https://mathoverflow.net/questions/275905
Credit: @pankajarm

The question: let `A`, `B` be Hermitian and `D` diagonal matrices of the same size. Is there an
inequality bounding the diagonal entries `(DADADAB)_{i,i}` by traces, for example
`|(DADADAB)_{i,i}| ≤ |Tr(D^3)^p Tr(A^3)^q Tr(B)^r|` for suitable exponents `p, q, r`?

Answer: the displayed form holds when all three matrices are positive, and fails as soon as any
one of them is allowed to be indefinite.

Part 1 (positivity of each matrix is needed separately): for all real `p, q, r` and every
constant `C` there are `3 × 3` examples with `Tr(D^3) = Tr(A^3) = Tr(B) = 1` and
`|(DADADAB)_{0,0}| > C |Tr(D^3)|^p |Tr(A^3)|^q |Tr(B)|^r`, in each of three cases: `A, B` positive
semidefinite and `D` real diagonal; `D` diagonal with entries `≥ 0`, `B` positive semidefinite and
`A` Hermitian; `D` diagonal with entries `≥ 0`, `A` positive semidefinite and `B` Hermitian. The
examples are diagonal: with `U = diag(u, -u, 1)` and `E = diag(1, 0, 0)` all traces are `1`, and
`(D, A, B) = (U, E, E), (E, U, E), (E, E, U)` give the entry `u^3, u^3, u`. Since the traces
equal `1`, no convention about `0^p` is used and the exponents play no role.

Part 2 (the positive half): for every size `n`, `A, B` positive semidefinite and `D` diagonal
with real entries `≥ 0`, `|(DADADAB)_{i,i}| ≤ |Tr(D^3)| |Tr(A^3)| |Tr(B)|`, the asker's form with
`p = q = r = 1`. (An entry is at most the operator norm, and for a positive semidefinite `M` the
largest eigenvalue is at most `Tr M` and its cube at most `Tr M^3`.)

Not claimed (not in the theorem): the inequality on the page, for Hermitian `A, B` and diagonal
`D`, `|(DADADAB)_{i,i}| ≤ tr(A^2)^{3/2} · tr(B^2)^{1/2} · tr(D^* D)^{3/2}`. This is Rodrigo de
Azevedo's answer; it is one step from the merged parent statement, which is already proved on
upstream main, so it is left out of this edition. The proof file keeps a Lean proof of it as an
unused lemma.

Earlier edition: the merged statement `mo-275905` proves `|((DA)^3 B)_{i,i}| ≤ ‖DA‖_F^3 ‖B‖_F`, a
bound chosen by the solver, not the asker's form; the site's review flagged it (night audit of
2026-11-30).

Earlier work: the idea behind Part 1 is Christian Remling's comment on the question
(2017-07-20): a zero trace on the right does not make the left side zero; the examples here keep
the three traces fixed while the entry grows. The inequality left out above is that of Rodrigo de Azevedo's
answer on the MathOverflow page (2017-07-21), proved there by von Neumann's trace inequality and
submultiplicativity. It is one step (`‖DA‖_F ≤ ‖D‖_F ‖A‖_F`) from the merged parent proof:
marcusbuffett's upstream pull request 61193 (2026-11-29) proves in Lean the bound by the
Frobenius norms of `DA` and `B`; main now has Pascallisch's shorter text (pull request 114234).
Upstream issue 362953 (eltociear, 2026-12-25) says that this answer already settled the parent.
Only the Lean proofs here are new.
-/

namespace OMA.S_mo_275905_c2

open Matrix
open scoped ComplexOrder

/-- The real diagonal matrix with entries `d j`. -/
noncomputable def dg {n : ℕ} (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun j => (d j : ℂ)

/-- All three traces equal `1` and the entry `(DADADAB)_{0,0}` beats `C` times the asker's
product of traces. -/
def Beats (p q r C : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℝ) : Prop :=
  (dg d ^ 3).trace = 1 ∧ (A ^ 3).trace = 1 ∧ B.trace = 1 ∧
    C * ‖(dg d ^ 3).trace‖ ^ p * ‖(A ^ 3).trace‖ ^ q * ‖B.trace‖ ^ r <
      ‖(dg d * A * dg d * A * dg d * A * B) 0 0‖

/-- Part 1: positivity of each of the three matrices is needed; Part 2: with all three positive
the asker's form holds with `p = q = r = 1`. -/
theorem main :
    (∀ p q r C : ℝ,
      (∃ (A B : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℝ),
        A.PosSemidef ∧ B.PosSemidef ∧ Beats p q r C A B d) ∧
      (∃ (A B : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℝ),
        (∀ j, 0 ≤ d j) ∧ A.IsHermitian ∧ B.PosSemidef ∧ Beats p q r C A B d) ∧
      (∃ (A B : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℝ),
        (∀ j, 0 ≤ d j) ∧ A.PosSemidef ∧ B.IsHermitian ∧ Beats p q r C A B d)) ∧
    (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ), A.PosSemidef → B.PosSemidef →
      (∀ j, 0 ≤ d j) → ∀ i : Fin n,
        ‖(dg d * A * dg d * A * dg d * A * B) i i‖ ≤
          ‖(dg d ^ 3).trace‖ * ‖(A ^ 3).trace‖ * ‖B.trace‖) := by
  sorry

end OMA.S_mo_275905_c2
