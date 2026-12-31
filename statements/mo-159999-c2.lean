-- corrects: mo-159999
import Mathlib

/-!
# Must the coordinates of a polynomial iteration have about the same size? (corrected edition)

Source: https://mathoverflow.net/questions/159999, question (a).

A polynomial map F of ℂ² is called reducible if it has the shape (x, y) ↦ (f(x), B(x, y)) or (x, y) ↦ (A(x, y), g(y)). Write the
N-th iterate of F as (A_N, B_N). The question: if F is not reducible, must log(deg A_N) / log(deg B_N) → 1?

What was wrong with the former edition: it had no hypothesis that the degrees grow. Its accepted disproof uses a linear map, where all
degrees are 1 and the quotient log 1 / log 1 has no meaning (Lean gives it the value 0). See site review, issue 200897.

What changed in this edition: `main` assumes that the degree of the N-th iterate, max(deg A_N, deg B_N), tends to infinity. Then the
answer is yes, for every F that is not reducible (F need not be dominant).

Growth cannot simply be replaced by deg F ≥ 2. In issue 200897 Cameron-Lyons gives a polynomial automorphism that is not reducible and
whose N-th iterate has coordinate degrees 2 and 4 for all N ≥ 1, so that the quotient is always 1/2. That example is theirs and is not
part of `main`.

Not stated here: part (b) of the question, on heights.
-/

namespace OMA.S_mo_159999_c2

open MvPolynomial

/-- The polynomial coordinates of the iterates, starting from the identity. -/
noncomputable def coordinates (F : Fin 2 → MvPolynomial (Fin 2) ℂ) :
    ℕ → Fin 2 → MvPolynomial (Fin 2) ℂ
  | 0 => X
  | k + 1 => fun i => eval₂Hom C (coordinates F k) (F i)

/-- A coordinate depends only on its own variable if its value is unchanged
whenever two points agree in that variable. Over `ℂ` this is equivalent to
being a univariate polynomial in that variable. -/
def Nonreducible (F : Fin 2 → MvPolynomial (Fin 2) ℂ) : Prop :=
  ∀ i, ∃ a b : Fin 2 → ℂ, a i = b i ∧ eval a (F i) ≠ eval b (F i)

theorem main : ∀ F : Fin 2 → MvPolynomial (Fin 2) ℂ,
    Nonreducible F →
      Filter.Tendsto
        (fun k => max (totalDegree (coordinates F k 0)) (totalDegree (coordinates F k 1)))
        Filter.atTop Filter.atTop →
      Filter.Tendsto
        (fun k => Real.log (totalDegree (coordinates F k 0) : ℝ) /
          Real.log (totalDegree (coordinates F k 1) : ℝ))
        Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_159999_c2
