-- corrects: mo-477522
import Mathlib

namespace OMA.S_mo_477522_c2

open Polynomial
open scoped ComplexOrder

noncomputable def chosen (a : ℕ → ℝ) (s : Finset ℕ) : ℝ[X] :=
  ∑ i ∈ s, C (a i) * X ^ i

noncomputable def selections (n : ℕ) (a : ℕ → ℝ) : Finset ℝ[X] := by
  classical
  exact (((Finset.range (n + 1)).powerset.filter
    (fun s => s.Nonempty ∧ (chosen a s).Splits)).image (chosen a))

/-- Expand p(x+iT)p(x-iT) in the formal variable T. -/
noncomputable def expansion (p : ℝ[X]) (x : ℝ) : ℂ[X] :=
  let q := p.map Complex.ofRealHom
  q.comp (C (x : ℂ) + C Complex.I * X) * q.comp (C (x : ℂ) - C Complex.I * X)

/-- Each coefficient in T is a polynomial in the real parameter x.
ComplexOrder requires a real, nonnegative value. -/
def passes (p : ℝ[X]) : Prop :=
  ∀ x : ℝ, ∀ k ≤ (expansion p x).natDegree, 0 ≤ (expansion p x).coeff k

noncomputable def score (p : ℝ[X]) : ℕ := by
  classical
  exact if passes p then 1 else 0

/-- Nonempty consecutive blocks of exponents from 0 through n. -/
def blocks (n : ℕ) : Finset (Finset ℕ) :=
  (((Finset.range (n+1)) ×ˢ (Finset.range (n+1))).filter
    (fun ij => ij.1 ≤ ij.2)).image (fun ij => Finset.Icc ij.1 ij.2)

/-- Count distinct real-rooted choices. The full polynomial contributes one.
All other contributions use only univariate coefficient inequalities. -/
theorem main :
    ∀ (n : ℕ) (a : ℕ → ℝ),
      (∀ i ≤ n, 0 < a i) → (chosen a (Finset.range (n + 1))).Splits →
      (selections n a).card = 1 +
        ∑ s ∈ (blocks n).erase (Finset.range (n + 1)),
          score (chosen a s) := by sorry

end OMA.S_mo_477522_c2
