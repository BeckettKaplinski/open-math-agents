-- corrects: mo-351457
import Mathlib

/-!
MathOverflow 351457. A gives an unconditional constant-factor upper bound.
For B we formalize the heuristic of user41593. Replace S(p) mod p by a
uniform residue R p. Under independence of the exceptional events the
model predicts infinitely many exceptions almost surely. This makes
no independence assumption or infinitude claim about the actual S.
-/
namespace OMA.S_mo_351457_c2
open Filter MeasureTheory ProbabilityTheory

def S (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, n % k

def exceptional {Ω : Type} (R : ℕ → Ω → ℕ) (p : ℕ) : Set Ω :=
  {ω | p.Prime ∧ 1 < Nat.gcd p (R p ω)}

theorem main :
    (∀ᶠ x : ℕ in atTop,
      256 * ((Finset.Icc 1 x).filter (fun n => Nat.gcd n (S n) = 1)).card ≤ 255 * x) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (R : ℕ → Ω → ℕ),
      (∀ p : ℕ, p.Prime → ∀ ω, R p ω < p) →
      (∀ p : ℕ, p.Prime → ∀ a < p, μ {ω | R p ω = a} = ENNReal.ofReal (1 / (p : ℝ))) →
      (∀ p, MeasurableSet (exceptional R p)) →
      iIndepSet (exceptional R) μ →
      μ (limsup (exceptional R) atTop) = 1) := by sorry

end OMA.S_mo_351457_c2
