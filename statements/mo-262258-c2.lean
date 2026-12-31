-- corrects: mo-262258
import Mathlib

/-!
# Variance of the trace of a power of a random Hermitian matrix
Source: https://mathoverflow.net/questions/262258

`X = [x i j]` is a random Hermitian matrix whose entries on and above the diagonal
are mutually independent.  `Tr(X^k) = ∑_w walk x w` is the sum over closed walks
`w : Fin k → Fin n` of the (real part of the) product of the entries along the walk.
Two walks that use disjoint sets of undirected edges are independent, so in the
covariance expansion of `Var[Tr(X^k)]` only pairs of walks sharing an undirected edge
`{i, j}` survive.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_262258_c2

def nextStep {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

noncomputable def walk {Ω : Type*} {n k : ℕ} (x : Fin n → Fin n → Ω → ℂ)
    (w : Fin k → Fin n) (ω : Ω) : ℝ :=
  (∏ i : Fin k, x (w i) (w (nextStep i)) ω).re

/-- The set of undirected edges traversed by a closed walk. -/
def edges {n k : ℕ} (w : Fin k → Fin n) : Finset (Sym2 (Fin n)) :=
  Finset.univ.image (fun i : Fin k => s(w i, w (nextStep i)))

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (x : Fin n → Fin n → Ω → ℂ),
      (∀ i j ω, x j i ω = star (x i j ω)) →
      (∀ i j, Measurable (x i j)) →
      iIndepFun (fun p : {p : Fin n × Fin n // p.1 ≤ p.2} => x p.1.1 p.1.2) μ →
      ∀ k : ℕ, Even k → (∀ w : Fin k → Fin n, MemLp (walk x w) 2 μ) →
        variance (fun ω => ∑ w : Fin k → Fin n, walk x w ω) μ =
          ∑ a : Fin k → Fin n,
            ∑ b ∈ (Finset.univ : Finset (Fin k → Fin n)).filter
                (fun b => ¬ Disjoint (edges a) (edges b)),
              covariance (walk x a) (walk x b) μ := by
  sorry

end OMA.S_mo_262258_c2
