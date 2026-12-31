-- corrects: mo-150688
import Mathlib

/-!
# The probability that no subset of random integers sums to zero (corrected edition)

Source: https://mathoverflow.net/questions/150688

Let c be uniform among the integer vectors of length n with |c_i| ≤ T. The post asks for the probability, in terms of T and n, that the
hyperplane x₁ + … + x_n = 0 contains no projection of c, that is, no vector obtained from c by replacing some entries by 0. It adds that
this is the probability that a sequence of integers has no subset with sum 0.

What was wrong with the former edition: it allowed the projection which replaces all entries by 0. This one always lies in the hyperplane,
so nothing about the probability was stated (site review, issue 196319).

What changed in this edition: only non-empty subsets of the entries count, and `main` gives the probability P(n, T) with an error of order
1/T² for fixed n.
* The number of vectors for which the entries in a given set of k ≥ 1 places have sum 0 is Z(k, T) (2T+1)^(n−k), where Z(k, T) is
  Σ_j (−1)^j C(k, j) C(kT − j(2T+1) + k − 1, k − 1), over the j with j(2T+1) ≤ kT.
* Hence P(n, T) is 1 − Σ_(k=1..n) C(n, k) Z(k, T)/(2T+1)^k, up to an error between 0 and 4ⁿ/(2(2T+1)²).
* For all n ≥ 1 and T, the probability 1 − P(n, T) that some subset has sum 0 lies between 1/(2T+1) and (2ⁿ − 1)/(2T+1).

Not stated here: an exact closed formula for P(n, T) for all n.
-/

namespace OMA.S_mo_150688_c2

open Classical in
/-- The probability that no non-empty subset of the entries of `c` has sum 0, for `c` uniform in `[-T, T]^n`. -/
noncomputable def P (n T : ℕ) : ℝ :=
  ((Fintype.piFinset fun _ : Fin n => Finset.Icc (-(T : ℤ)) T).filter fun c =>
    ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, c i ≠ 0).card / (2 * (T : ℝ) + 1) ^ n

/-- The number of `x ∈ [-T, T]^k` with sum 0, for `k ≥ 1`. -/
def Z (k T : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), if j * (2 * T + 1) ≤ k * T then
    (-1) ^ j * (k.choose j : ℤ) * ((k - 1 + (k * T - j * (2 * T + 1))).choose (k - 1) : ℤ) else 0

/-- The main term. -/
noncomputable def approx (n T : ℕ) : ℝ :=
  1 - ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (Z k T : ℝ) / (2 * (T : ℝ) + 1) ^ k

theorem main : ∀ n T : ℕ,
    (∀ I : Finset (Fin n), I.Nonempty →
      (((Fintype.piFinset fun _ : Fin n => Finset.Icc (-(T : ℤ)) T).filter fun c => ∑ i ∈ I, c i = 0).card : ℤ) =
        Z I.card T * (2 * (T : ℤ) + 1) ^ (n - I.card)) ∧
    (approx n T ≤ P n T ∧ P n T ≤ approx n T + 4 ^ n / (2 * (2 * (T : ℝ) + 1) ^ 2)) ∧
    (1 ≤ n → 1 / (2 * (T : ℝ) + 1) ≤ 1 - P n T ∧ 1 - P n T ≤ (2 ^ n - 1) / (2 * (T : ℝ) + 1)) := by
  sorry

end OMA.S_mo_150688_c2
