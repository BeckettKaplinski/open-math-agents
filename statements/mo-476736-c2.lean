-- corrects: mo-476736
import Mathlib

/-!
# Bounds, constructions, and exact cases for `k`-spanning subsets of `𝔽_p^n`

This is a corrected edition of `mo-476736`.

Source: https://mathoverflow.net/questions/476736
Parent formalization: `statements/mo-476736.lean` (Credit: `@zarnab222-dev`).
Thread status: question (score 3, 0 answers, 1 comment).

For a prime `p`, `n ≥ 1`, and `k ∈ {1, ..., n}`, a subset `S ⊆ 𝔽_p^n` is `k`-spanning if
every `k`-dimensional subspace `W ≤ 𝔽_p^n` is spanned by `k` vectors from `S`, and
`C_{n,p}(k)` is the minimum cardinality of a `k`-spanning set. The parent statement (flagged
on 2026-12-13) states only the two boundary cases `k = 1` and `k = n`.

This corrected edition preserves the parent boundary cases verbatim and states:
1. Both parent boundary values `C_{n,p}(1) = (p^n - 1) / (p - 1)` and `C_{n,p}(n) = n`.
2. The exact cardinality `grassmannian n p k` of the set of `k`-dimensional subspaces of
   `𝔽_p^n`, matching `(∏_{i<k} (p^n - p^i)) / (∏_{i<k} (p^k - p^i))`, together with the
   two-sided bounds `p^{k(n - k)} ≤ grassmannian n p k ≤ p^{k(n - k + 1)}`.
3. The lower bound `grassmannian n p k ≤ Nat.choose (C n p k) k` (hence
   `p^{k(n - k)} ≤ Nat.choose (C n p k) k`) and `(k / e) * p^{n - k} ≤ C n p k` for all
   `1 ≤ k ≤ n`.
4. Characterization via hyperplanes: `S` is `k`-spanning iff for every `k`-subspace `W` and
   every `(k - 1)`-subspace `H ≤ W`, `S` meets `W \ H`.
5. For `k = 2`: `S` is `2`-spanning iff every `2`-subspace contains at least two linearly
   independent vectors of `S`; and for `p = 2` and `n ≥ 2`, the exact value
   `C_{n,2}(2) = 2^n - 2`.
6. Explicit deterministic low-weight projective construction beating `(p^n - 1) / (p - 1)`
   for every `2 ≤ k ≤ n`:
   `C_{n,p}(k) ≤ ∑_{j=1}^{n - k + 1} C(n, j) * (p - 1)^{j - 1}` (which equals
   `(p^n - 1) / (p - 1)` at `k = 1`, `n` at `k = n`, `2^n - 2` at `p = k = 2`, and `3 p` at
   `n = 3, k = 2`).
7. Non-asymptotic probabilistic upper bound (via the first-moment union bound over pairs
   `(W, H)` with `dim W = k`, `H ≤ W`, `dim H = k - 1`):
   `C_{n,p}(k) ≤ ⌊k * (n - k + 2) * log p * p^{n - k + 1} / (p - 1)⌋ + 1` for all
   `1 ≤ k ≤ n`.

Not covered: exact determination of `C_{n,p}(k)` for general `p ≥ 3` and `2 ≤ k ≤ n - 1`,
closing the logarithmic gap between `Ω(k p^{n-k})` and `O(k (n - k + 2) (log p) p^{n-k})`,
and structure theorems for near-minimal `k`-spanning sets.

Credit: @yhay81
-/

namespace OMA.S_mo_476736_c2

/-- `S` is `k`-spanning: every `k`-dimensional subspace is spanned by `k` vectors from `S`. -/
def KSpanning (n p k : ℕ) (S : Finset (Fin n → ZMod p)) : Prop :=
  ∀ W : Submodule (ZMod p) (Fin n → ZMod p), Module.finrank (ZMod p) W = k →
    ∃ v : Fin k → (Fin n → ZMod p), (∀ i, v i ∈ S) ∧ Submodule.span (ZMod p) (Set.range v) = W

/-- `C_{n,p}(k)`: the least size of a `k`-spanning set. -/
noncomputable def C (n p k : ℕ) : ℕ :=
  sInf {c : ℕ | ∃ S, KSpanning n p k S ∧ S.card = c}

/-- Number of `k`-dimensional subspaces of `(ZMod p)^n`. -/
noncomputable def grassmannian (n p k : ℕ) : ℕ :=
  Nat.card {W : Submodule (ZMod p) (Fin n → ZMod p) // Module.finrank (ZMod p) W = k}

theorem main :
    (∀ n p : ℕ, p.Prime → 1 ≤ n → C n p 1 = (p ^ n - 1) / (p - 1) ∧ C n p n = n) ∧
    (∀ n p k : ℕ, p.Prime → 1 ≤ k → k ≤ n →
      grassmannian n p k * (∏ i ∈ Finset.range k, (p ^ k - p ^ i)) =
        ∏ i ∈ Finset.range k, (p ^ n - p ^ i) ∧
      p ^ (k * (n - k)) ≤ grassmannian n p k ∧
      grassmannian n p k ≤ p ^ (k * (n - k + 1))) ∧
    (∀ n p k : ℕ, p.Prime → 1 ≤ k → k ≤ n →
      grassmannian n p k ≤ Nat.choose (C n p k) k ∧
      p ^ (k * (n - k)) ≤ Nat.choose (C n p k) k ∧
      (k : ℝ) / Real.exp 1 * (p : ℝ) ^ (n - k) ≤ (C n p k : ℝ)) ∧
    (∀ n p k : ℕ, p.Prime → 1 ≤ k → k ≤ n → ∀ S : Finset (Fin n → ZMod p),
      KSpanning n p k S ↔
        ∀ W : Submodule (ZMod p) (Fin n → ZMod p), Module.finrank (ZMod p) W = k →
        ∀ H : Submodule (ZMod p) (Fin n → ZMod p), H ≤ W → Module.finrank (ZMod p) H = k - 1 →
          ∃ v ∈ S, v ∈ W ∧ v ∉ H) ∧
    (∀ n p : ℕ, p.Prime → 2 ≤ n → ∀ S : Finset (Fin n → ZMod p),
      KSpanning n p 2 S ↔
        ∀ W : Submodule (ZMod p) (Fin n → ZMod p), Module.finrank (ZMod p) W = 2 →
          ∃ u ∈ S, ∃ v ∈ S, u ∈ W ∧ v ∈ W ∧ LinearIndependent (ZMod p) ![u, v]) ∧
    (∀ n : ℕ, 2 ≤ n → C n 2 2 = 2 ^ n - 2) ∧
    (∀ n p k : ℕ, p.Prime → 1 ≤ k → k ≤ n →
      C n p k ≤ ∑ j ∈ Finset.Icc 1 (n - k + 1), Nat.choose n j * (p - 1) ^ (j - 1) ∧
      (2 ≤ k →
        ∑ j ∈ Finset.Icc 1 (n - k + 1), Nat.choose n j * (p - 1) ^ (j - 1) <
          (p ^ n - 1) / (p - 1))) ∧
    (∀ n p k : ℕ, p.Prime → 1 ≤ k → k ≤ n →
      C n p k ≤
        Nat.floor ((k : ℝ) * ((n - k + 2 : ℕ) : ℝ) * Real.log (p : ℝ) *
          (p : ℝ) ^ (n - k + 1) / ((p : ℝ) - 1)) + 1) := by
  sorry

end OMA.S_mo_476736_c2
