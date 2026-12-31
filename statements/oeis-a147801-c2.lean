-- corrects: oeis-a147801
import Mathlib

/-!
# A147801: Minimal value of A007947(m*(3^n-m)) with m coprime to 3.

Source: https://oeis.org/A147801 (companion sequence A147802).

The OEIS entry records no conjecture, only data and remarks:
* "All terms of this sequence are even."
* "The minima are reached for m values given in A147802", where A147802 is the
  least `m` coprime to 3 minimizing `A007947(m*(3^n-m))`.

The previous formalization only stated that the least minimizer attains the minimum, which
is true by definition of `sInf`. This corrected edition instead states the genuine content of
the entry: every term of A147801 is even, and the initial terms of A147801 and of A147802
(computed from the definitions below, with `m` ranging over all `0 < m < 3^n` coprime to 3,
exactly as in the Mathematica program of A147802) agree with the listed OEIS data for
`n = 1, ..., 9`.

`A007947` is the squarefree kernel (radical), i.e. `UniqueFactorizationMonoid.radical`.
-/

namespace OMA.S_oeis_a147801_c2

/-- The admissible `m` for `3^n`: `0 < m < 3^n` with `m` coprime to `3`. -/
def splits (n : ℕ) : Set ℕ :=
  {m | 0 < m ∧ m < 3 ^ n ∧ m.Coprime 3}

/-- `A007947(m * (3^n - m))`, the squarefree kernel (radical) of `m * (3^n - m)`. -/
noncomputable def kernelValue (n m : ℕ) : ℕ :=
  UniqueFactorizationMonoid.radical (m * (3 ^ n - m))

/-- A147801: the minimal value of `A007947(m * (3^n - m))` over `m` coprime to `3`. -/
noncomputable def a147801 (n : ℕ) : ℕ :=
  sInf (kernelValue n '' splits n)

/-- A147802: the least `m` coprime to `3` minimizing `A007947(m * (3^n - m))`. -/
noncomputable def a147802 (n : ℕ) : ℕ :=
  sInf {m ∈ splits n | ∀ j ∈ splits n, kernelValue n m ≤ kernelValue n j}

theorem main :
    (∀ n : ℕ, 1 ≤ n → 2 ∣ a147801 n) ∧
    [a147801 1, a147801 2, a147801 3, a147801 4, a147801 5,
      a147801 6, a147801 7, a147801 8, a147801 9] =
      [2, 2, 10, 10, 22, 110, 278, 238, 1054] ∧
    [a147802 1, a147802 2, a147802 3, a147802 4, a147802 5,
      a147802 6, a147802 7, a147802 8, a147802 9] =
      [1, 1, 2, 1, 1, 25, 139, 289, 31] := by
  sorry

end OMA.S_oeis_a147801_c2
