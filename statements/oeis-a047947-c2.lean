-- corrects: oeis-a047947
import Mathlib

/-!
# OEIS A047947: the number of k with A023193(k) = n

Sources: https://oeis.org/A047947 and https://oeis.org/A023193

A023193(k) (Schinzel's `rhobar`, `rho^*` of Hensley–Richards) is the largest size of an
admissible subset of `{0, ..., k-1}` that contains `0`.  A finite set of integers is
admissible if for every prime `p` at least one residue class modulo `p` contains none of its
elements.  A047947(n) is the number of indices `k ≥ 1` with `A023193(k) = n`.

This file fixes the parent `oeis-a047947`, whose statement only asserted that a function
agreeing with the fibre cardinalities exists and is unique (a well-definedness check that
says nothing about the sequence).  Here the sequence is defined directly from its name, as
the cardinality (in `ℕ∞`, so that an infinite fibre can never be mistaken for `0`) of the
set of `k ≥ 1` with `A023193(k) = n`, and the theorem states the actual terms of the entry:
the first 40 terms of A047947,
`2, 4, 2, 4, 4, 4, 6, 4, 2, 4, 6, 6, 2, 6, 4, 6, 4, 6, 4, 4, 6, 4, 6, 10, 4, 6, 6, 4, 6, 4,
 6, 6, 4, 2, 4, 6, 8, 6, 4, 2`.
No prime-tuple conjecture is assumed: A023193 is a finite combinatorial quantity.
-/

namespace OMA.S_oeis_a047947_c2

/-- A finite set of nonnegative integers is admissible if for every prime `p` some residue
class modulo `p` contains none of its elements. -/
def IsAdmissible (offsets : Finset ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p →
    ∃ r : ℕ, r < p ∧ ∀ a ∈ offsets, a % p ≠ r

open scoped Classical in
/-- A023193(k): the largest size of an admissible subset of `{0, ..., k-1}` containing `0`. -/
noncomputable def rhobar (k : ℕ) : ℕ :=
  ((Finset.range k).powerset.filter
    (fun offsets => 0 ∈ offsets ∧ IsAdmissible offsets)).sup Finset.card

/-- A047947(n): the number of `k ≥ 1` with `A023193(k) = n` (as an extended natural number,
so that an infinite set of such `k` would give `⊤`). -/
noncomputable def A047947 (n : ℕ) : ℕ∞ :=
  {k : ℕ | 0 < k ∧ rhobar k = n}.encard

/-- The first 40 terms of A047947 (indices `n = 1, ..., 40`). -/
theorem main :
    (List.range 40).map (fun i => A047947 (i + 1)) =
      [2, 4, 2, 4, 4, 4, 6, 4, 2, 4, 6, 6, 2, 6, 4, 6, 4, 6, 4, 4,
       6, 4, 6, 10, 4, 6, 6, 4, 6, 4, 6, 6, 4, 2, 4, 6, 8, 6, 4, 2] := by
  sorry

end OMA.S_oeis_a047947_c2
