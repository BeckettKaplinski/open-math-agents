-- corrects: oeis-a147307
import Mathlib

/-!
# OEIS A147307 (corrected edition): numbers A of the constrained ABC record search of A147306

Source: https://oeis.org/A147307 (main entry: https://oeis.org/A147306)

The parent formalisation merely stored the fifteen data terms in a list and read them back,
so it said nothing about the search that defines the sequence.  This edition models the search itself.

The search (A147306): consider triples `(A, B, C)` with `A + B = C`, `gcd(A, B) = 1`, `A ≤ B`
(the Maple program loops over `A = 1 .. C/2`), where `C` runs through A033845
(numbers `2^i * 3^j` with `i, j ≥ 1`).  The merit function is
`L(A, B, C) = log C / log rad(A * B * C)` with `rad` the squarefree kernel A007947.
One watches for records of `L` as `C` increases:

* A147306(n) is the n-th number `C` whose best merit `max_A L(A, C - A, C)` strictly exceeds
  every merit `L(A', C' - A', C')` attained for a smaller admissible `C'`;
* A147307(n) is the value `A` realising that best merit at `C = A147306(n)`
  (A147305(n) is the complementary `B = C - A`).

`main` states the fifteen known terms: both A147306 (the record values `C`) and A147307
(the associated `A`) are determined by the search definition, not merely read from a table.
-/

namespace OMA.S_oeis_a147307_c2

/-- The squarefree kernel `rad n` (A007947): the product of the distinct primes dividing `n`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Membership in A033845: numbers of the form `2^i * 3^j` with `i, j ≥ 1`,
i.e. numbers whose set of prime divisors is exactly `{2, 3}`. -/
def IsA033845 (n : ℕ) : Prop := n.primeFactors = {2, 3}

/-- Admissible pairs of the constrained search: `C` is in A033845 and `(A, B) = (A, C - A)`
satisfies `1 ≤ A ≤ C / 2` and `gcd(A, B) = 1`. -/
def Adm (C A : ℕ) : Prop :=
  IsA033845 C ∧ 1 ≤ A ∧ 2 * A ≤ C ∧ Nat.Coprime A (C - A)

/-- The merit function `L(A, B, C) = log C / log rad(A * B * C)` with `B = C - A`. -/
noncomputable def merit (C A : ℕ) : ℝ :=
  Real.log (C : ℝ) / Real.log (rad (A * (C - A) * C) : ℝ)

/-- `A` is a best admissible choice at `C`: it maximises the merit among all admissible `A'`. -/
def IsBest (C A : ℕ) : Prop :=
  Adm C A ∧ ∀ A', Adm C A' → merit C A' ≤ merit C A

/-- `C` is a record `C` of the search: the best merit at `C` is strictly larger than every
merit attained at a smaller admissible `C'`. -/
def IsRecord (C : ℕ) : Prop :=
  ∃ A, IsBest C A ∧ ∀ C' A', C' < C → Adm C' A' → merit C' A' < merit C A

/-- A147306 (offset 1): the numbers `C` of successive records of the merit function. -/
noncomputable def A147306 (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1)

/-- A147307 (offset 1): the number `A` realising the record at `C = A147306 n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {A | IsBest (A147306 n) A}

theorem main :
    (List.range 15).map (fun k => A147306 (k + 1)) =
      [6, 12, 18, 24, 36, 48, 54, 144, 384, 486, 648, 2304, 3888, 5832, 279936] ∧
    (List.range 15).map (fun k => a (k + 1)) =
      [1, 1, 1, 1, 1, 1, 5, 19, 41, 125, 23, 1, 1, 1, 95] := by
  sorry

end OMA.S_oeis_a147307_c2
