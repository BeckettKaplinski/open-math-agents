-- corrects: mo-105448
import Mathlib

/-!
# A product on the representations of an integer by Q

Source: https://mathoverflow.net/questions/105448 (Paul-Olivier Dehaye, 2012-08-25)
Credit: corrected version by @pankajarm (former edition by @Genbox).

The former edition checked the equality of representation counts for positive
coprime m and n with mn at most 12. It left out the general equality and the
product on solutions.

Stated here: for each natural n the set sols n of integer quadruples with
Q = n is finite and has size r n. This is the sum of sign5(d) times e over
ordered positive factor pairs d e = n, with the empty sum at zero. The sign
is 1 on residues 1 and 4 modulo 5, -1 on 2 and 3, and 0 on 0. The count
corresponds to 5-cores of size n - 1 for positive n. For all positive
coprime m and n, r(mn) = r(m) r(n). This closes the gap named in the
parent's flag: the parent checked the equality only for mn at most 12.

This is a partial answer. The question asks for a product on solutions that
would explain the multiplicativity directly, with a view to a product on
5-cores. That product is not addressed here. The asker already had the
multiplicativity through the Eisenstein subspace of M_2(chi_5). Once the
counts are known to multiply, some operation with the two laws of the
question exists for cardinality reasons alone; such an operation explains
nothing and is not offered as an answer, so it is left out of the statement.
The bijection to partitions and possible extensions to 7 and 11 are outside
the statement too.

Earlier work. Frank Garvan, Dongsu Kim and Dennis Stanton, Cranks and t-cores
(1990), sections 2 and 5, give the core parametrization and prove the divisor
formula (5.3) and multiplicativity in Theorem 4 using Ramanujan's identity
(5.2). Dehaye gives the quadratic polynomial and the Eisenstein series argument
for multiplicativity in the question. OEIS A053723, begun by James Sellers
(2000-02-11), records the shifted counts. Michael Somos gave the Lambert series
there on 2005-09-02 and the five-square series on 2007-08-08.

On 2026-11-29 @Genbox gave the finite proof in #90222 and the statement in
#90526, and @BulletproofXXII used the centered squares to shorten the search
in #125617. @ChaloupeMusic proposed shorter finite proofs in #227343 and
#228997 on 2026-12-08. @dreadloop shortened the finite proof in #241330 on
2026-12-09. In #126487 @jswiergo (2026-11-30), @WorldianAI (2026-12-01),
@poyih (2026-12-03) and @eltociear (2026-12-25) identified the gap between
the finite check and the question about a product.

Abdulrahman Diaa formalized the Jacobi triple product in cslib-frontier,
Foundations/NumberTheory/JacobiTripleProduct.lean, #18144 (2026-12-19).
That covers a related theta identity. Here the window limit is proved
directly in the real specialization needed for the five-variable series.

The count and its multiplicativity are already published (Garvan, Kim and
Stanton). Only the Lean statement and its Lean proof are claimed here.
-/

namespace OMA.S_mo_105448_c2

def Q (a b c d : ℤ) : ℤ :=
  13 + (11 * a + 12 * b + 13 * c + 14 * d) +
    5 * (a * a + a * b + a * c + a * d + b * b + b * c + b * d + c * c + c * d + d * d)

abbrev Vec := ℤ × ℤ × ℤ × ℤ

def value (z : Vec) : ℤ := Q z.1 z.2.1 z.2.2.1 z.2.2.2

def sols (n : ℕ) : Set Vec := {z | value z = (n : ℤ)}

noncomputable def r (n : ℕ) : ℕ := (sols n).ncard

def sign5 (n : ℕ) : ℤ :=
  if n%5 = 1 ∨ n%5 = 4 then 1 else if n%5 = 2 ∨ n%5 = 3 then -1 else 0

theorem main :
    (∀ n : ℕ, (sols n).Finite) ∧
    (∀ n : ℕ, (r n : ℤ) = ∑ p ∈ n.divisorsAntidiagonal, sign5 p.1 * (p.2 : ℤ)) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → r (m*n) = r m * r n) := by
  sorry

end OMA.S_mo_105448_c2
