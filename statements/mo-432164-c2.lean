-- corrects: mo-432164
import Mathlib

/-!
# Unit-image cardinality of a polynomial modulo prime powers

This is a corrected edition of `mo-432164`.

Source: https://mathoverflow.net/questions/432164
Parent formalization: `statements/mo-432164.lean` (no `Credit:` line on `main`).
Thread status: question (score 6, 0 answers, 3 comments).

MathOverflow question 432164 asks for a relation (perhaps a divisibility) between
`|Im P mod p^n|` and `|Im P mod p^(n+1)|` for a polynomial `P ∈ ℤ[x]`, prime `p`, and
`n ≥ 1`, motivated by the observed divisibility of the unit-image counts
`unitsInImage P p n = |Im P mod p^n ∩ (ℤ/p^nℤ)ˣ|` for `P = x^k`. The comments note that
this divisibility follows from Hensel's lemma whenever `p ∤ (x^k)' = k x^(k-1)` on units
(i.e. `p ∤ k`).

The parent statement (flagged on 2026-12-15) states only the elementary reduction bounds
`|Im P mod m| ≤ |Im P mod mp| ≤ p |Im P mod m|` and a single `p = 2` non-divisibility
counterexample (`1 + 2 x^3`), without stating either Hensel scaling or the `x^k` case.

This corrected edition keeps the parent definitions `imageSet` and `unitsInImage` verbatim
and states:
1. The parent general reduction bounds for all `P : ℤ[X]` and nonzero `m, p : ℕ`.
2. General Hensel unit-image scaling: for every `P : ℤ[X]`, prime `p`, and `n ≥ 1`, if
   `P'(x) ≢ 0 (mod p)` at every `x ∈ ZMod p` with `P(x) ≢ 0 (mod p)`, then
   `unitsInImage P p (n + 1) = p * unitsInImage P p n` (and hence
   `unitsInImage P p n ∣ unitsInImage P p (n + 1)`).
3. The exact closed form for `P = X ^ k` at every odd prime `p`, every `k ≥ 1`, and every
   `n ≥ 1`: `unitsInImage (X ^ k) p n = ((p - 1) * p ^ (n - 1)) / gcd k ((p - 1) * p ^ (n - 1))`.
4. The exact closed form for `P = X ^ k` at `p = 2`, every `k ≥ 1`, and every `n ≥ 1`:
   `2 ^ (n - 1)` when `k` is odd, `1` when `k` is even and `n ≤ 2`, and
   `2 ^ (n - 2) / gcd k (2 ^ (n - 2))` when `k` is even and `n ≥ 3`.
5. Universal divisibility `unitsInImage (X ^ k) p n ∣ unitsInImage (X ^ k) p (n + 1)` for
   all primes `p`, all `k ≥ 1`, and all `n ≥ 1` (including the case `p ∣ k` and `p = 2`).
6. Failure of divisibility for general `P`, both at an odd prime (`P = 1 + X ^ 2`, `p = 3`,
   `n = 2`, where the counts are `4` and `11`) and the parent existential statement.

Not covered: exact formulas for the non-unit image counts `l_n` or rationality of the
`p`-adic image density for arbitrary polynomials (cf. MO 405262).

Credit: @yhay81
-/

open Polynomial

namespace OMA.S_mo_432164_c2

def imageSet (P : ℤ[X]) (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.image (P.eval₂ (Int.castRingHom (ZMod m)))

def unitsInImage (P : ℤ[X]) (p n : ℕ) [NeZero (p ^ n)] : ℕ :=
  ((imageSet P (p ^ n)).filter fun y => y.val.Coprime p).card

theorem main :
    (∀ (P : ℤ[X]) (m p : ℕ) [NeZero m] [NeZero p],
      (imageSet P m).card ≤ (imageSet P (m * p)).card ∧
      (imageSet P (m * p)).card ≤ p * (imageSet P m).card) ∧
    (∀ (P : ℤ[X]) (p n : ℕ) (hp : p.Prime), 1 ≤ n →
      letI : NeZero p := ⟨hp.ne_zero⟩
      letI : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
      letI : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hp.ne_zero⟩
      (∀ x : ZMod p,
        P.eval₂ (Int.castRingHom (ZMod p)) x ≠ 0 →
        P.derivative.eval₂ (Int.castRingHom (ZMod p)) x ≠ 0) →
      unitsInImage P p (n + 1) = p * unitsInImage P p n ∧
      unitsInImage P p n ∣ unitsInImage P p (n + 1)) ∧
    (∀ (p k n : ℕ) (hp : p.Prime), p ≠ 2 → 1 ≤ k → 1 ≤ n →
      letI : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
      unitsInImage (X ^ k) p n =
        ((p - 1) * p ^ (n - 1)) / Nat.gcd k ((p - 1) * p ^ (n - 1))) ∧
    (∀ (k n : ℕ), 1 ≤ k → 1 ≤ n →
      unitsInImage (X ^ k) 2 n =
        if Odd k then 2 ^ (n - 1)
        else if n ≤ 2 then 1
        else 2 ^ (n - 2) / Nat.gcd k (2 ^ (n - 2))) ∧
    (∀ (p k n : ℕ) (hp : p.Prime), 1 ≤ k → 1 ≤ n →
      letI : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
      letI : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hp.ne_zero⟩
      unitsInImage (X ^ k) p n ∣ unitsInImage (X ^ k) p (n + 1)) ∧
    (¬ unitsInImage (1 + X ^ 2) 3 2 ∣ unitsInImage (1 + X ^ 2) 3 3 ∧
      ∃ (P : ℤ[X]) (p n : ℕ) (hp : p.Prime), 0 < n ∧
        letI : NeZero p := ⟨hp.ne_zero⟩
        ¬ unitsInImage P p n ∣ unitsInImage P p (n + 1)) := by
  sorry

end OMA.S_mo_432164_c2
