-- corrects: oeis-a264745
import Mathlib

/-!
# OEIS A264745: the conjectured row generating function, with A001566(n-1)

Source: https://oeis.org/A264745 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition.

A264745 (offset 1): "Rectangular array A read by upward antidiagonals in which the entry in
row n and column k is defined by A(n,k) = Fibonacci(2^(n-1)*(2*k-1) + 1), n,k >= 1."
Formula section (the line has no author or date; the entry is by L. Edson Jeffery, Nov 23 2015):
"Conjectured g.f. for row n: x*(A000045(2^(n-1)+1) - A000045(2^(n-1)-1)*x)/(1 - A001566(n)*x
+ x^2), n >= 1."
A000045 is the Fibonacci sequence, `Nat.fib`. A001566 has offset 0: a(0) = 3,
a(n) = a(n-1)^2 - 2 (3, 7, 47, 2207, ...), the Lucas numbers L(2^(n+1)).

Formalization notes.
* The g.f. of row n is the power series of the row, Sum_{k >= 1} A(n,k) x^k, written as
  X * Sum_{j >= 0} A(n,j+1) X^j.
* The identity is stated for every n >= 1 as an identity of formal power series over the
  rationals after multiplication by the denominator, whose constant term is 1.

What changed. The former edition took A001566(n) literally. With the offset 0 of A001566 that
is false already for n = 1: row 1 is F(2k) = 1, 3, 8, 21, ..., with g.f. x/(1 - 3x + x^2), and
3 = A001566(0), not A001566(1) = 7. The coefficient of the middle term is the Lucas number
L(2^n) = A001566(n-1). This edition states the line with A001566(n-1), the form named by the
project's review of the former edition; nothing else changes.
Check for n = 2: row 2 is F(3), F(7), F(11), ... = 2, 13, 89, 610, ..., A001566(1) = 7, and
(2x + 13x^2 + 89x^3 + ...)(1 - 7x + x^2) = 2x - x^2 = x*(F(3) - F(1)*x).
-/

namespace OMA.S_oeis_a264745_c2

/-- The array: A(n,k) = Fibonacci(2^(n-1)*(2*k-1) + 1). -/
def A (n k : ℕ) : ℕ := Nat.fib (2 ^ (n - 1) * (2 * k - 1) + 1)

/-- A001566: a(0) = 3, a(n) = a(n-1)^2 - 2. -/
def A001566 : ℕ → ℤ
  | 0 => 3
  | (n + 1) => A001566 n ^ 2 - 2

/-- The conjectured g.f. of row n of A264745, for every n >= 1, with A001566(n-1). -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    PowerSeries.X * PowerSeries.mk (fun j => (A n (j + 1) : ℚ)) *
        (1 - (PowerSeries.C : ℚ →+* PowerSeries ℚ) (A001566 (n - 1) : ℚ) * PowerSeries.X +
          PowerSeries.X ^ 2) =
      PowerSeries.X * ((PowerSeries.C : ℚ →+* PowerSeries ℚ) (Nat.fib (2 ^ (n - 1) + 1) : ℚ) -
        (PowerSeries.C : ℚ →+* PowerSeries ℚ) (Nat.fib (2 ^ (n - 1) - 1) : ℚ) *
          PowerSeries.X) := by
  sorry

end OMA.S_oeis_a264745_c2
