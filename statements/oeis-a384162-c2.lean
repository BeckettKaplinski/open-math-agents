-- corrects: oeis-a384162
import Mathlib

/-!
# OEIS A384162: marked runs in words over an n-letter alphabet, argument of U shifted by one

Source: https://oeis.org/A384162 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition
(formalization by @KoaOkano).

A384162 (offset 1): "Number of length n words over an n-ary alphabet such that a single letter
in every run of letters is marked." A run of length r offers r choices.
Formula section (John Tyler Rascoe, May 21 2025): "a(n) = [x^n] n*x/(1 - x*(1 - x + n))." and
"Conjecture: a(n) = n * A342168(n-1)."
A342168(j) is U_j((j+3)/2), with U the Chebyshev polynomial of the second kind.

What changed. The former edition took the cited A-number literally, a(n) = n * U_{n-1}((n+2)/2).
That is false at n = 2: a(2) = 6, while 2 * U_1(2) = 8. The entry's own generating function
gives a(n) = n * U_{n-1}((n+1)/2), the same claim with the argument of U shifted by one. This
is the form named by the project's review of the former edition, and this edition states it:
`companion j` is U_j((j+2)/2) instead of U_j((j+3)/2). Nothing else changes.
Check: 1 = 1 * U_0, 6 = 2 * U_1(3/2) = 2 * 3, 45 = 3 * U_2(2) = 3 * 15,
460 = 4 * U_3(5/2) = 4 * 115.
-/

namespace OMA.S_oeis_a384162_c2

def words (q : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range q).flatMap fun c => (words q k).map (c :: ·)

def markings (w : List ℕ) : ℕ := ((w.splitBy (· == ·)).map List.length).prod

def markedWords (n : ℕ) : ℕ := ((words n n).map markings).sum

/-- `U_j(t/2)` obtained from the Chebyshev recurrence. -/
def scaledU (t : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => t
  | j + 2 => t * scaledU t (j + 1) - scaledU t j

/-- `U_j((j+2)/2)`: the scaled argument is `t = j + 2`. -/
def companion (j : ℕ) : ℤ := scaledU ((j : ℤ) + 2) j

theorem main : ∀ n : ℕ, 1 ≤ n → (markedWords n : ℤ) = (n : ℤ) * companion (n - 1) := by
  sorry

end OMA.S_oeis_a384162_c2
