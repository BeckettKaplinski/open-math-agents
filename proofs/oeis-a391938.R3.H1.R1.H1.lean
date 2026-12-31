import OMAReductions.R_oeis_a391938_R3_H1_R1
import Mathlib

-- Credit: @jmillertasirio

/-
A391938: use the product rule from the reduction to recover
the fixed point equation. AM–GM then bounds the primorial
logarithm by k²/4, so large logarithms need no factorization.
-/
namespace TwoLargePrimes

open OMA.S_oeis_a391938 OMA.R_oeis_a391938_R3

private def check : ℕ → Bool
  | 0 => true
  | i+1 =>
    let k := 2*i+1
    decide (k = 5 ∨ primorialLog k > 22500 ∨ arithDeriv (primorialLog k) ≠ k) && check i

private theorem spec {n : ℕ} (h : check n = true) (i : ℕ) (hi : i < n) :
    let k := 2*i+1
    k = 5 ∨ primorialLog k > 22500 ∨ arithDeriv (primorialLog k) ≠ k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check] at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases eq_or_ne i n with rfl | ne
    · exact h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem certified : check 150 = true := by decide +kernel

private theorem budget {a b : ℕ} (h : a + b ≤ 300) : a*b ≤ 22500 := by
  zify at h ⊢
  nlinarith [sq_nonneg ((a:ℤ) - b)]

theorem exclude {k b q r : ℕ} (hi : k ≤ 300) (odd : ¬ 2 ∣ k)
    (hp : q.Prime) (hr : r.Prime) (lt : q < r) (above : ∀ p ∈ k.primeFactors, p < q)
    (form : primorialLog k = b*(q*r)) : k ≠ b*(q+r) + q*r*arithDeriv b := by
  intro eq
  have nq := hp.two_le
  have nr := hr.two_le
  have nb : b ≠ 0 := by rintro rfl; simp [arithDeriv] at eq; omega
  have lim : b*q + r ≤ 300 := by
    have : r ≤ b*r := Nat.le_mul_of_pos_left r (by omega)
    rw [mul_add] at eq
    omega
  have bound : primorialLog k ≤ 22500 := by rw [form, ← mul_assoc]; exact budget lim
  have fixed : arithDeriv (primorialLog k) = k := by
    rw [form, arithDeriv_mul nb (by positivity), arithDeriv_mul hp.ne_zero hr.ne_zero,
      prime_one hp, prime_one hr]
    exact Eq.trans (by ring) eq.symm
  have h := spec certified (k/2) (by omega)
  dsimp only at h
  rw [show 2*(k/2)+1 = k by omega] at h
  rcases h with h|h|h
  · rw [h] at form above
    have := above 5 (by decide +kernel)
    rw [show primorialLog 5 = 6 by decide +kernel] at form
    have l : 1*(6*7) ≤ b*(q*r) := by gcongr <;> omega
    omega
  · omega
  · exact h fixed

end TwoLargePrimes

theorem OMA.solution : OMA.R_oeis_a391938_R3_H1_R1.H1 := by
  intro k b q r hi _ odd _ _ hp hr lt above form
  exact TwoLargePrimes.exclude hi odd hp hr lt above form
