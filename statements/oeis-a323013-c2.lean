-- corrects: oeis-a323013
import Mathlib

/-!
# OEIS A323013, Fibonacci differences in a greedy additive triangle

We use the greedy test in Michel Lagneau's Maple program at
https://oeis.org/A323013, extended to all rows and all positive Fibonacci
candidates. Rows start at 1. Column k here is column k + 1 in OEIS.
For a candidate x the program tests x and x plus the previous row's
first entry against the union of *all* previous rows, including every
later column. The first row starts with 1. No formula for the first
column is assumed.
-/

namespace OMA.S_oeis_a323013_c2

def Used (T : ℕ → ℕ → ℕ) (n x : ℕ) : Prop :=
  ∃ m k : ℕ, m < n ∧ k < m ∧ T m k = x

def Eligible (T : ℕ → ℕ → ℕ) (n x : ℕ) : Prop :=
  (∃ i : ℕ, 0 < i ∧ Nat.fib i = x) ∧
  ¬ Used T n x ∧ ¬ Used T n (x + T (n - 1) 0)

def Greedy (T : ℕ → ℕ → ℕ) : Prop :=
  T 1 0 = 1 ∧
  (∀ n : ℕ, 2 ≤ n → IsLeast {x | Eligible T n x} (T n 0)) ∧
  (∀ n k : ℕ, k + 1 < n → T n (k + 1) = T n k + T (n - 1) k)

theorem main : (∃ T, Greedy T) ∧
    ∀ T, Greedy T → ∀ n k : ℕ, 1 ≤ k → k ≤ 3 → k ≤ n →
      ∃ i j : ℕ, T n (k - 1) < Nat.fib i ∧
        (∀ i' : ℕ, T n (k - 1) < Nat.fib i' → Nat.fib i ≤ Nat.fib i') ∧
        T n (k - 1) + Nat.fib j = Nat.fib i := by
  sorry

end OMA.S_oeis_a323013_c2
