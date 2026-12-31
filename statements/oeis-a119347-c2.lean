-- corrects: oeis-a119347
import Mathlib

/-!
# OEIS A119347 的记录位置
原题 https://oeis.org/A119347 （Sudharsan Rajendiran）
保留父版的定义，同时证明 Jaycob Coleman 在 A002093 提出的猜想 (a)
以及 Amiram Eldar 据此给出的记录位置刻画。空集的和不计入 a。
-/

namespace OMA.S_oeis_a119347_c2

/-- A119347(n): the number of distinct sums of nonempty sets of distinct divisors of `n`. -/
def a (n : ℕ) : ℕ :=
  ((n.divisors.powerset.filter (fun s => s.Nonempty)).image (fun s => ∑ d ∈ s, d)).card

/-- The sum of divisors `sigma(k)`. -/
def sigma (k : ℕ) : ℕ := ∑ d ∈ k.divisors, d

/-- Highly abundant numbers (A002093). -/
def HighlyAbundant (k : ℕ) : Prop := 1 ≤ k ∧ ∀ m : ℕ, 1 ≤ m → m < k → sigma m < sigma k

/-- Practical numbers (A005153). -/
def Practical (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ j : ℕ, j ≤ sigma m → ∃ s ⊆ m.divisors, ∑ d ∈ s, d = j

/-- `n` is the index of a record of A119347. -/
def IsRecord (n : ℕ) : Prop := 1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → m < n → a m < a n

theorem main :
    (∀ k : ℕ, HighlyAbundant k → k ≠ 3 → k ≠ 10 → Practical k) ∧
    (∀ n : ℕ, IsRecord n ↔ (HighlyAbundant n ∧ n ≠ 3 ∧ n ≠ 10)) := by
  sorry

end OMA.S_oeis_a119347_c2
