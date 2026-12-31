-- corrects: oeis-a117098
import Mathlib

/-!
OEIS A117098 中 Bouayoun 的逐点极限猜想。保留原序列中的 1，
但只在 n ≥ 2 上比较合数与素数。关于集合嵌套的旁注不成立，
例如 18 属于 A(2) 却不属于 A(3)，因此不列入极限猜想。
-/

namespace OMA.S_oeis_a117098_c2

noncomputable def nextPrime (n : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes n)

def A (p : ℕ) : Set ℕ := {n | 0 < n ∧ nextPrime (p * n) < nextPrime p * nextPrime n}

def B (p : ℕ) : Set ℕ := {n | 0 < n ∧ nextPrime p * nextPrime n < nextPrime (p * n)}

def composite (n : ℕ) : Prop := 1 < n ∧ ¬n.Prime

def Pointwise (s : ℕ → Set ℕ) (target : ℕ → Prop) : Prop :=
  ∀ n, 1 < n → ∃ K, ∀ p, K ≤ p → p.Prime → (n ∈ s p ↔ target n)

theorem main : Pointwise A composite ∧ Pointwise B Nat.Prime := by sorry

end OMA.S_oeis_a117098_c2
