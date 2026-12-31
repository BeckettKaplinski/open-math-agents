-- corrects: oeis-a073610
import Mathlib

/-!
# OEIS A073610

来源 https://oeis.org/A073610

保留奇数项公式，并补全原文对 Goldbach 猜想和孪生素数猜想的两条等价改写。
孪生素数的标准表述要求较小的素数无上界，序列表述中的素数则是较大的那个。
当 k = 0 时，自然数减法得到 0，与整数 −1 一样不满足素性条件。
-/

namespace OMA.S_oeis_a073610_c2

/-- 统计满足 n − p 也是素数的素数 p。 -/
def a (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card

theorem main :
    (∀ k : ℕ, a (2 * k + 1) = if Nat.Prime (2 * k - 1) then 2 else 0) ∧
    ((∀ m : ℕ, 4 ≤ m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m) ↔
      ∀ n : ℕ, 2 ≤ n → a (2 * n) > 0) ∧
    ((∀ n : ℕ, ∃ p : ℕ, n < p ∧ p.Prime ∧ (p + 2).Prime) ↔
      ∀ n : ℕ, ∃ p : ℕ, n < p ∧ p.Prime ∧ a p > 0) := by
  sorry

end OMA.S_oeis_a073610_c2
