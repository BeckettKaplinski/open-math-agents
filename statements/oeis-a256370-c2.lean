-- corrects: oeis-a256370
import Mathlib

/-!
OEIS A256370, Robert Israel 的 2015 年 3 月 29 日评论。
第一部分给出所有项的同余性质。第二部分在 Bunyakovsky 猜想下推出序列无穷。
-/

namespace OMA.S_oeis_a256370_c2

def f (n : ℕ) : ℕ := n ^ 4 + (n + 1) ^ 4 + (n + 2) ^ 4 + (n + 3) ^ 4 + (n + 4) ^ 4

def S : Set ℕ := {n | 0 < n ∧ Nat.Prime (f n)}

/-- 每个正次数、首项系数为正、不可约且没有固定素因子的整系数多项式，
在任意大的自然数处取正素数值。 -/
def Bunyakovsky : Prop :=
  ∀ P : Polynomial ℤ, 0 < P.natDegree → 0 < P.leadingCoeff → Irreducible P →
    (∀ p : ℕ, Nat.Prime p → ∃ n : ℕ, ¬ (p : ℤ) ∣ P.eval (n : ℤ)) →
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∃ q : ℕ, Nat.Prime q ∧ P.eval (n : ℤ) = (q : ℤ)

theorem main : (∀ n : ℕ, n ∈ S → n % 6 = 1) ∧ (Bunyakovsky → S.Infinite) := by
  sorry

end OMA.S_oeis_a256370_c2
