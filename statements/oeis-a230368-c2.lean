-- corrects: oeis-a230368
import Mathlib

/-!
# A230368 所指的 A082630 猜想

https://oeis.org/A230368 的末条评论把 A082630 列为猜测中的另一个例子。
Peter Bala 在 https://oeis.org/A082630 的 2014 年 1 月 10 日评论中
指定了代数整数 2 + √3。这里使用其整数环 ℤ[√3]。

从 [1, 1] 出发，每轮同时在所有满足 7y ≤ 11x 的相邻项 x, y 之间插入 x+y。
猜想为每个正下标 n 处的项最终稳定到 Silverman 序列的第 n 项。
同时明确断言最大值确实取得，并给出强整除恒等式。
-/

namespace OMA.S_oeis_a230368_c2

def insertSums : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: xs =>
    if 7 * y ≤ 11 * x then x :: (x + y) :: insertSums (y :: xs)
    else x :: insertSums (y :: xs)

def stage : ℕ → List ℕ
  | 0 => [1, 1]
  | t + 1 => insertSums (stage t)

def alpha : Zsqrtd 3 := ⟨2, 1⟩

noncomputable def silverman (n : ℕ) : ℕ :=
  sSup {d : ℕ | (d : Zsqrtd 3) ∣ alpha ^ n - 1}

theorem main :
    (∀ n : ℕ, 0 < n →
      IsGreatest {d : ℕ | (d : Zsqrtd 3) ∣ alpha ^ n - 1} (silverman n) ∧
      ∀ᶠ t in Filter.atTop, (stage t)[n - 1]? = some (silverman n)) ∧
    (∀ m n : ℕ, 0 < m → 0 < n →
      Nat.gcd (silverman m) (silverman n) = silverman (Nat.gcd m n)) := by sorry

end OMA.S_oeis_a230368_c2
