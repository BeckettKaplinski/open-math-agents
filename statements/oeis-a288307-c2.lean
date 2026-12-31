-- corrects: oeis-a288307
import Mathlib

/-!
# OEIS A288307

Clark Kimberling 的 A288307 按从 1 开始的编号列出 A288306 中所有 0 的位置。
从 00 出发，每轮自左向右把不重叠的 00 换成 0010，把 1 换成 110，单独的 0 保留。
每个正整数对应的位置都须在迭代中稳定。前两个位置是 1 和 2，故在这两项
表达式等于上界 1。按评审意见，严格不等式从第 3 项开始。

https://oeis.org/A288306 和 https://oeis.org/A288307 （CC BY-SA 4.0）
https://github.com/lefttosolve2/open-math-agents/issues/122261
-/

namespace OMA.S_oeis_a288307_c2

open Filter

def step : List Bool → List Bool
  | false :: false :: xs => false :: false :: true :: false :: step xs
  | true :: xs => true :: true :: false :: step xs
  | b :: xs => b :: step xs
  | [] => []

def word : ℕ → List Bool
  | 0 => [false, false]
  | t + 1 => step (word t)

def places (b : Bool) : ℕ → List Bool → List ℕ
  | _, [] => []
  | p, c :: cs =>
    if c = b then p :: places b (p + 1) cs else places b (p + 1) cs

def isPosition (n p : ℕ) : Prop :=
  ∀ᶠ t : ℕ in atTop, (places false 1 (word t))[n - 1]? = some p

theorem main : ∃ a : ℕ → ℕ,
    (∀ n, 1 ≤ n → isPosition n (a n)) ∧
    (∀ n : ℕ, 3 ≤ n → -1 < 2 - (a n : ℝ) / n ∧
      2 - (a n : ℝ) / n < 1) := by
  sorry

end OMA.S_oeis_a288307_c2
