-- corrects: mo-514920
import Mathlib
namespace OMA.S_mo_514920_c2
open Polynomial
def H {n : ℕ} (b : Fin n → Bool) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = j then (if b i then 1 else 0)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
noncomputable def distinctCount (n : ℕ) : ℕ :=
  (Finset.univ.image fun b : Fin n → Bool => (H b).charpoly).card

/-!
原题 https://mathoverflow.net/questions/514920

以下给出精确有限和及适用于所有等长串的碰撞充要条件，包括互不反转的串。
取 B = 2·3ⁿ + 2。各特征多项式的系数绝对值至多为 3ⁿ，故在 B 处的
一次求值即可区分所有不同多项式。该值是以 B 或 B-1 为部分商的负连分数
的分子，由 frac 从右向左计算。空串对应初始对 (1, 0)。

计数公式只使用整数区间及算术递推。对每个候选分子 x，检查是否存在
较小的非负分母 y，使反向递推 n 步恰好到达 (1, 0)。每步由 x 与
(B-1)y 的比较唯一确定所取数字。此公式不主张计算效率或渐近估计。
-/
def radix (n : ℕ) : ℤ := 2 * 3 ^ n + 2

def digit (B : ℤ) (a : Bool) : ℤ := if a then B - 1 else B

def frac (B : ℤ) : {n : ℕ} → (Fin n → Bool) → ℤ × ℤ
  | 0, _ => (1, 0)
  | k + 1, b =>
    let t := frac B (fun i : Fin k => b i.succ)
    (digit B (b 0) * t.1 - t.2, t.1)

def accepts (B : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 1 ∧ y = 0)
  | k + 1, x, y =>
    let d := if x ≤ (B - 1) * y then B - 1 else B
    accepts B k y (d * y - x)

/-- 有合格分母的每个分子只计一次。 -/
noncomputable def countFormula (n : ℕ) : ℕ :=
  let B := radix n
  ∑ x ∈ Finset.Icc (1 : ℤ) (B ^ n),
    if ∃ y ∈ Finset.Ico (0 : ℤ) x, accepts B n x y = true then 1 else 0

theorem main :
    (∀ n : ℕ, distinctCount n = countFormula n) ∧
    (∀ (n : ℕ) (b c : Fin n → Bool),
      (H b).charpoly = (H c).charpoly ↔
        (frac (radix n) b).1 = (frac (radix n) c).1) := by sorry
end OMA.S_mo_514920_c2
