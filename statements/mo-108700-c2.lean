-- corrects: mo-108700
import Mathlib

namespace OMA.S_mo_108700_c2

/-!
二进制浮点数有 p 位小数和一位隐含首位，指数无界。
只接受唯一最近值，因而成功的计算与平局处理方式无关。
采用逐列右看 Cholesky，乘法和减法分别舍入。none 是最后一个指标。
-/

def Binary (p : ℕ) (x : ℝ) : Prop :=
  x = 0 ∨ ∃ (e : ℤ) (m : ℕ), m < 2^p ∧
    |x| = (1 + (m : ℝ) / 2^p) * (2 : ℝ)^e

def Round (p : ℕ) (x y : ℝ) : Prop :=
  Binary p y ∧ ∀ z : ℝ, Binary p z → z ≠ y → |x-y| < |x-z|

abbrev Idx (n : ℕ) := Option (Fin n)
abbrev Mat (n : ℕ) := Matrix (Idx n) (Idx n) ℝ

def tailIdx {n : ℕ} : Idx n → Idx (n+1) := Option.map Fin.succ

def Pass (p : ℕ) : (n : ℕ) → Mat n → Prop
  | 0, A => 0 < A none none ∧ ∃ d, Round p (Real.sqrt (A none none)) d ∧ 0 < d
  | n+1, A =>
    let h : Idx (n+1) := some 0
    0 < A h h ∧ ∃ (d : ℝ) (v : Idx n → ℝ) (B : Mat n),
      Round p (Real.sqrt (A h h)) d ∧ 0 < d ∧
      (∀ i, Round p (A (tailIdx i) h / d) (v i)) ∧
      (∀ i j, ∃ t, Round p (v i * v j) t ∧
        Round p (A (tailIdx i) (tailIdx j) - t) (B i j)) ∧
      Pass p n B

/-! 对任意精度构造可精确输入的对称矩阵。单位对角使对角归一化不改变矩阵。 -/
theorem main :
    ∀ p k : ℕ, 0 < p → p + 2 < k + k →
      ∃ (A : Mat (4 * 2^(k+k))),
        A.IsSymm ∧ (∀ i, A i i = 1) ∧ (∀ i j, Binary p (A i j)) ∧
        Pass p _ A ∧
        (∃ x, x ≠ 0 ∧ A.mulVec x = (-1 : ℝ) • x) ∧
        (∃ y, y ≠ 0 ∧ A.mulVec y = (3 : ℝ) • y) := by sorry

end OMA.S_mo_108700_c2
