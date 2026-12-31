-- corrects: oeis-a072834
import Mathlib

/-!
# OEIS A072834 — F₈(q²) 中出现的指数

原题 https://oeis.org/A072834 的系数序列见 https://oeis.org/A023919 。
这里直接取 Ramanujan 圆周求和恒等式中 Laurent 变量的常数项来写出 theta 级数。
参见 S. Ahlgren, Proc. Amer. Math. Soc. 128 (2000), 1333–1338, 式 (1.1) 和 (1.2)，
https://doi.org/10.1090/S0002-9939-99-05181-3 。

在 (1.2) 中令 n = 8，a = qz，b = q/z。左侧展开后，八个整数指标 yᵢ 同余模 8，
每项为 q^(∑ yᵢ² / 8) z^(∑ yᵢ / 8)。右侧为 f(qz,q/z) F₈(q²)，其中 f 的 z 常数项为 1。
因此 [q^m] F₈(q²) 正是下述集合的基数，每个有序八元组计一次。
-/

namespace OMA.S_oeis_a072834_c2

/-- 圆周求和中贡献 q^m z^0 的整数指标。 -/
def shell (m : ℕ) : Set (Fin 8 → ℤ) :=
  {y | (∑ i, y i) = 0 ∧ (∀ i, y i % 8 = y 0 % 8) ∧ (∑ i, y i ^ 2) = 8 * (m : ℤ)}

/-- 逐项计数得到的形式幂级数 F₈(q²)。 -/
noncomputable def F8q2 : PowerSeries ℕ :=
  PowerSeries.mk fun m => (shell m).ncard

/-- 将非零系数的次数从小到大排列，从下标 0 开始。 -/
noncomputable def a : ℕ → ℕ :=
  Nat.nth (fun m => PowerSeries.coeff m F8q2 ≠ 0)

def pa (k : ℕ) : ℕ := if k = 0 then 0 else if k = 2 then 4 else 3

theorem main :
    StrictMono a ∧
    (∀ m, PowerSeries.coeff m F8q2 ≠ 0 ↔ ∃ n, a n = m) ∧
    (∀ n, a n = 4 * n + pa (n % 4)) ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds 4) ∧
    (∀ n : ℕ, 0 < n → (4 : ℝ) ≤ (a n : ℝ) / n) ∧
    (∀ n, a (n + 4) = a n + 16) := by sorry

end OMA.S_oeis_a072834_c2
