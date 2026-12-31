-- corrects: oeis-a259663
import Mathlib

/-!
# OEIS A259663 的约化 Collatz 序列首次下降表

依据 Bob Selcoe 在 https://oeis.org/A259663 中给出的定义和 2017 年 7 月 15 日的公式。
从奇数 S 出发，按出现顺序保留奇数项，记第 0 项为 S。表中第 k 列表示第 k 步
首次降到前一项以下，第 n 行表示这一步在乘 3 加 1 后恰好除以 2 共 n 次。
排除不动点 1，它属于余数类 1 mod 8 却从不严格下降。

对 n ≥ 4，先取最小的非负偏移 i，使 j = k + i 满足条目中的同余条件。
定理还验证原公式对每个合法的 j 都成立，包括 i = 0 时的起始值。
-/

namespace OMA.S_oeis_a259663_c2

/-- 去掉 3x + 1 的全部因子 2。 -/
def red (x : ℕ) : ℕ := (3 * x + 1) / 2 ^ padicValNat 2 (3 * x + 1)

/-- 从 S 出发做 i 次约化迭代。 -/
def R (S i : ℕ) : ℕ := red^[i] S

/-- 第 k 步首次严格下降，且最后一步的二进赋值为 n。 -/
def InClass (n k S : ℕ) : Prop :=
  1 ≤ k ∧ (∀ i : ℕ, 1 ≤ i → i < k → R S (i - 1) ≤ R S i) ∧ R S k < R S (k - 1) ∧
    padicValNat 2 (3 * R S (k - 1) + 1) = n

/-- 从列 k 向右到最近一个满足 Selcoe 同余条件的列的距离，适用于 n ≥ 4。 -/
def offset (n k : ℕ) : ℕ :=
  let p := 2 ^ (n - 2)
  (2 ^ (n - 3) + p - k % p) % p

/-- 数表从 T(2,1) 开始。前两行按列的奇偶性取值，其余行取最小非负余数。 -/
def T (n k : ℕ) : ℕ :=
  if n = 2 then
    if k % 2 = 1 then 2 ^ k - 1 else 3 * 2 ^ k - 1
  else if n = 3 then
    if k % 2 = 1 then 7 * 2 ^ k - 1 else 5 * 2 ^ k - 1
  else
    (2 ^ k * 3 ^ offset n k - 1) % 2 ^ (n + k)

/-- 每个奇数 S > 1 都有首次下降。全表恰好描述相应的余数类，
且第 n ≥ 4 行从任一符合条件的 j 向左计算均给出同一个表。 -/
theorem main :
    (∀ S : ℕ, Odd S → 1 < S → ∃ n k : ℕ, 2 ≤ n ∧ 1 ≤ k ∧ InClass n k S) ∧
    (∀ n k : ℕ, 2 ≤ n → 1 ≤ k → T n k < 2 ^ (n + k) ∧
      ∀ S : ℕ, Odd S → 1 < S → (InClass n k S ↔ S % 2 ^ (n + k) = T n k)) ∧
    (∀ n j : ℕ, 4 ≤ n → j % 2 ^ (n - 2) = 2 ^ (n - 3) →
      T n j = 2 ^ j - 1 ∧ ∀ i : ℕ, 1 ≤ i → i < j →
        T n (j - i) = (2 ^ (j - i) * 3 ^ i - 1) % 2 ^ (n + (j - i))) := by
  sorry

end OMA.S_oeis_a259663_c2
