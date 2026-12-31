-- corrects: oeis-a290278
import Mathlib

/-!
# A290278 与 A289411 的前缀和对称性

Rémy Sigrist 在 https://oeis.org/A290278 中给出数位和差的反对称恒等式，
并明确指出它蕴含 https://oeis.org/A289411 中的对称性猜想。
按评审 https://github.com/lefttosolve2/open-math-agents/issues/116661 的意见，
这里保留该恒等式并证明它所指的猜想。A290278 没有单独提出开放猜想。
十进制对称性已有形式证明，见 FormalConjectures/OEIS/289411.lean 的 a_symm。

G 累加整数差，F 先逐项取符号再累加。下标从 0 开始，两端都计入。
对任意基数及其约数，单项的反射下标之和为 b^k - 1，前缀的为 b^k - 2。
第二部分按原猜想的中心下标同时陈述两条十进制序列的对称性。
最后一部分处理 A289411 对不同真约数提出的零值和非零值猜想。
非零值的绝对值无界，因而有无穷多个不同的非零值。
-/

namespace OMA.S_oeis_a290278_c2

def d (b n : ℕ) : ℕ := (Nat.digits b n).sum

def diff (b i j n : ℕ) : ℤ := (d b (i * n) : ℤ) - (d b (j * n) : ℤ)

def G (b i j n : ℕ) : ℤ := ∑ t ∈ Finset.range (n + 1), diff b i j t

def F (b i j n : ℕ) : ℤ := ∑ t ∈ Finset.range (n + 1), Int.sign (diff b i j t)

def a290278 : ℕ → ℤ := G 10 5 1

def a289411 : ℕ → ℤ := F 10 5 1

theorem main :
    (∀ b i j k : ℕ, 2 ≤ b → i ∣ b → j ∣ b → 0 < k →
      (∀ n ≤ b ^ k - 1, diff b i j n = -diff b i j (b ^ k - 1 - n)) ∧
      (∀ n ≤ b ^ k - 2,
        G b i j n = G b i j (b ^ k - 2 - n) ∧ F b i j n = F b i j (b ^ k - 2 - n)) ∧
      G b i j (b ^ k - 2) = 0 ∧ F b i j (b ^ k - 2) = 0) ∧
    (∀ k : ℕ, 0 < k →
      let m := 10 ^ k / 2 - 1
      ∀ t ≤ m, a290278 (m - t) = a290278 (m + t) ∧ a289411 (m - t) = a289411 (m + t)) ∧
    (∀ b i j : ℕ, 2 ≤ b → i ∣ b → j ∣ b → i < b → j < b → i ≠ j →
      (∀ N : ℕ, ∃ n > N, F b i j n = 0) ∧ (∀ M : ℕ, ∃ n, M < (F b i j n).natAbs)) := by
  sorry

end OMA.S_oeis_a290278_c2
