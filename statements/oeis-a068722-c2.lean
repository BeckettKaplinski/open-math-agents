-- corrects: oeis-a068722
import Mathlib

/-!
# Zumkeller 猜想的奇数平方版本
依据 https://oeis.org/A068722 的流量定义和 https://oeis.org/A255437 的猜想。
后一条记录补全了前一条记录漏掉的平方。下标从 1 开始，要求首次出现。
-/

namespace OMA.S_oeis_a068722_c2

/-- 按行排列的十二个内壁速度。前六个向右，后六个向下，外壁速度为零。 -/
structure Walls where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ
  j : ℤ
  k : ℤ
  l : ℤ

def bounded (n : ℕ) (x : ℤ) : Prop := -(n : ℤ) ≤ x ∧ x ≤ n

def IsFlow (n : ℕ) (w : Walls) : Prop :=
  bounded n w.a ∧ bounded n w.b ∧ bounded n w.c ∧ bounded n w.d ∧
  bounded n w.e ∧ bounded n w.f ∧ bounded n w.g ∧ bounded n w.h ∧
  bounded n w.i ∧ bounded n w.j ∧ bounded n w.k ∧ bounded n w.l ∧
  0 = w.a + w.g ∧ w.a = w.b + w.h ∧ w.b = w.i ∧
  w.g = w.c + w.j ∧ w.c + w.h = w.d + w.k ∧ w.d + w.i = w.l ∧
  w.j = w.e ∧ w.e + w.k = w.f ∧ w.f + w.l = 0

noncomputable def a (n : ℕ) : ℕ := Nat.card {w : Walls // IsFlow n w}

/-- 处理完前 k 个平方及各自之后、下一个平方之前的非平方数时的总长度。 -/
def prefixLen : ℕ → ℕ
  | 0 => 0
  | k + 1 => prefixLen k + 3 * (k + 1)

/-- A255437 的图。第 k 组把 k² 替换为前 k 个奇数，然后原样列出
k²+1 至 k²+2k。A255437 m v 表示第 m 项为 v。 -/
def A255437 (m v : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∃ j : ℕ, 1 ≤ j ∧
    ((j ≤ k ∧ m = prefixLen (k - 1) + j ∧ v = 2 * j - 1) ∨
     (j ≤ 2 * k ∧ m = prefixLen (k - 1) + k + j ∧ v = k ^ 2 + j))

theorem main : ∀ n : ℕ, A255437 (a n) ((2 * n + 1) ^ 2) ∧
    ∀ m : ℕ, 1 ≤ m → m < a n → ¬ A255437 m ((2 * n + 1) ^ 2) := by sorry

end OMA.S_oeis_a068722_c2
