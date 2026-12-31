-- corrects: mo-397133
import Mathlib

/-!
对复反对称矩阵的酉相似类，选取仍为反对称的标准代表 N = X + iY。
X、Y 都是实反对称矩阵。X 按顺序分解为 [0,t; -t,0] 块，t 非负递减，
奇数阶时末尾补零。在 X 的核上，Y 的压缩也具有这种块形。
不要求 Y 的其他非对角块消失。相似变换始终是 U A U*。

第一部分断言 X 由酉相似类唯一确定。第二部分用虚部的主块参数、
再用虚部严格上三角的行序消除剩余自由度，得到唯一的完整矩阵。
-/

namespace OMA.S_mo_397133_c2

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

def orbit (A : Mat n) : Set (Mat n) :=
  (fun U : Mat n => U * A * star U) '' (Matrix.unitaryGroup (Fin n) ℂ : Set (Mat n))

def lo (k : Fin (n / 2)) : Fin n := ⟨2 * k.val, by omega⟩

def hi (k : Fin (n / 2)) : Fin n := ⟨2 * k.val + 1, by omega⟩

def pivot (N : Mat n) (k : Fin (n / 2)) : ℂ := N (lo k) (hi k)

def RealBlocks (N : Mat n) : Prop :=
  N.transpose = -N ∧
  (∀ k, 0 ≤ (pivot N k).re) ∧ Antitone (fun k => (pivot N k).re) ∧
  ∀ k j, hi k < j → (N (lo k) j).re = 0 ∧ (N (hi k) j).re = 0

def KernelBlocks (N : Mat n) : Prop :=
  ∀ k, (pivot N k).re = 0 →
    0 ≤ (pivot N k).im ∧
    (∀ l, k < l → (pivot N l).im ≤ (pivot N k).im) ∧
    ∀ j, hi k < j → (N (lo k) j).im = 0 ∧ (N (hi k) j).im = 0

def FixedReal (N : Mat n) : Set (Mat n) :=
  {M ∈ orbit N | M.transpose = -M ∧ ∀ i j, (M i j).re = (N i j).re}

def Maximizes {ι : Type} [LinearOrder ι] (f : ι → Mat n → ℝ)
    (s : Set (Mat n)) (N : Mat n) : Prop :=
  ∀ k M, M ∈ s → (∀ l, l < k → f l M = f l N) → f k M ≤ f k N

abbrev Upper (n : ℕ) := {p : Fin n ×ₗ Fin n // (ofLex p).1 < (ofLex p).2}

def upperIm (p : Upper n) (N : Mat n) : ℝ :=
  (N (ofLex p.val).1 (ofLex p.val).2).im

def Canonical (N : Mat n) : Prop :=
  RealBlocks N ∧ KernelBlocks N ∧
  Maximizes (fun k M => (pivot M k).im) (FixedReal N) N ∧
  Maximizes upperIm {M ∈ FixedReal N | ∀ k, (pivot M k).im = (pivot N k).im} N

theorem main : ∀ n : ℕ,
    (∀ M N : Mat n, RealBlocks M → RealBlocks N → M ∈ orbit N →
      ∀ i j, (M i j).re = (N i j).re) ∧
    (∀ A : Mat n, (∃ S : Mat n, S.transpose = -S ∧ A ∈ orbit S) ↔
      ∃! N : Mat n, N ∈ orbit A ∧ Canonical N) := by sorry

end OMA.S_mo_397133_c2
