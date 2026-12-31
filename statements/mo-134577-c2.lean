-- corrects: mo-134577
import Mathlib

/-!
# 整数分拆中与偶数部件个数同分布的统计量

原题 https://mathoverflow.net/questions/134577

对任意自然数 n 和任意取值 k，要求原题列出的三种统计量与偶数部件个数
有相同的频数，并要求存在实现这种对应的分拆双射。另给出一种统计量，
即 Young 图中高度为偶数的非空列数，并要求证明它确实不同于已有各项。
例如分拆 (3, 2) 的列高为 (2, 2, 1)，新统计量为 2，偶数部件个数为 1，
原题的 (1)、(2)、(3) 均为 0。
-/

namespace OMA.S_mo_134577_c2

/-- 偶数部件的个数，按重数计。 -/
def evenParts {n : ℕ} (p : Nat.Partition n) : ℕ :=
  p.parts.countP Even

/-- (1) 至少出现两次的最大部件，无重复时取 0。 -/
def largestRepeated {n : ℕ} (p : Nat.Partition n) : ℕ :=
  (p.parts.toFinset.filter fun i => 2 ≤ p.parts.count i).sup id

/-- 对每个不同的值，计算能配出的不相交同值对数，再求和。 -/
def pairCount (s : Multiset ℕ) : ℕ :=
  ∑ i ∈ s.toFinset, s.count i / 2

/-- (2) 各部件重数除以 2 下取整之和。 -/
def halfMult {n : ℕ} (p : Nat.Partition n) : ℕ :=
  pairCount p.parts

/-- 列号从 0 起，第 j 列的高度为长度大于 j 的行数。 -/
def height (s : Multiset ℕ) (j : ℕ) : ℕ :=
  s.countP (j < ·)

/-- 非空列的高度多重集。总格数是列数的上界。 -/
def columns (s : Multiset ℕ) : Multiset ℕ :=
  ((Multiset.range s.sum).map (height s)).filter (· ≠ 0)

/-- (3) 腿长为零且臂长为奇数的格子数。每个非空列 j 恰有一个腿长为零
的格子，即底格。其臂长为右侧仍含有该行格子（高度至少与 j 相同）的列数。 -/
def oddArmZeroLeg {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ((Finset.range n).filter fun j => height p.parts j ≠ 0 ∧
    Odd ((Finset.range n).filter fun k =>
      j < k ∧ height p.parts j ≤ height p.parts k).card).card

/-- 原题之外的统计量，计数高度为偶数的非空列。 -/
def evenColumns {n : ℕ} (p : Nat.Partition n) : ℕ :=
  (columns p.parts).countP Even

/-- 同一个双射同时对应所有取值，并明确给出各取值的频数等式。 -/
def MatchesEvenParts {n : ℕ} (stat : Nat.Partition n → ℕ) : Prop :=
  (∃ f : Equiv.Perm (Nat.Partition n), ∀ p, evenParts p = stat (f p)) ∧
  ∀ k : ℕ, (Finset.univ.filter fun p : Nat.Partition n => evenParts p = k).card =
    (Finset.univ.filter fun p : Nat.Partition n => stat p = k).card

theorem main :
    (∀ n : ℕ,
      MatchesEvenParts (n := n) largestRepeated ∧
      MatchesEvenParts (n := n) halfMult ∧
      MatchesEvenParts (n := n) oddArmZeroLeg ∧
      MatchesEvenParts (n := n) evenColumns) ∧
    (∃ n : ℕ, ∃ p : Nat.Partition n,
      evenColumns p ≠ evenParts p ∧ evenColumns p ≠ largestRepeated p ∧
      evenColumns p ≠ halfMult p ∧ evenColumns p ≠ oddArmZeroLeg p) := by sorry

end OMA.S_mo_134577_c2
