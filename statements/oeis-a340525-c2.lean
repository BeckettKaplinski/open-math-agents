-- corrects: oeis-a340525
import Mathlib

/-!
# A340525 的逐项分拆解释与行和
来源 https://oeis.org/A340525 ，Omar E. Pol 的行和猜想。

原版行和已可由 A339258 的卷积求和得到。这里额外要求逐项解释。
在分拆中标记大小为 d 的第 r 个部件，删去 r 个 d 后再去掉所有 1。
剩余重量为 k-1 的标记恰有 T(n,k) 个。特别地，d = 1 时只删去
尚余的 1，不能把已删去的 r 个 1 重复计算。
-/

namespace OMA.S_oeis_a340525_c2

open Finset

def A006218 (m : ℕ) : ℕ := ∑ i ∈ Icc 1 m, (Nat.divisors i).card

def A002865 (j : ℕ) : ℕ :=
  ((univ : Finset (Nat.Partition j)).filter (fun p => 1 ∉ p.parts)).card

def A006128 (n : ℕ) : ℕ := ∑ p : Nat.Partition n, p.parts.card

def T (n k : ℕ) : ℕ := A006218 (n - k + 1) * A002865 (k - 1)

abbrev Mark (n : ℕ) := Σ _ : Nat.Partition n, Σ _ : ℕ, ℕ

def marks (n : ℕ) : Finset (Mark n) :=
  univ.sigma fun p => p.parts.toFinset.sigma fun d =>
    Icc 1 (p.parts.count d)

def column {n : ℕ} (x : Mark n) : ℕ :=
  ((x.1.parts - Multiset.replicate x.2.2 x.2.1).filter (· ≠ 1)).sum + 1

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∀ k ∈ Icc 1 n, T n k = ((marks n).filter fun x => column x = k).card) ∧
    ∑ k ∈ Icc 1 n, T n k = A006128 n := by sorry

end OMA.S_oeis_a340525_c2
