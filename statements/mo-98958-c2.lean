-- corrects: mo-98958
import Mathlib

/-!
# 循环群中使 Cayley 有向图邻接矩阵奇异的所有连接集

原题 https://mathoverflow.net/questions/98958

给出一种用子群陪集构造所有坏集的办法。选取真子群 K（允许零子群），
在商群中取非平凡子群的陪集指标函数的有限有理线性组合。只保留各点取值
均为 0 到 |K| 之间整数的组合，再在每个 K 陪集中任取相应个数的不同元素。
所得非空集合恰为所有坏集。每个陪集都是单点和子群的无歧义和，组合允许
相减，商群本身也可作为非平凡子群。这个判据不要求连接集对称或生成全群。
-/

namespace OMA.S_mo_98958_c2

open Classical in
/-- 将 S 投到商群时，逐点记录原像中落在 S 内的元素个数。 -/
noncomputable def fiberCounts {n : ℕ} {Q : Type} [AddCommGroup Q]
    (π : ZMod n →+ Q) (S : Finset (ZMod n)) (q : Q) : ℚ :=
  ∑ s ∈ S, if π s = q then 1 else 0

open Classical in
/-- 非平凡子群的所有陪集的指标函数所张成的有理向量空间。 -/
noncomputable def cosetSpan (Q : Type) [AddCommGroup Q] : Submodule ℚ (Q → ℚ) :=
  Submodule.span ℚ {f | ∃ (H : AddSubgroup Q), H ≠ ⊥ ∧
    ∃ a : Q, f = fun x => if x - a ∈ H then (1 : ℚ) else 0}

theorem main : ∀ (n : ℕ) [NeZero n] (S : Finset (ZMod n)), S.Nonempty →
    ((Matrix.of fun g h : ZMod n => if h - g ∈ S then (1 : ℂ) else 0).det = 0 ↔
      ∃ K : AddSubgroup (ZMod n), K < ⊤ ∧
        fiberCounts (QuotientAddGroup.mk' K) S ∈ cosetSpan (ZMod n ⧸ K)) := by
  sorry

end OMA.S_mo_98958_c2
