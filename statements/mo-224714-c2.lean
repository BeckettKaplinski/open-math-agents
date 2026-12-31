-- corrects: mo-224714
import Mathlib

namespace OMA.S_mo_224714_c2

/-- 平面嵌入。每条边由一条简单连续弧表示，反向时沿原弧返回。
弧的内部避开所有顶点，且不同无向边的内部互不相交。 -/
def Planar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (p : V ↪ ℝ × ℝ) (arc : ∀ {u v : V}, G.Adj u v → Path (p u) (p v)),
    (∀ {u v : V} (e : G.Adj u v), Function.Injective (arc e) ∧
      arc e.symm = (arc e).symm) ∧
    (∀ {u v : V} (e : G.Adj u v) (t : unitInterval), t ≠ 0 → t ≠ 1 →
      ∀ w : V, arc e t ≠ p w) ∧
    ∀ {u v x y : V} (e : G.Adj u v) (f : G.Adj x y), s(u, v) ≠ s(x, y) →
      Disjoint ((arc e) '' Set.Ioo 0 1) ((arc f) '' Set.Ioo 0 1)

/-!
原题 https://mathoverflow.net/questions/224714

刻画由 C. Yang 与 H. Ren 的 New Formulae for the Decycling Number of Graphs
（2019，定理 9，https://doi.org/10.7151/dmgt.2064）中的计数恒等式推出。
对删去后留下非空森林的顶点集 F，以原图中的度数减一为权重。
总权重超过 |E| − |V| + 1 的部分等于 F 内部的边数加上剩余森林的分支数减一。
因此可用最小权重判定所求划分。权重取整数以涵盖孤立点。
此计数判据对任意有限简单图成立，这里陈述原题的平面二分图情形。
-/

open Classical in
theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Planar G → G.IsBipartite →
    ((∃ S : Finset V, (G.induce ↑(Sᶜ)).IsTree ∧ G.IsIndepSet ↑S) ↔
      IsLeast {w : ℤ | ∃ F : Finset V, Fᶜ.Nonempty ∧ (G.induce ↑(Fᶜ)).IsAcyclic ∧
        w = ∑ v ∈ F, ((G.degree v : ℤ) - 1)}
        ((G.edgeFinset.card : ℤ) - Fintype.card V + 1)) := by
  sorry

end OMA.S_mo_224714_c2
