-- corrects: mo-485367
import Mathlib

/-!
# 辅助图方法对 Hadwiger 猜想的局限

原题 https://mathoverflow.net/questions/485367 询问这一构造的文献先例，
以及能否利用辅助图的团数下界来证明 Hadwiger 猜想。

Forcey 和 Ronco 在 Algebraic structures on graph associahedra
(https://arxiv.org/abs/1910.00670，定义 1.1.1、1.2.1) 中研究了 tubes 及其
linked 关系。第一部分证明原题的图恰以 tubes 为顶点，以 linked 关系为邻接。
这里沿用包含 universal tube 的约定，不要求原图连通。

第二部分量化 David Wood 在 https://mathoverflow.net/a/485553 中提出的规模问题。
第三部分用 OpenAI 的 A counterexample to Hadwiger's conjecture (2026)
说明原题需要的团数下界对任意大的图均可能失效。这些反例的独立数至多为二，
其辅助图的顶点数至少随原图阶数指数增长。
-/

namespace OMA.S_mo_485367_c2

/-- 所有非空且诱导连通子图的顶点集。 -/
abbrev BranchSet {V : Type} (G : SimpleGraph V) :=
  {s : Set V // s.Nonempty ∧ (G.induce s).Connected}

/-- 两个连通集互不相交且有一条原图的边横跨其间时相邻。 -/
def hadwigerGraph {V : Type} (G : SimpleGraph V) : SimpleGraph (BranchSet G) where
  Adj s t := Disjoint s.1 t.1 ∧ ∃ x ∈ s.1, ∃ y ∈ t.1, G.Adj x y
  symm := by
    constructor
    rintro s t ⟨h, x, hx, y, hy, hxy⟩
    exact ⟨h.symm, y, hy, x, hx, hxy.symm⟩
  loopless := by
    constructor
    intro s h
    obtain ⟨x, hx⟩ := s.2.1
    exact (Set.disjoint_left.mp h.1 hx hx).elim

/-- 两个 tubes 相容，当且仅当其中一个包含另一个，或二者之并不连通。 -/
def TubeCompatible {V : Type} (G : SimpleGraph V) (s t : BranchSet G) : Prop :=
  s.val ⊆ t.val ∨ t.val ⊆ s.val ∨ ¬ (G.induce (s.val ∪ t.val)).Connected

theorem main :
    (∀ {V : Type} [Finite V] (G : SimpleGraph V) (s t : BranchSet G),
      (hadwigerGraph G).Adj s t ↔ Disjoint s.val t.val ∧ ¬ TubeCompatible G s t) ∧
    (∀ {V : Type} [Finite V] [Nonempty V] (G : SimpleGraph V),
      2 ^ (G.chromaticNumber.toNat - 1) ≤ Nat.card (BranchSet G)) ∧
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      G.indepNum ≤ 2 ∧ (↑(hadwigerGraph G).cliqueNum : ℕ∞) < G.chromaticNumber ∧
      2 ^ (n / 2 - 1) ≤ Nat.card (BranchSet G)) := by sorry

end OMA.S_mo_485367_c2
