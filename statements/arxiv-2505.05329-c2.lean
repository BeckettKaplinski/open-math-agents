-- corrects: arxiv-2505.05329
import Mathlib

namespace OMA.S_arxiv_2505_05329_c2

/-- 从零开始，每步任选一个 A 中的元素相加。允许重复，Finset 自动合并相同的和。 -/
def sumset {G : Type} [AddCommMonoid G] [DecidableEq G] (A : Finset G) : ℕ → Finset G
  | 0 => {0}
  | h + 1 => (A ×ˢ sumset A h).image (fun p => p.1 + p.2)

abbrev LatticePoint (k : ℕ) := Fin k → ℤ

/-- 标准单纯形的 k 个顶点。它们的 h 重和恰为坐标总和为 h 的非负整数向量。 -/
def vertices (k : ℕ) : Finset (LatticePoint k) :=
  Finset.univ.image (fun i : Fin k => fun j : Fin k => if j = i then (1 : ℤ) else 0)

/-- 取点集 X 的弦向量 d 和一个非零坐标 i。 -/
def pivots {k : ℕ} (X : Finset (LatticePoint k)) : Finset (LatticePoint k × Fin k) :=
  (((X ×ˢ X).image (fun p => p.1 - p.2)) ×ˢ Finset.univ).filter (fun p => p.1 p.2 ≠ 0)

/-- 沿 d 消去第 i 个坐标，无需除法。 -/
def project {k : ℕ} (d : LatticePoint k) (i : Fin k) (x : LatticePoint k) : LatticePoint k :=
  d i • x - x i • d

/-- 对顶点 V 和点集 X 同时做至多 n 次弦方向投影。每层记录 X 的不同像点数，
若两个顶点重合就删去该分支。整个递推只需有限集合运算和整数运算。 -/
def counts {k : ℕ} : ℕ → Finset (LatticePoint k) → Finset (LatticePoint k) → Finset ℕ
  | 0, V, X => if V.card = k then {X.card} else ∅
  | n + 1, V, X =>
    if V.card = k then
      insert X.card ((pivots X).biUnion fun p =>
        counts n (V.image (project p.1 p.2)) (X.image (project p.1 p.2)))
    else ∅

/-- Nathanson 在 arXiv:2505.05329 提出的全值域问题。对每一对 h,k ≥ 3，
所有 k 元整数集的 h 重和集基数恰为以下有限递推给出的数。
右侧只从标准单纯形及其 h 倍中的格点出发，投影深度至多 k−2。 -/
theorem main : ∀ h k : ℕ, 3 ≤ h → 3 ≤ k →
    {t : ℕ | ∃ A : Finset ℤ, A.card = k ∧ (sumset A h).card = t} =
      (↑(counts (k - 2) (vertices k) (sumset (vertices k) h)) : Set ℕ) := by sorry

end OMA.S_arxiv_2505_05329_c2
