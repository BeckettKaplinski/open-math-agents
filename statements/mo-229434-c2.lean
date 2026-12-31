-- corrects: mo-229434
import Mathlib

/-!
原题见 https://mathoverflow.net/questions/229434/spectral-radius-of-perturbed-bipartite-graphs

二分图中，改动 B 的一个元素就增删一条无向边，转置块随之改变。
若还要求 B 保持对称，则同时改动两个互为转置的元素。非对角情形对应两条不相交的边。
这里同时给出这两种约定下的谱扰动界，以及多分图中单条跨部边的扰动界。
-/

namespace OMA.S_mo_229434_c2

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-- 两个等大顶点部之间以 B 为关联块的邻接矩阵。 -/
def bipAdj (B : Matrix V V ℝ) : Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  Matrix.fromBlocks 0 B Bᵀ 0

/-- 翻转二分图的单条边，对应关联块中的一个元素。 -/
def toggleEntry (B : Matrix V V ℝ) (i j : V) : Matrix V V ℝ :=
  Matrix.of fun a b => if a = i ∧ b = j then 1 - B a b else B a b

/-- 翻转对称位置。对角位置只翻转一次。 -/
def toggleEdge (A : Matrix V V ℝ) (u v : V) : Matrix V V ℝ :=
  Matrix.of fun a b =>
    if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then 1 - A a b else A a b

/-- 实对称矩阵的谱半径。 -/
noncomputable def radius (A : Matrix V V ℝ) : ℝ := (spectralRadius ℝ A).toReal

/-- A 为原图，C 为新图，e 为改动前的边值。两个谱的 Hausdorff 距离至多为 1。
两图的谱半径都是最大特征值，加边时增量、删边时减量均在闭区间 [0,1] 内。 -/
def Perturbation (A C : Matrix V V ℝ) (e : ℝ) : Prop :=
  IsGreatest (spectrum ℝ A) (radius A) ∧
  IsGreatest (spectrum ℝ C) (radius C) ∧
  (∀ μ ∈ spectrum ℝ A, ∃ ν ∈ spectrum ℝ C, |μ - ν| ≤ 1) ∧
  (∀ ν ∈ spectrum ℝ C, ∃ μ ∈ spectrum ℝ A, |ν - μ| ≤ 1) ∧
  (e = 0 → radius C - radius A ∈ Set.Icc (0 : ℝ) 1) ∧
  (e = 1 → radius A - radius C ∈ Set.Icc (0 : ℝ) 1)

theorem main :
    (∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ), B.IsSymm →
      (∀ a b, B a b = 0 ∨ B a b = 1) → ∀ i j : Fin n,
        Perturbation (bipAdj B) (bipAdj (toggleEntry B i j)) (B i j) ∧
        (toggleEdge B i j).IsSymm ∧
        Perturbation (bipAdj B) (bipAdj (toggleEdge B i j)) (B i j)) ∧
    (∀ (W : Type) [Fintype W] [DecidableEq W] (m : ℕ) (part : W → Fin m)
      (A : Matrix W W ℝ), A.IsSymm → (∀ a b, A a b = 0 ∨ A a b = 1) →
      (∀ a b, part a = part b → A a b = 0) → ∀ u v, part u ≠ part v →
        (∀ a b, part a = part b → toggleEdge A u v a b = 0) ∧
        Perturbation A (toggleEdge A u v) (A u v)) := by
  sorry

end OMA.S_mo_229434_c2
