-- corrects: mo-307574
import Mathlib

/-!
MathOverflow 307574 的一种构造性回答。采用 Geelen、Wright、Willcox
《Operator inference for non-intrusive model reduction with quadratic manifolds》
(arXiv:2205.02304, §2) 的 SVD 编码与多项式解码，推广到任意阶 p。
这里无中心化、无正则化，比较的是样本平方误差之和。线性部分全局最优，
多项式部分在固定 SVD 编码下最优。张量系数吸收 Taylor 展开的阶乘因子。

使用样本 Gram 矩阵 K。求解 K² Cᵀ = K 即可，即使 K 奇异也成立。
解码时只需点积和幂的和，无须列出所有有序张量项。
-/

namespace OMA.S_mo_307574_c2

open scoped RealInnerProductSpace
noncomputable section

abbrev Col (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Code (k : ℕ) := Fin k → ℝ
abbrev Term (k p : ℕ) := (d : Fin (p - 1)) × (Fin (d.val + 2) → Fin k)

variable {n k s p : ℕ}

def scatter (A : Fin s → Col n) (v : Col n) : Col n :=
  ∑ j, ⟪A j, v⟫ • A j

/-- U 取 AAᵀ 的前 k 个正交归一特征向量，权重为奇异值的平方。 -/
def Leading (A : Fin s → Col n) (U : Fin k → Col n) : Prop :=
  ∃ (h : k ≤ n) (b : OrthonormalBasis (Fin n) ℝ (Col n)) (w : Fin n → ℝ),
    Antitone w ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, scatter A (b i) = w i • b i) ∧
    U = fun i => b (Fin.castLE h i)

def encode (U : Fin k → Col n) (v : Col n) : Code k := fun i => ⟪U i, v⟫

def linear (U : Fin k → Col n) (x : Code k) : Col n := ∑ i, x i • U i

def loss (A B : Fin s → Col n) : ℝ := ∑ j, ‖A j - B j‖ ^ 2

def feature (t : Term k p) (x : Code k) : ℝ := ∏ i, x (t.2 i)

def decode (U : Fin k → Col n) (W : Term k p → Col n) (x : Code k) : Col n :=
  linear U x + ∑ t, feature t x • W t

def kernel (p : ℕ) (x y : Code k) : ℝ :=
  ∑ d : Fin (p - 1), (∑ i, x i * y i) ^ (d.val + 2)

def weight (p : ℕ) (X : Fin s → Code k) (C : Fin s → Fin s → ℝ)
    (j : Fin s) (x : Code k) : ℝ := ∑ i, C j i * kernel p (X i) x

/-- 每个右端 j 只需求解一个 s 元线性方程组。 -/
def Solve (p : ℕ) (X : Fin s → Code k) (C : Fin s → Fin s → ℝ) : Prop :=
  ∀ j i, ∑ l, kernel p (X i) (X l) *
    ((if l = j then (1 : ℝ) else 0) - weight p X C j (X l)) = 0

def tensor (p : ℕ) (X : Fin s → Code k) (R : Fin s → Col n)
    (C : Fin s → Fin s → ℝ) (t : Term k p) : Col n :=
  ∑ j, (∑ i, C j i * feature t (X i)) • R j

/-- 抛物线 y = x²/4 上的两个样本。 -/
def parabola : Fin 2 → Col 2 :=
  ![WithLp.toLp 2 ![(2 : ℝ), 1], WithLp.toLp 2 ![(-2 : ℝ), 1]]

theorem main :
    (∀ (n k s p : ℕ), k < n → 2 ≤ p → ∀ A : Fin s → Col n,
      (∃ U : Fin k → Col n, Leading A U) ∧
      ∀ U : Fin k → Col n, Leading A U →
        let X := encode U ∘ A
        let L := linear U ∘ X
        let R := A - L
        (∀ (V : Fin k → Col n) (Y : Fin s → Code k), Orthonormal ℝ V →
          loss A L ≤ loss A (linear V ∘ Y)) ∧
        (∃ C, Solve p X C) ∧
        ∀ C, Solve p X C →
          let W := tensor p X R C
          let D := decode U W
          (∀ x, D x = linear U x + ∑ j, weight p X C j x • R j) ∧
          (∀ x, encode U (D x) = x) ∧
          (∀ B : Term k p → Col n, loss A (D ∘ X) ≤ loss A (decode U B ∘ X)) ∧
          (∀ (V : Fin k → Col n) (Y : Fin s → Code k), Orthonormal ℝ V →
            loss A (D ∘ X) ≤ loss A (linear V ∘ Y)) ∧
          ((∀ (V : Fin k → Col n) (Y : Fin s → Code k), Orthonormal ℝ V →
            loss A (D ∘ X) < loss A (linear V ∘ Y)) ↔
            ∃ t : Term k p, ∑ j, feature t (X j) • R j ≠ 0) ∧
          (∀ a b : Fin k, ∑ j, (X j a * X j b) • R j ≠ 0 →
            loss A (D ∘ X) < loss A L)) ∧
    (∀ p : ℕ, 2 ≤ p →
      ∃ U : Fin 1 → Col 2, Leading parabola U ∧
        let X := encode U ∘ parabola
        let R := parabola - linear U ∘ X
        (∀ C, Solve p X C → loss parabola (decode U (tensor p X R C) ∘ X) = 0) ∧
        ∀ (V : Fin 1 → Col 2) (Y : Fin 2 → Code 1), Orthonormal ℝ V →
          0 < loss parabola (linear V ∘ Y)) := by
  sorry

end
end OMA.S_mo_307574_c2
