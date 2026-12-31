-- corrects: mo-434831
import Mathlib

namespace OMA.S_mo_434831_c2

/-!
MathOverflow 434831 问有多少种四棱锥能单独铺满三维空间。
按相似类计数，排除平移、旋转、镜像、缩放及顶点编号造成的重复。
坐标空间使用通常的乘积拓扑，度量条件用欧氏距离的平方表示。
-/

abbrev Point := Fin 3 → ℝ
abbrev Vertices := Fin 5 → Point

noncomputable def distSq (x y : Point) : ℝ := ∑ j, (x j - y j) ^ 2

/-- 顶点 0 是锥顶。底面内以第一个角为原点，两条邻边为基，
四个角依次为 (0,0), (1,0), (s,t), (0,1)。三个严格不等式恰使
四边形严格凸。可逆线性变换及平移允许任意底面和任意面外锥顶。 -/
def model (s t : ℝ) : Vertices :=
  ![![0,0,0], ![1,0,0], ![1,1,0], ![1,s,t], ![1,0,1]]

def IsPyramid (p : Vertices) : Prop :=
  ∃ (o : Point) (A : Point ≃ₗ[ℝ] Point) (s t : ℝ),
    0 < s ∧ 0 < t ∧ 1 < s + t ∧ p = fun i => o + A (model s t i)

/-- 包含四边形底面与四个三角形侧面的闭凸多面体。 -/
def solid (p : Vertices) : Set Point := convexHull ℝ (Set.range p)

/-- 可数个欧氏全等副本覆盖整个空间，内部两两不交，允许边界任意接触。 -/
def Tiles (S : Set Point) : Prop :=
  ∃ I : Type, Countable I ∧ ∃ f : I → Point → Point,
    (∀ i, Function.Bijective (f i) ∧ ∀ x y, distSq (f i x) (f i y) = distSq x y) ∧
    (∀ x : Point, ∃ i, x ∈ f i '' S) ∧
    (∀ i j, i ≠ j → Disjoint (interior (f i '' S)) (interior (f j '' S)))

/-- 允许任意顶点置换，所有顶点间距离的平方须按同一正比例变化。 -/
def similarityClass (p : Vertices) : Set Vertices :=
  {q | ∃ c : ℝ, 0 < c ∧ ∃ σ : Equiv.Perm (Fin 5),
    ∀ i j, distSq (q (σ i)) (q (σ j)) = c * distSq (p i) (p j)}

def tilingClasses : Set (Set Vertices) :=
  {C | ∃ p, IsPyramid p ∧ Tiles (solid p) ∧ C = similarityClass p}

/-- 能用全等副本铺满三维空间的四棱锥恰有连续统多个相似类。 -/
theorem main : Cardinal.mk tilingClasses = Cardinal.mk ℝ := by sorry

end OMA.S_mo_434831_c2
