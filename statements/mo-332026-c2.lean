-- corrects: mo-332026
import Mathlib

/-!
# 三角形之间的 1-Lipschitz 映射

原题 https://mathoverflow.net/questions/332026

判据只涉及有限点列的距离矩阵和点在边上的归属。固定一次顶点标号后，
每个规模 n 都给出一个有限维实几何条件。不同点列的解无需相容。
允许 i = j，此时线段退化为顶点。三角形取含内部的闭凸包。
-/

namespace OMA.S_mo_332026_c2

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Vertices := Fin 3 → Plane

def triangle (A : Vertices) : Set Plane := convexHull ℝ (Set.range A)

def Majorizes (A B : Vertices) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (f : Plane → Plane),
    LipschitzOnWith 1 f (triangle A) ∧ Set.MapsTo f (triangle A) (triangle B) ∧
    (∀ i, f (A i) = B (σ i)) ∧
    ∀ i j, f '' segment ℝ (A i) (A j) = segment ℝ (B (σ i)) (B (σ j))

def FiniteTest (A B : Vertices) (σ : Equiv.Perm (Fin 3)) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Plane), (∀ k, x k ∈ triangle A) →
    ∃ y : Fin n → Plane, (∀ k, y k ∈ triangle B) ∧
      (∀ k i j, x k ∈ segment ℝ (A i) (A j) →
        y k ∈ segment ℝ (B (σ i)) (B (σ j))) ∧
      ∀ k l, dist (y k) (y l) ≤ dist (x k) (x l)

theorem main : ∀ A B : Vertices, Majorizes A B ↔
    ∃ σ : Equiv.Perm (Fin 3), FiniteTest A B σ := by sorry

end OMA.S_mo_332026_c2
