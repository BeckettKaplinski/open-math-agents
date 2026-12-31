-- corrects: mo-161087
import Mathlib

/-!
直接在顶点系数上做有限搜索。沿用 mo-161087 的归一化网格。
精度参数 N 为正时，算法返回可行解，误差至多为各顶点散度之和除以 N。
若生成函数在 S 上连续，还保证输出点收敛到唯一最优点，系数无需唯一。
-/
namespace OMA.S_mo_161087_c2

open Set

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin m)

noncomputable def point {m n : ℕ} (v : Fin n → Space m) (a : Fin n → ℝ) : Space m :=
  ∑ i, a i • v i

def count {N n : ℕ} (c : Fin n → Fin (N + 1)) : ℕ := ∑ i, (c i : ℕ)

noncomputable def weights {N n : ℕ} (c : Fin n → Fin (N + 1)) (i : Fin n) : ℝ :=
  ((c i : ℕ) : ℝ) / count c

noncomputable def grid (n N : ℕ) : List (Fin n → Fin (N + 1)) :=
  (Finset.univ.filter fun c : Fin n → Fin (N + 1) => 0 < count c).toList

noncomputable def search {m n : ℕ} (v : Fin n → Space m) (D : Space m → ℝ) (N : ℕ) :=
  (grid n N).argmin fun c => D (point v (weights c))

theorem main : ∀ (m n : ℕ) (S : Set (Space m)) (φ : Space m → ℝ)
    (v : Fin n → Space m) (y : Space m) (g : Space m →L[ℝ] ℝ),
    0 < n → StrictConvexOn ℝ S φ → (∀ i, v i ∈ S) → y ∈ S → HasFDerivWithinAt φ g S y →
    let D := fun x => φ x - φ y - g (x - y)
    (∀ N : ℕ, 0 < N → ∃ c, search v D N = some c ∧
      weights c ∈ stdSimplex ℝ (Fin n) ∧
      0 ≤ D (point v (weights c)) ∧
      ∀ a ∈ stdSimplex ℝ (Fin n),
        D (point v (weights c)) ≤ D (point v a) + (∑ i, D (v i)) / N) ∧
    (ContinuousOn φ S → ∃ a ∈ stdSimplex ℝ (Fin n),
      (∀ b ∈ stdSimplex ℝ (Fin n), D (point v a) ≤ D (point v b)) ∧
      (∀ b ∈ stdSimplex ℝ (Fin n), point v b ≠ point v a →
        D (point v a) < D (point v b)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ N ≥ K, ∀ c, search v D N = some c →
        dist (point v (weights c)) (point v a) < ε) := by sorry

end OMA.S_mo_161087_c2
