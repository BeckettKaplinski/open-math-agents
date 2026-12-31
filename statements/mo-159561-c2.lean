-- corrects: mo-159561
import Mathlib

namespace OMA.S_mo_159561_c2

/-!
原题 https://mathoverflow.net/questions/159561 询问如何判断立方体内的非空
多面体是否含有整数点。这里给出逐坐标凸化判据，并说明单凭题设不能保证存在性。
-/

abbrev Rows (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def feasible {m n : ℕ} (A : Rows m n) (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i, b i ≤ ∑ j, A i j * x j}

/-- 沿坐标 i 取多面体在立方体两个相对面上的截面，再对其并集取凸包。 -/
def faceHull {n : ℕ} (i : Fin n) (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  convexHull ℝ {x ∈ P | x i = 0 ∨ x i = 1}

/-- 从列表末端开始依次进行单坐标凸化。 -/
def sweep {n : ℕ} (P : Set (Fin n → ℝ)) (order : List (Fin n)) : Set (Fin n → ℝ) :=
  order.foldr faceHull P

/-- 每个坐标处理至少一次后，所得集合恰为整数点的凸包。因此它非空等价于
存在可行整数点。特别地，若每个单坐标凸化都保持原多面体，就能直接推出存在性。
最后一项断言每个正维数都有满足原题全部条件、却不含整数点的例子。 -/
theorem main :
    (∀ (m n : ℕ) (A : Rows m n) (b : Fin m → ℝ),
      (feasible A b).Nonempty →
      (∀ x ∈ feasible A b, ∀ j, 0 ≤ x j ∧ x j ≤ 1) →
      ¬ A.IsTotallyUnimodular →
      (∀ order : List (Fin n), (∀ j, j ∈ order) →
        sweep (feasible A b) order =
          convexHull ℝ {x ∈ feasible A b | ∃ z : Fin n → ℤ, (fun j => (z j : ℝ)) = x} ∧
        ((sweep (feasible A b) order).Nonempty ↔
          ∃ z : Fin n → ℤ, (fun j => (z j : ℝ)) ∈ feasible A b)) ∧
      ((∀ i, faceHull i (feasible A b) = feasible A b) →
        ∃ z : Fin n → ℤ, (fun j => (z j : ℝ)) ∈ feasible A b)) ∧
    (∀ n : ℕ, 0 < n → ∃ (m : ℕ) (A : Rows m n) (b : Fin m → ℝ),
      (feasible A b).Nonempty ∧
      (∀ x ∈ feasible A b, ∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
      ¬ A.IsTotallyUnimodular ∧
      ¬ ∃ z : Fin n → ℤ, (fun j => (z j : ℝ)) ∈ feasible A b) := by
  sorry

end OMA.S_mo_159561_c2
