-- corrects: mo-296411
import Mathlib

/-!
# E₈ 的全部 Weyl 向量的坐标判据

https://mathoverflow.net/questions/296411

在标准偶坐标系中，任取不落在根超平面上的实向量 h，以与 h 内积为正的根构成正根系。
这样遍历所有 Weyl 室，所得正根半和正是原题要识别的全体向量。

第一个判据只需检查平方范数和到各根超平面的距离。第二个判据还给出有限的
枚举方法。在整数或半整数格点中枚举平方和为 620 的向量，保留坐标和为偶数
且与每个根都不正交的向量。若只需 D₈ 轨道代表，可将绝对值递增排列并只允许
第一坐标带负号。各根也由同一坐标条件和平方和 2 直接给出。
-/

namespace OMA.S_mo_296411_c2

abbrev V := Fin 8 → ℝ

/-- b 为 0 或 1，分别对应全整数和全半整数坐标。 -/
noncomputable def coords (b : ℤ) (z : Fin 8 → ℤ) : V := fun i => (z i : ℝ) + (b : ℝ) / 2

/-- 八个坐标的公共偏移量总和为 4b，因此只须要求 z 的坐标和为偶数。 -/
def InLattice (x : V) : Prop :=
  ∃ (b : ℤ) (z : Fin 8 → ℤ) (k : ℤ),
    (b = 0 ∨ b = 1) ∧ ∑ i, z i = 2 * k ∧ x = coords b z

def IsRoot (a : V) : Prop := InLattice a ∧ a ⬝ᵥ a = 2

def Regular (h : V) : Prop := ∀ a, IsRoot a → h ⬝ᵥ a ≠ 0

/-- P 恰含 h 所选的全部正根，x 是其半和。 -/
def HalfSum (h x : V) : Prop :=
  ∃ P : Finset V, (∀ a, a ∈ P ↔ IsRoot a ∧ 0 < h ⬝ᵥ a) ∧
    ∑ a ∈ P, a = (2 : ℝ) • x

def IsWeyl (x : V) : Prop := ∃ h, Regular h ∧ HalfSum h x

theorem main : ∀ x : V,
    (IsWeyl x ↔ x ⬝ᵥ x = 620 ∧ ∀ a, IsRoot a → 1 ≤ |x ⬝ᵥ a|) ∧
    (IsWeyl x ↔ InLattice x ∧ x ⬝ᵥ x = 620 ∧ Regular x) := by sorry

end OMA.S_mo_296411_c2
