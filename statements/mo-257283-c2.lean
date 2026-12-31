-- corrects: mo-257283
import Mathlib

/-!
MathOverflow 257283, https://mathoverflow.net/questions/257283

这里考虑通过仿射映射恢复原变量的精确凸重构，包括引入辅助变量后投影回原空间。
Dirk 在原帖中的论证针对保留全部最优解的情形，不排除非线性变量替换，
也不排除仅返回某一个最优解的方法。
-/

namespace OMA.S_mo_257283_c2

def inputBall (n : ℕ) (b : ℝ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {x | ‖x‖ ≤ b}

noncomputable def outputNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ∑ i, ‖(A.mulVec (WithLp.ofLp x)) i‖

noncomputable def objective {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (c : ℝ) (x : EuclideanSpace ℂ (Fin n)) : ℝ :=
  |outputNorm A x - c|

def minimizers {X : Type} (S : Set X) (f : X → ℝ) : Set X :=
  {x ∈ S | ∀ y ∈ S, f x ≤ f y}

/-- 凸规划的可行集和最优解集分别映满原问题的可行集和最优解集，
且在每个最优解上保持目标值。`ConvexOn` 已包含可行集的凸性。 -/
def HasConvexReformulation {X : Type} [AddCommGroup X] [Module ℝ X]
    (S : Set X) (f : X → ℝ) : Prop :=
  ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℝ Y)
    (D : Set Y) (g : Y → ℝ) (P : Y →ᵃ[ℝ] X),
    ConvexOn ℝ D g ∧ P '' D = S ∧
    P '' (minimizers D g) = minimizers S f ∧
    ∀ y ∈ minimizers D g, g y = f (P y)

/-- 半径非负时最小值可达。目标函数在球上凸、存在精确凸重构、最优解集凸
这三个性质各自都等价于所列的参数条件。负半径对应空可行集。 -/
theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) (b c : ℝ),
    (0 ≤ b → (minimizers (inputBall n b) (objective A c)).Nonempty) ∧
    (ConvexOn ℝ (inputBall n b) (objective A c) ↔ c ≤ 0 ∨ b ≤ 0 ∨ A = 0) ∧
    (HasConvexReformulation (inputBall n b) (objective A c) ↔ c ≤ 0 ∨ b ≤ 0 ∨ A = 0) ∧
    (Convex ℝ (minimizers (inputBall n b) (objective A c)) ↔ c ≤ 0 ∨ b ≤ 0 ∨ A = 0) := by sorry

end OMA.S_mo_257283_c2
