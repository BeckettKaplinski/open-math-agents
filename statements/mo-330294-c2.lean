-- corrects: mo-330294
import Mathlib

/-!
# 约束相似变换的全局最小化和唯一性

原题 https://mathoverflow.net/questions/330294 （Krivoi）。
下标从 0 开始。目标中每一项均取谱范数，即欧氏空间上的算子范数。

对精确数据，给出到实多项式等式和不等式的量词问题的归约。
把复数拆成实部和虚部即可使用实闭域量词消去法。第一条等价式给出全部
全局极小点（允许空集），第二条直接检验唯一性。第三条针对原帖更新中的
精确拟合情形，给出只需检查齐次线性系统的判据。第四条说明即使 Bᵢ
在谱范数下任意接近 Cᵢ = I，仍可能只有下确界而没有最小值。

对任意复数的数值输入，以任意精度的有理近似提供数据。计算一个有限精度的
输出时，终止的算法只能读取有限多次输入。最后两条排除满足此必要条件的
通用求解器和唯一性判定器，即使保证最小值取到且数据任意接近。结论对每个正整数 N（包括原帖的 15）成立。
这里要求逼近真正的最优矩阵，单纯逼近最优目标值是不同的问题。
-/

namespace OMA.S_mo_330294_c2

open scoped Matrix.Norms.L2Operator
open Matrix

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ
abbrev Family (n : ℕ) := Fin n → Mat

def rows (A : Mat) (s : ℂ) : Prop :=
  A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 3 1 = 0 ∧ A 3 2 = 0 ∧
  A 0 0 + A 3 0 = s ∧ A 0 3 + A 3 3 = s

def feasible (A : Mat) : Prop := rows A 1 ∧ IsUnit A.det

noncomputable def cost {n : ℕ} (B C : Family n) (A : Mat) : ℝ :=
  ∑ i, ‖A * B i * A⁻¹ - C i‖

def minimizes {n : ℕ} (B C : Family n) (A : Mat) : Prop :=
  feasible A ∧ ∀ X, feasible X → cost B C A ≤ cost B C X

def energy (x : Fin 4 → ℂ) : ℝ :=
  ∑ i, Complex.normSq (x i)

/-- 对每个残差引入一个非负上界。全部向量和矩阵的维数都是固定的。 -/
def sublevel {n : ℕ} (B C : Family n) (r : ℝ) (A : Mat) : Prop :=
  rows A 1 ∧ ∃ (Y : Mat) (t : Fin n → ℝ), A * Y = 1 ∧ (∑ i, t i) ≤ r ∧
    ∀ i, 0 ≤ t i ∧ ∀ x : Fin 4 → ℂ,
      energy ((A * B i * Y - C i) *ᵥ x) ≤ (t i)^2 * energy x

abbrev QMat := Matrix (Fin 4) (Fin 4) (ℚ × ℚ)
abbrev Input (n : ℕ) := ℕ → Fin n → QMat × QMat

def approx (k : ℕ) (R : QMat) (X : Mat) : Prop :=
  ∀ i j, ‖((R i j).1 : ℂ) + ((R i j).2 : ℂ) * Complex.I - X i j‖ ≤
    1 / ((k : ℝ) + 1)

/-- 输入可以有多种编码。δ 给出两组数据逐项接近的先验界。 -/
def instanceOf {n : ℕ} (δ : ℝ) (p : Input n) (B C : Family n) : Prop :=
  (∀ k i, approx k (p k i).1 (B i) ∧ approx k (p k i).2 (C i)) ∧
  (∀ i u v, ‖B i u v - C i u v‖ ≤ δ) ∧ ∃ A, minimizes B C A

/-- 在每个合法输入处，输出由某个有限前缀决定。前缀长度可以依赖输入。 -/
def finiteRead {n : ℕ} {α : Type} (δ : ℝ) (f : Input n → α) : Prop :=
  ∀ p B C, instanceOf δ p B C → ∃ k : ℕ, ∀ q B' C', instanceOf δ q B' C' →
    (∀ j ≤ k, p j = q j) → f p = f q

def solver (n : ℕ) (δ : ℝ) : Prop :=
  ∃ f : ℕ → Input n → QMat, (∀ k, finiteRead δ (f k)) ∧
    ∀ p B C, instanceOf δ p B C →
      ∃ A, minimizes B C A ∧ ∀ k, approx k (f k p) A

def uniquenessTest (n : ℕ) (δ : ℝ) : Prop :=
  ∃ f : Input n → Bool, finiteRead δ f ∧
    ∀ p B C, instanceOf δ p B C → (f p = true ↔ ∃! A, minimizes B C A)

theorem main :
    (∀ (n : ℕ) (B C : Family n) (A : Mat), minimizes B C A ↔
      ∃ r, sublevel B C r A ∧ ∀ s < r, ¬ ∃ X, sublevel B C s X) ∧
    (∀ (n : ℕ) (B C : Family n), (∃! A, minimizes B C A) ↔
      ∃ r, ∃! A, sublevel B C r A) ∧
    (∀ (n : ℕ) (B C : Family n) (A : Mat), feasible A →
      (∀ i, A * B i = C i * A) →
      ((∃! X, minimizes B C X) ↔
        ∀ H : Mat, rows H 0 → (∀ i, H * B i = C i * H) → H = 0)) ∧
    (∀ n : ℕ, 0 < n → ∀ δ : ℝ, 0 < δ → ∃ B C : Family n,
      (∀ i, C i = 1 ∧ ‖B i - C i‖ < δ) ∧
      (∀ ε : ℝ, 0 < ε → ∃ A, feasible A ∧ cost B C A < ε) ∧
      ¬ ∃ A, minimizes B C A) ∧
    (∀ n : ℕ, 0 < n → ∀ δ : ℝ, 0 < δ → ¬ solver n δ) ∧
    (∀ n : ℕ, 0 < n → ∀ δ : ℝ, 0 < δ → ¬ uniquenessTest n δ) := by
  sorry

end OMA.S_mo_330294_c2
