-- corrects: mo-389328
import Mathlib

/-!
# 分块三对角矩阵的可逆性

原题 https://mathoverflow.net/questions/389328

用右端为零的矩阵值差分方程解检验左端边界。每一步只检验相邻块的秩条件，
无需计算 Schur 补。结论同时要求此判据对原题给出的两组测试块和任意长度成立。
-/

namespace OMA.S_mo_389328_c2

open Matrix

/-- 块编号为 1 到 n，各块可有不同大小。 -/
abbrev Idx (n : ℕ) (m : ℕ → ℕ) := Σ i : Fin n, Fin (m (i.val + 1))

/-- 把一个行向量放在第 j 个块列，超出矩阵范围的块贡献为零。 -/
def inBlock {n : ℕ} (m : ℕ → ℕ) (j : ℕ) (a : Fin (m j) → ℝ) (q : Idx n m) : ℝ :=
  if h : q.1.val + 1 = j then a (Fin.cast (congrArg m h) q.2) else 0

/-- 第 i 行块在第 i-1、i、i+1 列依次为 A (i-1)、B i、C i。 -/
noncomputable def blockTridiag (n : ℕ) (m : ℕ → ℕ)
    (B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ)
    (A : ∀ i, Matrix (Fin (m (i+1))) (Fin (m i)) ℝ)
    (C : ∀ i, Matrix (Fin (m i)) (Fin (m (i+1))) ℝ) :
    Matrix (Idx n m) (Idx n m) ℝ :=
  Matrix.of fun p q =>
    inBlock m p.1.val (A p.1.val p.2) q +
    inBlock m (p.1.val+1) (B (p.1.val+1) p.2) q +
    inBlock m (p.1.val+2) (C (p.1.val+1) p.2) q

/-- 从右向左传递 p 列边界数据。A 0 和 A n 是可自由选择的辅助边界映射，
不出现在原矩阵中。第一项要求 A (i+1) 在 B (i+1)⁻¹ 作用于 A i 的像上单射。
X 的列满足块递推和右端零边界，A n * X n 的列张成 A n 的像，
最后只需检查 A 0 * X 0 列满秩。 -/
def shooting (n : ℕ) (m : ℕ → ℕ)
    (B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ)
    (A : ∀ i, Matrix (Fin (m (i+1))) (Fin (m i)) ℝ)
    (C : ∀ i, Matrix (Fin (m i)) (Fin (m (i+1))) ℝ) : Prop :=
  (∀ i < n, ∀ y, A (i+1) *ᵥ ((B (i+1))⁻¹ *ᵥ (A i *ᵥ y)) = 0 → A i *ᵥ y = 0) ∧
  ∃ p : ℕ, 0 < p ∧ ∃ X : ∀ i, Matrix (Fin (m i)) (Fin p) ℝ,
    X (n+1) = 0 ∧
    (∀ i < n, A i * X i + B (i+1) * X (i+1) + C (i+1) * X (i+2) = 0) ∧
    (∀ y, ∃ t, A n *ᵥ y = A n *ᵥ (X n *ᵥ t)) ∧
    (∀ t, A 0 *ᵥ (X 0 *ᵥ t) = 0 → t = 0)

noncomputable def A₁ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1/8, 0, 0, 0; -1/8, 0, 0, 0; -1/4, 0, 0, 0; -1/2, 0, 0, 0]

noncomputable def C₁ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1/8, 3/4, -3/2; 0, -1/8, 3/4, -3/2;
     0, -1/4, 3/2, -2; 0, -1/2, 2, -2]

noncomputable def A₂ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1/4, -1; 0, 0, 1/4, -3/4; 0, 0, 1/4, -3/4; 0, 0, 1/4, -1/2]

noncomputable def C₂ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1/2, 1/4, 0, 0; -3/4, 1/4, 0, 0; -3/4, 1/4, 0, 0; -1, 1/4, 0, 0]

/-- 充分条件适用于可变块大小及矩形副对角块。两组测试均取 B i = I。 -/
theorem main :
    (∀ (n : ℕ) (m : ℕ → ℕ)
      (B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ)
      (A : ∀ i, Matrix (Fin (m (i+1))) (Fin (m i)) ℝ)
      (C : ∀ i, Matrix (Fin (m i)) (Fin (m (i+1))) ℝ),
      (∀ i < n, IsUnit (B (i+1)).det) →
      shooting n m B A C → IsUnit (blockTridiag n m B A C).det) ∧
    (∀ n : ℕ, shooting n (fun _ => 4) (fun _ => 1) (fun _ => A₁) (fun _ => C₁) ∧
      IsUnit (blockTridiag n (fun _ => 4) (fun _ => 1) (fun _ => A₁) (fun _ => C₁)).det) ∧
    (∀ n : ℕ, shooting n (fun _ => 4) (fun _ => 1) (fun _ => A₂) (fun _ => C₂) ∧
      IsUnit (blockTridiag n (fun _ => 4) (fun _ => 1) (fun _ => A₂) (fun _ => C₂)).det) := by
  sorry

end OMA.S_mo_389328_c2
