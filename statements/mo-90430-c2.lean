-- corrects: mo-90430
import Mathlib

/-!
# MathOverflow 90430 · 正矩阵扰动的 Perron 根和向量的逐分量开根渐近式

原题 https://mathoverflow.net/questions/90430 ，Ngoc Mai Tran。
按原帖显示的加法公式取 c = 2。若要求极限矩阵为 L，取 c = 1，
即只在 L 的零位置加指数小量。以下结论对这两种约定都成立。

一般情形给出根的任意阶 1/k 展开和指数误差。行和条件允许多个环，
此时即使固定一个分量为 1，向量开根也未必趋于全 1，末项给出反例。
原帖讨论的简单 Perron 根情形对应唯一的环，此时选环上一点 p，
把向量归一为 v p = 1。每个点 i 走 d i 步到 p，p 走 r 步回到自身。
递推的第 m 步仅用已知矩阵数据，两个开根误差均为 O(exp (-(m+1)ηk)/k)。
-/

namespace OMA.S_mo_90430_c2

open Real Finset

variable {n : ℕ}

/-- 原题对 L 和代价矩阵 ε 的全部条件。 -/
def Admissible (L ε : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, L i j = 0 ∨ L i j = 1) ∧ (∀ i, ∑ j, L i j = 1) ∧
  (∀ i j, 0 ≤ ε i j) ∧ (∀ i j, ε i j = 0 ↔ L i j = 1)

/-- 零位置上的一致正代价下界。 -/
def Gap (L ε : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) : Prop :=
  0 < η ∧ ∀ i j, L i j = 0 → η ≤ ε i j

noncomputable def T (L ε : Matrix (Fin n) (Fin n) ℝ) (c k : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (c - 1) * L i j + exp (-k * ε i j)

/-- 对正矩阵，以正右特征向量刻画 Perron 特征对。 -/
def Perron (M : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (v : Fin n → ℝ) : Prop :=
  0 < ρ ∧ (∀ i, 0 < v i) ∧ ∀ i, ∑ j, M i j * v j = ρ * v i

/-- 扰动矩阵 T - c L。 -/
noncomputable def off (L ε : Matrix (Fin n) (Fin n) ℝ) (k : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if L i j = 1 then 0 else exp (-k * ε i j)

noncomputable def along (f : Fin n → Fin n) (y : Fin n → ℝ) (i : Fin n) (l : ℕ) : ℝ :=
  ∑ t ∈ range l, y (f^[t] i)

/-- 从 (0, 1) 开始，递推计算 ρ - c 和 v 的近似。
第一步的特征值修正量就是扰动行和在环上的平均值。 -/
noncomputable def approx (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (f : Fin n → Fin n) (p : Fin n) (r : ℕ) (d : Fin n → ℕ) :
    ℕ → ℝ × (Fin n → ℝ)
  | 0 => (0, fun _ => 1)
  | m + 1 =>
    let u := approx A c f p r d m
    let y := fun i => (∑ j, A i j * u.2 j) - u.1 * (u.2 i - 1)
    let b := along f y p r / r
    (b, fun i => 1 + (along f y i (d i) - (d i : ℝ) * b) / c)

/-- 给出一般的开根展开、单环时任意精度的特征对近似，以及一般向量断言的反例。 -/
theorem main :
    (∀ (n : ℕ) (L ε : Matrix (Fin n) (Fin n) ℝ), 0 < n → Admissible L ε →
      (∃ η, Gap L ε η) ∧
      ∀ η, Gap L ε η → ∀ c : ℝ, 1 ≤ c → c ≤ 2 → ∀ k : ℝ, 1 ≤ k →
      ∀ ρ v, Perron (T L ε c k) ρ v →
        let B := (n : ℝ) * exp (-k * η)
        0 ≤ ρ - c ∧ ρ - c ≤ B ∧
        (∀ s : ℕ, 0 < s →
          |ρ ^ (1 / k) - ∑ j ∈ range s, (log c / k) ^ j / j.factorial| ≤
            2 * B / k + (log c / k) ^ s * ((s.succ : ℝ) / (s.factorial * (s : ℝ)))) ∧
        (∀ (f : Fin n → Fin n) (p : Fin n) (r N : ℕ) (d : Fin n → ℕ),
          (∀ i, L i (f i) = 1) → 0 < r → f^[r] p = p → 0 < N →
          (∀ i, d i ≤ N) → (∀ i, f^[d i] i = p) → v p = 1 →
          let q := 8 * (N : ℝ) * B
          q ≤ 1 → ∀ m : ℕ,
            let u := approx (off L ε k) c f p r d m
            |ρ ^ (1 / k) - (c + u.1) ^ (1 / k)| ≤ 2 * (B * q ^ m) / k ∧
            ∀ i, |(v i) ^ (1 / k) - (u.2 i) ^ (1 / k)| ≤
              4 * (N : ℝ) * (B * q ^ m) / k)) ∧
    (∃ L ε : Matrix (Fin 2) (Fin 2) ℝ, Admissible L ε ∧
      ∀ c : ℝ, 1 ≤ c → c ≤ 2 → ∀ k : ℝ, 0 < k →
        (∃ ρ v, Perron (T L ε c k) ρ v ∧ v 0 = 1 ∧ v 1 ^ (1 / k) = exp (-1)) ∧
        (∀ ρ v, Perron (T L ε c k) ρ v → (v 1 / v 0) ^ (1 / k) = exp (-1)) ∧
        exp (-1) < 1) := by
  sorry

end OMA.S_mo_90430_c2
