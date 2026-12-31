-- corrects: mo-431639
import Mathlib

/-!
# 屏蔽 Poisson 方程与翘曲积的标量曲率

原题 https://mathoverflow.net/questions/431639 询问此方程在黎曼几何中的应用。
这里给出指定标量曲率的应用。在全局坐标 (x,y) 上取曲面度量
g = dx² + h(x)² dy²，再用正函数 φ(x,y) 构造三维翘曲积 G = g + φ² dz²。
齐次方程 (Δ_g − λ²)φ = 0 恰好刻画标量曲率比底面低 2λ² 的这种度量。
对每个 κ > 0，在曲率为 −κ² 的双曲平面上构造沿 y 严格凸的正解，
由此得到标量曲率为 −6κ² 的三维度量。

下文采用正交坐标。曲率从 Levi-Civita 联络的 Christoffel 符号计算，
取 R(X,Y)Z = ∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_[X,Y] Z。
-/

namespace OMA.S_mo_431639_c2

open scoped ContDiff

noncomputable def dx (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => u (x, p.2)) p.1

noncomputable def dy (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y => u (p.1, y)) p.2

/-- 底面上的 Laplace–Beltrami 算子，采用 div grad 符号约定。 -/
noncomputable def laplace (h : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  dx (dx u) p + deriv h p.1 / h p.1 * dx u p + dy (dy u) p / h p.1 ^ 2

/-- 底面度量 dx² + h(x)² dy² 的 Gauss 曲率。 -/
noncomputable def gauss (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv h) x / h x

/-- 正交坐标的尺度因子 Hᵢ，度量分量为 Gᵢⱼ = δᵢⱼ Hᵢ²。 -/
noncomputable def scale (h : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (i : Fin 3) : ℝ × ℝ → ℝ :=
  if i = 0 then fun _ => 1 else if i = 1 then fun p => h p.1 else φ

/-- 所有度量分量和联络系数均与 z 无关，故第三个坐标导数恒为零。 -/
noncomputable def coordD (i : Fin 3) (u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  if i = 0 then dx u else if i = 1 then dy u else fun _ => 0

/-- 对角度量的 Christoffel 符号 Γᵏᵢⱼ。 -/
noncomputable def gamma (h : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (k i j : Fin 3) (p : ℝ × ℝ) : ℝ :=
  let H := scale h φ
  (if k = i then coordD j (H i) p / H i p else 0) +
  (if k = j then coordD i (H j) p / H j p else 0) -
  (if i = j then H i p * coordD k (H i) p / H k p ^ 2 else 0)

/-- 当 i ≠ j 时，坐标平面的截面曲率为 R(∂ᵢ,∂ⱼ)∂ⱼ 的第 i 分量除以 Gⱼⱼ。 -/
noncomputable def sectional (h : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (i j : Fin 3) (p : ℝ × ℝ) : ℝ :=
  let Γ := gamma h φ
  (coordD i (Γ i j j) p - coordD j (Γ i i j) p +
    ∑ k : Fin 3, (Γ i i k p * Γ k j j p - Γ i j k p * Γ k i j p)) /
  scale h φ j p ^ 2

/-- 三维度量 G 的标量曲率为三个正交坐标平面的截面曲率之和的两倍。 -/
noncomputable def scalar (h : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * (sectional h φ 0 1 p + sectional h φ 0 2 p + sectional h φ 1 2 p)

noncomputable def hypScale (κ x : ℝ) : ℝ := Real.exp (κ * x)

theorem main :
    (∀ (h : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (lam : ℝ),
      ContDiff ℝ ∞ h → (∀ x, 0 < h x) →
      ContDiff ℝ ∞ φ → (∀ p, 0 < φ p) →
      ((∀ p, laplace h φ p - lam ^ 2 * φ p = 0) ↔
       (∀ p, scalar h φ p = 2 * gauss h p.1 - 2 * lam ^ 2))) ∧
    (∀ κ : ℝ, 0 < κ →
      (∀ x, gauss (hypScale κ) x = -(κ ^ 2)) ∧
      ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ p, 0 < φ p) ∧
        (∀ p, 0 < dy (dy φ) p) ∧
        (∀ p, laplace (hypScale κ) φ p - (Real.sqrt 2 * κ) ^ 2 * φ p = 0) ∧
        (∀ p, scalar (hypScale κ) φ p = -6 * κ ^ 2)) := by
  sorry

end OMA.S_mo_431639_c2
