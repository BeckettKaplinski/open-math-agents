-- corrects: mo-28124
import Mathlib

/-!
# 任意阶三角恒等式

原题 https://mathoverflow.net/questions/28124

令 k = 2r + p，其中 p ∈ {0,1}。原式中大小为 n 的子集的权重来自
Pₖ(x) = ∏_{j < r} (x - p - 2j)。按子集直接求和等价于先按大小分组。
本修订给出所有 k 的恒等式。右端只用总角 t 和单角量
zᵢ = sin² θᵢ + i sin(2θᵢ)/2 的至多 r 次初等对称和。
第 j 次的系数是 Pₖ 在 0 处的 j 阶前向差分，与角的数量无关。
例如 t = π 时，f₄ = Re(∑ zᵢ - 2∑_{i<j} zᵢzⱼ)，
f₅ = Im(3∑ zᵢ - 2∑_{i<j} zᵢzⱼ)。

定理先给出任意有限指标集的公式，再给出可求和角族的公式（包括 ℕ 上的序列）。
HasSum (summand k θ) 按所有有限子集求和，和即为 fₖ。
最后列出原来的四式及 f₂ 的几何意义。总角为 π 时，单位圆上从 1 到 exp(2iθᵢ)
的弦长平方之和等于 4f₂。
-/

namespace OMA.S_mo_28124_c2

open Finset Complex
open scoped Real

noncomputable def weight (k : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ range (k / 2), (x - ((k % 2 : ℕ) : ℝ) - 2 * j)

noncomputable def multiplier (k n : ℕ) : ℝ :=
  if n % 2 = k % 2 ∧ k ≤ n then (-1 : ℝ) ^ ((n - k) / 2) * weight k n else 0

noncomputable def f {ι : Type} [DecidableEq ι] (k : ℕ) (θ : ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ A ∈ s.powerset, multiplier k A.card * (∏ i ∈ A, Real.sin (θ i)) *
    ∏ i ∈ s \ A, Real.cos (θ i)

noncomputable def summand {ι : Type} [DecidableEq ι] (k : ℕ) (θ : ι → ℝ) (A : Finset ι) : ℝ :=
  multiplier k A.card * (∏ i ∈ A, Real.sin (θ i)) *
    ∏' i, if i ∈ A then 1 else Real.cos (θ i)

noncomputable def z (x : ℝ) : ℂ :=
  ↑(Real.sin x ^ 2) + ↑(Real.sin (2 * x) / 2) * I

noncomputable def coeff (k j : ℕ) : ℝ :=
  (fwdDiff (1 : ℝ))^[j] (weight k) 0

noncomputable def symTerm {ι : Type} (k : ℕ) (θ : ι → ℝ) (A : Finset ι) : ℂ :=
  if A.card ≤ k / 2 then (coeff k A.card : ℂ) * ∏ i ∈ A, z (θ i) else 0

noncomputable def value (k : ℕ) (t : ℝ) (w : ℂ) : ℝ :=
  let u := exp (↑t * I) * w
  (-1 : ℝ) ^ (k / 2) * (if k % 2 = 0 then u.re else u.im)

theorem main : ∀ (ι : Type) [DecidableEq ι] (θ : ι → ℝ),
    (∀ (s : Finset ι) (k : ℕ), f k θ s =
      value k (∑ i ∈ s, θ i) (∑ j ∈ range (k / 2 + 1),
        (coeff k j : ℂ) * ∑ A ∈ s.powersetCard j, ∏ i ∈ A, z (θ i))) ∧
    (∀ s : Finset ι, (∑ i ∈ s, θ i) = π →
      f 4 θ s = ((∑ i ∈ s, z (θ i)) -
        2 * ∑ A ∈ s.powersetCard 2, ∏ i ∈ A, z (θ i)).re ∧
      f 5 θ s = (3 * (∑ i ∈ s, z (θ i)) -
        2 * ∑ A ∈ s.powersetCard 2, ∏ i ∈ A, z (θ i)).im) ∧
    (∀ t : ℝ, HasSum θ t →
      (∀ A : Finset ι, Multipliable (fun i => if i ∈ A then 1 else Real.cos (θ i))) ∧
      (∀ k : ℕ, Summable (symTerm k θ) ∧
        HasSum (summand k θ) (value k t (∑' A, symTerm k θ A))) ∧
      HasSum (summand 0 θ) (Real.cos t) ∧
      HasSum (summand 1 θ) (Real.sin t) ∧
      (t = π →
        HasSum (summand 2 θ) (∑' i, Real.sin (θ i) ^ 2) ∧
        HasSum (summand 3 θ) ((1 / 2) * ∑' i, Real.sin (2 * θ i)) ∧
        HasSum (summand 2 θ) ((1 / 4) * ∑' i, ‖1 - exp (↑(2 * θ i : ℝ) * I)‖ ^ 2))) := by
  sorry

end OMA.S_mo_28124_c2
