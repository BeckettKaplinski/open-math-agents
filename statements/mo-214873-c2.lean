-- corrects: mo-214873
import Mathlib

/-!
# Bateman–Horn 常数的收敛与截断误差

原题 https://mathoverflow.net/questions/214873 同时询问正极限和收敛速度。
用有限集合保证多项式互异，按素数递增顺序计算到 p ≤ x。
局部根数和乘积的定义改编自 Formal Conjectures 的 BatemanHornConjecture
（Copyright 2025 The Formal Conjectures Authors, Apache-2.0）。

给出依赖于多项式的 Tauber 型误差界。每个非线性因子只需要其根计数
Dirichlet 级数在 1 右侧的振幅。取平滑宽度 η 和逼近多项式 Q，
P = X + X(1-X)Q 的各次幂对应于在 s = 1 + j/log x 取值。
代价的三部分分别控制平滑与逼近、素数窗口、Dirichlet 级数的振幅。
对这些代价取下确界得到不含未知极限或原乘积的界，并证明它趋于零。
当 x 充分大时，所有 y ≥ x 的相对误差均不超过该界的两倍。
若所有因子都是一次的，对数误差界直接为 (2k + 2k²)/x。
-/

namespace OMA.S_mo_214873_c2

open Polynomial Filter Topology

def BunyakovskyCondition (f : ℤ[X]) : Prop :=
  1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff

/-- 模 p 时乘积的不同根数。 -/
noncomputable def OmegaP (F : Finset ℤ[X]) (p : ℕ) : ℕ :=
  {n : ZMod p | ∃ f ∈ F, (f.map (Int.castRingHom (ZMod p))).eval n = 0}.ncard

noncomputable def partialProduct (F : Finset ℤ[X]) (x : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesBelow (x + 1),
    (1 - (1 : ℝ) / p) ^ (-(F.card : ℤ)) * (1 - (OmegaP F p : ℝ) / p)

/-- 只在 s > 1 使用，此时级数绝对收敛。 -/
noncomputable def abel (f : ℤ[X]) (s : ℝ) : ℝ :=
  ∑' p : Nat.Primes, ((OmegaP {f} p : ℝ) - 1) / (p : ℝ) ^ s

noncomputable def oscillation (f : ℤ[X]) (h : ℝ) : ℝ :=
  Metric.diam (abel f '' Set.Ioc 1 (1 + h))

noncomputable def lo (η : ℝ) : ℝ := Real.exp (-(1 + η))
noncomputable def hi (η : ℝ) : ℝ := Real.exp (-(1 - η))

noncomputable def ramp (η v : ℝ) : ℝ :=
  max 0 (min 1 ((v - lo η) / (hi η - lo η)))

/-- 将截断的连续近似写为 v + v(1-v) kap(η,v)，消除两端的奇点。 -/
noncomputable def kap (η v : ℝ) : ℝ :=
  (1 - ramp η v) * (-1 / (1 - min v (hi η))) + ramp η v * (1 / max v (lo η))

noncomputable def testPoly (Q : ℝ[X]) : ℝ[X] := X + X * (1 - X) * Q

def fits (η : ℝ) (Q : ℝ[X]) : Prop :=
  0 < η ∧ η ≤ 1 / 2 ∧ ∀ v ∈ Set.Icc (0 : ℝ) 1, |Q.eval v - kap η v| < η

noncomputable def cost (f : ℤ[X]) (x : ℕ) (η : ℝ) (Q : ℝ[X]) : ℝ :=
  f.natDegree * (32 * η + 8 / Real.log x) +
    (∑ j ∈ Finset.range ((testPoly Q).natDegree + 1), |(testPoly Q).coeff j|) *
      oscillation f ((testPoly Q).natDegree / Real.log x)

noncomputable def rootError (f : ℤ[X]) (x : ℕ) : ℝ :=
  if f.natDegree = 1 then 0 else
    sInf {r : ℝ | ∃ η Q, fits η Q ∧ r = cost f x η Q}

noncomputable def errorBound (F : Finset ℤ[X]) (x : ℕ) : ℝ :=
  (2 * F.card + 2 * ((∑ f ∈ F, f.natDegree : ℕ) : ℝ) ^ 2) / (x : ℝ) +
    ∑ f ∈ F, rootError f x

theorem main : ∀ F : Finset ℤ[X],
    (∀ f ∈ F, BunyakovskyCondition f) →
    (∀ p : ℕ, p.Prime → OmegaP F p < p) →
    ∃ C : ℝ, 0 < C ∧ Tendsto (partialProduct F) atTop (𝓝 C) ∧
      Tendsto (errorBound F) atTop (𝓝 0) ∧
      ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, x ≤ y →
        |Real.log (partialProduct F y) - Real.log C| ≤ errorBound F x ∧
        |partialProduct F y / C - 1| ≤ 2 * errorBound F x := by
  sorry

end OMA.S_mo_214873_c2
