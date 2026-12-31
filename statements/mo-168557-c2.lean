-- corrects: mo-168557
import Mathlib

/-!
# 非交换环面的量子系统与经典极限
https://mathoverflow.net/questions/168557

采用角坐标 z = exp(ix)，圆的 Haar 测度归一化。选择单位跃迁强度的磁性方格晶格。
k 是纵向 Bloch 准动量，k = 0 给出题中两个生成元之和及其伴随构成的 Hamiltonian。
Bloch 波在纵向一般不可平方求和，故晶格方程逐点表述，纤维上的算子作用于整个 L²。

在经典环面上选取 Fourier 标号 exp(i(mx − ny))，使 Poisson 张量
θ ∂x ∧ ∂y 的符号与 UV = exp(2πiθ) VU 一致。ħ = 2π 给出题设参数。
在全体三角多项式上给出扭曲乘法及其交换子的一阶展开和二阶余项估计，不涉及连续场的完备化。
-/

namespace OMA.S_mo_168557_c2
open MeasureTheory
open scoped Real Topology
noncomputable section

instance circlePeriod : Fact (0 < 2 * π) := ⟨by positivity⟩
abbrev T := AddCircle (2 * π)
abbrev μ : Measure T := AddCircle.haarAddCircle
abbrev K := Lp ℂ 2 μ
abbrev Mode := ℤ × ℤ
abbrev Poly := Mode →₀ ℂ

def phase (r : ℝ) : ℂ := Circle.exp r

def potential (θ k : ℝ) (n : ℤ) : ℝ := 2 * Real.cos (k - 2 * π * θ * n)

def harper (θ k : ℝ) (c : ℤ → ℂ) (n : ℤ) : ℂ :=
  c (n - 1) + c (n + 1) + (potential θ k n : ℂ) * c n

def magnetic (θ : ℝ) (ψ : ℤ → ℤ → ℂ) (n m : ℤ) : ℂ :=
  ψ (n - 1) m + ψ (n + 1) m + phase (-(2 * π * θ * n)) * ψ n (m + 1) +
    phase (2 * π * θ * n) * ψ n (m - 1)

def bloch (k : ℝ) (c : ℤ → ℂ) (n m : ℤ) : ℂ := phase (k * m) * c n

def wave (p : Mode) (x y : ℝ) : ℂ :=
  phase (p.1 * x) * phase (-(p.2 : ℝ) * y)

def symbol (a : Poly) (x y : ℝ) : ℂ :=
  ∑ p ∈ a.support, a p * wave p x y

def poisson (θ : ℝ) (f g : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (θ : ℂ) * (deriv (fun u => f u y) x * deriv (g x) y -
    deriv (f x) y * deriv (fun u => g u y) x)

def twist (θ h : ℝ) (p q : Mode) : ℂ :=
  phase (h * (θ * ((p.1 : ℝ) * q.2 - (p.2 : ℝ) * q.1) / 2))

def starProd (θ h : ℝ) (a b : Poly) (x y : ℝ) : ℂ :=
  ∑ p ∈ a.support, ∑ q ∈ b.support, a p * b q * twist θ h p q * wave (p + q) x y

theorem main : ∀ θ : ℝ, Irrational θ →
    ∃ (W : ℝ → Mode → K ≃ₗᵢ[ℂ] K) (U V : K ≃ₗᵢ[ℂ] K) (H : ℝ → K →L[ℂ] K),
      U = W (2 * π) (1, 0) ∧ V = W (2 * π) (0, 1) ∧
      (∀ f : K, ∀ᵐ x ∂μ, U f x = (AddCircle.toCircle x : ℂ) * f x) ∧
      (∀ f : K, ∀ᵐ x ∂μ, V f x = f ((↑(-(2 * π * θ) : ℝ) : T) + x)) ∧
      (∀ f : K, U (V f) = phase (2 * π * θ) • V (U f)) ∧
      (∀ k : ℝ, H k = (U : K →L[ℂ] K) + (U : K →L[ℂ] K).adjoint +
        phase k • (V : K →L[ℂ] K) + phase (-k) • (V : K →L[ℂ] K).adjoint ∧
        (H k).adjoint = H k ∧
        ∀ (f : K) (n : ℤ), fourierBasis.repr (H k f) n =
          harper θ k (fourierBasis.repr f) n) ∧
      (∀ (k : ℝ) (c : ℤ → ℂ), magnetic θ (bloch k c) = bloch k (harper θ k c)) ∧
      (∀ d : ℤ, Function.Periodic (potential θ 0) d → d = 0) ∧
      (∀ (h : ℝ) (p q : Mode) (f : K),
        W h p (W h q f) = twist θ h p q • W h (p + q) f) ∧
      (∀ (h : ℝ) (p q r : Mode), twist θ h p q * twist θ h (p + q) r =
        twist θ h q r * twist θ h p (q + r)) ∧
      (∀ (a b : Poly) (x y : ℝ),
        starProd θ 0 a b x y = symbol a x y * symbol b x y ∧
        HasDerivAt (fun h => starProd θ h a b x y - starProd θ h b a x y)
          (Complex.I * poisson θ (symbol a) (symbol b) x y) 0 ∧
        Asymptotics.IsBigO (𝓝 (0 : ℝ))
          (fun h => starProd θ h a b x y - starProd θ h b a x y -
            (h : ℂ) * (Complex.I * poisson θ (symbol a) (symbol b) x y))
          (fun h => h ^ 2)) := by sorry

end
end OMA.S_mo_168557_c2
