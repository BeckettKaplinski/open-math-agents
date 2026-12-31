-- corrects: mo-46692
import Mathlib

/-!
# Banach 空间单位球面上的 Hessian 度量

原题 https://mathoverflow.net/questions/46692 的严格凸性按 Banach 空间的通常含义理解。
二维 ℓ⁴ 的例子表明，此时 Legendre 映射的微分仍可退化。在去掉原点后，dL 总是双射。
它是微分同胚当且仅当 Hessian 在每一点的球面切空间上正定。

对球面上的 C² 曲线，采用动能的受约束 Euler–Lagrange 方程定义仿射参数测地线。
记 p = dL ∘ γ，则测地线恰好满足 p″ + g(γ)(γ″, ·) = −2 g(γ)(γ′, γ′) p。
速度恒定，因此弧长由初速度和参数区间长度决定。退化时同样的等式刻画动能泛函的
驻曲线，此时长度公式按半正定形式计算。
-/

open scoped ContDiff Topology
open Metric

namespace OMA.S_mo_46692_c2

noncomputable section

def SmoothNorm (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∀ q : V, q ≠ 0 → ContDiffAt ℝ ∞ (fun x : V => ‖x‖) q

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def L (q : V) : ℝ := ‖q‖ ^ 2 / 2

def legendre (q : V) : V →L[ℝ] ℝ := fderiv ℝ L q

/-- 在去掉零点的空间和对偶空间之间，Legendre 映射及其逆均光滑。 -/
def LegendreDiffeo (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  Set.MapsTo legendre {x : E | x ≠ 0} {p | p ≠ 0} ∧
  ContDiffOn ℝ ∞ legendre {x : E | x ≠ 0} ∧
  ∃ F : (E →L[ℝ] ℝ) → E, Set.MapsTo F {p | p ≠ 0} {x | x ≠ 0} ∧
    Set.InvOn F legendre {x | x ≠ 0} {p | p ≠ 0} ∧ ContDiffOn ℝ ∞ F {p | p ≠ 0}

def g (q : V) : V →L[ℝ] V →L[ℝ] ℝ := fderiv ℝ legendre q

/-- 在单位球面上，切空间是水平集 L = 1/2 的切空间。 -/
def tangent (q : V) : Submodule ℝ V := (legendre q).ker

def kinetic (q v : V) : ℝ := g q v v / 2

def speedSq (γ : ℝ → V) (t : ℝ) : ℝ := g (γ t) (deriv γ t) (deriv γ t)

def arcLength (γ : ℝ → V) (a b : ℝ) : ℝ :=
  ∫ t in a..b, Real.sqrt (speedSq γ t)

/-- 对球面曲线，动量的导数与动能对位置的微分之差在所有切向量上为零。 -/
def IsGeodesic (γ : ℝ → V) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ u ∈ tangent (γ t),
    deriv (fun s => fderiv ℝ (kinetic (γ s)) (deriv γ s)) t u =
      fderiv ℝ (fun x => kinetic x (deriv γ t)) (γ t) u

scoped instance : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩

abbrev FourPlane := PiLp 4 (fun _ : Fin 2 => ℝ)

/-- 严格凸光滑范数的退化反例、一般正定性判据、原曲线与 Legendre 像的
加速度方程，以及任意测地线段从初速度算出的长度。 -/
theorem main :
    (StrictConvexSpace ℝ FourPlane ∧ SmoothNorm FourPlane ∧ ¬ LegendreDiffeo FourPlane ∧
      ∃ q ∈ sphere (0 : FourPlane) 1, ∃ v ∈ tangent q, v ≠ 0 ∧ g q v v = 0) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E], SmoothNorm E →
      Set.BijOn legendre {x : E | x ≠ 0} {p | p ≠ 0} ∧
      (LegendreDiffeo E ↔ ∀ q ∈ sphere (0 : E) 1, ∀ v ∈ tangent q, v ≠ 0 → 0 < g q v v) ∧
      (∀ q ∈ sphere (0 : E) 1,
        ContDiffAt ℝ ∞ g q ∧ legendre q q = 1 ∧
        (∀ v : E, v ∈ tangent q ↔ ∃ c : ℝ → E, c 0 = q ∧ HasDerivAt c v 0 ∧
          ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ sphere 0 1) ∧
        (∀ u v : E, g q u v = g q v u) ∧ (∀ u : E, 0 ≤ g q u u) ∧
        ((∀ v ∈ tangent q, v ≠ 0 → 0 < g q v v) ↔ Function.Injective (g q))) ∧
      ∀ (I : Set ℝ), IsOpen I → Convex ℝ I →
        ∀ γ : ℝ → E, ContDiffOn ℝ 2 γ I → Set.MapsTo γ I (sphere 0 1) →
        (IsGeodesic γ I ↔ ∀ t ∈ I,
          deriv (deriv (legendre ∘ γ)) t + g (γ t) (deriv (deriv γ) t) =
            (-2 * speedSq γ t) • legendre (γ t)) ∧
        (IsGeodesic γ I → ∀ a ∈ I, ∀ b ∈ I, a ≤ b →
          arcLength γ a b = (b - a) * Real.sqrt (speedSq γ a)) := by sorry

end

end OMA.S_mo_46692_c2
