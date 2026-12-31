-- corrects: mo-56223
import Mathlib

/-!
MathOverflow 56223
https://mathoverflow.net/questions/56223

在实 Hilbert 空间上构造一种广义函数。每个有限向量集给出其张成空间上的
分布（光滑紧支撑测试函数上的连续线性泛函）。若两个分布族在包含某个固定有限集的所有阶段相等，就把它们
视为相同。任何有限组方向都能同时进入这些子空间，且此后正交投影保持它们。
因此可把每个方向的分布导数定义在同一个商空间上，无需无穷维 Lebesgue 测度。

连续泛函线性嵌入这个空间。方向导数由测试函数导数的负转置给出，并与经典
Fréchet 导数相容。每个阶段把平移向量投影到该子空间，在整个 Hilbert 空间上
得到光滑的标量配对。所有混合 Fréchet 导数的分布族在商中恰好等于依次施加
广义方向导数的结果。对任意非零 h，泛函 x ↦ |⟪h,x⟫| 在原点不可微，
它沿 h 的广义导数无法由连续泛函表示。
Taylor 等式成立于商空间中，积分余项通过各阶段的测试配对表述。
这里只给出有限阶弱展开，不要求原泛函可微，也不主张逐点级数收敛。
-/

namespace OMA.S_mo_56223_c2

open Filter MeasureTheory TopologicalSpace LineDeriv
open scoped Distributions ContDiff

noncomputable section

abbrev Test (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] :=
  𝓓((⊤ : Opens H), ℝ)

abbrev DistSpace (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] :=
  𝓓'((⊤ : Opens H), ℝ)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev plane (s : Finset E) := Submodule.span ℝ (s : Set E)

abbrev Family (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  (s : Finset E) → DistSpace (plane s)

def vanishing (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submodule ℝ (Family E) where
  carrier T := ∀ᶠ s in atTop, T s = 0
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := fun {_ _} h k => (h.and k).mono fun _ e => by
    rw [Pi.add_apply, e.1, e.2, add_zero]
  smul_mem' := fun c _ h => h.mono fun _ e => by rw [Pi.smul_apply, e, smul_zero]

abbrev Generalized (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Family E ⧸ vanishing E

def cls : Family E →ₗ[ℝ] Generalized E := (vanishing E).mkQ

def shift (f : C(E, ℝ)) (h : E) : C(E, ℝ) :=
  ⟨fun x => f (x + h), f.continuous.comp (continuous_id.add continuous_const)⟩

def classicalD (f : C(E, ℝ)) (hf : ContDiff ℝ 1 f) (h : E) : C(E, ℝ) :=
  ⟨fun x => fderiv ℝ f x h, (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const⟩

def stageD (h : E) (T : Family E) : Family E :=
  fun s => ∂_{(plane s).orthogonalProjectionOnto h} (T s)

def pairing (R : C(E, ℝ) →ₗ[ℝ] Family E) (f : C(E, ℝ)) (s : Finset E)
    (φ : Test (plane s)) (y : E) : ℝ :=
  R (shift f ((plane s).starProjection y)) s φ

def cusp (h : E) : C(E, ℝ) :=
  ⟨fun x => |innerSL ℝ h x|, (innerSL ℝ h).continuous.abs⟩

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E] [BorelSpace E],
    ∃ (R : C(E, ℝ) →ₗ[ℝ] Family E)
      (D : E →ₗ[ℝ] Module.End ℝ (Generalized E)),
      (∀ f s φ, R f s φ = ∫ x : plane s, φ x * f (x : E)) ∧
      Function.Injective (cls.comp R) ∧
      (∀ h T, D h (cls T) = cls (stageD h T)) ∧
      (∀ (f : C(E, ℝ)) (hf : ContDiff ℝ 1 f) h,
        D h (cls (R f)) = cls (R (classicalD f hf h))) ∧
      (∀ h : E, h ≠ 0 → ¬ DifferentiableAt ℝ (cusp h) 0 ∧
        ∀ g : C(E, ℝ), D h (cls (R (cusp h))) ≠ cls (R g)) ∧
      (∀ f s φ, ContDiff ℝ ∞ (pairing R f s φ)) ∧
      (∀ (f : C(E, ℝ)) (y : E) (k : ℕ) (v : Fin k → E), ∃ J : Family E,
        cls J = (List.ofFn v).foldl (fun T h => D h T) (cls (R (shift f y))) ∧
        ∀ s φ, J s φ = iteratedFDeriv ℝ k (pairing R f s φ) y v) ∧
      (∀ (f : C(E, ℝ)) (h : E) (n : ℕ), ∃ W : Family E,
        cls (R (shift f h)) =
          (∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ • (D h)^[k] (cls (R f))) +
          cls W ∧
        ∀ (s : Finset E), h ∈ plane s → ∀ φ : Test (plane s),
          W s φ = (n.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
            (1 - t)^n • ((stageD h)^[n+1] (R (shift f (t • h)))) s φ) := by sorry

end
end OMA.S_mo_56223_c2
