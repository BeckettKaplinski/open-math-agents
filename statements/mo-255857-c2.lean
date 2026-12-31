-- corrects: mo-255857
import Mathlib

/-!
# Weyl 乘积渐近逆的闭式系数

原题 https://mathoverflow.net/questions/255857/inverse-of-pseudo-differential-operator

取标准半经典坐标，h 放在 Weyl 乘积中。采用双相空间上的精确演化定义
a ♯ₕ b = diag* exp(hG) (a ⊗ b)，参见 Zworski, Semiclassical Analysis,
§4.3–4.4。给定的演化满足初值条件和一阶方程 U' = U G，作用在
所有导数有界的光滑符号上。这里要求的是演化在紧时间区间上的有界性，
没有预设任何渐近展开。仅在 S⁰ 上使用 U，域外赋值任意。

对每个 n 独立地枚举 n 的全部有序正整数分拆。每项为微分算子的有序乘积
作用在 1/a 上，不调用任何较低阶的逆系数。对任意光滑无零点 a 给出
各阶恒等式。对一致椭圆的 S⁰ 符号给出每个导数的一致解析余项估计。
-/
namespace OMA.S_mo_255857_c2
open scoped ContDiff
noncomputable section

abbrev Phase (d : ℕ) := (Fin d → ℝ) × (Fin d → ℝ)
abbrev DoublePhase (d : ℕ) := Phase d × Phase d

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

def smoothSpace : Submodule ℂ (E → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : E => (0 : ℂ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change ContDiff ℝ ∞ f at hf
    exact (contDiff_const (c := c)).mul hf

abbrev Sm := ↥(smoothSpace E)

variable {E} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def constS (c : ℂ) : Sm E := ⟨fun _ => c, by change ContDiff ℝ ∞ _; exact contDiff_const⟩

def times (a : Sm E) : Module.End ℂ (Sm E) where
  toFun b := ⟨a.val * b.val, (show ContDiff ℝ ∞ a.val from a.property).mul (show ContDiff ℝ ∞ b.val from b.property)⟩
  map_add' b c := by apply Subtype.ext; exact mul_add _ _ _
  map_smul' r b := by
    apply Subtype.ext
    funext x
    exact mul_left_comm (a.val x) r (b.val x)

def pull (L : E →L[ℝ] F) : Sm F →ₗ[ℂ] Sm E where
  toFun f := ⟨f.val ∘ L, (show ContDiff ℝ ∞ f.val from f.property).comp L.contDiff⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def D (v : E) : Module.End ℂ (Sm E) where
  toFun f := ⟨fun z => fderiv ℝ f.val z v,
    ((show ContDiff ℝ ∞ f.val from f.property).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩
  map_add' f g := by
    apply Subtype.ext
    funext z
    change fderiv ℝ (f.val + g.val) z v = _
    rw [fderiv_add ((show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp) z) ((show ContDiff ℝ ∞ g.val from g.property).differentiable (by simp) z)]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext z
    change fderiv ℝ (fun y => c * f.val y) z v = _
    rw [fderiv_const_mul ((show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp) z)]
    rfl

def jet : List E → Module.End ℂ (Sm E)
  | [] => LinearMap.id
  | v :: vs => (jet vs).comp (D v)

def S0 (f : Sm E) : Prop :=
  ∀ vs : List E, ∃ C : ℝ, ∀ z, ‖(jet vs f).val z‖ ≤ C

def recip (a : Sm E) (ha : ∀ z, a.val z ≠ 0) : Sm E :=
  ⟨fun z => (a.val z)⁻¹, (show ContDiff ℝ ∞ a.val from a.property).inv ha⟩

variable {d : ℕ}

def xdir (j : Fin d) : Phase d := (Pi.single j 1, 0)
def pdir (j : Fin d) : Phase d := (0, Pi.single j 1)

def generator (d : ℕ) : Module.End ℂ (Sm (DoublePhase d)) :=
  (Complex.I / 2) • ∑ j : Fin d,
    ((D (xdir j, (0 : Phase d))).comp (D (0, pdir j)) -
     (D (pdir j, (0 : Phase d))).comp (D (0, xdir j)))

def tensor (a : Sm (Phase d)) : Sm (Phase d) →ₗ[ℂ] Sm (DoublePhase d) :=
  (times (pull (ContinuousLinearMap.fst ℝ _ _) a)).comp
    (pull (ContinuousLinearMap.snd ℝ _ _))

def diagonal (d : ℕ) : Phase d →L[ℝ] DoublePhase d :=
  (ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _)

def moyal (a : Sm (Phase d)) (k : ℕ) : Module.End ℂ (Sm (Phase d)) :=
  (k.factorial : ℂ)⁻¹ • (pull (diagonal d)).comp (((generator d) ^ k).comp (tensor a))

def factor (a u : Sm (Phase d)) (k : ℕ) : Module.End ℂ (Sm (Phase d)) :=
  -(times u).comp (moyal a k)

def coeff (a u : Sm (Phase d)) (n : ℕ) : Sm (Phase d) :=
  ∑ p : Composition n, (p.blocks.map (factor a u)).prod u

def truncation (a u : Sm (Phase d)) (N : ℕ) (h : ℝ) : Sm (Phase d) :=
  ∑ n ∈ Finset.range (N + 1), (h : ℂ) ^ n • coeff a u n

abbrev Evolution (d : ℕ) := ℝ → Sm (DoublePhase d) → Sm (DoublePhase d)

def WeylEvolution (U : Evolution d) : Prop :=
  (∀ f, S0 f → U 0 f = f) ∧
  (∀ t c f g, S0 f → S0 g → U t ((c : ℂ) • f + g) = c • U t f + U t g) ∧
  (∀ f, S0 f → ∀ vs : List (DoublePhase d), ∀ t z,
    HasDerivAt (fun s => (jet vs (U s f)).val z)
      ((jet vs (U t (generator d f))).val z) t) ∧
  (∀ f, S0 f → ∀ vs : List (DoublePhase d), ∃ C : ℝ,
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, ‖(jet vs (U t f)).val z‖ ≤ C)

def sharp (U : Evolution d) (h : ℝ) (a b : Sm (Phase d)) : Sm (Phase d) :=
  pull (diagonal d) (U h (tensor a b))

theorem main : ∀ (d : ℕ), 0 < d → ∀ (a : Sm (Phase d)) (ha : ∀ z, a.val z ≠ 0),
    let u := recip a ha
    (∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), moyal a k (coeff a u (n - k))) =
      if n = 0 then constS 1 else 0) ∧
    (S0 a → (∃ δ : ℝ, 0 < δ ∧ ∀ z, δ ≤ ‖a.val z‖) →
      (∀ n, S0 (coeff a u n)) ∧
      ∀ (U : Evolution d), WeylEvolution U → ∀ (N : ℕ) (vs : List (Phase d)),
        ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Icc (0 : ℝ) 1, ∀ z : Phase d,
          ‖(jet vs (sharp U h a (truncation a u N h) - constS 1)).val z‖ ≤
            C * h ^ (N + 1)) := by sorry

end
end OMA.S_mo_255857_c2
