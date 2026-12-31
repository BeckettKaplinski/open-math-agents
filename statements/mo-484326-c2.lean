-- corrects: mo-484326
import Mathlib

/-!
# 缝合与商上链复形的一阶上同调

原题 https://mathoverflow.net/questions/484326 ，采用 Z. M 的回答给出的分次。
点、边和三角形允许顶点重合，连续上链分别位于 0、1、2 次。
小量子空间要求对整个单形一致地为 o(跨度)，并在跨度为零处消失，
因此它在 0 次为零。这里只需计算一阶上同调所涉及的三项。

缝合的原函数以 f(0) = 0 规范化。原帖的临界小量条件下，
上同调解释成立，但消失性本身有实值反例。
-/

namespace OMA.S_mo_484326_c2

noncomputable section

abbrev Point (T : ℝ) := Set.Icc (0 : ℝ) T
abbrev Edge (T : ℝ) := {p : Point T × Point T // p.1 ≤ p.2}
abbrev Triangle (T : ℝ) :=
  {p : Point T × Point T × Point T // p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2}

def span₁ {T : ℝ} (p : Edge T) : ℝ := p.val.2.val - p.val.1.val
def span₂ {T : ℝ} (p : Triangle T) : ℝ := p.val.2.2.val - p.val.1.val

variable (T : ℝ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- 一致小量，包括对角线上的零值条件。 -/
def small {X : Type} [TopologicalSpace X] (w : X → ℝ) : Submodule ℝ C(X, V) where
  carrier := {r | ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ p : X, w p ≤ δ → ‖r p‖ ≤ ε * |w p|}
  zero_mem' := by
    intro ε hε
    exact ⟨1, one_pos, fun p _ => by simp only [ContinuousMap.zero_apply, norm_zero]; positivity⟩
  add_mem' := by
    intro r s hr hs ε hε
    obtain ⟨a, ha, hra⟩ := hr (ε / 2) (half_pos hε)
    obtain ⟨b, hb, hsb⟩ := hs (ε / 2) (half_pos hε)
    refine ⟨min a b, lt_min ha hb, fun p hp => ?_⟩
    rw [ContinuousMap.add_apply]
    exact (norm_add_le _ _).trans ((add_le_add (hra p (le_min_iff.mp hp).1)
      (hsb p (le_min_iff.mp hp).2)).trans_eq (by ring))
  smul_mem' := by
    intro c r hr ε hε
    have hc : 0 < ‖c‖ + 1 := by positivity
    obtain ⟨a, ha, hra⟩ := hr (ε / (‖c‖ + 1)) (div_pos hε hc)
    refine ⟨a, ha, fun p hp => ?_⟩
    rw [ContinuousMap.smul_apply, norm_smul]
    calc
      _ ≤ (‖c‖ + 1) * (ε / (‖c‖ + 1) * |w p|) :=
        mul_le_mul (by linarith) (hra p hp) (norm_nonneg _) hc.le
      _ = ε * |w p| := by rw [← mul_assoc, mul_div_cancel₀ _ hc.ne']

abbrev L₁ := small V (@span₁ T)
abbrev L₂ := small V (@span₂ T)

/-- 点上的上链取增量。 -/
def d₀ : C(Point T, V) →ₗ[ℝ] C(Edge T, V) where
  toFun f := ⟨fun p => f p.val.2 - f p.val.1, by fun_prop⟩
  map_add' f g := by ext p; simp; abel
  map_smul' c f := by ext p; simp [smul_sub]

/-- 取原帖的符号约定，长边减去两条短边。 -/
def d₁ : C(Edge T, V) →ₗ[ℝ] C(Triangle T, V) where
  toFun g := ⟨fun p =>
    g ⟨(p.val.1, p.val.2.2), p.property.1.trans p.property.2⟩ -
    g ⟨(p.val.1, p.val.2.1), p.property.1⟩ -
    g ⟨(p.val.2.1, p.val.2.2), p.property.2⟩, by fun_prop⟩
  map_add' g h := by ext p; simp; abel
  map_smul' c g := by ext p; simp [smul_sub]

abbrev Q₁ := C(Edge T, V) ⧸ L₁ T V
abbrev Q₂ := C(Triangle T, V) ⧸ L₂ T V
def D₀ : C(Point T, V) →ₗ[ℝ] Q₁ T V := (L₁ T V).mkQ.comp (d₀ T V)

/-- 商复形在 1 次的上同调，核模掉落在核中的像。 -/
abbrev HOne (D : Q₁ T V →ₗ[ℝ] Q₂ T V) :=
  (LinearMap.ker D) ⧸ ((LinearMap.range (D₀ T V)).comap (LinearMap.ker D).subtype)

def Sews (hT : 0 ≤ T) (g : C(Edge T, V)) (f : C(Point T, V)) : Prop :=
  f ⟨0, le_rfl, hT⟩ = 0 ∧ g - d₀ T V f ∈ L₁ T V

/-- 小量构成子复形。商复形上的闭性和恰当性分别对应近似闭性和
可缝合性。一阶上同调消失等价于双向缝合命题。最后给出临界情形的障碍。 -/
theorem main :
    (∀ (T : ℝ) (hT : 0 ≤ T) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V],
      (∀ r ∈ L₁ T V, d₁ T V r ∈ L₂ T V) ∧
      ∃ D : Q₁ T V →ₗ[ℝ] Q₂ T V,
        (∀ g, D ((L₁ T V).mkQ g) = (L₂ T V).mkQ (d₁ T V g)) ∧
        D.comp (D₀ T V) = 0 ∧
        (∀ g, (L₁ T V).mkQ g ∈ LinearMap.range (D₀ T V) ↔
          ∃! f, Sews T V hT g f) ∧
        (Subsingleton (HOne T V D) ↔
          ∀ g, d₁ T V g ∈ L₂ T V ↔ ∃! f, Sews T V hT g f)) ∧
    (∃ g : C(Edge 1, ℝ), d₁ 1 ℝ g ∈ L₂ 1 ℝ ∧
      ∀ f : C(Point 1, ℝ), g - d₀ 1 ℝ f ∉ L₁ 1 ℝ) := by
  sorry

end

end OMA.S_mo_484326_c2
