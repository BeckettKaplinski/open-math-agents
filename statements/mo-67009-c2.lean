-- corrects: mo-67009
import Mathlib

/-!
# 有限维表示的自同态空间与零化理想的直和补

原题 https://mathoverflow.net/questions/67009

对每个表示单独给出充要条件。对任意群，任一自同态的共轭轨道的仿射包
应当恰含一个与群作用交换的自同态。一般 Hopf 代数中，仿射轨道由余单位
取值为 1 的元素作用得到。判据不要求群有限，也不要求代数半单。
-/

namespace OMA.S_mo_67009_c2

open Coalgebra HopfAlgebra
open scoped TensorProduct

variable {k H V : Type} [Field k] [Ring H] [HopfAlgebra k H]
  [AddCommGroup V] [Module k V] (ρ : H →ₐ[k] Module.End k V)

/-- 将 a ⊗ b 作用在 f 上得到 ρ(S(a)) ∘ f ∘ ρ(b)。 -/
noncomputable def tensorAct : H ⊗[k] H →ₗ[k] Module.End k (Module.End k V) :=
  TensorProduct.lift <|
    (LinearMap.mul k (Module.End k (Module.End k V))).compl₁₂
      (LinearMap.mul k (Module.End k V) ∘ₗ ρ.toLinearMap ∘ₗ antipode k)
      ((LinearMap.mul k (Module.End k V)).flip ∘ₗ ρ.toLinearMap)

/-- 原题的右作用，其中 h 的两个张量分量来自余乘法。 -/
noncomputable def act : H →ₗ[k] Module.End k (Module.End k V) :=
  tensorAct ρ ∘ₗ comul

/-- 右作用对应的反向乘法由对代数编码。 -/
noncomputable def actionHom : H →ₐ[k] (Module.End k (Module.End k V))ᵐᵒᵖ :=
  AlgHom.ofLinearMap ((MulOpposite.opLinearEquiv k).toLinearMap ∘ₗ act ρ)
    (by
      apply MulOpposite.unop_injective
      change act ρ 1 = 1
      rw [act, LinearMap.comp_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      apply LinearMap.ext
      intro f
      change ρ (antipode k 1) * (f * ρ 1) = f
      rw [antipode_one, map_one, mul_one, one_mul])
    (by
      have hm (x y : H ⊗[k] H) :
          tensorAct ρ (x * y) = tensorAct ρ y * tensorAct ρ x := by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add _ _ ha hb => rw [add_mul, map_add, ha, hb, map_add, mul_add]
        | tmul a b =>
          induction y using TensorProduct.induction_on with
          | zero => simp
          | add _ _ ha hb => rw [mul_add, map_add, ha, hb, map_add, add_mul]
          | tmul c d =>
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            apply LinearMap.ext
            intro f
            change ρ (antipode k (a * c)) * (f * ρ (b * d)) =
              ρ (antipode k c) * (ρ (antipode k a) * (f * ρ b) * ρ d)
            rw [antipode_mul_antidistrib, map_mul, map_mul]
            simp only [mul_assoc]
      intro x y
      apply MulOpposite.unop_injective
      change act ρ (x * y) = act ρ y * act ρ x
      simp only [act, LinearMap.comp_apply, Bialgebra.comul_mul, hm])

noncomputable def annEnd : TwoSidedIdeal H :=
  TwoSidedIdeal.ker (actionHom ρ).toRingHom

abbrev QuotAlg := (annEnd ρ).ringCon.Quotient

/-- J 在商映射下的原像条件唯一刻画 Ann(I)，其中 I = k · id_V。 -/
def Splits : Prop :=
  ∃ L J : TwoSidedIdeal (QuotAlg ρ),
    (∀ h : H, (annEnd ρ).ringCon.mk' h ∈ J ↔ act ρ h LinearMap.id = 0) ∧
      IsCompl L J

def IsFixed (p : Module.End k V) : Prop :=
  ∀ h : H, act ρ h p = counit (R := k) h • p

def OrbitCriterion : Prop :=
  ∀ f : Module.End k V, ∃! p : Module.End k V,
    IsFixed ρ p ∧ ∃ h : H, counit (R := k) h = 1 ∧ act ρ h f = p

def conjugate {G : Type} [Group G] (σ : Representation k G V)
    (f : Module.End k V) (g : G) : Module.End k V :=
  σ g⁻¹ * f * σ g

theorem main :
    (∀ (k H V : Type) [Field k] [Ring H] [HopfAlgebra k H]
      [AddCommGroup V] [Module k V] [Module.Finite k V]
      (ρ : H →ₐ[k] Module.End k V), Splits ρ ↔ OrbitCriterion ρ) ∧
    (∀ (k G V : Type) [Field k] [Group G]
      [AddCommGroup V] [Module k V] [Module.Finite k V]
      (σ : Representation k G V), Splits σ.asAlgebraHom ↔
        ∀ f : Module.End k V, ∃! p : Module.End k V,
          (∀ g : G, Commute p (σ g)) ∧
            p ∈ affineSpan k (Set.range (conjugate σ f))) := by sorry

end OMA.S_mo_67009_c2
