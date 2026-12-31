-- corrects: mo-237449
import Mathlib

/-!
MathOverflow 237449. 用环自身的自同态判别多项式环。变量集可以任意指定，
包括有限集和空集。右侧只要求每个赋值能延拓，不预设延拓唯一或生成元代数无关。
-/
namespace OMA.S_mo_237449_c2

theorem main : ∀ (R σ : Type) [Ring R],
    (∃ (K : Type) (_ : Field K), Nonempty (MvPolynomial σ K ≃+* R)) ↔
    (∀ a b : R, a * b = b * a) ∧ IsDomain R ∧ (Nonempty σ → Infinite R) ∧
    ∃ (K : Type) (_ : Field K) (ι : K →+* R) (x : σ → R),
      Subring.closure (Set.range ι ∪ Set.range x) = ⊤ ∧
      ∀ y : σ → R, ∃ f : R →+* R, (∀ c, f (ι c) = ι c) ∧ ∀ i, f (x i) = y i := by sorry

end OMA.S_mo_237449_c2
