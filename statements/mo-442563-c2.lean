-- corrects: mo-442563
import Mathlib

/-!
原题 https://mathoverflow.net/questions/442563 已将问题化为仿射图册上的下降。
取函数上的左作用 ρ，则点作用 g 的拉回为 σ = ρ(g⁻¹)。
在箭头空间 G × Spec A 上，两个拉回模都是有限乘积 Mᴳ（作为加法群）。
第二个拉回在 g 分量用 m ⊗ b ↦ σ⁻¹(b) • m 识别，逆为 m ↦ m ⊗ 1。
因此乘积环元素 b 在目标上的标量作用为 ρ(g)(b g)。
下面直接写出整个乘积环上的线性条件。三重纤维积上先走 h 再走 g，
余循环等式在从 M 拉回的生成元上检验。
-/

namespace OMA.S_mo_442563_c2

variable {k A G : Type} [Field k] [CommRing A] [Algebra k A] [Group G]

def Descent (ρ : G →* (A ≃ₐ[k] A)) (M : Type) [AddCommGroup M] [Module A M] :=
  { d : (G → M) ≃+ (G → M) //
    (∀ (b : G → A) (x : G → M),
      d (fun i => b i • x i) = fun i => ρ i (b i) • d x i) ∧
    (∀ (g h : G) (m : M),
      d (fun _ => m) (g * h) = d (fun _ => d (fun _ => m) h) g) }

def Equivariant (ρ : G →* (A ≃ₐ[k] A)) (M : Type) [AddCommGroup M] [Module A M] :=
  { r : G → (M ≃+ M) //
    (∀ g (a : A) (m : M), r g (a • m) = ρ g a • r g m) ∧
    r 1 = AddEquiv.refl M ∧ ∀ g h, r (g * h) = (r h).trans (r g) }

/-- 对每个图册上的模给出显式双射，且任意线性映射满足下降相容性当且仅当它等变。 -/
theorem main : ∀ (k A G : Type) [Field k] [CommRing A] [Algebra k A]
    [Group G] [Fintype G] (ρ : G →* (A ≃ₐ[k] A)),
    ∃ E : ∀ (M : Type) [AddCommGroup M] [Module A M], Descent ρ M ≃ Equivariant ρ M,
      (∀ (M : Type) [AddCommGroup M] [Module A M] (d : Descent ρ M) (x : G → M) (g : G),
        d.val x g = (E M d).val g (x g)) ∧
      (∀ (M N : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
        (d : Descent ρ M) (e : Descent ρ N) (f : M →ₗ[A] N),
        (∀ x : G → M, (fun i => f (d.val x i)) = e.val (fun i => f (x i))) ↔
        ∀ g m, f ((E M d).val g m) = (E N e).val g (f m)) := by
  sorry

end OMA.S_mo_442563_c2
