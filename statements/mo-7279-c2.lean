-- corrects: mo-7279
import Mathlib

/-!
MathOverflow 7279, Leonid Positselski. Two independent sufficient conditions
for left modules over an associative ring. The first uses the author's answer
(the extension argument does not require left coherence). The second uses the
right coherent case in the question. Both conclusions concern the dimensions
of the actual sum and product.
-/
namespace OMA.S_mo_7279_c2

def InjDimLE (R : Type) [Ring R] : ℕ → (M : Type) → [AddCommGroup M] → [Module R M] → Prop
  | 0, M, _, _ => Module.Injective R M
  | n + 1, M, _, _ =>
    ∃ (I : Type) (_ : AddCommGroup I) (_ : Module R I) (f : M →ₗ[R] I),
      Function.Injective f ∧ Module.Injective R I ∧ InjDimLE R n (I ⧸ LinearMap.range f)

def ProjDimLE (R : Type) [Ring R] : ℕ → (M : Type) → [AddCommGroup M] → [Module R M] → Prop
  | 0, M, _, _ => Module.Projective R M
  | n + 1, M, _, _ =>
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module R P) (f : P →ₗ[R] M),
      Function.Surjective f ∧ Module.Projective R P ∧ ProjDimLE R n (LinearMap.ker f)

/-- FP-injectivity via extension from finitely generated submodules of finite free modules. -/
def FPInjective (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (n : ℕ) (K : Submodule R (Fin n → R)), K.FG → ∀ f : K →ₗ[R] M,
    ∃ g : (Fin n → R) →ₗ[R] M, g.comp K.subtype = f

/-- Right coherence in dual form. Dualizing a finite left presentation gives
a kernel of a map between finite free right modules, and every such kernel arises this way. -/
def RightCoherent (R : Type) [Ring R] : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Module R A] [Module.FinitePresentation R A],
    Module.Finite Rᵐᵒᵖ (A →ₗ[R] R)

/-- The finite presentation factorization criterion for flatness of a left module. -/
def FlatLeft (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Module R A] [Module.FinitePresentation R A]
    (f : A →ₗ[R] M), ∃ (n : ℕ) (u : A →ₗ[R] (Fin n → R)) (v : (Fin n → R) →ₗ[R] M),
      v.comp u = f

theorem main : ∀ (R : Type) [Ring R],
    ((∀ (X : Type) [AddCommGroup X] [Module R X], FPInjective R X → ∃ d, InjDimLE R d X) →
      ∀ (M : ℕ → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
        (∀ i, Module.Injective R (M i)) → ∃ d, InjDimLE R d (DirectSum ℕ M)) ∧
    (RightCoherent R →
      (∀ (X : Type) [AddCommGroup X] [Module R X], FlatLeft R X → ∃ d, ProjDimLE R d X) →
      ∀ (M : ℕ → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
        (∀ i, Module.Projective R (M i)) → ∃ d, ProjDimLE R d (∀ i, M i)) := by
  sorry

end OMA.S_mo_7279_c2
