import OMAStatements.S_mo_458472
import Mathlib

-- Source: Qwert Otto, https://mathoverflow.net/questions/458472
-- Source: V. Ginzburg, https://arxiv.org/abs/math/0506603, §18.4 (opposite kernel sign)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/99f2098de859a48bd80744b7a36c1f4b812ffba1/proofs/mo-458472.lean

open OMA.S_mo_458472
open scoped TensorProduct
universe u

section
variable {K A M : Type u} [CommRing K] [Ring A] [Algebra K A]
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]

private theorem tm (a : A) (m : M) : mult K A M (a ⊗ₜ[K] m) = a • m := rfl

private def j : M →ₗ[K] A ⊗[K] M := TensorProduct.mk K A M 1

private theorem cs : HasConnection K A M ↔ Splits K A M := by
  constructor
  · rintro ⟨D, hz, hD⟩
    let S := j - D
    refine ⟨{ toFun := S, map_add' := map_add S, map_smul' := ?_ }, ?_⟩
    · intro a m
      simp [S, j, hD, smul_sub, TensorProduct.smul_tmul']
      abel
    · intro m
      simp [S, j, tm, hz]
  · rintro ⟨s, hs⟩
    refine ⟨j - s.restrictScalars K, ?_, ?_⟩
    · intro m
      simp [j, tm, hs]
    · intro a m
      simp [j, smul_sub, TensorProduct.smul_tmul']

section
variable {X Y : Type u}
  [AddCommGroup X] [Module A X] [Module K X] [IsScalarTower K A X]
  [AddCommGroup Y] [Module A Y] [Module K Y] [IsScalarTower K A Y]

private def mapA (g : M →ₗ[K] X) : A ⊗[K] M →ₗ[A] A ⊗[K] X :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id g

-- A base-linear lift on generators induces an A-linear lift on the tensor product.
private theorem naturalMult (p : X →ₗ[A] Y) (f : M →ₗ[A] Y) (g : M →ₗ[K] X)
    (h : ∀ m, p (g m) = f m) (x : A ⊗[K] M) :
    p (mult K A X (mapA (A := A) g x)) = f (mult K A M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp [mapA, tm, h]
  | add x y hx hy => simp [hx, hy]
end

private theorem sr : Splits K A M ↔ RelativeProjective K A M := by
  constructor
  · rintro ⟨s, hs⟩ X Y _ _ _ _ _ _ _ _ p f ⟨t, ht⟩
    let g := t.comp (f.restrictScalars K)
    refine ⟨(mult K A X).comp ((mapA (A := A) g).comp s), fun m => ?_⟩
    exact (naturalMult p f g (fun m => ht (f m)) (s m)).trans (congrArg f (hs m))
  · intro h
    exact h (A ⊗[K] M) M (mult K A M) LinearMap.id
      ⟨j, fun m => one_smul A m⟩

end

private theorem fieldCase {K A M : Type u} [Field K] [Ring A] [Algebra K A]
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M] :
  HasConnection K A M ↔ Module.Projective A M := by
  rw [cs, sr]
  constructor
  · intro h
    apply Module.Projective.of_lifting_property
    intro X Y _ _ _ _ p f hp
    letI : Module K X := Module.compHom X (algebraMap K A)
    letI : Module K Y := Module.compHom Y (algebraMap K A)
    letI : IsScalarTower K A X := IsScalarTower.of_compHom K A X
    letI : IsScalarTower K A Y := IsScalarTower.of_compHom K A Y
    obtain ⟨t, ht⟩ := (p.restrictScalars K).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
    obtain ⟨g, hg⟩ := h X Y p f ⟨t, fun y => LinearMap.congr_fun ht y⟩
    exact ⟨g, LinearMap.ext hg⟩
  · rintro h X Y _ _ _ _ _ _ _ _ p f ⟨t,ht⟩
    letI := h
    obtain ⟨g, hg⟩ := Module.projective_lifting_property p f (fun y => ⟨t y, ht y⟩)
    exact ⟨g, fun m => LinearMap.congr_fun hg m⟩

theorem OMA.solution : type_of% @OMA.S_mo_458472.main := by
  refine ⟨fun K A M _ _ _ _ _ _ _ => ⟨cs, sr⟩, ?_⟩
  intro K A M _ _ _ _ _ _ _
  refine ⟨fieldCase, ?_, ?_⟩
  · intro P _ _ _ _ h
    exact Classical.axiomOfChoice (fun n => fieldCase.mpr (h n))
  · intro P₀ P₁ _ _ _ _ _ _ _ _ d q hex hq D₀ D₁ h₀ h₁
    let F := mapA (A := A) (d.restrictScalars K)
    let G := mapA (A := A) (q.restrictScalars K)
    let B := D₀.comp (d.restrictScalars K) - (F.restrictScalars K).comp D₁
    refine ⟨?_, ?_⟩
    · refine ⟨{ toFun := B, map_add' := map_add B, map_smul' := ?_ }, fun x => rfl⟩
      intro a x
      change D₀ (d (a • x)) - F (D₁ (a • x)) = a • (D₀ (d x) - F (D₁ x))
      rw [map_smul d, h₀.2, h₁.2, map_add, map_sub, map_smul F, smul_sub]
      change _ + _ - (_ + ((1 : A) ⊗ₜ[K] d (a • x) - a ⊗ₜ[K] d x)) = _
      rw [map_smul d]
      abel
    · intro hd
      have hz (x : P₀) (hx : q x = 0) : G (D₀ x) = 0 := by
        obtain ⟨z, rfl⟩ := (hex x).mp hx
        have zero : G.comp F = 0 := TensorProduct.AlgebraTensorModule.ext fun a y => by
          change a ⊗ₜ[K] q (d y) = 0
          rw [hex.apply_apply_eq_zero, TensorProduct.tmul_zero]
        rw [show D₀ (d z) = F (D₁ z) from hd z]
        exact LinearMap.congr_fun zero (D₁ z)
      let f := q.restrictScalars K
      let L := f.ker.liftQ ((G.restrictScalars K).comp D₀) (fun x hx => hz x hx)
      let E := L.comp (f.quotKerEquivOfSurjective hq).symm.toLinearMap
      have he (x : P₀) : E (q x) = G (D₀ x) := by
        exact congrArg L (f.quotKerEquivOfSurjective_symm_apply hq x)
      refine ⟨E, ⟨?_, ?_⟩, he⟩
      · intro m
        obtain ⟨x, rfl⟩ := hq m
        rw [he]
        exact (naturalMult (LinearMap.id : M →ₗ[A] M) q (q.restrictScalars K)
          (fun _ => rfl) (D₀ x)).trans (by rw [h₀.1, map_zero])
      · intro a m
        obtain ⟨x, rfl⟩ := hq m
        rw [← map_smul q a x, he, he, h₀.2, map_add, map_sub, map_smul G]
        rfl
