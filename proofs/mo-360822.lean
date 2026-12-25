import OMAStatements.S_mo_360822
import Mathlib

-- Problem: mo-360822
-- Upstream: https://mathoverflow.net/questions/360822
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

-- The invariants form a submodule I, and evaluation in degree 0 is a linear equivalence from I onto M_0 tensor V;
-- the extension of g is its inverse after g, and I is stable under the Lie algebra action.

open OMA.S_mo_360822 TensorProduct LinearMap

theorem N {K W V U : Type u} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    (A : W →ₗ[K] U) (B : V →ₗ[K] V) t p :
    tensorToHomDual K U V (map A B t) p = B (tensorToHomDual K W V t (p ∘ₗ A)) := by
  induction t <;> simp_all [tensorToHomDual, dualTensorHom_apply]

theorem OMA.solution : type_of% @OMA.S_mo_360822.main := by
  intro K _ D
  let := D.addL
  let := D.modL
  let := D.addM
  let := D.modM
  let := D.finM
  let := D.addV
  let := D.modV
  let H := completedTensorToHom K D.M D.V
  have s F n p : completedTensorToHom K D.M D.V F (.single n p) = tensorToHomDual K (D.M n) D.V (F n) p := by
    simp [completedTensorToHom]
  let T n := (congr (Module.evalEquiv K (D.M n)) (.refl K D.V)).trans (dualTensorHomEquiv K (Module.Dual K (D.M n)) D.V)
  have h : Function.Bijective H := ((LinearEquiv.piCongrRight T).trans (DFinsupp.lsum K)).bijective
  let P a := diagonalPosAction K D.M D.V (D.actPos_M a) (D.degBound a) (D.actPos_V a)
  let R a := contragredientPosAction K D.M (D.actPos_M a) (D.degBound a)
  have j a F : H (P a F) = D.actPos_V a ∘ₗ H F - H F ∘ₗ R a := by
    apply DFinsupp.lhom_ext
    intro m p
    simp [H, P, R, s, diagonalPosAction, contragredientPosAction, N]
    exact add_comm ..
  have i F : (∀ a, P a F = 0) ↔ ∀ a q, H F (R a q) = D.actPos_V a (H F q) := forall_congr' fun a => by
    rw [← h.1.eq_iff, map_zero, j, sub_eq_zero, eq_comm, LinearMap.ext_iff]
    rfl
  have q n x t : tensorToHomDual K (D.M n) D.V (diagonalTensorAction K (D.actG_M x n) (D.actG_V x) t) = homAction K (dualAction K (D.actG_M x n)) (D.actG_V x) (tensorToHomDual K (D.M n) D.V t) := by
    ext p
    simp [diagonalTensorAction, homAction, dualAction, N]
    exact add_comm ..
  refine ⟨⟨(T 0).bijective, q 0⟩, ⟨h, fun x F => DFinsupp.lhom_ext fun m p => ?_⟩, i, fun g k => ?_⟩
  · simp [s, completedTensorAction, restrictedDualAction, q, homAction]
  let I : Submodule K (CompletedTensor K D.M D.V) := { 
    carrier := {F | ∀ a, P a F = 0}
    add_mem' := by simp_all
    zero_mem' := by simp
    smul_mem' := by simp_all }
  have b : Function.Bijective (proj 0 ∘ₗ I.subtype) := by
    refine ((T 0).bijective.of_comp_iff' _).1 (Eq.mp (congrArg _ (funext fun F => ?_)) (D.freeGen_restrictedDual.comp ((Equiv.ofBijective H h).subtypeEquiv i).bijective))
    exact LinearMap.ext (s F.1 0)
  let e := LinearEquiv.ofBijective _ b
  have z w : (e.symm (g w)).1 0 = g w := e.apply_symm_apply _
  have c x F (h : F ∈ I) : completedTensorAction K D.M D.V (D.actG_M x) (D.actG_V x) F ∈ I := by
    intro a
    ext m
    have u := congrFun (h a) m
    have v := congrFun (h (D.adPos x a)) m
    have w n : D.actG_M x m ∘ₗ D.actPos_M a n m = D.actPos_M (D.adPos x a) n m + D.actPos_M a n m ∘ₗ D.actG_M x n := ext fun w => sub_eq_iff_eq_add.1 (D.comm_M ..)
    have y : D.actG_V x ∘ₗ D.actPos_V a = D.actPos_V (D.adPos x a) + D.actPos_V a ∘ₗ D.actG_V x := ext fun w => sub_eq_iff_eq_add.1 (D.comm_V ..)
    have t : ∑ n ∈ .range (m + D.degBound (D.adPos x a) + 1), map (D.actPos_M (D.adPos x a) n m) .id (F n) = ∑ n ∈ .range (m + D.degBound a + 1), map (D.actPos_M (D.adPos x a) n m) .id (F n) := by
      refine Finset.sum_congr_of_eq_on_inter ?_ ?_ fun _ _ _ => rfl <;> intro n _ l <;> simp at l
      · have : D.actPos_M (D.adPos x a) n m = 0 := ext fun w => by simp [← D.comm_M, D.actPos_M_eq_zero a n m (by omega)]
        simp [this]
      · simp [D.actPos_M_eq_zero _ n m (by omega : m + D.degBound (D.adPos x a) < n)]
    have u := congrArg (diagonalTensorAction K (D.actG_M x m) (D.actG_V x)) u
    simp [P, diagonalPosAction, completedTensorAction, diagonalTensorAction, t] at u v ⊢
    simp [w, y, map_add_left, map_add_right, Finset.sum_add_distrib, ← LinearMap.comp_apply, ← map_comp] at u v ⊢
    linear_combination (norm := abel) u - v
  refine ⟨I.subtype ∘ₗ e.symm ∘ₗ g, ⟨fun x w => ?_, fun a w => (e.symm (g w)).2 a, z⟩, fun Ψ ⟨_, p, q⟩ => ext fun w => ?_⟩
  · exact congrArg Subtype.val (b.1 (a₂ := ⟨_, c x _ (e.symm (g w)).2⟩) ((z _).trans ((k x w).trans (congrArg (diagonalTensorAction K _ _) (z w).symm))))
  · exact congrArg Subtype.val (b.1 (a₁ := ⟨Ψ w, fun a => p a w⟩) ((q w).trans (z w).symm))
