import OMAReductions.R_mo_313049_R1_H1_R1_H2_R1
import Mathlib

/-!
For a vector u and functional f with f(u) = 1, the projection along u
takes both lattices onto full lattices in the same kernel. Integrality
of f lets us subtract the first coordinate inside each lattice.
-/

open OMA.S_mo_313049

private theorem full_image {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (P : V →ₗ[ℚ] W) (hP : Function.Surjective P)
    (H : Submodule ℤ V) (hH : FullLattice H) : FullLattice (H.map (P.restrictScalars ℤ)) := by
  refine ⟨hH.1.map (P.restrictScalars ℤ), ?_⟩
  change Submodule.span ℚ (P '' (H : Set V)) = ⊤
  rw [← Submodule.map_span, hH.2, Submodule.map_top, LinearMap.range_eq_top.mpr hP]

theorem OMA.solution : OMA.R_mo_313049_R1_H1_R1_H2_R1.H1 := by
  intro V _ _ _ H K hH hK hs
  obtain ⟨u,f,hU,kU,fu,hz⟩ := hs
  let P : V →ₗ[ℚ] LinearMap.ker f :=
    { toFun := fun v => ⟨v - f v • u, by simp [LinearMap.mem_ker,fu]⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        change a + b - f (a+b) • u = (a - f a • u) + (b - f b • u)
        rw [map_add, add_smul]
        abel
      map_smul' := by
        intro a b
        apply Subtype.ext
        change a • b - f (a • b) • u = a • (b - f b • u)
        rw [map_smul, smul_sub, smul_eq_mul, mul_smul] }
  have back (a : ℚ) (w : LinearMap.ker f) : f (a • u + w.val) = a := by
    rw [map_add, map_smul, fu, show f w.val = 0 from w.property, smul_eq_mul, mul_one, add_zero]
  have proj (a : ℚ) (w : LinearMap.ker f) : P (a • u + w.val) = w := by
    apply Subtype.ext
    change a • u + w.val - f (a • u + w.val) • u = w.val
    rw [back]
    abel
  let e : V ≃ₗ[ℚ] ℚ × LinearMap.ker f :=
    { toFun := fun v => (f v, P v)
      invFun := fun y => y.1 • u + y.2.val
      map_add' := by intro a b; exact Prod.ext (map_add f a b) (map_add P a b)
      map_smul' := by intro a b; exact Prod.ext (map_smul f a b) (map_smul P a b)
      left_inv := by
        intro v
        change f v • u + (v - f v • u) = v
        abel
      right_inv := by
        rintro ⟨a,w⟩
        exact Prod.ext (back a w) (proj a w) }
  have im (L : Submodule ℤ V) (hu : u ∈ L) (hL : ∀ v ∈ L, ∃ z : ℤ, f v = z) :
      L.map (e.toLinearMap.restrictScalars ℤ) = (Submodule.span ℤ {(1 : ℚ)}).prod
        (L.map (P.restrictScalars ℤ)) := by
    ext y
    rw [Submodule.mem_prod, Submodule.mem_map, Submodule.mem_map]
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨z,hzv⟩ := hL v hv
      refine ⟨Submodule.mem_span_singleton.mpr ⟨z,?_⟩,v,hv,rfl⟩
      change z • (1 : ℚ) = f v
      rw [zsmul_eq_mul, mul_one, hzv]
    · rintro ⟨hy, v, hv, hw⟩
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hy
      obtain ⟨b,hb⟩ := hL v hv
      have hmem : y.2.val ∈ L := by
        change P v = y.2 at hw
        rw [← hw]
        change v - f v • u ∈ L
        rw [hb, Int.cast_smul_eq_zsmul]
        exact L.sub_mem hv (L.smul_mem b hu)
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change y.1 • u + y.2.val ∈ L
      rw [zsmul_eq_mul, mul_one] at ha
      rw [← ha, Int.cast_smul_eq_zsmul]
      exact L.add_mem (L.smul_mem a hu) hmem
  have onto : Function.Surjective P := fun w => ⟨_,proj 0 w⟩
  exact ⟨LinearMap.ker f, inferInstance, inferInstance, inferInstance, _, _, e,
    full_image P onto H hH, full_image P onto K hK,
    im H hU (fun v hv => hz v (Or.inl hv)), im K kU (fun v hv => hz v (Or.inr hv))⟩
