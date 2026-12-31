import OMAStatements.S_oeis_a002106_c2

-- Reduction oeis-a002106-c2.R1 of A002106: Number of transitive permutation groups of degree n.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a002106_c2_R1

open Polynomial
open OMA.S_oeis_a002106_c2

section Helpers

private lemma realizable_of_subsingleton (G : Type) [Group G] [Subsingleton G] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L),
      FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Nonempty ((L ≃ₐ[ℚ] L) ≃* G) := by
  refine ⟨ℚ, inferInstance, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  refine
    { toFun := fun _ => 1
      invFun := fun _ => AlgEquiv.refl
      left_inv := fun τ => by
        ext x
        have h : τ (algebraMap ℚ ℚ x) = algebraMap ℚ ℚ x := τ.commutes x
        exact h.symm
      right_inv := fun g => Subsingleton.elim _ _
      map_mul' := fun _ _ => (mul_one 1).symm }

private lemma exists_primitive_element_intermediateField
    (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (E : IntermediateField F L) :
    ∃ α : E,
      (minpoly F (α : L)).natDegree = Module.finrank F E ∧
      (∀ τ : L ≃ₐ[F] L, τ (α : L) = (α : L) → ∀ x : E, τ (x : L) = (x : L)) := by
  have _ : FiniteDimensional F E := Module.Finite.left F E L
  have _ : Algebra.IsSeparable F E := Algebra.isSeparable_tower_bot_of_isSeparable F E L
  obtain ⟨α, hα_top⟩ := Field.exists_primitive_element F E
  have hf_eq : minpoly F (α : L) = minpoly F α :=
    minpoly.algHom_eq E.val E.val.injective α
  have hα_int_E : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  refine ⟨α, ?_, ?_⟩
  · rw [hf_eq, ← IntermediateField.adjoin.finrank hα_int_E, hα_top]
    exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq
  · intro τ hτ_α x
    let Kτ : IntermediateField F E :=
      { carrier := {y : E | τ (y : L) = (y : L)}
        mul_mem' := fun {a b} ha hb => by
          change τ ((a : L) * (b : L)) = (a : L) * (b : L)
          rw [map_mul, ha, hb]
        one_mem' := by
          change τ 1 = 1
          exact map_one τ
        add_mem' := fun {a b} ha hb => by
          change τ ((a : L) + (b : L)) = (a : L) + (b : L)
          rw [map_add, ha, hb]
        zero_mem' := by
          change τ 0 = 0
          exact map_zero τ
        algebraMap_mem' := fun q => by
          change τ ((algebraMap F E q : E) : L) = ((algebraMap F E q : E) : L)
          simp
        inv_mem' := fun {a} ha => by
          change τ ((a : L)⁻¹) = (a : L)⁻¹
          rw [map_inv₀, ha] }
    have hle : IntermediateField.adjoin F ({α} : Set E) ≤ Kτ := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hτ_α
    have hx : x ∈ (⊤ : IntermediateField F E) := trivial
    rw [← hα_top] at hx
    exact hle hx

private lemma realizable_of_galois_extension {n : ℕ} (hn : 1 ≤ n)
    (G : Subgroup (Equiv.Perm (Fin n))) (htrans : TransitiveSubgroup n G)
    (L : Type) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (φ : (L ≃ₐ[ℚ] L) ≃* G) :
    ∃ f : Polynomial ℚ, Irreducible f ∧ f.natDegree = n ∧
      ∃ e : Fin n ≃ f.rootSet f.SplittingField, ∀ s : Equiv.Perm (Fin n),
        s ∈ G ↔ ∃ t : f.SplittingField ≃ₐ[ℚ] f.SplittingField,
          ∀ i : Fin n, t (e i : f.SplittingField) = (e (s i) : f.SplittingField) := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let H : Subgroup (L ≃ₐ[ℚ] L) :=
    { carrier := {τ | ((φ τ : G) : Equiv.Perm (Fin n)) i₀ = i₀}
      mul_mem' := fun {τ₁ τ₂} h₁ h₂ => by
        change ((φ (τ₁ * τ₂) : G) : Equiv.Perm (Fin n)) i₀ = i₀
        rw [map_mul, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, h₂, h₁]
      one_mem' := by
        change ((φ 1 : G) : Equiv.Perm (Fin n)) i₀ = i₀
        rw [map_one, OneMemClass.coe_one, Equiv.Perm.coe_one, id_eq]
      inv_mem' := fun {τ} h => by
        change ((φ τ⁻¹ : G) : Equiv.Perm (Fin n)) i₀ = i₀
        rw [map_inv, Subgroup.coe_inv]
        exact (((φ τ : G) : Equiv.Perm (Fin n)).symm_apply_eq).mpr h.symm }
  have hrep_ex : ∀ i : Fin n, ∃ τ : L ≃ₐ[ℚ] L, ((φ τ : G) : Equiv.Perm (Fin n)) i₀ = i := by
    intro i
    obtain ⟨g, hg, hgi⟩ := htrans i₀ i
    refine ⟨φ.symm ⟨g, hg⟩, ?_⟩
    simp [hgi]
  let rep : Fin n → L ≃ₐ[ℚ] L := fun i => Classical.choose (hrep_ex i)
  have hrep : ∀ i : Fin n, ((φ (rep i) : G) : Equiv.Perm (Fin n)) i₀ = i :=
    fun i => Classical.choose_spec (hrep_ex i)
  let eProd : Fin n × H ≃ (L ≃ₐ[ℚ] L) :=
    { toFun := fun p => rep p.1 * p.2.1
      invFun := fun τ =>
        let j : Fin n := ((φ τ : G) : Equiv.Perm (Fin n)) i₀
        ⟨j, ⟨(rep j)⁻¹ * τ, by
          change ((φ ((rep j)⁻¹ * τ) : G) : Equiv.Perm (Fin n)) i₀ = i₀
          rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.coe_mul,
            Function.comp_apply]
          exact (((φ (rep j) : G) : Equiv.Perm (Fin n)).symm_apply_eq).mpr (hrep j).symm⟩⟩
      left_inv := fun ⟨i, ⟨h, hh⟩⟩ => by
        have hj : ((φ (rep i * h) : G) : Equiv.Perm (Fin n)) i₀ = i := by
          rw [map_mul, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
          have hh' : ((φ h : G) : Equiv.Perm (Fin n)) i₀ = i₀ := hh
          rw [hh', hrep i]
        exact Prod.ext hj (Subtype.ext (by dsimp only; rw [hj, inv_mul_cancel_left]))
      right_inv := fun τ => by
        simp }
  let E : IntermediateField ℚ L := IntermediateField.fixedField H
  have hcard_mul : Nat.card (L ≃ₐ[ℚ] L) = n * Nat.card H := by
    rw [← Nat.card_congr eProd, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hfinrank_E : Module.finrank ℚ E = n := by
    have hmul := Module.finrank_mul_finrank ℚ E L
    have hL : Module.finrank ℚ L = Nat.card (L ≃ₐ[ℚ] L) := (IsGalois.card_aut_eq_finrank ℚ L).symm
    have hEL : Module.finrank E L = Nat.card H := IntermediateField.finrank_fixedField_eq_card H
    have hHpos : 0 < Nat.card H := Nat.card_pos
    rw [hL, hEL, hcard_mul] at hmul
    exact Nat.eq_of_mul_eq_mul_right hHpos hmul
  obtain ⟨α, hα_deg, hα_fix⟩ := exists_primitive_element_intermediateField ℚ L E
  let f : Polynomial ℚ := minpoly ℚ (α : L)
  have hα_int_L : IsIntegral ℚ (α : L) := Algebra.IsIntegral.isIntegral (α : L)
  have hf_irred : Irreducible f := minpoly.irreducible hα_int_L
  have hf_deg : f.natDegree = n := hα_deg.trans hfinrank_E
  have hf_sep : f.Separable := hf_irred.separable
  have hf_splits : (f.map (algebraMap ℚ L)).Splits :=
    Normal.splits (inferInstance : Normal ℚ L) (α : L)
  have hroot_rep : ∀ i : Fin n, rep i (α : L) ∈ f.rootSet L := by
    intro i
    rw [Polynomial.mem_rootSet_of_ne hf_irred.ne_zero]
    have h0 : Polynomial.aeval (α : L) f = 0 := minpoly.aeval ℚ (α : L)
    calc Polynomial.aeval (rep i (α : L)) f
        = rep i (Polynomial.aeval (α : L) f) := (Polynomial.aeval_algHom_apply (rep i).toAlgHom (α : L) f)
      _ = rep i 0 := by rw [h0]
      _ = 0 := map_zero (rep i)
  let r : Fin n → f.rootSet L := fun i => ⟨rep i (α : L), hroot_rep i⟩
  have hr_equiv : ∀ (τ : L ≃ₐ[ℚ] L) (i : Fin n),
      τ (r i : L) = (r (((φ τ : G) : Equiv.Perm (Fin n)) i) : L) := by
    intro τ i
    let j : Fin n := ((φ τ : G) : Equiv.Perm (Fin n)) i
    have hmem : (rep j)⁻¹ * (τ * rep i) ∈ H := by
      change ((φ ((rep j)⁻¹ * (τ * rep i)) : G) : Equiv.Perm (Fin n)) i₀ = i₀
      rw [map_mul, map_inv, map_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul,
        Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply, hrep i]
      exact (((φ (rep j) : G) : Equiv.Perm (Fin n)).symm_apply_eq).mpr (hrep j).symm
    have hfix : ((rep j)⁻¹ * (τ * rep i)) (α : L) = (α : L) := α.2 ⟨_, hmem⟩
    have h1 := congrArg (fun x => rep j x) hfix
    change rep j ((rep j)⁻¹ (τ (rep i (α : L)))) = rep j (α : L) at h1
    simpa [r, j] using h1
  have hr_inj : Function.Injective r := by
    intro i j hij
    have hval : rep i (α : L) = rep j (α : L) := congrArg Subtype.val hij
    let τ : L ≃ₐ[ℚ] L := (rep j)⁻¹ * rep i
    have hτ_α : τ (α : L) = (α : L) := by
      change (rep j)⁻¹ (rep i (α : L)) = (α : L)
      rw [hval]
      exact (rep j).symm_apply_apply (α : L)
    have hτ_E : ∀ x : E, τ (x : L) = (x : L) := hα_fix τ hτ_α
    have hτ_fix : τ ∈ E.fixingSubgroup := by
      intro x
      exact hτ_E x
    rw [IntermediateField.fixingSubgroup_fixedField H] at hτ_fix
    have hτ_i0 : ((φ τ : G) : Equiv.Perm (Fin n)) i₀ = i₀ := hτ_fix
    change ((φ ((rep j)⁻¹ * rep i) : G) : Equiv.Perm (Fin n)) i₀ = i₀ at hτ_i0
    rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.coe_mul,
      Function.comp_apply, hrep i] at hτ_i0
    have h1 := (((φ (rep j) : G) : Equiv.Perm (Fin n)).symm_apply_eq).mp hτ_i0
    rw [hrep j] at h1
    exact h1
  have hcard_roots : Fintype.card (f.rootSet L) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hf_sep hf_splits, hf_deg]
  let eL : Fin n ≃ f.rootSet L :=
    Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr
      ⟨hr_inj, by rw [Fintype.card_fin, hcard_roots]⟩)
  have hsplitField : f.IsSplittingField ℚ L := by
    rw [isSplittingField_iff_intermediateField]
    refine ⟨hf_splits, ?_⟩
    let K : IntermediateField ℚ L := IntermediateField.adjoin ℚ (f.rootSet L)
    have hK_fix : K.fixingSubgroup = ⊥ := by
      ext τ
      simp only [Subgroup.mem_bot]
      constructor
      · intro hτ
        apply φ.injective
        rw [map_one]
        apply Subtype.ext
        apply Equiv.ext
        intro i
        have hri_mem : (r i : L) ∈ K := IntermediateField.subset_adjoin ℚ (f.rootSet L) (r i).2
        have hfix_ri : τ (r i : L) = (r i : L) := hτ ⟨(r i : L), hri_mem⟩
        rw [hr_equiv τ i] at hfix_ri
        have hri_eq : r (((φ τ : G) : Equiv.Perm (Fin n)) i) = r i := Subtype.ext hfix_ri
        exact hr_inj hri_eq
      · rintro rfl
        exact one_mem _
    have hK_top := IsGalois.fixedField_fixingSubgroup K
    rw [hK_fix, IntermediateField.fixedField_bot] at hK_top
    exact hK_top.symm
  let ψ : L ≃ₐ[ℚ] f.SplittingField :=
    @Polynomial.IsSplittingField.algEquiv ℚ L _ _ _ f hsplitField
  have hψ_root : ∀ x ∈ f.rootSet L, ψ x ∈ f.rootSet f.SplittingField := by
    intro x hx
    rw [Polynomial.mem_rootSet_of_ne hf_irred.ne_zero] at hx ⊢
    calc Polynomial.aeval (ψ x) f
        = ψ (Polynomial.aeval x f) := Polynomial.aeval_algHom_apply ψ.toAlgHom x f
      _ = ψ 0 := by rw [hx]
      _ = 0 := map_zero ψ
  have hψ_symm_root : ∀ y ∈ f.rootSet f.SplittingField, ψ.symm y ∈ f.rootSet L := by
    intro y hy
    rw [Polynomial.mem_rootSet_of_ne hf_irred.ne_zero] at hy ⊢
    calc Polynomial.aeval (ψ.symm y) f
        = ψ.symm (Polynomial.aeval y f) := Polynomial.aeval_algHom_apply ψ.symm.toAlgHom y f
      _ = ψ.symm 0 := by rw [hy]
      _ = 0 := map_zero ψ.symm
  let eRoot : f.rootSet L ≃ f.rootSet f.SplittingField :=
    { toFun := fun x => ⟨ψ x.1, hψ_root x.1 x.2⟩
      invFun := fun y => ⟨ψ.symm y.1, hψ_symm_root y.1 y.2⟩
      left_inv := fun x => Subtype.ext (ψ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (ψ.apply_symm_apply y.1) }
  let e : Fin n ≃ f.rootSet f.SplittingField := eL.trans eRoot
  refine ⟨f, hf_irred, hf_deg, e, fun s => ?_⟩
  constructor
  · intro hs
    let τ : L ≃ₐ[ℚ] L := φ.symm ⟨s, hs⟩
    refine ⟨ψ.symm.trans (τ.trans ψ), fun i => ?_⟩
    change ψ (τ (ψ.symm (ψ (r i : L)))) = ψ (r (s i) : L)
    rw [ψ.symm_apply_apply, hr_equiv τ i]
    have hφτ : ((φ τ : G) : Equiv.Perm (Fin n)) = s := by
      simp [τ]
    rw [hφτ]
  · rintro ⟨t, ht⟩
    let τ : L ≃ₐ[ℚ] L := ψ.trans (t.trans ψ.symm)
    have hseq : ((φ τ : G) : Equiv.Perm (Fin n)) = s := Equiv.ext fun i => by
      have hti : t (ψ (r i : L)) = ψ (r (s i) : L) := ht i
      have h1 : τ (r i : L) = (r (s i) : L) := by
        change ψ.symm (t (ψ (r i : L))) = (r (s i) : L)
        rw [hti, ψ.symm_apply_apply]
      rw [hr_equiv τ i] at h1
      exact hr_inj (Subtype.ext h1)
    rw [← hseq]
    exact (φ τ).2

private lemma galois_extension_of_main
    (hmain : type_of% @OMA.S_oeis_a002106_c2.main)
    (G : Type) [Group G] [Finite G] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L),
      FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Nonempty ((L ≃ₐ[ℚ] L) ≃* G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let n : ℕ := Fintype.card G
  have hn : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨1⟩
  let σ : Fin n ≃ G := (Fintype.equivFin G).symm
  let ρ : G →* Equiv.Perm (Fin n) :=
    { toFun := fun g => σ.trans ((Equiv.mulLeft g).trans σ.symm)
      map_one' := by
        ext i
        simp
      map_mul' := fun g₁ g₂ => by
        ext i
        simp }
  have hρ_inj : Function.Injective ρ := by
    intro g₁ g₂ h
    have h1 := congrArg (fun p : Equiv.Perm (Fin n) => σ (p (σ.symm 1))) h
    simpa [ρ] using h1
  have htrans : TransitiveSubgroup n ρ.range := by
    intro x y
    refine ⟨ρ (σ y * (σ x)⁻¹), ⟨σ y * (σ x)⁻¹, rfl⟩, ?_⟩
    simp [ρ]
  obtain ⟨f, hf_irred, _, e, hG⟩ := hmain n hn ρ.range htrans
  have hf_sep : f.Separable := hf_irred.separable
  have _ : Polynomial.IsSplittingField ℚ f.SplittingField f :=
    Polynomial.IsSplittingField.splittingField f
  have hgal : IsGalois ℚ f.SplittingField :=
    IsGalois.of_separable_splitting_field (p := f) hf_sep
  have ht_root : ∀ (t : f.SplittingField ≃ₐ[ℚ] f.SplittingField)
      (x : f.SplittingField), x ∈ f.rootSet f.SplittingField → t x ∈ f.rootSet f.SplittingField := by
    intro t x hx
    rw [Polynomial.mem_rootSet_of_ne hf_irred.ne_zero] at hx ⊢
    calc Polynomial.aeval (t x) f
        = t (Polynomial.aeval x f) := Polynomial.aeval_algHom_apply t.toAlgHom x f
      _ = t 0 := by rw [hx]
      _ = 0 := map_zero t
  let actRoot : (f.SplittingField ≃ₐ[ℚ] f.SplittingField) → Equiv.Perm (f.rootSet f.SplittingField) :=
    fun t =>
      { toFun := fun x => ⟨t x.1, ht_root t x.1 x.2⟩
        invFun := fun x => ⟨t.symm x.1, ht_root t.symm x.1 x.2⟩
        left_inv := fun x => Subtype.ext (t.symm_apply_apply x.1)
        right_inv := fun x => Subtype.ext (t.apply_symm_apply x.1) }
  let θ : (f.SplittingField ≃ₐ[ℚ] f.SplittingField) →* Equiv.Perm (Fin n) :=
    { toFun := fun t => e.trans ((actRoot t).trans e.symm)
      map_one' := by
        ext i
        simp [actRoot]
      map_mul' := fun t₁ t₂ => by
        ext i
        simp [actRoot] }
  have hθ_apply : ∀ (t : f.SplittingField ≃ₐ[ℚ] f.SplittingField) (i : Fin n),
      t (e i : f.SplittingField) = (e (θ t i) : f.SplittingField) := by
    intro t i
    change (actRoot t (e i) : f.SplittingField) = (e (e.symm (actRoot t (e i))) : f.SplittingField)
    rw [e.apply_symm_apply]
  have hθ_inj : Function.Injective θ := by
    intro t₁ t₂ h
    have hroots : ∀ x ∈ f.rootSet f.SplittingField, t₁ x = t₂ x := by
      intro x hx
      let i : Fin n := e.symm ⟨x, hx⟩
      have hei : (e i : f.SplittingField) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      rw [← hei, hθ_apply t₁ i, hθ_apply t₂ i, h]
    have htop : Algebra.adjoin ℚ (f.rootSet f.SplittingField) = ⊤ :=
      Polynomial.SplittingField.adjoin_rootSet f
    have heq : Algebra.adjoin ℚ (f.rootSet f.SplittingField) ≤
        AlgHom.equalizer t₁.toAlgHom t₂.toAlgHom :=
      Algebra.adjoin_le fun x hx => hroots x hx
    exact AlgEquiv.ext fun y => heq (by rw [htop]; trivial)
  have hrange : θ.range = ρ.range := by
    ext s
    rw [MonoidHom.mem_range, hG s]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, fun i => hθ_apply t i⟩
    · rintro ⟨t, ht⟩
      refine ⟨t, Equiv.ext fun i => ?_⟩
      have h1 : (e (θ t i) : f.SplittingField) = (e (s i) : f.SplittingField) :=
        (hθ_apply t i).symm.trans (ht i)
      exact e.injective (Subtype.ext h1)
  let eθ : (f.SplittingField ≃ₐ[ℚ] f.SplittingField) ≃* θ.range :=
    MulEquiv.ofBijective (θ.rangeRestrict) ⟨fun x y h => hθ_inj (congrArg Subtype.val h),
      θ.rangeRestrict_surjective⟩
  let eρ : G ≃* ρ.range :=
    MulEquiv.ofBijective (ρ.rangeRestrict) ⟨fun x y h => hρ_inj (congrArg Subtype.val h),
      ρ.rangeRestrict_surjective⟩
  refine ⟨f.SplittingField, inferInstance, inferInstance, inferInstance, hgal,
    ⟨eθ.trans ((MulEquiv.subgroupCongr hrange).trans eρ.symm)⟩⟩

end Helpers

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Nontrivial G → (∀ x y : G, x * y = y * x) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L),
      FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Nonempty ((L ≃ₐ[ℚ] L) ≃* G)

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → ¬ (∀ x y : G, x * y = y * x) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L),
      FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Nonempty ((L ≃ₐ[ℚ] L) ≃* G)

def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G →
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L),
      FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Nonempty ((L ≃ₐ[ℚ] L) ≃* G)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a002106_c2.main := by
  intro h1 h2 h3 n hn G htrans
  have hreal : ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L),
      FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Nonempty ((L ≃ₐ[ℚ] L) ≃* G) := by
    by_cases hsub : Subsingleton G
    · exact realizable_of_subsingleton G
    · have hnt : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
      by_cases hab : ∀ x y : G, x * y = y * x
      · exact h1 G hnt hab
      · by_cases hsol : Group.IsSolvable G
        · exact h2 G hsol hab
        · exact h3 G hsol
  obtain ⟨L, _, _, _, _, ⟨φ⟩⟩ := hreal
  exact realizable_of_galois_extension hn G htrans L φ

private theorem main_iff : type_of% @OMA.S_oeis_a002106_c2.main ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨fun hmain => ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ => main h1 h2 h3⟩
  · intro G _ _ _ _
    exact galois_extension_of_main hmain G
  · intro G _ _ _ _
    exact galois_extension_of_main hmain G
  · intro G _ _ _
    exact galois_extension_of_main hmain G

end OMA.R_oeis_a002106_c2_R1
