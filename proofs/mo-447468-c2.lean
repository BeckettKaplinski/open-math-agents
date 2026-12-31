import OMAStatements.S_mo_447468_c2

-- Upstream: lefttosolve statements/mo-447468-c2.lean (declaration OMA.S_mo_447468_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof (the argument of comment [0] on the question, in the 1-categorical form of the statement).
-- Conjunct 1: for X : J → D and K compact with L K compact, postcomposition with the comparison
-- map c : ∐ R (X j) ⟶ R (∐ X) composed with compactMap K (R ∘ X) equals
-- (adjunction) ∘ compactMap (L K) X ∘ (adjunction on each summand); both send g at j to
-- g ≫ R.map (ι j). So postcomposition with c is bijective on Hom(G i, -) for every i, the
-- generating family makes c an isomorphism, and R preserves the coproduct.
-- Conjunct 2: coproducts and coequalizers give all small colimits.
-- Conjunct 3: a right adjoint preserves finite limits; stability gives finite colimits.

namespace W50mo447468

open CategoryTheory CategoryTheory.Limits OMA.S_mo_447468_c2

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]
  [HasColimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} D]
  {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive]

/-- The adjunction bijection `Hom(A, R B) ≃ Hom(L A, B)`, as an additive equivalence. -/
noncomputable def homAE (adj : L ⊣ R) (A : C) (B : D) : (A ⟶ R.obj B) ≃+ (L.obj A ⟶ B) :=
  { (adj.homEquiv A B).symm with
    map_add' := fun f g => by simp [Adjunction.homEquiv_counit] }

lemma compactMap_single {A : Type 1} [Category.{0} A] [Preadditive A] [HasCoproducts.{0} A]
    (K : A) {J : Type} [DecidableEq J] (X : J → A) (j : J) (g : K ⟶ X j) :
    compactMap K X (DFinsupp.single j g) = g ≫ Sigma.ι X j := by
  simp [compactMap]

lemma homAE_symm_apply (adj : L ⊣ R) (A : C) (B : D) (f : L.obj A ⟶ B) :
    (homAE adj A B).symm f = adj.homEquiv A B f := rfl

/-- Postcomposition with the comparison map `∐ R (X j) ⟶ R (∐ X)` is bijective on `Hom(K, -)`
when `K` and `L K` are compact. -/
lemma key (adj : L ⊣ R) (K : C) (hK : IsCompactObj K) (hLK : IsCompactObj (L.obj K))
    (J : Type) [DecidableEq J] (X : J → D) :
    Function.Bijective (fun f : K ⟶ ∐ (fun j => R.obj (X j)) => f ≫ sigmaComparison R X) := by
  let e : (Π₀ j : J, K ⟶ R.obj (X j)) ≃+ (Π₀ j : J, L.obj K ⟶ X j) :=
    DFinsupp.mapRange.addEquiv (fun j => homAE adj K (X j))
  have hid : (Preadditive.rightComp K (sigmaComparison R X)).comp
      (compactMap K (fun j => R.obj (X j))) =
      (homAE adj K (∐ X)).symm.toAddMonoidHom.comp
        ((compactMap (L.obj K) X).comp e.toAddMonoidHom) := by
    ext j g
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, DFinsupp.singleAddHom_apply,
      compactMap_single, AddEquiv.coe_toAddMonoidHom, e, DFinsupp.mapRange.addEquiv_apply,
      DFinsupp.mapRange_single, homAE_symm_apply]
    change (g ≫ Sigma.ι (fun b => R.obj (X b)) j) ≫ sigmaComparison R X = _
    rw [Category.assoc, ι_comp_sigmaComparison, Adjunction.homEquiv_naturality_right]
    change _ = adj.homEquiv K (X j) ((adj.homEquiv K (X j)).symm g) ≫ _
    rw [Equiv.apply_symm_apply]
  have hb : Function.Bijective ((homAE adj K (∐ X)).symm.toAddMonoidHom.comp
      ((compactMap (L.obj K) X).comp e.toAddMonoidHom)) := by
    simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom]
    exact (homAE adj K _).symm.bijective.comp ((hLK J X).comp e.bijective)
  rw [← hid, AddMonoidHom.coe_comp] at hb
  exact (Function.Bijective.of_comp_iff _ (hK J _)).1 hb

theorem conj1 (adj : L ⊣ R) {ι : Type} (G : ι → C) (hGc : ∀ i : ι, IsCompactObj (G i))
    (hgen : IsGeneratingFamily G) (hLc : ∀ i : ι, IsCompactObj (L.obj (G i))) (J : Type) :
    PreservesColimitsOfShape (Discrete.{0} J) R := by
  classical
  haveI : ∀ X : J → D, PreservesColimit (Discrete.functor X) R := fun X => by
    haveI : IsIso (sigmaComparison R X) :=
      hgen _ (fun i => key adj (G i) (hGc i) (hLc i) J X)
    exact PreservesCoproduct.of_iso_comparison R X
  exact preservesColimitsOfShape_of_discrete R

omit [Preadditive C] [Preadditive D] [L.Additive] [R.Additive] in
theorem conj2 (R : D ⥤ C) (hcop : ∀ J : Type, PreservesColimitsOfShape (Discrete.{0} J) R)
    (hfin : PreservesFiniteColimits R) : PreservesColimitsOfSize.{0, 0} R := by
  haveI := hcop
  haveI := hfin
  exact preservesColimits_of_preservesCoequalizers_and_coproducts R

end W50mo447468

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_447468_c2.main := by
  intro C D _ _ _ _ _ _ L R _ _ adj ι G
  refine ⟨fun hGc hgen hLc J => W50mo447468.conj1 adj G hGc hgen hLc J,
    fun hcop hfin => W50mo447468.conj2 R hcop hfin, fun hGc hgen hLc hst => ?_⟩
  haveI : PreservesLimitsOfSize.{0, 0} R := adj.rightAdjoint_preservesLimits
  exact W50mo447468.conj2 R (W50mo447468.conj1 adj G hGc hgen hLc) (hst inferInstance)

