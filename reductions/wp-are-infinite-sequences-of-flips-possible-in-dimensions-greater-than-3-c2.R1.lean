import OMAStatements.S_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_c2

-- Reduction wp-are-infinite-sequences-of-flips-possible-in-dimensions-greater-than-3-c2.R1 of Are infinite sequences of flips possible in dimensions greater than 3?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_c2_R1

open OMA.S_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_c2
open AlgebraicGeometry CategoryTheory Order TopologicalSpace

/-- Fourfold klt flip termination (`d = 4`), equipped with the birational invariants of any
infinite flip sequence: a common finite nonnegative boundary coefficient set, constant boundary
support cardinality, and `K`-linearly isomorphic function fields along the sequence. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K],
    ¬ ∃ (X : ℕ → KltPair K 4) (B₀ : Finset ℚ),
      (∀ i : ℕ, IsFlip (X i) (X (i + 1))) ∧
      (∀ q ∈ B₀, 0 ≤ q) ∧
      (∀ i x, (X i).boundary x ∈ B₀) ∧
      (∀ i, (Function.support (X i).boundary).ncard = (Function.support (X 0).boundary).ncard) ∧
      (∀ i,
        let _ : IsIntegral (X 0).V.X := (X 0).V.integral
        let _ : IsIntegral (X i).V.X := (X i).V.integral
        ∃ e : (X 0).V.X.functionField ≃+* (X i).V.X.functionField,
          ∀ c : K,
            e (stalkConstants (X 0).V.base (genericPoint (X 0).V.X) c) =
              stalkConstants (X i).V.base (genericPoint (X i).V.X) c)

/-- Higher-dimensional pure (zero-boundary) klt flip termination (`d ≥ 5`), with `K`-linearly
isomorphic function fields along the sequence. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (d : ℕ), 5 ≤ d →
    ¬ ∃ X : ℕ → KltPair K d,
      (∀ i : ℕ, IsFlip (X i) (X (i + 1))) ∧
      (∀ i x, (X i).boundary x = 0) ∧
      (∀ i,
        let _ : IsIntegral (X 0).V.X := (X 0).V.integral
        let _ : IsIntegral (X i).V.X := (X i).V.integral
        ∃ e : (X 0).V.X.functionField ≃+* (X i).V.X.functionField,
          ∀ c : K,
            e (stalkConstants (X 0).V.base (genericPoint (X 0).V.X) c) =
              stalkConstants (X i).V.base (genericPoint (X i).V.X) c)

/-- Higher-dimensional log (nonzero-boundary) klt flip termination (`d ≥ 5`), equipped with a
common finite nonnegative boundary coefficient set, constant positive boundary support
cardinality, and `K`-linearly isomorphic function fields along the sequence. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (d : ℕ), 5 ≤ d →
    ¬ ∃ (X : ℕ → KltPair K d) (B₀ : Finset ℚ),
      (∀ i : ℕ, IsFlip (X i) (X (i + 1))) ∧
      (∀ i, (Function.support (X i).boundary).Nonempty) ∧
      (∀ q ∈ B₀, 0 ≤ q) ∧
      (∀ i x, (X i).boundary x ∈ B₀) ∧
      (∀ i, (Function.support (X i).boundary).ncard = (Function.support (X 0).boundary).ncard) ∧
      (∀ i,
        let _ : IsIntegral (X 0).V.X := (X 0).V.integral
        let _ : IsIntegral (X i).V.X := (X i).V.integral
        ∃ e : (X 0).V.X.functionField ≃+* (X i).V.X.functionField,
          ∀ c : K,
            e (stalkConstants (X 0).V.base (genericPoint (X 0).V.X) c) =
              stalkConstants (X i).V.base (genericPoint (X i).V.X) c)

section Helpers

noncomputable section

local instance instProjectiveVarietyIsIntegral {K : Type} [Field K] (V : ProjectiveVariety K) :
    IsIntegral V.X :=
  V.integral

local instance instProjectiveVarietyIsLocallyNoetherian {K : Type} [Field K]
    (V : ProjectiveVariety K) : IsLocallyNoetherian V.X :=
  V.noetherian

/-! ### Part 1: Open-subset `coheight` invariance and `IsSmallBirational` codimension-1 bijection -/

private lemma scheme_isOpenEmbedding_coheight_eq {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f]
    (x : X) : coheight (f x) = coheight x :=
  Topology.IsOpenEmbedding.coheight_eq (f := f) f.isOpenEmbedding

private lemma morphismRestrict_coheight_eq {X Y : Scheme} (f : X ⟶ Y) (U : Y.Opens)
    [IsIso (f ∣_ U)] (x : (f ⁻¹ᵁ U).toScheme) : coheight (f x.1) = coheight x.1 := by
  have h1 : coheight ((f ⁻¹ᵁ U).ι x) = coheight x :=
    scheme_isOpenEmbedding_coheight_eq (f ⁻¹ᵁ U).ι x
  have h2 : coheight ((f ∣_ U) x) = coheight x :=
    scheme_isOpenEmbedding_coheight_eq (f ∣_ U) x
  have h3 : coheight (U.ι ((f ∣_ U) x)) = coheight ((f ∣_ U) x) :=
    scheme_isOpenEmbedding_coheight_eq U.ι ((f ∣_ U) x)
  have hcomm : U.ι ((f ∣_ U) x) = f ((f ⁻¹ᵁ U).ι x) := by
    have hc := morphismRestrict_ι f U
    exact congrArg (fun φ : (f ⁻¹ᵁ U).toScheme ⟶ Y => φ x) hc
  calc
    coheight (f x.1) = coheight (f ((f ⁻¹ᵁ U).ι x)) := rfl
    _ = coheight (U.ι ((f ∣_ U) x)) := by rw [← hcomm]
    _ = coheight ((f ∣_ U) x) := h3
    _ = coheight x := h2
    _ = coheight ((f ⁻¹ᵁ U).ι x) := h1.symm
    _ = coheight x.1 := rfl

private lemma morphismRestrict_apply_val {X Y : Scheme} (f : X ⟶ Y) (U : Y.Opens)
    (x : (f ⁻¹ᵁ U).toScheme) : ((f ∣_ U) x).1 = f x.1 := by
  have hc := morphismRestrict_ι f U
  exact congrArg (fun φ : (f ⁻¹ᵁ U).toScheme ⟶ Y => φ x) hc

/-- A small birational morphism induces an explicit bijection between codimension-1 points. -/
private def isSmallBirational_codim1Equiv {X Y : Scheme} {f : X ⟶ Y}
    (hf : IsSmallBirational f) :
    {x : X // coheight x = 1} ≃ {y : Y // coheight y = 1} := by
  classical
  let U : Y.Opens := hf.choose
  have hU := hf.choose_spec
  haveI : IsIso (f ∣_ U) := hU.2.1
  have hY1 : ∀ y : Y, coheight y = 1 → y ∈ U := hU.2.2.1
  have hX1 : ∀ x : X, coheight x = 1 → f x ∈ U := hU.2.2.2
  refine
    { toFun := fun x =>
        ⟨f x.1, by
          have hxU : x.1 ∈ f ⁻¹ᵁ U := hX1 x.1 x.2
          have hco := morphismRestrict_coheight_eq f U ⟨x.1, hxU⟩
          exact hco.trans x.2⟩
      invFun := fun y =>
        let x' : (f ⁻¹ᵁ U).toScheme := (inv (f ∣_ U)) ⟨y.1, hY1 y.1 y.2⟩
        ⟨x'.1, by
          have hfx' : f x'.1 = y.1 := by
            have h1 := morphismRestrict_apply_val f U x'
            have h2 : (f ∣_ U) x' = ⟨y.1, hY1 y.1 y.2⟩ := by
              change ((inv (f ∣_ U)) ≫ (f ∣_ U)) ⟨y.1, hY1 y.1 y.2⟩ = _
              simp
              rfl
            rw [h2] at h1
            exact h1.symm
          have hco := morphismRestrict_coheight_eq f U x'
          rw [← hco, hfx']
          exact y.2⟩
      left_inv := fun x => by
        apply Subtype.ext
        have hxU : x.1 ∈ f ⁻¹ᵁ U := hX1 x.1 x.2
        have hfx : (f ∣_ U) ⟨x.1, hxU⟩ = ⟨f x.1, hX1 x.1 x.2⟩ := by
          apply Subtype.ext
          exact morphismRestrict_apply_val f U ⟨x.1, hxU⟩
        have hinv : (inv (f ∣_ U)) ⟨f x.1, hX1 x.1 x.2⟩ = ⟨x.1, hxU⟩ := by
          rw [← hfx]
          change ((f ∣_ U) ≫ inv (f ∣_ U)) ⟨x.1, hxU⟩ = _
          simp
          rfl
        exact congrArg (fun z : (f ⁻¹ᵁ U).toScheme => z.1) hinv
      right_inv := fun y => by
        apply Subtype.ext
        let x' : (f ⁻¹ᵁ U).toScheme := (inv (f ∣_ U)) ⟨y.1, hY1 y.1 y.2⟩
        have h1 := morphismRestrict_apply_val f U x'
        have h2 : (f ∣_ U) x' = ⟨y.1, hY1 y.1 y.2⟩ := by
          change ((inv (f ∣_ U)) ≫ (f ∣_ U)) ⟨y.1, hY1 y.1 y.2⟩ = _
          simp
          rfl
        rw [h2] at h1
        exact h1.symm }

private lemma isSmallBirational_codim1Equiv_apply {X Y : Scheme} {f : X ⟶ Y}
    (hf : IsSmallBirational f) (x : {x : X // coheight x = 1}) :
    (isSmallBirational_codim1Equiv hf x).1 = f x.1 :=
  rfl

/-! ### Part 2: Function-field `K`-isomorphism induced by a small birational morphism -/

private lemma dense_opens_nonempty {Y : Scheme} [Nonempty Y] {U : Y.Opens}
    (hU : Dense (U : Set Y)) : Nonempty U := by
  by_contra h
  have hemp : (U : Set Y) = ∅ := by
    ext y
    exact ⟨fun hy => (h ⟨⟨y, hy⟩⟩).elim, False.elim⟩
  have hcl : closure (U : Set Y) = Set.univ := hU.closure_eq
  rw [hemp, closure_empty] at hcl
  obtain ⟨y⟩ := ‹Nonempty Y›
  have hy : y ∈ (∅ : Set Y) := by
    rw [hcl]
    trivial
  exact hy

private lemma isSmallBirational_genericPoint_eq {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    {f : X ⟶ Y} (hf : IsSmallBirational f) : f (genericPoint X) = genericPoint Y := by
  obtain ⟨U, hU_dense, hU_iso, _, _⟩ := hf
  have : IsIso (f ∣_ U) := hU_iso
  have : Nonempty U := dense_opens_nonempty hU_dense
  have : Nonempty (f ⁻¹ᵁ U) := ⟨(inv (f ∣_ U)) (Classical.arbitrary U)⟩
  have : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
  have : IsIntegral (f ⁻¹ᵁ U) := isIntegral_of_isOpenImmersion (f ⁻¹ᵁ U).ι
  have h1 : (f ⁻¹ᵁ U).ι (genericPoint (f ⁻¹ᵁ U)) = genericPoint X :=
    genericPoint_eq_of_isOpenImmersion (f ⁻¹ᵁ U).ι
  have h2 : (f ∣_ U) (genericPoint (f ⁻¹ᵁ U)) = genericPoint U :=
    genericPoint_eq_of_isOpenImmersion (f ∣_ U)
  have h3 : U.ι (genericPoint U) = genericPoint Y :=
    genericPoint_eq_of_isOpenImmersion U.ι
  have hcomm := congrArg (fun φ : (f ⁻¹ᵁ U).toScheme ⟶ Y => φ (genericPoint (f ⁻¹ᵁ U)))
    (morphismRestrict_ι f U)
  calc
    f (genericPoint X) = f ((f ⁻¹ᵁ U).ι (genericPoint (f ⁻¹ᵁ U))) := by rw [h1]
    _ = U.ι ((f ∣_ U) (genericPoint (f ⁻¹ᵁ U))) := hcomm.symm
    _ = U.ι (genericPoint U) := by rw [h2]
    _ = genericPoint Y := h3

private lemma isSmallBirational_isIso_stalkMap_genericPoint {X Y : Scheme}
    [IsIntegral X] [IsIntegral Y] {f : X ⟶ Y} (hf : IsSmallBirational f) :
    IsIso (f.stalkMap (genericPoint X)) := by
  obtain ⟨U, hU_dense, hU_iso, _, _⟩ := hf
  have : IsIso (f ∣_ U) := hU_iso
  have : Nonempty U := dense_opens_nonempty hU_dense
  have : Nonempty (f ⁻¹ᵁ U) := ⟨(inv (f ∣_ U)) (Classical.arbitrary U)⟩
  have : IsIntegral (f ⁻¹ᵁ U) := isIntegral_of_isOpenImmersion (f ⁻¹ᵁ U).ι
  let η : (f ⁻¹ᵁ U).toScheme := genericPoint (f ⁻¹ᵁ U)
  have hη : η.1 = genericPoint X := genericPoint_eq_of_isOpenImmersion (f ⁻¹ᵁ U).ι
  have : IsIso ((f ∣_ U).stalkMap η) := inferInstance
  have hsq := morphismRestrictStalkMap f U η
  have : IsIso (f.stalkMap η.1) := by
    have hcomp : hsq.hom.left ≫ f.stalkMap η.1 = (f ∣_ U).stalkMap η ≫ hsq.hom.right :=
      hsq.hom.w
    have hfac : f.stalkMap η.1 = inv hsq.hom.left ≫ (f ∣_ U).stalkMap η ≫ hsq.hom.right := by
      rw [IsIso.eq_inv_comp]
      exact hcomp
    rw [hfac]
    infer_instance
  rw [← hη]
  exact inferInstance

private lemma stalk_germ_eqToHom {Y : Scheme} {y₁ y₂ : Y} (hy : y₁ = y₂) :
    Y.presheaf.germ ⊤ y₂ trivial ≫ eqToHom (congrArg (fun z : Y => Y.presheaf.stalk z) hy.symm) =
      Y.presheaf.germ ⊤ y₁ trivial := by
  subst hy
  simp

private lemma pullbackFunction_stalkConstants {K : Type} [Field K] {X Y : Scheme}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) (xbase : X ⟶ FieldSpec K)
    (ybase : Y ⟶ FieldSpec K) (hbase : f ≫ ybase = xbase)
    (hgen : f (genericPoint X) = genericPoint Y) (c : K) :
    pullbackFunction f hgen (stalkConstants ybase (genericPoint Y) c) =
      stalkConstants xbase (genericPoint X) c := by
  unfold pullbackFunction stalkConstants
  change (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ ybase.appTop ≫
      Y.presheaf.germ ⊤ (genericPoint Y) trivial) ≫
      (eqToHom (congrArg (fun z : Y => Y.presheaf.stalk z) hgen.symm) ≫
      f.stalkMap (genericPoint X))).hom c = _
  have h1 :
      ybase.appTop ≫ Y.presheaf.germ ⊤ (genericPoint Y) trivial ≫
        eqToHom (congrArg (fun z : Y => Y.presheaf.stalk z) hgen.symm) ≫
        f.stalkMap (genericPoint X) =
      xbase.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial := by
    rw [← Category.assoc (Y.presheaf.germ ⊤ (genericPoint Y) trivial),
      stalk_germ_eqToHom hgen]
    have hg := Scheme.Hom.germ_stalkMap f ⊤ (genericPoint X) trivial
    rw [hg]
    have happ : ybase.appTop ≫ f.app ⊤ = xbase.appTop ≫ X.presheaf.map (eqToHom (by simp)).op := by
      rw [← hbase]
      simp [Scheme.Hom.appTop, Scheme.Hom.app]
    rw [← Category.assoc, happ, Category.assoc]
    congr 1
    exact X.presheaf.germ_res (eqToHom (by simp : f ⁻¹ᵁ ⊤ = ⊤)) (genericPoint X) (by simp)
  simp only [Category.assoc]
  rw [h1]

/-- A small birational morphism over `FieldSpec K` induces a `K`-fixing isomorphism of function
fields. -/
private lemma isSmallBirational_functionFieldEquiv {K : Type} [Field K] {X Y : Scheme}
    [IsIntegral X] [IsIntegral Y] {f : X ⟶ Y} (hf : IsSmallBirational f)
    (xbase : X ⟶ FieldSpec K) (ybase : Y ⟶ FieldSpec K) (hbase : f ≫ ybase = xbase) :
    ∃ e : Y.functionField ≃+* X.functionField,
      ∀ c : K,
        e (stalkConstants ybase (genericPoint Y) c) =
          stalkConstants xbase (genericPoint X) c := by
  have hgen : f (genericPoint X) = genericPoint Y := isSmallBirational_genericPoint_eq hf
  have : IsIso (f.stalkMap (genericPoint X)) :=
    isSmallBirational_isIso_stalkMap_genericPoint hf
  let φ : Y.functionField ⟶ X.functionField :=
    eqToHom (congrArg (fun z : Y => Y.presheaf.stalk z) hgen.symm) ≫
      f.stalkMap (genericPoint X)
  have : IsIso φ := inferInstance
  let e : Y.functionField ≃+* X.functionField :=
    { φ.hom with
      invFun := (inv φ).hom
      left_inv := fun x => by
        change (φ ≫ inv φ).hom x = x
        simp
      right_inv := fun x => by
        change (inv φ ≫ φ).hom x = x
        simp }
  refine ⟨e, fun c => ?_⟩
  exact pullbackFunction_stalkConstants f xbase ybase hbase hgen c

/-! ### Part 3: Boundary conservation and function-field invariance along flip sequences -/

private lemma flip_codim1_boundary {K : Type} [Field K] {d : ℕ} {A B : KltPair K d}
    (h : IsFlip A B) :
    ∃ e : {x : A.V.X // coheight x = 1} ≃ {y : B.V.X // coheight y = 1},
      ∀ x, B.boundary (e x).1 = A.boundary x.1 := by
  obtain ⟨W, f, g, _, _, _, _, hf, hg, hbd, _, _, _⟩ := h
  let ef := isSmallBirational_codim1Equiv hf
  let eg := isSmallBirational_codim1Equiv hg
  refine ⟨ef.trans eg.symm, fun x => ?_⟩
  have hfg : f x.1 = g (eg.symm (ef x)).1 := by
    have h1 : (eg (eg.symm (ef x))).1 = (ef x).1 := by simp
    exact h1.symm
  exact hbd x.1 (eg.symm (ef x)).1 x.2 (eg.symm (ef x)).2 hfg

private lemma flip_boundary_range_eq {K : Type} [Field K] {d : ℕ} {A B : KltPair K d}
    (h : IsFlip A B) : Set.range B.boundary = Set.range A.boundary := by
  obtain ⟨e, he⟩ := flip_codim1_boundary h
  have hzeroA : (0 : ℚ) ∈ Set.range A.boundary := by
    refine ⟨genericPoint A.V.X, A.boundary_codim _ ?_⟩
    have h0 : coheight (genericPoint A.V.X) = 0 := by
      rw [coheight_eq_zero]
      intro y hy
      exact (genericPoint_spec A.V.X).specializes trivial
    rw [h0]
    simp
  have hzeroB : (0 : ℚ) ∈ Set.range B.boundary := by
    refine ⟨genericPoint B.V.X, B.boundary_codim _ ?_⟩
    have h0 : coheight (genericPoint B.V.X) = 0 := by
      rw [coheight_eq_zero]
      intro y hy
      exact (genericPoint_spec B.V.X).specializes trivial
    rw [h0]
    simp
  ext q
  constructor
  · rintro ⟨y, rfl⟩
    by_cases hy : coheight y = 1
    · refine ⟨(e.symm ⟨y, hy⟩).1, ?_⟩
      have hq := he (e.symm ⟨y, hy⟩)
      simpa using hq.symm
    · rw [B.boundary_codim y hy]
      exact hzeroA
  · rintro ⟨x, rfl⟩
    by_cases hx : coheight x = 1
    · refine ⟨(e ⟨x, hx⟩).1, he ⟨x, hx⟩⟩
    · rw [A.boundary_codim x hx]
      exact hzeroB

private lemma flip_boundary_support_ncard_eq {K : Type} [Field K] {d : ℕ} {A B : KltPair K d}
    (h : IsFlip A B) :
    (Function.support B.boundary).ncard = (Function.support A.boundary).ncard := by
  obtain ⟨e, he⟩ := flip_codim1_boundary h
  have hcoA : ∀ x ∈ Function.support A.boundary, coheight x = 1 := by
    intro x hx
    by_contra hne
    exact hx (A.boundary_codim x hne)
  have hcoB : ∀ y ∈ Function.support B.boundary, coheight y = 1 := by
    intro y hy
    by_contra hne
    exact hy (B.boundary_codim y hne)
  symm
  refine Set.ncard_congr (fun x hx => (e ⟨x, hcoA x hx⟩).1) ?_ ?_ ?_
  · intro x hx
    show B.boundary (e ⟨x, hcoA x hx⟩).1 ≠ 0
    rw [he ⟨x, hcoA x hx⟩]
    exact hx
  · intro x₁ x₂ hx₁ hx₂ heq
    have hsub : e ⟨x₁, hcoA x₁ hx₁⟩ = e ⟨x₂, hcoA x₂ hx₂⟩ := Subtype.ext heq
    exact congrArg Subtype.val (e.injective hsub)
  · intro y hy
    let x := e.symm ⟨y, hcoB y hy⟩
    refine ⟨x.1, ?_, ?_⟩
    · show A.boundary x.1 ≠ 0
      rw [← he x]
      simpa [x] using hy
    · have hsub : (⟨x.1, hcoA x.1 (by show A.boundary x.1 ≠ 0; rw [← he x]; simpa [x] using hy)⟩ :
          {x : A.V.X // coheight x = 1}) = x := Subtype.ext rfl
      rw [hsub]
      simp [x]

private lemma flip_functionField_equiv {K : Type} [Field K] {d : ℕ} {A B : KltPair K d}
    (h : IsFlip A B) :
    ∃ e : A.V.X.functionField ≃+* B.V.X.functionField,
      ∀ c : K,
        e (stalkConstants A.V.base (genericPoint A.V.X) c) =
          stalkConstants B.V.base (genericPoint B.V.X) c := by
  obtain ⟨W, f, g, hfbase, hgbase, _, _, hf, hg, _, _, _, _⟩ := h
  obtain ⟨ef, hef⟩ := isSmallBirational_functionFieldEquiv hf A.V.base W.base hfbase
  obtain ⟨eg, heg⟩ := isSmallBirational_functionFieldEquiv hg B.V.base W.base hgbase
  refine ⟨ef.symm.trans eg, fun c => ?_⟩
  simp only [RingEquiv.trans_apply]
  have h1 : ef.symm (stalkConstants A.V.base (genericPoint A.V.X) c) =
      stalkConstants W.base (genericPoint W.X) c := by
    apply ef.injective
    simp [hef c]
  rw [h1, heg c]

private lemma flipSeq_invariants {K : Type} [Field K] {d : ℕ}
    (X : ℕ → KltPair K d) (hflip : ∀ i : ℕ, IsFlip (X i) (X (i + 1))) :
    (∀ i, Set.range (X i).boundary = Set.range (X 0).boundary) ∧
    (∀ i, (Function.support (X i).boundary).ncard = (Function.support (X 0).boundary).ncard) ∧
    (∀ i, ∃ e : (X 0).V.X.functionField ≃+* (X i).V.X.functionField,
      ∀ c : K,
        e (stalkConstants (X 0).V.base (genericPoint (X 0).V.X) c) =
          stalkConstants (X i).V.base (genericPoint (X i).V.X) c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    induction i with
    | zero => rfl
    | succ i ih => exact (flip_boundary_range_eq (hflip i)).trans ih
  · intro i
    induction i with
    | zero => rfl
    | succ i ih => exact (flip_boundary_support_ncard_eq (hflip i)).trans ih
  · intro i
    induction i with
    | zero => exact ⟨RingEquiv.refl _, fun _ => rfl⟩
    | succ i ih =>
      obtain ⟨e₁, he₁⟩ := ih
      obtain ⟨e₂, he₂⟩ := flip_functionField_equiv (hflip i)
      refine ⟨e₁.trans e₂, fun c => ?_⟩
      simp only [RingEquiv.trans_apply, he₁ c, he₂ c]

private lemma flipSeq_finite_coeff_set {K : Type} [Field K] {d : ℕ}
    (X : ℕ → KltPair K d) (hflip : ∀ i : ℕ, IsFlip (X i) (X (i + 1))) :
    ∃ B₀ : Finset ℚ, (∀ q ∈ B₀, 0 ≤ q) ∧ ∀ i x, (X i).boundary x ∈ B₀ := by
  classical
  let B₀ : Finset ℚ := insert 0 ((X 0).boundary_finite.toFinset.image (X 0).boundary)
  have hrange := (flipSeq_invariants X hflip).1
  refine ⟨B₀, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hmem
    · exact le_rfl
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hmem
      exact (X 0).boundary_nonneg x
  · intro i x
    have hmem : (X i).boundary x ∈ Set.range (X 0).boundary := by
      rw [← hrange i]
      exact ⟨x, rfl⟩
    obtain ⟨x₀, hx₀⟩ := hmem
    rw [← hx₀]
    by_cases h0 : (X 0).boundary x₀ = 0
    · rw [h0]
      exact Finset.mem_insert_self 0 _
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      refine ⟨x₀, ?_, rfl⟩
      exact (X 0).boundary_finite.mem_toFinset.mpr h0

private lemma flipSeq_boundary_dichotomy {K : Type} [Field K] {d : ℕ}
    (X : ℕ → KltPair K d) (hflip : ∀ i : ℕ, IsFlip (X i) (X (i + 1))) :
    (∀ i x, (X i).boundary x = 0) ∨ (∀ i, (Function.support (X i).boundary).Nonempty) := by
  have hrange := (flipSeq_invariants X hflip).1
  by_cases h0 : ∀ x, (X 0).boundary x = 0
  · left
    intro i x
    have hmem : (X i).boundary x ∈ Set.range (X 0).boundary := by
      rw [← hrange i]
      exact ⟨x, rfl⟩
    obtain ⟨x₀, hx₀⟩ := hmem
    rw [← hx₀, h0 x₀]
  · right
    push Not at h0
    obtain ⟨x₀, hx₀⟩ := h0
    intro i
    have hmem : (X 0).boundary x₀ ∈ Set.range (X i).boundary := by
      rw [hrange i]
      exact ⟨x₀, rfl⟩
    obtain ⟨xi, hxi⟩ := hmem
    refine ⟨xi, ?_⟩
    show (X i).boundary xi ≠ 0
    rw [hxi]
    exact hx₀

/-! ### Part 4: Nonemptiness and codimension `≥ 2` of the flipping locus -/

/-- Every flip contraction `f : A.V.X ⟶ W.X` collapses a smooth projective curve, so `f` is never
injective and the complement of any open isomorphism locus `f ⁻¹ᵁ U` contains at least two
distinct points (and is disjoint from all codimension-1 points when `U` witnesses
`IsSmallBirational f`). -/
private lemma flip_exceptional_locus_nonempty {K : Type} [Field K] {d : ℕ} {A B : KltPair K d}
    (h : IsFlip A B) :
    ∃ (W : ProjectiveVariety K) (f : A.V.X ⟶ W.X),
      IsSmallBirational f ∧ ¬ Function.Injective f ∧
      ∀ U : W.X.Opens, IsIso (f ∣_ U) →
        ∃ x y : A.V.X, x ≠ y ∧ x ∉ (f ⁻¹ᵁ U : Set A.V.X) ∧ y ∉ (f ⁻¹ᵁ U : Set A.V.X) := by
  obtain ⟨W, f, g, _, _, _, _, hf, _, _, hpic, _, _⟩ := h
  obtain ⟨⟨C, hc, hn, c, gC, e, hcurve, _, _⟩, _⟩ := hpic
  obtain ⟨_, _, _, _, ⟨x₀, y₀, hne⟩, ⟨p, _, hgf⟩⟩ := hcurve
  have hsub : Subsingleton (FieldSpec K) := by
    change Subsingleton (PrimeSpectrum K)
    infer_instance
  have hfx : f (gC x₀) = f (gC y₀) := by
    have h1 : f (gC x₀) = p (c x₀) := congrArg (fun φ : C ⟶ W.X => φ x₀) hgf
    have h2 : f (gC y₀) = p (c y₀) := congrArg (fun φ : C ⟶ W.X => φ y₀) hgf
    rw [h1, h2, Subsingleton.elim (c x₀) (c y₀)]
  refine ⟨W, f, hf, fun hinj => hne (hinj hfx), fun U hUiso => ?_⟩
  have : IsIso (f ∣_ U) := hUiso
  have hnotx : gC x₀ ∉ (f ⁻¹ᵁ U : Set A.V.X) := by
    intro hx
    have hy : gC y₀ ∈ (f ⁻¹ᵁ U : Set A.V.X) := by
      show f (gC y₀) ∈ U
      rw [← hfx]
      exact hx
    let a₀ : (f ⁻¹ᵁ U).toScheme := ⟨gC x₀, hx⟩
    let b₀ : (f ⁻¹ᵁ U).toScheme := ⟨gC y₀, hy⟩
    have heq : (f ∣_ U) a₀ = (f ∣_ U) b₀ := by
      apply Subtype.ext
      rw [morphismRestrict_apply_val f U a₀, morphismRestrict_apply_val f U b₀]
      exact hfx
    have hinjU : Function.Injective (f ∣_ U) := (f ∣_ U).isOpenEmbedding.injective
    exact hne (congrArg Subtype.val (hinjU heq))
  have hnoty : gC y₀ ∉ (f ⁻¹ᵁ U : Set A.V.X) := by
    intro hy
    apply hnotx
    show f (gC x₀) ∈ U
    rw [hfx]
    exact hy
  exact ⟨gC x₀, gC y₀, hne, hnotx, hnoty⟩

/-! ### Part 5: Exact logical equivalence `main ↔ H1 ∧ H2 ∧ H3` -/

/-- The reduction introduces zero strengthening: the original conjecture implies `H1 ∧ H2 ∧ H3`. -/
private theorem main_implies_all :
    type_of% @OMA.S_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_c2.main →
      H1 ∧ H2 ∧ H3 := by
  intro hmain
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ _ ⟨X, _, hflip, _, _, _, _⟩
    exact hmain K 4 (by omega) ⟨X, hflip⟩
  · intro K _ _ _ d hd ⟨X, hflip, _, _⟩
    exact hmain K d (by omega) ⟨X, hflip⟩
  · intro K _ _ _ d hd ⟨X, _, hflip, _, _, _, _, _⟩
    exact hmain K d (by omega) ⟨X, hflip⟩

end

end Helpers

theorem main :
    H1 → H2 → H3 →
      type_of% @OMA.S_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_c2.main := by
  intro h1 h2 h3 K _ _ _ d hd ⟨X, hflip⟩
  obtain ⟨_, hncard, hff⟩ := flipSeq_invariants X hflip
  obtain ⟨B₀, hB₀_nonneg, hB₀_mem⟩ := flipSeq_finite_coeff_set X hflip
  by_cases hd4 : d = 4
  · subst hd4
    exact h1 K ⟨X, B₀, hflip, hB₀_nonneg, hB₀_mem, hncard, hff⟩
  · have hd5 : 5 ≤ d := by omega
    rcases flipSeq_boundary_dichotomy X hflip with hzero | hpos
    · exact h2 K d hd5 ⟨X, hflip, hzero, hff⟩
    · exact h3 K d hd5 ⟨X, B₀, hflip, hpos, hB₀_nonneg, hB₀_mem, hncard, hff⟩

end OMA.R_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_c2_R1
