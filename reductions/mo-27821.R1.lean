import OMAStatements.S_mo_27821

/-!
# Relative-dimension constancy, projective and zero-dimensional closure, and characteristic split for finite alterations

Source: https://mathoverflow.net/questions/27821

Splits `mo-27821` into two hypotheses:
* `H1`: Characteristic-zero SNC compactification (Hironaka) — every non-projective smooth integral
  quasi-projective variety of dimension `d ≥ 1` over a field of characteristic `0` admits a
  `GoodCompactification` directly (so `U = X`, `f = 𝟙 X` suffices).
* `H2`: Positive-characteristic core — every non-projective smooth integral quasi-projective
  variety of dimension `d ≥ 1` over a perfect field of prime characteristic `p` admits a smooth
  integral finite dominant alteration with a `GoodCompactification`.

Unconditionally proved here:
1. Constant relative dimension: every smooth morphism `x : X ⟶ base k` from an integral scheme `X`
   satisfies `SmoothOfRelativeDimension d x` for a unique `d : ℕ` (via `IrreducibleSpace X`,
   `exists_basicOpen_le_affine_inter`, and `IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential`).
2. Reduction from `GoodCompactification k x` to the alteration conclusion via `U = X, f = 𝟙 X`.
3. Complete closure of the projective case (`ProjectiveOver k x`) with `B = X, j = 𝟙 X, r = 0`
   using `IsIso (IdealSheafData.subschemeι ⊥)`.
4. Separatedness of `projectiveSpaceMap k n` over `base k`.
5. Complete closure of the zero-dimensional case (`SmoothOfRelativeDimension 0 x`): étaleness
   forces `LocallyQuasiFinite x`, hence `DiscreteTopology X`, hence `Subsingleton X` by
   irreducibility, hence `CompactSpace X`, `IsFinite x`, `IsFinite i`, `IsClosedImmersion i`,
   and `ProjectiveOver k x`.
6. Field characteristic dichotomy (`CharZero k ∨ ∃ p, p.Prime ∧ CharP k p`).
-/

namespace OMA.R_mo_27821_R1

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_27821

noncomputable local instance (k : Type) [Field k] (n : ℕ) : GradedAlgebra (grading k n) :=
  MvPolynomial.gradedAlgebra

/-! ### 1. Constant relative dimension for smooth integral varieties over a field -/

private lemma exists_submersive_dim_of_isStandardSmooth {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsStandardSmooth R S] :
    ∃ d : ℕ, Algebra.IsStandardSmoothOfRelativeDimension d R S := by
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := (inferInstance : Algebra.IsStandardSmooth R S).out
  exact ⟨P.dimension, ⟨⟨ι, σ, hσ, hι, P, rfl⟩⟩⟩

private lemma isStandardSmoothOfRelativeDimension_ringHom_exists {R S : Type*}
    [CommRing R] [CommRing S] {f : R →+* S} (hf : f.IsStandardSmooth) :
    ∃ d : ℕ, RingHom.IsStandardSmoothOfRelativeDimension d f := by
  algebraize [f]
  have : Algebra.IsStandardSmooth R S := hf
  obtain ⟨d, hd⟩ := exists_submersive_dim_of_isStandardSmooth (R := R) (S := S)
  exact ⟨d, hd⟩

private lemma isStandardSmoothOfRelativeDimension_unique_of_nontrivial {R S : Type*}
    [CommRing R] [CommRing S] [Nontrivial S] {f : R →+* S} {d₁ d₂ : ℕ}
    (h₁ : RingHom.IsStandardSmoothOfRelativeDimension d₁ f)
    (h₂ : RingHom.IsStandardSmoothOfRelativeDimension d₂ f) : d₁ = d₂ := by
  algebraize [f]
  have : Algebra.IsStandardSmoothOfRelativeDimension d₁ R S := h₁
  have : Algebra.IsStandardSmoothOfRelativeDimension d₂ R S := h₂
  have hr₁ : Module.rank S (KaehlerDifferential R S) = d₁ :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential d₁
  have hr₂ : Module.rank S (KaehlerDifferential R S) = d₂ :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential d₂
  exact Nat.cast_injective (R := Cardinal) (hr₁.symm.trans hr₂)

private lemma eq_top_of_mem_base {k : Type} [Field k] {U : (base k).Opens}
    {y : base k} (hy : y ∈ U) : U = ⊤ := by
  ext z
  constructor
  · intro _; trivial
  · intro _
    have hsub : Subsingleton (base k) := inferInstance
    rwa [Subsingleton.elim z y]

private lemma isStandardSmoothOfRelativeDimension_basicOpen {k : Type} [Field k]
    {X : Scheme.{0}} (x : X ⟶ base k) {U : (base k).Opens}
    {V : X.Opens} (hV : IsAffineOpen V) (e : V ≤ x ⁻¹ᵁ U) {d : ℕ}
    (hd : RingHom.IsStandardSmoothOfRelativeDimension d (x.appLE U V e).hom)
    (r : Γ(X, V)) :
    RingHom.IsStandardSmoothOfRelativeDimension d
      (x.appLE U (X.basicOpen r) ((X.basicOpen_le r).trans e)).hom := by
  have : IsLocalization.Away r Γ(X, X.basicOpen r) := hV.isLocalization_basicOpen r
  have h0 : (algebraMap Γ(X, V) Γ(X, X.basicOpen r)).IsStandardSmoothOfRelativeDimension 0 :=
    RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway r
  have hcomp :
      (x.appLE U (X.basicOpen r) ((X.basicOpen_le r).trans e)).hom =
        (algebraMap Γ(X, V) Γ(X, X.basicOpen r)).comp (x.appLE U V e).hom := by
    change (x.appLE U (X.basicOpen r) ((X.basicOpen_le r).trans e)).hom =
      (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom.comp (x.appLE U V e).hom
    rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_map]
  rw [hcomp]
  simpa [Nat.zero_add] using RingHom.IsStandardSmoothOfRelativeDimension.comp h0 hd

private lemma nontrivial_sections_of_isAffineOpen_mem {X : Scheme.{0}} {W : X.Opens}
    (hW : IsAffineOpen W) {q : X} (hq : q ∈ W) :
    Nontrivial Γ(X, W) := by
  let P := hW.primeIdealOf ⟨q, hq⟩
  exact nontrivial_of_ne (0 : Γ(X, W)) 1 (fun h01 =>
    P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (h01 ▸ P.asIdeal.zero_mem) isUnit_one))

private lemma smooth_dim_eq_of_isIntegral {k : Type} [Field k]
    {X : Scheme.{0}} [IsIntegral X] (x : X ⟶ base k)
    {U₁ U₂ : (base k).Opens} {V₁ V₂ : X.Opens}
    (hV₁ : IsAffineOpen V₁) (hV₂ : IsAffineOpen V₂)
    {p₁ p₂ : X} (hp₁ : p₁ ∈ V₁) (hp₂ : p₂ ∈ V₂)
    (e₁ : V₁ ≤ x ⁻¹ᵁ U₁) (e₂ : V₂ ≤ x ⁻¹ᵁ U₂) {d₁ d₂ : ℕ}
    (hd₁ : RingHom.IsStandardSmoothOfRelativeDimension d₁ (x.appLE U₁ V₁ e₁).hom)
    (hd₂ : RingHom.IsStandardSmoothOfRelativeDimension d₂ (x.appLE U₂ V₂ e₂).hom) :
    d₁ = d₂ := by
  have hU₁ : U₁ = ⊤ := eq_top_of_mem_base (e₁ hp₁)
  have hU₂ : U₂ = ⊤ := eq_top_of_mem_base (e₂ hp₂)
  subst hU₁; subst hU₂
  have hinter : ((V₁ : Set X) ∩ (V₂ : Set X)).Nonempty :=
    nonempty_preirreducible_inter V₁.isOpen V₂.isOpen ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
  obtain ⟨q, hq₁, hq₂⟩ := hinter
  obtain ⟨r₁, r₂, hreq, hqr₁⟩ := exists_basicOpen_le_affine_inter hV₁ hV₂ q ⟨hq₁, hq₂⟩
  have hd₁' : RingHom.IsStandardSmoothOfRelativeDimension d₁
      (x.appLE ⊤ (X.basicOpen r₁) ((X.basicOpen_le r₁).trans e₁)).hom :=
    isStandardSmoothOfRelativeDimension_basicOpen x hV₁ e₁ hd₁ r₁
  have hd₂' : RingHom.IsStandardSmoothOfRelativeDimension d₂
      (x.appLE ⊤ (X.basicOpen r₂) ((X.basicOpen_le r₂).trans e₂)).hom :=
    isStandardSmoothOfRelativeDimension_basicOpen x hV₂ e₂ hd₂ r₂
  have hd₂_r₁ : RingHom.IsStandardSmoothOfRelativeDimension d₂
      (x.appLE ⊤ (X.basicOpen r₁) ((X.basicOpen_le r₁).trans e₁)).hom := by
    have h : ∀ (W : X.Opens), W = X.basicOpen r₂ → ∀ (eW : W ≤ x ⁻¹ᵁ ⊤),
        RingHom.IsStandardSmoothOfRelativeDimension d₂ (x.appLE ⊤ W eW).hom := by
      rintro W rfl eW
      exact hd₂'
    exact h (X.basicOpen r₁) hreq _
  have : Nontrivial Γ(X, X.basicOpen r₁) :=
    nontrivial_sections_of_isAffineOpen_mem (hV₁.basicOpen r₁) hqr₁
  exact isStandardSmoothOfRelativeDimension_unique_of_nontrivial hd₁' hd₂_r₁

private lemma exists_smoothOfRelativeDimension_of_isIntegral {k : Type} [Field k]
    {X : Scheme.{0}} [IsIntegral X] (x : X ⟶ base k) [Smooth x] :
    ∃ d : ℕ, SmoothOfRelativeDimension d x := by
  have : Nonempty X := inferInstance
  let p₀ : X := Classical.arbitrary X
  obtain ⟨U₀, hU₀, V₀, hV₀, hp₀, e₀, hss₀⟩ := Smooth.exists_isStandardSmooth x p₀
  obtain ⟨d, hd₀⟩ := isStandardSmoothOfRelativeDimension_ringHom_exists hss₀
  refine ⟨d, ⟨fun p => ?_⟩⟩
  obtain ⟨U, hU, V, hV, hp, e, hss⟩ := Smooth.exists_isStandardSmooth x p
  obtain ⟨d', hd'⟩ := isStandardSmoothOfRelativeDimension_ringHom_exists hss
  have hdd' : d = d' := smooth_dim_eq_of_isIntegral x hV₀ hV hp₀ hp e₀ e hd₀ hd'
  exact ⟨U, hU, V, hV, hp, e, hdd' ▸ hd'⟩

/-! ### 2. Direct reduction from `GoodCompactification` and projective closure -/

private lemma alteration_of_goodCompactification {k : Type} [Field k]
    {X : Scheme.{0}} (x : X ⟶ base k) [IsIntegral X] [Smooth x]
    (hgc : GoodCompactification k x) :
    ∃ (U : Scheme) (f : U ⟶ X),
      IsIntegral U ∧ IsFinite f ∧ IsDominant f ∧ Smooth (f ≫ x) ∧
      GoodCompactification k (f ≫ x) := by
  refine ⟨X, 𝟙 X, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · simpa using (inferInstance : Smooth x)
  · simpa using hgc

private lemma goodCompactification_of_projectiveOver {k : Type} [Field k]
    {X : Scheme.{0}} (x : X ⟶ base k) [IsIntegral X]
    {d : ℕ} [SmoothOfRelativeDimension d x] (hproj : ProjectiveOver k x) :
    GoodCompactification k x := by
  refine ⟨X, x, 𝟙 X, d, 0, Fin.elim0, inferInstance, hproj, inferInstance, inferInstance,
    Category.id_comp x, ?_, ?_, fun i => Fin.elim0 i, ?_⟩
  · simpa using (denseRange_id (X := X))
  · ext p
    simp [Set.range_id]
  · intro s _
    have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
    subst hs
    refine ⟨Nat.zero_le d, ?_⟩
    simp only [Finset.card_empty, Nat.sub_zero]
    have hbot : (∅ : Finset (Fin 0)).sup (Fin.elim0 : Fin 0 → X.IdealSheafData) = ⊥ :=
      Finset.sup_empty
    generalize hI : (∅ : Finset (Fin 0)).sup (Fin.elim0 : Fin 0 → X.IdealSheafData) = I
    have hIbot : I = ⊥ := hI.symm.trans hbot
    subst hIbot
    have : IsIso ((⊥ : X.IdealSheafData).subschemeι) := inferInstance
    have : IsOpenImmersion ((⊥ : X.IdealSheafData).subschemeι) := inferInstance
    have : SmoothOfRelativeDimension 0 ((⊥ : X.IdealSheafData).subschemeι) := inferInstance
    simpa [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + d)
        ((⊥ : X.IdealSheafData).subschemeι ≫ x))

/-! ### 3. Separatedness of projective space and zero-dimensional closure -/

private lemma isSeparated_projectiveSpaceMap (k : Type) [Field k] (n : ℕ) :
    IsSeparated (projectiveSpaceMap k n) := by
  unfold projectiveSpaceMap
  infer_instance

private lemma locallyQuasiFinite_of_etale {X Y : Scheme.{0}} (f : X ⟶ Y) [Etale f] :
    LocallyQuasiFinite f := by
  have : FormallyUnramified f := inferInstance
  have : LocallyOfFiniteType f := inferInstance
  rw [HasRingHomProperty.eq_affineLocally @LocallyQuasiFinite,
    affineLocally_iff_forall_isAffineOpen]
  intro U hU V hV e
  have h1 := f.formallyUnramified_appLE hU hV e
  have h2 := f.finiteType_appLE hU hV e
  algebraize [(f.appLE U V e).hom]
  have : Algebra.FormallyUnramified Γ(Y, U) Γ(X, V) := h1
  have : Algebra.FiniteType Γ(Y, U) Γ(X, V) := h2
  exact inferInstanceAs (Algebra.QuasiFinite Γ(Y, U) Γ(X, V))

private lemma subsingleton_of_isIntegral_of_smoothOfRelativeDimension_zero
    {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    (x : X ⟶ base k) [SmoothOfRelativeDimension 0 x] :
    Subsingleton X := by
  have : Etale x := (Etale.iff_smoothOfRelativeDimension_zero x).mpr inferInstance
  have : LocallyQuasiFinite x := locallyQuasiFinite_of_etale x
  have : Nonempty (base k) := inferInstance
  let y₀ : base k := Classical.arbitrary (base k)
  have hpre : x ⁻¹' ({y₀} : Set (base k)) = Set.univ := by
    ext p
    simp [Subsingleton.elim (x p) y₀]
  have hdisc_univ : _root_.IsDiscrete (Set.univ : Set X) := by
    rw [← hpre]
    exact x.isDiscrete_preimage_singleton y₀
  have : DiscreteTopology X := isDiscrete_univ_iff.mp hdisc_univ
  refine ⟨fun a b => ?_⟩
  have hinter : (({a} : Set X) ∩ ({b} : Set X)).Nonempty :=
    nonempty_preirreducible_inter (isOpen_discrete {a}) (isOpen_discrete {b}) ⟨a, rfl⟩ ⟨b, rfl⟩
  obtain ⟨c, hca, hcb⟩ := hinter
  exact hca.symm.trans hcb

private lemma projectiveOver_of_smoothOfRelativeDimension_zero
    {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    (x : X ⟶ base k) [SmoothOfRelativeDimension 0 x]
    (n : ℕ) (i : X ⟶ Proj (grading k n)) [IsImmersion i]
    (hi : i ≫ projectiveSpaceMap k n = x) :
    ProjectiveOver k x := by
  have : Etale x := (Etale.iff_smoothOfRelativeDimension_zero x).mpr inferInstance
  have : LocallyQuasiFinite x := locallyQuasiFinite_of_etale x
  have : Subsingleton X := subsingleton_of_isIntegral_of_smoothOfRelativeDimension_zero x
  have : Finite X := inferInstance
  have : CompactSpace X := inferInstance
  have : QuasiCompact x := by
    refine ⟨fun U _ _ => ?_⟩
    exact (isClosed_discrete (x ⁻¹' U)).isCompact
  have : IsArtinianRing k := inferInstance
  have : IsLocallyArtinian (base k) := by
    dsimp only [base]
    infer_instance
  have : IsFinite x := IsFinite.of_locallyQuasiFinite x
  have : IsSeparated (projectiveSpaceMap k n) := isSeparated_projectiveSpaceMap k n
  have : IsFinite (i ≫ projectiveSpaceMap k n) := hi ▸ inferInstance
  have : IsFinite i := IsFinite.of_comp i (projectiveSpaceMap k n)
  have : Mono i := inferInstance
  have : IsClosedImmersion i :=
    (IsClosedImmersion.iff_isFinite_and_mono i).mpr ⟨inferInstance, inferInstance⟩
  exact ⟨n, i, inferInstance, hi⟩

/-! ### 4. Characteristic dichotomy -/

private lemma charZero_or_exists_prime_charP (k : Type) [Field k] :
    CharZero k ∨ ∃ p : ℕ, p.Prime ∧ CharP k p := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hprime | rfl
  · exact Or.inr ⟨p, hprime, hp⟩
  · exact Or.inl (CharP.charP_to_charZero k)

/-! ### 5. Reduction hypotheses and main reduction -/

/-- Characteristic-zero SNC compactification (Hironaka): every non-projective smooth integral
quasi-projective variety of positive relative dimension `d ≥ 1` over a field of characteristic `0`
admits a strict normal crossings `GoodCompactification`. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (X : Scheme.{0}) (x : X ⟶ base k) (d : ℕ),
    1 ≤ d → IsIntegral X → SmoothOfRelativeDimension d x → ¬ ProjectiveOver k x →
    (∃ (n : ℕ) (i : X ⟶ Proj (grading k n)),
      IsImmersion i ∧ i ≫ projectiveSpaceMap k n = x) →
    GoodCompactification k x

/-- Positive-characteristic core: every non-projective smooth integral quasi-projective variety
of positive relative dimension `d ≥ 1` over a perfect field of prime characteristic `p` admits
a smooth integral finite dominant alteration with a `GoodCompactification`. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (x : X ⟶ base k) (d : ℕ),
      1 ≤ d → IsIntegral X → SmoothOfRelativeDimension d x → ¬ ProjectiveOver k x →
      (∃ (n : ℕ) (i : X ⟶ Proj (grading k n)),
        IsImmersion i ∧ i ≫ projectiveSpaceMap k n = x) →
      ∃ (U : Scheme) (f : U ⟶ X),
        IsIntegral U ∧ IsFinite f ∧ IsDominant f ∧ Smooth (f ≫ x) ∧
        GoodCompactification k (f ≫ x)

theorem main : H1 → H2 → type_of% @OMA.S_mo_27821.main := by
  intro h1 h2 k _ _ X x hInt hSm hQP
  have : IsIntegral X := hInt
  have : Smooth x := hSm
  obtain ⟨d, hd⟩ := exists_smoothOfRelativeDimension_of_isIntegral x
  have : SmoothOfRelativeDimension d x := hd
  by_cases hproj : ProjectiveOver k x
  · exact alteration_of_goodCompactification x (goodCompactification_of_projectiveOver (d := d) x hproj)
  · rcases d with _ | d'
    · obtain ⟨n, i, hi_imm, hi_eq⟩ := hQP
      have : IsImmersion i := hi_imm
      have hproj0 : ProjectiveOver k x :=
        projectiveOver_of_smoothOfRelativeDimension_zero x n i hi_eq
      exact (hproj hproj0).elim
    · have hdpos : 1 ≤ d' + 1 := Nat.succ_le_succ (Nat.zero_le d')
      rcases charZero_or_exists_prime_charP k with hchar0 | ⟨p, hp, hcharp⟩
      · have : CharZero k := hchar0
        exact alteration_of_goodCompactification x
          (h1 k X x (d' + 1) hdpos hInt hd hproj hQP)
      · exact h2 k p hp hcharp X x (d' + 1) hdpos hInt hd hproj hQP

end OMA.R_mo_27821_R1
