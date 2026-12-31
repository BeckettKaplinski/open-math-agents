import OMAStatements.S_mo_429394

-- Reduction mo-429394.R1 of Rational equivalence of smooth closed manifolds
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_429394_R1

-- Common-source and normal bordism ideas from @Cameron-Lyons, board
-- notes 3291983–3291986 for mo-429394. The reduction below separates
-- the initial normal data from a single surgery and iterates via ranks.

open CategoryTheory CategoryTheory.Limits OMA.S_mo_429394 AlgebraicTopology
open scoped Manifold ContDiff Simplicial
universe u v

/-- Rational duality facts for a single manifold, including surjectivity in
every degree for maps of nonzero degree. -/
def H1 : Prop :=
  ∀ (d : ℕ) (X : TopCat.{0}), SimplyConnectedSpace X → IsClosedSmoothManifold d X →
    let F := fun i : ℕ => (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj
      (ModuleCat.of ℚ (ULift.{0} ℚ))
    let b := fun i : ℕ => Module.finrank ℚ ((F i).obj X)
    (∀ i, Module.Finite ℚ ((F i).obj X)) ∧
    0 < b d ∧ (∀ i, d < i → b i = 0) ∧ (∀ i, i ≤ d → b i = b (d - i)) ∧
    ∀ (M : TopCat.{0}), SimplyConnectedSpace M → IsClosedSmoothManifold d M →
      ∀ f : M ⟶ X, (F d).map f ≠ 0 → ∀ i, Epi ((F i).map f)

/-- Refine just two arrows with common target. A candidate is the universal
cover of a CW model of the homotopy pullback. -/
def H2 : Prop :=
  ∀ (A B C : TopCat.{0}), SimplyConnectedSpace A → SimplyConnectedSpace B →
    SimplyConnectedSpace C → ∀ (f : A ⟶ C) (g : B ⟶ C),
    RationalHomologyEquivalence f → RationalHomologyEquivalence g →
      ∃ (T : TopCat.{0}) (p : T ⟶ A) (q : T ⟶ B),
        SimplyConnectedSpace T ∧ RationalHomologyEquivalence p ∧ RationalHomologyEquivalence q

/-- Over a single rational equivalence into a manifold, either lift a nonzero
degree endomorphism, or construct an initial normal representative. The
projection e describes a bundle whose pullback is the stabilized tangent
bundle. In dimension divisible by four a bordism to X can supply W, with
equal images of fundamental classes and the half-rank condition. The
initial manifold may have arbitrarily large homology kernels. -/
def H3 : Prop :=
  ∀ (d : ℕ) (X Z : TopCat.{0}) (g : Z ⟶ X), 0 < d →
  SimplyConnectedSpace X → IsClosedSmoothManifold d X → SimplyConnectedSpace Z →
  RationalHomologyEquivalence g →
  let F := fun i : ℕ => (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj
    (ModuleCat.of ℚ (ULift.{0} ℚ))
  (∃ h : X ⟶ Z, (F d).map (h ≫ g) ≠ 0) ∨
  (5 ≤ d ∧ ∃ (P : TopCat.{0}) (q : P ⟶ Z), SimplyConnectedSpace P ∧
    RationalHomologyEquivalence q ∧
    let p := q ≫ g
    let good := fun (M : TopCat.{0}) (f : M ⟶ P) =>
      SimplyConnectedSpace M ∧ T2Space M ∧ SecondCountableTopology M ∧ CompactSpace M ∧
      (F d).map (f ≫ p) ≠ 0 ∧
      (∃ c : ChartedSpace (EuclideanSpace ℝ (Fin d)) M, letI := c
        ∃ sm : IsManifold (𝓡 d) ∞ M, letI := sm
        ∃ k r : ℕ,
        let V := Fin r → ℝ
        ∃ (e : C(P, V →L[ℝ] V))
          (j : ∀ x : M, (TangentSpace (𝓡 d) x × (Fin k → ℝ)) →ₗ[ℝ] V),
          Continuous (fun v : TangentBundle (𝓡 d) M × (Fin k → ℝ) =>
            j v.1.proj (v.1.snd, v.2)) ∧
          (∀ y, (e y).comp (e y) = e y) ∧
          ∀ x, Function.Injective (j x) ∧ LinearMap.range (j x) =
            LinearMap.range (e (f x)).toLinearMap) ∧
      (4 ∣ d → ∃ (W : TopCat.{0}) (a : M ⟶ W) (b : X ⟶ W)
        (v : (F d).obj M) (w : (F d).obj X) (t : ℚ), w ≠ 0 ∧ t ≠ 0 ∧
        (F d).map (f ≫ p) v = (t^2) • w ∧ (F d).map a v = (F d).map b w ∧
        let G := F (d/2)
        let L : Submodule ℚ (G.obj W) := LinearMap.range (G.map a).hom ⊔ LinearMap.range (G.map b).hom
        Module.finrank ℚ (G.obj M) + Module.finrank ℚ (G.obj X) ≤
          2 * Module.finrank ℚ L)
    ∃ (M : TopCat.{0}) (f : M ⟶ P), good M f)

/-- One normal surgery at the first kernel. The maps to the trace T only
control degrees through i. In particular no bound on higher Betti numbers
of the new manifold is requested. -/
def H4 : Prop :=
  ∀ (d : ℕ) (X P : TopCat.{0}) (p : P ⟶ X), 5 ≤ d →
  SimplyConnectedSpace X → IsClosedSmoothManifold d X → SimplyConnectedSpace P →
  RationalHomologyEquivalence p →
  let F := fun i : ℕ => (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj
    (ModuleCat.of ℚ (ULift.{0} ℚ))
  let good := fun (M : TopCat.{0}) (f : M ⟶ P) =>
    SimplyConnectedSpace M ∧ T2Space M ∧ SecondCountableTopology M ∧ CompactSpace M ∧
    (F d).map (f ≫ p) ≠ 0 ∧
    (∃ c : ChartedSpace (EuclideanSpace ℝ (Fin d)) M, letI := c
      ∃ sm : IsManifold (𝓡 d) ∞ M, letI := sm
      ∃ k r : ℕ,
      let V := Fin r → ℝ
      ∃ (e : C(P, V →L[ℝ] V))
        (j : ∀ x : M, (TangentSpace (𝓡 d) x × (Fin k → ℝ)) →ₗ[ℝ] V),
        Continuous (fun v : TangentBundle (𝓡 d) M × (Fin k → ℝ) =>
          j v.1.proj (v.1.snd, v.2)) ∧
        (∀ y, (e y).comp (e y) = e y) ∧
        ∀ x, Function.Injective (j x) ∧ LinearMap.range (j x) =
          LinearMap.range (e (f x)).toLinearMap) ∧
    (4 ∣ d → ∃ (W : TopCat.{0}) (a : M ⟶ W) (b : X ⟶ W)
      (v : (F d).obj M) (w : (F d).obj X) (t : ℚ), w ≠ 0 ∧ t ≠ 0 ∧
      (F d).map (f ≫ p) v = (t^2) • w ∧ (F d).map a v = (F d).map b w ∧
      let G := F (d/2)
      let L : Submodule ℚ (G.obj W) := LinearMap.range (G.map a).hom ⊔ LinearMap.range (G.map b).hom
      Module.finrank ℚ (G.obj M) + Module.finrank ℚ (G.obj X) ≤
        2 * Module.finrank ℚ L)
  ∀ (M : TopCat.{0}) (f : M ⟶ P), good M f →
    ∀ i, 2*i ≤ d → (∀ j, j < i → IsIso ((F j).map (f ≫ p))) →
    ¬ Mono ((F i).map (f ≫ p)) →
    ∃ (N : TopCat.{0}) (h : N ⟶ P) (T : TopCat.{0}) (a : M ⟶ T) (b : N ⟶ T),
      good N h ∧ ¬ Mono ((F i).map a) ∧
      ∀ j, j ≤ i → Epi ((F j).map a) ∧ Mono ((F j).map b)

-- The four geometric questions are all in Type 0. To apply them to arbitrary
-- universes, first express rational equivalence in terms of chains, then
-- close a family of small subsets under choices of the required witnesses.
-- This keeps the original endpoints up to homeomorphism.

lemma rep_cycle (S : ShortComplex (ModuleCat.{u} ℚ)) (x : S.X₂) (h : S.g x = 0) :
    ∃ y : S.cycles, S.iCycles y = x := by
  let a : S.moduleCatLeftHomologyData.K := (⟨x, h⟩ : LinearMap.ker S.g.hom)
  refine ⟨S.moduleCatCyclesIso.inv a, ?_⟩
  rw [← ModuleCat.comp_apply, S.moduleCatCyclesIso_inv_iCycles]
  rfl

lemma rep_bound (S : ShortComplex (ModuleCat.{u} ℚ)) (x : S.cycles) :
    S.homologyπ x = 0 ↔ ∃ y : S.X₁, S.f y = S.iCycles x := by
  have hi := (ModuleCat.mono_iff_injective S.moduleCatHomologyIso.hom).mp inferInstance
  rw [← hi.eq_iff, map_zero, ← ModuleCat.comp_apply, S.π_moduleCatCyclesIso_hom,
    ModuleCat.comp_apply, ← S.moduleCatCyclesIso_hom_i, ModuleCat.comp_apply]
  let a : LinearMap.ker S.g.hom := S.moduleCatCyclesIso.hom x
  change (LinearMap.range S.moduleCatToCycles).mkQ a = 0 ↔ ∃ y, S.f y = a.val
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨y, e⟩ => ⟨y, congrArg Subtype.val e⟩,
    fun ⟨y, e⟩ => ⟨y, Subtype.ext e⟩⟩

/-- Injectivity and surjectivity on homology expressed using boundary
witnesses. This description can be restricted to a smaller subdiagram. -/
lemma test_homology {S T : ShortComplex (ModuleCat.{u} ℚ)} (f : S ⟶ T) :
    IsIso (ShortComplex.homologyMap f) ↔
      (∀ x : S.X₂, S.g x = 0 → ∀ y : T.X₁, T.f y = f.τ₂ x → ∃ z : S.X₁, S.f z = x) ∧
      (∀ y : T.X₂, T.g y = 0 → ∃ (x : S.X₂) (z : T.X₁),
        S.g x = 0 ∧ T.f z = f.τ₂ x - y) := by
  have closed (A : ShortComplex (ModuleCat.{u} ℚ)) (x : A.cycles) : A.g (A.iCycles x) = 0 := by
    rw [← ModuleCat.comp_apply, A.iCycles_g]; rfl
  have onto (A : ShortComplex (ModuleCat.{u} ℚ)) :=
    (ModuleCat.epi_iff_surjective A.homologyπ).mp inferInstance
  let m := ShortComplex.homologyMap f
  let k := ShortComplex.cyclesMap f
  have comm (x : S.cycles) : m (S.homologyπ x) = T.homologyπ (k x) := by
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ShortComplex.homologyπ_naturality]
  have cy (x : S.cycles) : T.iCycles (k x) = f.τ₂ (S.iCycles x) := by
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ShortComplex.cyclesMap_i]
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (ConcreteCategory.hom m) ↔ _
  constructor
  · rintro ⟨inj, sur⟩
    constructor
    · intro x hx y hy
      obtain ⟨c, rfl⟩ := rep_cycle S x hx
      apply (rep_bound S c).mp
      apply inj
      rw [comm, map_zero]
      exact (rep_bound T (k c)).mpr ⟨y, by rw [cy, hy]⟩
    · intro y hy
      obtain ⟨c, rfl⟩ := rep_cycle T y hy
      obtain ⟨a, ha⟩ := sur (T.homologyπ c)
      obtain ⟨x, rfl⟩ := onto S a
      rw [comm] at ha
      obtain ⟨z, hz⟩ := (rep_bound T (k x - c)).mp (by rw [map_sub, ha, sub_self])
      exact ⟨_, z, closed S x, by rwa [map_sub, cy] at hz⟩
  · rintro ⟨inj, sur⟩
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨x, rfl⟩ := onto S a
      rw [comm] at ha
      obtain ⟨y, hy⟩ := (rep_bound T (k x)).mp ha
      rw [cy] at hy
      exact (rep_bound S x).mpr (inj _ (closed S x) y hy)
    · intro a
      obtain ⟨y, rfl⟩ := onto T a
      obtain ⟨b, z, hb, hz⟩ := sur _ (closed T y)
      obtain ⟨x, rfl⟩ := rep_cycle S b hb
      refine ⟨S.homologyπ x, ?_⟩
      rw [comm, ← sub_eq_zero, ← map_sub, rep_bound]
      exact ⟨z, by rw [map_sub, cy, hz]⟩

lemma chain_test {A B : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : A ⟶ B) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap f n) ↔
    (∀ x : A.X n, A.d n (n-1) x = 0 → ∀ y : B.X (n+1),
      B.d (n+1) n y = f.f n x → ∃ z : A.X (n+1), A.d (n+1) n z = x) ∧
    (∀ y : B.X n, B.d n (n-1) y = 0 → ∃ (x : A.X n) (z : B.X (n+1)),
      A.d n (n-1) x = 0 ∧ B.d (n+1) n z = f.f n x - y) := by
  rw [← quasiIsoAt_iff_isIso_homologyMap, quasiIsoAt_iff' f (n+1) n (n-1)
    (by simp) (by cases n <;> simp), ShortComplex.quasiIso_iff]
  exact test_homology ((HomologicalComplex.shortComplexFunctor' (ModuleCat ℚ)
    (ComplexShape.down ℕ) (n+1) n (n-1)).map f)

/-- The coproduct of copies of the coefficient module is the free vector
space on the simplices, even when the coefficient module is lifted. -/
lemma free_chains (X : SSet.{u}) (n : ℕ) :
    let R := ModuleCat.of ℚ (ULift.{u} ℚ)
    ∃ e : (X _⦋n⦌ →₀ ℚ) ≃ₗ[ℚ] ((X.chainComplex R).X n),
      ∀ a r, e (Finsupp.single a r) = X.ιChainComplex (R := R) a (ULift.up r) := by
  intro R
  let c := fun x : X _⦋n⦌ => X.ιChainComplex (R := R) x
  let L := Finsupp.linearCombination ℚ (fun x => c x (ULift.up 1))
  let B := ModuleCat.of ℚ (X _⦋n⦌ →₀ ℚ)
  let i : ∀ _ : X _⦋n⦌, R ⟶ B := fun x =>
    ModuleCat.ofHom ((Finsupp.lsingle x).comp ULift.moduleEquiv.toLinearMap)
  let D : (X.chainComplex R).X n ⟶ B := Sigma.desc (f := fun _ => R) i
  have eq (x : X _⦋n⦌) : c x ≫ D = i x := Sigma.ι_desc i x
  have Ls (x : X _⦋n⦌) (r : ℚ) : L (Finsupp.single x r) = c x (ULift.up r) := by
    unfold L
    rw [Finsupp.linearCombination_single, ← map_smul]
    have he : r • (ULift.up 1 : ULift.{u} ℚ) = ULift.up r := by
      change ULift.up (r * 1) = _
      rw [mul_one]
    exact congrArg (c x) he
  have invl : Function.LeftInverse D.hom L := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y h k => rw [map_add, map_add, h, k]
    | single x r =>
      rw [Ls]
      change ((c x ≫ D).hom (ULift.up r)) = _
      rw [eq]; rfl
  have invr : D ≫ ModuleCat.ofHom L = 𝟙 _ := by
    apply SSet.chainComplex_hom_ext
    intro x
    rw [← Category.assoc, Category.comp_id, eq]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨r⟩
    exact Ls x r
  exact ⟨LinearEquiv.ofBijective L ⟨invl.injective,
    fun y => ⟨D.hom y, by change (D ≫ ModuleCat.ofHom L).hom y = y; rw [invr]; rfl⟩⟩, Ls⟩

lemma simplices (X : TopCat.{u}) :
    ∃ e : ∀ n : ℕ, C(SimplexCategory.toTop₀.obj ⦋n⦌, X) ≃ (TopCat.toSSet.obj X) _⦋n⦌,
      ∀ n (x : C(SimplexCategory.toTop₀.obj ⦋n⦌, X)),
        e n x = ULift.up (TopCat.ofHom (x.comp ⟨ULift.down, continuous_uliftDown⟩)) := by
  let e := fun (n : ℕ) (x : C(SimplexCategory.toTop₀.obj ⦋n⦌, X)) =>
    (ULift.up (TopCat.ofHom (x.comp ⟨ULift.down, continuous_uliftDown⟩)) :
      (TopCat.toSSet.obj X) _⦋n⦌)
  let p := fun (n : ℕ) (x : (TopCat.toSSet.obj X) _⦋n⦌) =>
    x.down.hom.comp ⟨ULift.up, continuous_uliftUp⟩
  exact ⟨fun n => ⟨e n, p n, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

/-- Index generators by maps from the same ordinary topological simplex
in every universe. Both the face formula and the action on maps are explicit. -/
lemma coords :
    let S := fun (X : TopCat.{u}) (n : ℕ) => C(SimplexCategory.toTop₀.obj ⦋n⦌, X)
    let K := fun (X : TopCat.{u}) =>
    (TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℚ (ULift.{u} ℚ))
    ∃ E : ∀ (X : TopCat.{u}) n, (S X n →₀ ℚ) ≃ₗ[ℚ] ((K X).X n),
      (∀ X (n : ℕ) (x : S X (n+1)) (r : ℚ),
        ((K X).d (n+1) n) (E X (n+1) (Finsupp.single x r)) =
          E X n (∑ i : Fin (n+2), (-1 : ℤ)^i.val •
            Finsupp.single (x.comp (SimplexCategory.toTop₀.map (SimplexCategory.δ i)).hom) r)) ∧
      (∀ (X Y : TopCat.{u}) (f : X ⟶ Y) n (a : S X n →₀ ℚ),
        ((SSet.chainComplexMap (TopCat.toSSet.map f)
          (ModuleCat.of ℚ (ULift.{u} ℚ))).f n) (E X n a) =
          E Y n (Finsupp.mapDomain (fun x => f.hom.comp x) a)) := by
  intro S K
  let R := ModuleCat.of ℚ (ULift.{u} ℚ)
  let A := fun (X : TopCat.{u}) => TopCat.toSSet.obj X
  choose e he using fun (X : TopCat.{u}) (n : ℕ) => free_chains (A X) n
  choose s hs using fun (X : TopCat.{u}) => simplices X
  let E := fun X n => (Finsupp.domLCongr (R := ℚ) (s X n)).trans (e X n)
  have basis (X : TopCat.{u}) (n : ℕ) (x : S X n) (r : ℚ) :
      E X n (Finsupp.single x r) =
        (A X).ιChainComplex (R := R) (s X n x) (ULift.up r) := by
    unfold E
    rw [LinearEquiv.trans_apply, Finsupp.domLCongr_single, he]
  refine ⟨E, ?_, ?_⟩
  · intro X n x r
    rw [basis]
    have h := congrArg (fun k => ModuleCat.Hom.hom k (ULift.up r))
      ((A X).ιChainComplex_d R (s X (n+1) x))
    dsimp only at h
    rw [ModuleCat.hom_sum, LinearMap.sum_apply] at h
    rw [map_sum]
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_zsmul, basis, ModuleCat.hom_zsmul, LinearMap.smul_apply, hs, hs]
    rfl
  · intro X Y f n a
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, Finsupp.mapDomain_add, map_add]
    | single x r =>
      rw [Finsupp.mapDomain_single, basis, basis, ← ModuleCat.comp_apply,
        SSet.ι_chainComplexMap_f, hs, hs]
      rfl

/-- A chain test with finite supports, in coordinates compatible with
postcomposition. The differential out of degree zero is the zero map. -/
lemma chain_model :
    let S := fun (X : TopCat.{u}) (n : ℕ) => C(SimplexCategory.toTop₀.obj ⦋n⦌, X)
    let C := fun X n => S X n →₀ ℚ
    ∃ D : ∀ (X : TopCat.{u}) (n : ℕ), C X n →ₗ[ℚ] C X (n-1),
      (∀ X, D X 0 = 0) ∧
      (∀ X n (x : S X (n+1)) (r : ℚ),
        D X (n+1) (Finsupp.single x r) =
          ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
            Finsupp.single (x.comp (SimplexCategory.toTop₀.map (SimplexCategory.δ i)).hom) r) ∧
      (∀ (X Y : TopCat.{u}) (f : X ⟶ Y), RationalHomologyEquivalence f ↔
        ∀ n : ℕ, let g := Finsupp.lmapDomain ℚ ℚ (fun x : S X n => f.hom.comp x)
        (∀ x : C X n, D X n x = 0 → ∀ y : C Y (n+1),
          D Y (n+1) y = g x → ∃ z : C X (n+1), D X (n+1) z = x) ∧
        (∀ y : C Y n, D Y n y = 0 → ∃ (x : C X n) (z : C Y (n+1)),
          D X n x = 0 ∧ D Y (n+1) z = g x - y)) := by
  intro S C
  let K := fun (X : TopCat.{u}) =>
    (TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℚ (ULift.{u} ℚ))
  obtain ⟨E, d, nat⟩ := coords.{u}
  let D := fun (X : TopCat.{u}) n => (E X (n-1)).symm.toLinearMap.comp
    (((K X).d n (n-1)).hom.comp (E X n).toLinearMap)
  have de (X : TopCat.{u}) n (a : C X n) :
      (K X).d n (n-1) (E X n a) = E X (n-1) (D X n a) := by
    exact ((E X (n-1)).apply_symm_apply _).symm
  refine ⟨D, ?_, ?_, ?_⟩
  · intro X
    unfold D
    rw [(K X).shape 0 (0-1) (by simp), ModuleCat.hom_zero, LinearMap.zero_comp, LinearMap.comp_zero]
  · intro X n x r
    exact (E X n).injective ((de X (n+1) _).symm.trans (d X n x r))
  · intro X Y f
    apply forall_congr'
    intro n
    let p := SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of ℚ (ULift.{u} ℚ))
    change IsIso (HomologicalComplex.homologyMap p n) ↔ _
    rw [chain_test]
    have na (x : C X n) : p.f n (E X n x) =
        E Y n (Finsupp.lmapDomain ℚ ℚ (fun a : S X n => f.hom.comp a) x) := nat X Y f n x
    have dm (Z : TopCat.{u}) (a : C Z (n+1)) :
        (K Z).d (n+1) n (E Z (n+1) a) = E Z n (D Z (n+1) a) := de Z (n+1) a
    have clo (Z : TopCat.{u}) (x : C Z n) :
        (K Z).d n (n-1) (E Z n x) = 0 ↔ D Z n x = 0 := by
      rw [de]; exact map_eq_zero_iff _ (E Z _).injective
    constructor
    · rintro ⟨h, k⟩
      constructor
      · intro x hx y hy
        obtain ⟨z, hz⟩ := h _ ((clo X x).mpr hx) (E Y (n+1) y)
          ((dm Y y).trans ((congrArg (E Y n) hy).trans (na x).symm))
        obtain ⟨z, rfl⟩ := (E X (n+1)).surjective z
        exact ⟨z, (E X n).injective ((dm X z).symm.trans hz)⟩
      · intro y hy
        obtain ⟨x, z, hx, hz⟩ := k _ ((clo Y y).mpr hy)
        obtain ⟨x, rfl⟩ := (E X n).surjective x
        obtain ⟨z, rfl⟩ := (E Y (n+1)).surjective z
        refine ⟨x, z, (clo X x).mp hx, (E Y n).injective ?_⟩
        rw [map_sub, ← na, ← dm]
        exact hz
    · rintro ⟨h, k⟩
      constructor
      · intro x hx y hy
        obtain ⟨x, rfl⟩ := (E X n).surjective x
        obtain ⟨y, rfl⟩ := (E Y (n+1)).surjective y
        obtain ⟨z, hz⟩ := h x ((clo X x).mp hx) y
          ((E Y n).injective (((dm Y y).symm.trans hy).trans (na x)))
        exact ⟨E X (n+1) z, (dm X z).trans (congrArg (E X n) hz)⟩
      · intro y hy
        obtain ⟨y, rfl⟩ := (E Y n).surjective y
        obtain ⟨x, z, hx, hz⟩ := k y ((clo Y y).mp hy)
        refine ⟨E X n x, E Y (n+1) z, (clo X x).mpr hx, ?_⟩
        exact (dm Y z).trans ((congrArg (E Y n) hz).trans
          ((map_sub (E Y n) _ _).trans (congrArg (· - E Y n y) (na x).symm)))

-- The filter below records the properties forced by closing a subset of Ω
-- under a small family of operations, each with a small set of inputs.
-- Evaluation of well-founded trees supplies such a subset in Type 0 up to
-- equivalence. The arities may be infinite, for example an entire path.
open Filter
lemma hull_filter (Ω : Type u) [Nonempty Ω] :
    ∃ L : Filter (Set Ω),
      (∀ p : Set Ω → Prop, (∀ᶠ s in L, p s) → ∃ s : Set Ω, Small.{0} s ∧ p s) ∧
      (∀ (I : Type) (p : I → Set Ω → Prop), (∀ i, ∀ᶠ s in L, p i s) → ∀ᶠ s in L, ∀ i, p i s) ∧
      (∀ (A : Type u) (B C : Type) (t : A → B → Ω), Function.Injective t →
        ∀ o : A → C → Ω, ∀ᶠ s in L, ∀ a, (∀ b, t a b ∈ s) → ∀ c, o a c ∈ s) := by
  classical
  let P := fun p : Set Ω → Prop => ∃ (I : Type) (B : I → Type)
    (op : ∀ i, (B i → Ω) → Ω),
    ∀ s : Set Ω, (∀ i f, (∀ b, f b ∈ s) → op i f ∈ s) → p s
  have all (J : Type) (p : J → Set Ω → Prop) (h : ∀ j, P (p j)) :
      P (fun s => ∀ j, p j s) := by
    unfold P at h
    choose I B op r using h
    refine ⟨Σ j, I j, fun i => B i.1 i.2, fun i => op i.1 i.2, ?_⟩
    intro s hs j
    exact r j s (fun i => hs ⟨j,i⟩)
  have mono (a b : Set (Set Ω)) (ha : P a) (h : a ⊆ b) : P b := by
    obtain ⟨I,B,op,hp⟩ := ha
    exact ⟨I,B,op,fun s hs => h (hp s hs)⟩
  let L : Filter (Set Ω) := {
    sets := {a | P a}
    univ_sets := ⟨Unit, fun _ => Unit, fun _ f => f (), fun _ _ => trivial⟩
    sets_of_superset := fun h k => mono _ _ h k
    inter_sets := by
      intro a b ha hb
      have e : P (fun s => ∀ j : Bool, (if j then a else b) s) :=
        all Bool (fun j => if j then a else b) (by rintro (_|_); exact hb; exact ha)
      exact mono _ _ e (fun _ h => ⟨h true, h false⟩)
  }
  refine ⟨L, ?_, all, ?_⟩
  · intro p h
    change P p at h
    obtain ⟨I,B,op,hp⟩ := h
    let val : WType B → Ω := WType.elim Ω (fun x => op x.1 x.2)
    refine ⟨Set.range val, small_range val, hp _ ?_⟩
    intro i f hf
    have h' : ∀ b, ∃ a, val a = f b := hf
    choose a ha using h'
    refine ⟨WType.mk i a, ?_⟩
    change op i (fun b => val (a b)) = op i f
    exact congrArg (op i) (funext ha)
  · intro A B C t ht o
    let op := fun c : C => Function.extend t (fun a => o a c) (fun _ => Classical.arbitrary Ω)
    change P _
    refine ⟨C, fun _ => B, op, ?_⟩
    intro s hs a h c
    have := hs c (t a) h
    simpa only [op, ht.extend_apply] using this

lemma hull_map {Ω : Type u} {L : Filter (Set Ω)}
    (op : ∀ (A : Type u) (B C : Type) (t : A → B → Ω), Function.Injective t →
        ∀ o : A → C → Ω, ∀ᶠ s in L, ∀ a, (∀ b, t a b ∈ s) → ∀ c, o a c ∈ s)
    {A : Type u} (t : A → Ω) (ht : Function.Injective t) (f : A → Ω) :
    ∀ᶠ s in L, ∀ a, t a ∈ s → f a ∈ s := by
  have h := op A Unit Unit (fun a _ => t a)
    (fun a b e => ht (congrFun e ())) (fun a _ => f a)
  exact h.mono fun _ k a ha => k a (fun _ => ha) ()

lemma hull_pair {Ω : Type u} {L : Filter (Set Ω)}
    (op : ∀ (A : Type u) (B C : Type) (t : A → B → Ω), Function.Injective t →
        ∀ o : A → C → Ω, ∀ᶠ s in L, ∀ a, (∀ b, t a b ∈ s) → ∀ c, o a c ∈ s)
    {A B : Type u} (t : A → Ω) (ht : Function.Injective t)
    (v : B → Ω) (hv : Function.Injective v) (f : A → B → Ω) :
    ∀ᶠ s in L, ∀ a b, t a ∈ s → v b ∈ s → f a b ∈ s := by
  have h := op (A × B) Bool Unit (fun x i => if i then t x.1 else v x.2)
    (fun a b e => Prod.ext (ht (congrFun e true)) (hv (congrFun e false)))
    (fun x _ => f x.1 x.2)
  exact h.mono fun _ k a b ha hb => k (a,b) (by rintro (_|_); exact hb; exact ha) ()

lemma hull_mem {Ω : Type u} {L : Filter (Set Ω)}
    (op : ∀ (A : Type u) (B C : Type) (t : A → B → Ω), Function.Injective t →
        ∀ o : A → C → Ω, ∀ᶠ s in L, ∀ a, (∀ b, t a b ∈ s) → ∀ c, o a c ∈ s) (x : Ω) : ∀ᶠ s in L, x ∈ s := by
  have h := op (ULift.{u} Unit) Empty Unit (fun _ _ => x)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ => x)
  exact h.mono fun _ k => k (ULift.up ()) (fun a => a.elim) ()

/-- The retained chains are exactly those coming from the subspace.
One implication uses closure under points of supports. The other uses
closure under single generators, addition and zero. -/
lemma hull_chains {Ω : Type u} {L : Filter (Set Ω)}
    (all : ∀ (I : Type) (p : I → Set Ω → Prop), (∀ i, ∀ᶠ s in L, p i s) → ∀ᶠ s in L, ∀ i, p i s)
    (op : ∀ (A : Type u) (B C : Type) (t : A → B → Ω), Function.Injective t →
        ∀ o : A → C → Ω, ∀ᶠ s in L, ∀ a, (∀ b, t a b ∈ s) → ∀ c, o a c ∈ s)
    {X : TopCat.{u}} {A : Type} [TopologicalSpace A]
    (t : X → Ω) (ht : Function.Injective t)
    (j : (C(A,X) →₀ ℚ) → Ω) (hj : Function.Injective j) :
    ∀ᶠ s in L, ∀ (B : TopCat.{v}) (e : C(B,X)), Topology.IsEmbedding e →
      Set.range e = t ⁻¹' s →
      ∀ c, j c ∈ s ↔ ∃ b : C(A,B) →₀ ℚ,
        Finsupp.lmapDomain ℚ ℚ (fun x => e.comp x) b = c := by
  classical
  have gen : ∀ᶠ s in L, ∀ r : ℚ, ∀ x : C(A,X), (∀ a, t (x a) ∈ s) →
      j (Finsupp.single x r) ∈ s := by
    apply all
    intro r
    have h := op C(A,X) A Unit (fun x a => t (x a))
      (fun x y eq => ContinuousMap.ext fun a => ht (congrFun eq a))
      (fun x _ => j (Finsupp.single x r))
    exact h.mono fun _ k x hx => k x hx ()
  let D := {c : C(A,X) →₀ ℚ // c.support.Nonempty}
  have enum (c : D) : ∃ f : ℕ → C(A,X), (c.val.support : Set _) = Set.range f :=
    c.val.support.finite_toSet.countable.exists_eq_range c.property
  choose f hf using enum
  have supp := op D Unit (ℕ × A) (fun c _ => j c.val)
    (fun c d eq => Subtype.ext (hj (congrFun eq ())))
    (fun c z => t (f c z.1 z.2))
  filter_upwards [gen, supp, hull_mem op (j 0), hull_pair op j hj j hj (fun a b => j (a+b))]
    with s gs ss zs add
  intro B e he ran c
  constructor
  · intro hc
    have hi : Function.Injective (fun x : C(A,B) => e.comp x) :=
      fun a b eq => ContinuousMap.ext fun z => he.injective (DFunLike.congr_fun eq z)
    rw [show (∃ b : C(A,B) →₀ ℚ, Finsupp.lmapDomain ℚ ℚ (fun x => e.comp x) b = c) ↔
      c ∈ Set.range (Finsupp.mapDomain (fun x : C(A,B) => e.comp x)) from Iff.rfl,
      Finsupp.mem_range_mapDomain_iff _ hi]
    intro x hx
    by_contra hn
    have mem := Finsupp.mem_support_iff.mpr hn
    let d : D := ⟨c, x, mem⟩
    have existsN : x ∈ Set.range (f d) := by rw [← hf]; exact mem
    obtain ⟨n, hn⟩ := existsN
    have lift (a : A) : ∃ b, e b = x a := by
      change x a ∈ Set.range e
      rw [ran]
      change t (x a) ∈ s
      rw [← hn]
      exact ss d (fun _ => hc) (n,a)
    choose g hg using lift
    have cont : Continuous g := he.continuous_iff.mpr (by
      rw [show (e ∘ g) = ⇑x from funext hg]; exact x.continuous)
    exact hx ⟨⟨g, cont⟩, ContinuousMap.ext hg⟩
  · rintro ⟨b, rfl⟩
    induction b using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zs
    | add a b ha hb => rw [map_add]; exact add _ _ ha hb
    | single x r =>
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      apply gs
      intro a
      change e (x a) ∈ t ⁻¹' s
      rw [← ran]; exact ⟨_, rfl⟩

-- Choose bounding chains and preimages of cycles before taking the
-- subspace. The two witness conditions then descend by injectivity of
-- the vertical maps of free vector spaces.
set_option maxHeartbeats 1400000 in
lemma restrict_equiv {Ω : Type u} {L : Filter (Set Ω)}
    (all : ∀ (I : Type) (p : I → Set Ω → Prop), (∀ i, ∀ᶠ s in L, p i s) → ∀ᶠ s in L, ∀ i, p i s)
    (op : ∀ (A : Type u) (B C : Type) (t : A → B → Ω), Function.Injective t →
        ∀ o : A → C → Ω, ∀ᶠ s in L, ∀ a, (∀ b, t a b ∈ s) → ∀ c, o a c ∈ s)
    {X Y : TopCat.{u}} (f : X ⟶ Y) (hf : RationalHomologyEquivalence f) :
    let Tag := fun (X : TopCat.{u}) => X ⊕ (Σ n : ℕ, (C(SimplexCategory.toTop₀.obj ⦋n⦌, X) →₀ ℚ))
    ∀ (l : Tag X → Ω) (r : Tag Y → Ω), Function.Injective l → Function.Injective r →
    ∀ᶠ s in L, ∀ (A B : TopCat.{v}) (a : C(A,X)) (b : C(B,Y)) (p : A ⟶ B),
      Topology.IsEmbedding a → Topology.IsEmbedding b →
      Set.range a = {x | l (.inl x) ∈ s} → Set.range b = {y | r (.inl y) ∈ s} →
      (∀ x, b (p x) = f (a x)) → RationalHomologyEquivalence p := by
  classical
  intro Tag l r hl hr
  let S := fun (X : TopCat.{u}) (n : ℕ) => C(SimplexCategory.toTop₀.obj ⦋n⦌, X)
  let K := fun X n => S X n →₀ ℚ
  let U := fun (A : TopCat.{v}) (n : ℕ) => C(SimplexCategory.toTop₀.obj ⦋n⦌, A)
  let V := fun A n => U A n →₀ ℚ
  let incl := fun {A : TopCat.{v}} {X : TopCat.{u}} (a : C(A,X)) n =>
    Finsupp.lmapDomain ℚ ℚ (fun x : U A n => a.comp x)
  have mono {A : TopCat.{v}} {Z : TopCat.{u}} (a : C(A,Z)) (ha : Topology.IsEmbedding a)
      (n : ℕ) : Function.Injective (incl a n) :=
    Finsupp.mapDomain_injective (f := fun x : U A n => a.comp x)
      (fun x y h => ContinuousMap.ext fun t => ha.injective (DFunLike.congr_fun h t))
  obtain ⟨D, zD, bD, iffD⟩ := chain_model.{u}
  obtain ⟨E, zE, bE, iffE⟩ := chain_model.{v}
  have nat {A : TopCat.{v}} {Z : TopCat.{u}} (a : C(A,Z)) (n : ℕ) (x : V A n) :
      D Z n (incl a n x) = incl a (n-1) (E A n x) := by
    cases n with
    | zero => rw [zD, zE, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    | succ n =>
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y h k => rw [map_add, map_add, map_add, map_add, h, k]
      | single x t =>
        unfold incl
        rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, bD, bE, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_zsmul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rfl
  let g := fun n => Finsupp.lmapDomain ℚ ℚ (fun x : S X n => f.hom.comp x)
  have R := (iffD X Y f).mp hf
  let t := fun n (c : K X n) => l (.inr ⟨n,c⟩)
  let w := fun n (c : K Y n) => r (.inr ⟨n,c⟩)
  have ti (n) : Function.Injective (t n) :=
    fun _ _ h => by have e := Sum.inr.inj (hl h); cases e; rfl
  have wi (n) : Function.Injective (w n) :=
    fun _ _ h => by have e := Sum.inr.inj (hr h); cases e; rfl
  have xs := all ℕ _ (fun n => hull_chains.{u,v} all op (X := X)
    (fun x => l (.inl x)) (fun _ _ h => Sum.inl.inj (hl h)) (t n) (ti n))
  have ys := all ℕ _ (fun n => hull_chains.{u,v} all op (X := Y)
    (fun y => r (.inl y)) (fun _ _ h => Sum.inl.inj (hr h)) (w n) (wi n))
  have ready (n : ℕ) : ∀ᶠ s in L,
      (∀ x : K X n, D X n x = 0 → ∀ y : K Y (n+1),
        D Y (n+1) y = g n x → t n x ∈ s → w (n+1) y ∈ s →
        ∃ z : K X (n+1), t (n+1) z ∈ s ∧ D X (n+1) z = x) ∧
      (∀ y : K Y n, D Y n y = 0 → w n y ∈ s → ∃ (x : K X n) (z : K Y (n+1)),
        t n x ∈ s ∧ w (n+1) z ∈ s ∧ D X n x = 0 ∧ D Y (n+1) z = g n x - y) := by
    have hi (x : K X n) (y : K Y (n+1)) :
        ∃ z : K X (n+1), D X n x = 0 → D Y (n+1) y = g n x → D X (n+1) z = x := by
      by_cases h : D X n x = 0 ∧ D Y (n+1) y = g n x
      · obtain ⟨z, hz⟩ := (R n).1 x h.1 y h.2
        exact ⟨z, fun _ _ => hz⟩
      exact ⟨0, fun a b => (h ⟨a,b⟩).elim⟩
    have hs (y : K Y n) : ∃ (x : K X n) (z : K Y (n+1)),
        D Y n y = 0 → D X n x = 0 ∧ D Y (n+1) z = g n x - y := by
      by_cases h : D Y n y = 0
      · obtain ⟨x,z,hx,hz⟩ := (R n).2 y h
        exact ⟨x,z,fun _ => ⟨hx,hz⟩⟩
      exact ⟨0,0,fun a => (h a).elim⟩
    choose i hi using hi
    choose m q hs using hs
    filter_upwards [hull_pair op _ (ti n) _ (wi (n+1)) (fun x y => t (n+1) (i x y)),
      hull_map op _ (wi n) (fun y => t n (m y)), hull_map op _ (wi n) (fun y => w (n+1) (q y))]
      with s ci cm cq
    exact ⟨fun x hx y hy x' y' => ⟨i x y, ci x y x' y', hi x y hx hy⟩,
      fun y hy y' => ⟨m y, q y, cm y y', cq y y', hs y hy⟩⟩
  filter_upwards [xs, ys, all ℕ _ ready] with s xx yy good
  intro A B a b p ha hb ra rb sq
  apply (iffE A B p).mpr
  intro n
  let h := Finsupp.lmapDomain ℚ ℚ (fun x : U A n => p.hom.comp x)
  have comm (x : V A n) : g n (incl a n x) = incl b n (h x) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single x r =>
      unfold g incl h
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      exact congrArg (fun z : S Y n => Finsupp.single z r)
        (ContinuousMap.ext fun y => (sq (x y)).symm)
  have embX (j) (x : V A j) : t j (incl a j x) ∈ s :=
    (xx j A a ha ra _).mpr ⟨x,rfl⟩
  have embY (j) (y : V B j) : w j (incl b j y) ∈ s :=
    (yy j B b hb rb _).mpr ⟨y,rfl⟩
  constructor
  · intro x hx y hy
    obtain ⟨z, mz, hz⟩ := (good n).1 _ (by rw [nat, hx, map_zero])
      _ (by rw [nat, hy, comm]; rfl) (embX n x) (embY (n+1) y)
    obtain ⟨v, hv⟩ := (xx _ A a ha ra z).mp mz
    apply Exists.intro v
    apply mono a ha n
    exact ((nat a (n+1) v).symm.trans (congrArg (D X (n+1)) hv)).trans hz
  · intro y hy
    obtain ⟨x,z,mx,mz,hx,hz⟩ := (good n).2 _ (by rw [nat, hy, map_zero]) (embY n y)
    obtain ⟨v, hv⟩ := (xx _ A a ha ra x).mp mx
    obtain ⟨k, hk⟩ := (yy _ B b hb rb z).mp mz
    change incl a n v = x at hv
    change incl b (n+1) k = z at hk
    subst x z
    refine ⟨v,k,mono a ha (n-1) ?_,mono b hb n ?_⟩
    · rw [← nat, hx, map_zero]
    · rw [map_sub, ← comm]
      exact (nat b (n+1) k).symm.trans hz

/-- For a change of universe by homeomorphisms we can retain every point. -/
lemma homeo_equiv {X Y : TopCat.{u}} {A B : TopCat.{v}}
    (a : A ≃ₜ X) (b : B ≃ₜ Y) {f : X ⟶ Y} {p : A ⟶ B}
    (hf : RationalHomologyEquivalence f) (sq : ∀ x, b (p x) = f (a x)) :
    RationalHomologyEquivalence p := by
  let Tag := fun (X : TopCat.{u}) => X ⊕ (Σ n : ℕ, (C(SimplexCategory.toTop₀.obj ⦋n⦌, X) →₀ ℚ))
  let Ω := Tag X ⊕ Tag Y
  let L : Filter (Set Ω) := pure Set.univ
  have all : ∀ (I : Type) (p : I → Set Ω → Prop), (∀ i, ∀ᶠ s in L, p i s) → ∀ᶠ s in L, ∀ i, p i s := by
    intro I p h
    exact fun i => (show p i Set.univ from h i)
  have op : ∀ (A : Type u) (B C : Type) (t : A → B → Ω), Function.Injective t →
        ∀ o : A → C → Ω, ∀ᶠ s in L, ∀ a, (∀ b, t a b ∈ s) → ∀ c, o a c ∈ s := by
    intro A B C t ht o
    exact fun a h c => Set.mem_univ _
  have h := restrict_equiv.{u,v} all op f hf Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective
  have run := Filter.eventually_pure.mp h
  exact run A B ⟨a,a.continuous⟩ ⟨b,b.continuous⟩ p a.isEmbedding b.isEmbedding
    (Set.range_eq_univ.mpr a.surjective) (Set.range_eq_univ.mpr b.surjective) sq

/-- Finite chart covers give a universe bound for the endpoints. -/
lemma small_manifold {X : TopCat.{u}} {d : ℕ} (hx : IsClosedSmoothManifold d X) :
    Small.{0} X := by
  classical
  obtain ⟨_, _, _, c, _⟩ := hx
  let H := EuclideanSpace ℝ (Fin d)
  let U := fun x : X => (chartAt H x).source
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U
    (fun x => (chartAt H x).open_source) (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_chart_source H x⟩)
  let k := Fintype.equivFin (↥t)
  let g := fun p : (Fin (Fintype.card ↥t) × H) => (chartAt H (k.symm p.1).1).symm p.2
  apply small_of_surjective (f := g)
  intro x
  obtain ⟨y, h⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
  obtain ⟨hy, hx⟩ := Set.mem_iUnion.mp h
  refine ⟨(k ⟨y,hy⟩, chartAt H y x), ?_⟩
  dsimp only [g]
  rw [k.symm_apply_apply]
  exact (chartAt H y).left_inv hx

lemma move_manifold {X : TopCat.{u}} {Y : TopCat.{v}} {d : ℕ}
    (e : X ≃ₜ Y) (hx : IsClosedSmoothManifold d X) : IsClosedSmoothManifold d Y := by
  obtain ⟨_, _, _, c, sm⟩ := hx
  let H := EuclideanSpace ℝ (Fin d)
  let F := fun a : OpenPartialHomeomorph X H => e.symm.transOpenPartialHomeomorph a
  let ch : ChartedSpace H Y := {
    atlas := F '' (atlas H X)
    chartAt := fun y => F (chartAt H (e.symm y))
    mem_chart_source := fun y => mem_chart_source H (e.symm y)
    chart_mem_atlas := fun y => ⟨_, chart_mem_atlas H (e.symm y), rfl⟩
  }
  refine ⟨e.t2Space, e.symm.secondCountableTopology, e.compactSpace, ch, ?_⟩
  change IsManifold (𝓡 d) ∞ X at sm
  let := ch
  have hg : HasGroupoid Y (contDiffGroupoid ∞ (𝓡 d)) := by
    constructor
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    have eq : (F a).symm.trans (F b) = a.symm.trans b := by
      apply OpenPartialHomeomorph.ext
      · intro x
        change b (e.symm (e (a.symm x))) = _
        rw [e.symm_apply_apply]; rfl
      · intro x
        change a (e.symm (e (b.symm x))) = _
        rw [e.symm_apply_apply]; rfl
      · ext x
        change (x ∈ a.target ∧ e.symm (e (a.symm x)) ∈ b.source) ↔ _
        rw [e.symm_apply_apply]; rfl
    rw [eq]
    exact HasGroupoid.compatible ha hb
  exact IsManifold.mk

/-- Retain a basepoint, a chosen joining path per pair of points and a
chosen contraction for every retained loop. -/
lemma hull_connected {Ω : Type u} {L : Filter (Set Ω)}
    (op : ∀ (A : Type u) (B C : Type) (t : A → B → Ω), Function.Injective t →
        ∀ o : A → C → Ω, ∀ᶠ s in L, ∀ a, (∀ b, t a b ∈ s) → ∀ c, o a c ∈ s)
    {X : TopCat.{u}} (hx : SimplyConnectedSpace X) (t : X → Ω)
    (ht : Function.Injective t) :
    ∀ᶠ s in L, SimplyConnectedSpace (t ⁻¹' s) := by
  classical
  let P := fun x y : X => PathConnectedSpace.somePath x y
  have paths := op (X × X) Bool unitInterval (fun p i => if i then t p.1 else t p.2)
    (fun _ _ e => Prod.ext (ht (congrFun e true)) (ht (congrFun e false)))
    (fun p u => t (P p.1 p.2 u))
  let A := Σ x : X, Path x x
  let enc := fun a : A => fun u => t (a.2 u)
  have inj : Function.Injective enc := by
    rintro ⟨x,p⟩ ⟨y,q⟩ eq
    have h (z : unitInterval) : p z = q z := ht (congrFun eq z)
    have xy := p.source.symm.trans ((h 0).trans q.source)
    subst y
    have := Path.ext (funext h)
    subst q
    rfl
  let F := fun a : A =>
    Classical.choice (SimplyConnectedSpace.paths_homotopic a.2 (Path.refl a.1))
  have loops := op A unitInterval (unitInterval × unitInterval) enc inj
    (fun a z => t (F a z))
  let x₀ := Classical.arbitrary X
  filter_upwards [paths, loops, hull_mem op (t x₀)] with s hp hl hx₀
  let S := (t ⁻¹' s)
  apply simply_connected_iff_loops_nullhomotopic.mpr
  constructor
  · refine ⟨⟨⟨x₀,hx₀⟩⟩, ?_⟩
    intro x y
    have H := hp (x.val,y.val) (by rintro (_|_); exact y.property; exact x.property)
    exact ⟨⟨⟨fun u => ⟨P x.val y.val u, H u⟩, (P x.val y.val).continuous.subtype_mk _⟩,
      Subtype.ext (P x.val y.val).source, Subtype.ext (P x.val y.val).target⟩⟩
  · intro x p
    let a : A := ⟨x.val, p.map continuous_subtype_val⟩
    have H := hl a (fun u => (p u).property)
    refine ⟨⟨⟨⟨fun z => ⟨F a z, H z⟩, (F a).continuous.subtype_mk _⟩, ?_, ?_⟩, ?_⟩⟩
    · intro z
      exact Subtype.ext ((F a).map_zero_left z)
    · intro z
      exact Subtype.ext ((F a).map_one_left z)
    · intro z u hu
      exact Subtype.ext ((F a).prop z u hu)

lemma shrink_space {X : TopCat.{u}} (S : Set X) (hs : Small.{0} S)
    (hc : SimplyConnectedSpace S) :
    ∃ (A : TopCat.{0}) (a : C(A,X)), Topology.IsEmbedding a ∧
      Set.range a = S ∧ SimplyConnectedSpace A := by
  let e := (equivShrink.{0} S).symm
  let := e.topologicalSpace
  let A := TopCat.of (Shrink.{0} S)
  let h : A ≃ₜ S := e.homeomorph
  refine ⟨A, ⟨fun x => (h x).val, continuous_subtype_val.comp h.continuous⟩,
    Topology.IsEmbedding.subtypeVal.comp h.isEmbedding, ?_,
    h.toHomotopyEquiv.simplyConnectedSpace_iff.mpr hc⟩
  ext x
  exact ⟨fun ⟨a,ha⟩ => ha ▸ (h a).property, fun hx =>
    ⟨h.symm ⟨x,hx⟩, congrArg Subtype.val (h.apply_symm_apply _)⟩⟩

lemma hull_arrow {Ω : Type u} {L : Filter (Set Ω)}
    (all : ∀ (I : Type) (p : I → Set Ω → Prop), (∀ i, ∀ᶠ s in L, p i s) → ∀ᶠ s in L, ∀ i, p i s)
    (op : ∀ (A : Type u) (B C : Type) (t : A → B → Ω), Function.Injective t →
        ∀ o : A → C → Ω, ∀ᶠ s in L, ∀ a, (∀ b, t a b ∈ s) → ∀ c, o a c ∈ s)
    {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : RationalHomologyEquivalence f) :
    let Tag := fun (X : TopCat.{u}) => X ⊕ (Σ n : ℕ, (C(SimplexCategory.toTop₀.obj ⦋n⦌, X) →₀ ℚ))
    ∀ (l : Tag X → Ω) (r : Tag Y → Ω), Function.Injective l → Function.Injective r →
    ∀ᶠ s in L, ∀ (A B : TopCat.{0}) (a : C(A,X)) (b : C(B,Y)),
      Topology.IsEmbedding a → Topology.IsEmbedding b →
      Set.range a = {x | l (.inl x) ∈ s} → Set.range b = {y | r (.inl y) ∈ s} →
      ∃ p : A ⟶ B, RationalHomologyEquivalence p := by
  intro Tag l r hl hr
  have compat := hull_map op (fun x : X => l (.inl x))
    (fun _ _ h => Sum.inl.inj (hl h)) (fun x => r (.inl (f x)))
  filter_upwards [restrict_equiv.{u,0} all op f hf l r hl hr, compat] with s iso stable
  intro A B a b ha hb ra rb
  have lift (x : A) : ∃ y, b y = f (a x) := by
    change f (a x) ∈ Set.range b
    rw [rb]
    exact stable _ (show a x ∈ {x | l (.inl x) ∈ s} from ra ▸ Set.mem_range_self x)
  choose g hg using lift
  have cont : Continuous g := hb.continuous_iff.mpr (by
    rw [show b ∘ g = f.hom ∘ a from funext hg]; exact f.hom.continuous.comp a.continuous)
  exact ⟨TopCat.ofHom ⟨g,cont⟩, iso A B a b _ ha hb ra rb hg⟩

-- Use separate tags for every vertex, its points and every chain group.
-- Closure under the edge maps and all the above choices is simultaneous.
-- Only the two endpoints have to be small before the construction.
set_option maxHeartbeats 900000 in
lemma shrink_zigzag {X Y : TopCat.{u}} (sx : Small.{0} X) (sy : Small.{0} Y)
    (z : RationalZigzag (fun _ => True) X Y) :
    ∃ (A B : TopCat.{0}), Nonempty (A ≃ₜ X) ∧ Nonempty (B ≃ₜ Y) ∧
      RationalZigzag (fun _ => True) A B := by
  classical
  obtain ⟨n, U, rfl, rfl, hc, edges⟩ := z
  let Tag := fun (X : TopCat.{u}) => X ⊕ (Σ n : ℕ, (C(SimplexCategory.toTop₀.obj ⦋n⦌, X) →₀ ℚ))
  let Ω := Σ i : Fin (n+1), Tag (U i)
  let tag := fun (i : Fin (n+1)) (x : Tag (U i)) => (⟨i,x⟩ : Ω)
  let t := fun (i : Fin (n+1)) (x : U i) => tag i (.inl x)
  have ti (i) : Function.Injective (tag i) := fun _ _ h => by cases h; rfl
  have inj (i) : Function.Injective (t i) := fun _ _ h => Sum.inl.inj (ti i h)
  have : Nonempty Ω := ⟨tag 0 (.inr ⟨0,0⟩)⟩
  obtain ⟨L, build, all, op⟩ := hull_filter Ω
  have full (i) [Small.{0} (U i)] : ∀ᶠ s in L, ∀ x, t i x ∈ s := by
    let e := equivShrink.{0} (U i)
    have h := all _ _ (fun a => hull_mem op (t i (e.symm a)))
    exact h.mono (fun s hs x => by simpa using hs (e x))
  have step (i : Fin n) : ∀ᶠ s in L, ∀ (A B : TopCat.{0})
      (a : C(A,U i.castSucc)) (b : C(B,U i.succ)),
      Topology.IsEmbedding a → Topology.IsEmbedding b →
      Set.range a = (t i.castSucc) ⁻¹' s → Set.range b = (t i.succ) ⁻¹' s →
      (∃ p : A ⟶ B, RationalHomologyEquivalence p) ∨
      (∃ p : B ⟶ A, RationalHomologyEquivalence p) := by
    rcases edges i with ⟨f,hf⟩ | ⟨f,hf⟩
    · filter_upwards [hull_arrow all op hf _ _ (ti _) (ti _)] with s ok
      exact fun A B a b ha hb ra rb => .inl (ok A B a b ha hb ra rb)
    · filter_upwards [hull_arrow all op hf _ _ (ti _) (ti _)] with s ok
      exact fun A B a b ha hb ra rb => .inr (ok B A b a hb ha rb ra)
  have sc := all _ _ (fun i => hull_connected op (hc i).1 _ (inj i))
  obtain ⟨s, small, ⟨⟨simple, next⟩, start⟩, last⟩ := build _
    (((sc.and (all _ _ step)).and (full 0)).and (full (Fin.last n)))
  have tiny (i) : Small.{0} ((t i) ⁻¹' s) := by
    let g := fun x : (t i) ⁻¹' s => (⟨t i x.val,x.property⟩ : s)
    exact small_of_injective (f := g) fun x y h => Subtype.ext (inj i (congrArg Subtype.val h))
  choose V a emb ran conn using fun i => shrink_space _ (tiny i) (simple i)
  have homeo (i) (h : ∀ x, t i x ∈ s) : Nonempty (V i ≃ₜ U i) := by
    refine ⟨(emb i).toHomeomorphOfSurjective ?_⟩
    intro x
    change x ∈ Set.range (a i)
    rw [ran]; exact h x
  refine ⟨V 0, V (Fin.last n), homeo _ start, homeo _ last, n, V, rfl, rfl,
    fun i => ⟨conn i, trivial⟩, ?_⟩
  intro i
  exact next i _ _ (a _) (a _) (emb _) (emb _) (ran _) (ran _)

lemma rat_id (X : TopCat.{u}) : RationalHomologyEquivalence (𝟙 X) := by
  intro i
  infer_instance

lemma rat_comp {A B C : TopCat.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : RationalHomologyEquivalence f) (hg : RationalHomologyEquivalence g) :
    RationalHomologyEquivalence (f ≫ g) := by
  intro i
  rw [Functor.map_comp]
  exact IsIso.comp_isIso' (hf i) (hg i)

lemma rat_cancel {A B C : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (h : RationalHomologyEquivalence (f ≫ g)) (hg : RationalHomologyEquivalence g) :
    RationalHomologyEquivalence f := by
  intro i
  specialize h i
  rw [Functor.map_comp] at h
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℚ) i).obj
    (ModuleCat.of ℚ (ULift.{u} ℚ))
  have : IsIso (H.map g) := hg i
  exact IsIso.of_isIso_comp_right (H.map f) (H.map g)

/-- Maintain a common source for the endpoints of each initial segment.
Only a backward edge requires a new space. -/
lemma common_span (refineSpan : H2) {X Y : TopCat.{0}}
    (h : RationalZigzag (fun _ => True) X Y) :
    ∃ (T : TopCat.{0}) (p : T ⟶ X) (q : T ⟶ Y),
      SimplyConnectedSpace T ∧ RationalHomologyEquivalence p ∧ RationalHomologyEquivalence q := by
  obtain ⟨l, s, rfl, rfl, hs, edges⟩ := h
  suffices ∀ j : Fin (l + 1), ∃ (T : TopCat.{0}) (p : T ⟶ s 0) (q : T ⟶ s j),
      SimplyConnectedSpace T ∧ RationalHomologyEquivalence p ∧ RationalHomologyEquivalence q
    from this (Fin.last l)
  intro j
  induction j using Fin.induction with
  | zero => exact ⟨s 0, 𝟙 _, 𝟙 _, (hs 0).1, rat_id _, rat_id _⟩
  | succ i ih =>
    obtain ⟨T, p, q, cT, hp, hq⟩ := ih
    rcases edges i with ⟨g, hg⟩ | ⟨g, hg⟩
    · exact ⟨T, p, q ≫ g, cT, hp, rat_comp hq hg⟩
    · obtain ⟨U, a, b, cU, ha, hb⟩ :=
        refineSpan T _ _ cT (hs i.succ).1 (hs i.castSucc).1 q g hq hg
      exact ⟨U, a ≫ p, b, cU, rat_comp ha hp, hb⟩

lemma point_of_zero {X : TopCat.{u}} (conn : SimplyConnectedSpace X)
    (hx : IsClosedSmoothManifold 0 X) : Subsingleton X := by
  obtain ⟨_, _, _, atlas, _⟩ := hx
  let := atlas
  let : DiscreteTopology X := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) X
  exact subsingleton_of_preconnected_totallyDisconnected

lemma point_arrow {X Y : TopCat.{u}} (cx : SimplyConnectedSpace X)
    (cy : SimplyConnectedSpace Y) (hx : IsClosedSmoothManifold 0 X)
    (hy : IsClosedSmoothManifold 0 Y) : ∃ f : X ⟶ Y, RationalHomologyEquivalence f := by
  let := point_of_zero cx hx
  let := point_of_zero cy hy
  let : Unique X := ⟨⟨Classical.arbitrary X⟩, fun _ => Subsingleton.elim _ _⟩
  let : Unique Y := ⟨⟨Classical.arbitrary Y⟩, fun _ => Subsingleton.elim _ _⟩
  let e : X ≅ Y := TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique X Y)
  refine ⟨e.hom, fun i => ?_⟩
  infer_instance

lemma rat_rank {A B : TopCat.{0}} {f : A ⟶ B} (hf : RationalHomologyEquivalence f)
    (i : ℕ) :
    let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj
      (ModuleCat.of ℚ (ULift.{0} ℚ))
    Module.finrank ℚ (F.obj A) = Module.finrank ℚ (F.obj B) := by
  intro F
  have h : IsIso (F.map f) := hf i
  exact (LinearEquiv.ofBijective (F.map f).hom
    ((ConcreteCategory.isIso_iff_bijective _).mp h)).finrank_eq

lemma compare_dim (dual : H1) {X Y T : TopCat.{0}} {n m : ℕ}
    (x : SimplyConnectedSpace X) (y : SimplyConnectedSpace Y)
    (hx : IsClosedSmoothManifold n X) (hy : IsClosedSmoothManifold m Y)
    {p : T ⟶ X} {q : T ⟶ Y} (hp : RationalHomologyEquivalence p)
    (hq : RationalHomologyEquivalence q) : n = m := by
  obtain ⟨_, tx, ax, _⟩ := dual n X x hx
  obtain ⟨_, ty, ay, _⟩ := dual m Y y hy
  have eq := fun i => (rat_rank hp i).symm.trans (rat_rank hq i)
  rcases lt_trichotomy n m with l | e | g
  · exact (ty.ne' (((eq m).symm).trans (ax m l))).elim
  · exact e
  · exact (tx.ne' ((eq n).trans (ay n g))).elim

/-- Detect homology isomorphisms and kernels by comparing the dimensions
of the source and target of the surjection. -/
lemma degree_bounds (dual : H1) {M X : TopCat.{0}} {d : ℕ}
    (cm : SimplyConnectedSpace M) (cx : SimplyConnectedSpace X)
    (sm : IsClosedSmoothManifold d M) (sx : IsClosedSmoothManifold d X)
    (f : M ⟶ X) :
    let F := fun i : ℕ => (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj
      (ModuleCat.of ℚ (ULift.{0} ℚ))
    let b := fun (A : TopCat.{0}) i => Module.finrank ℚ ((F i).obj A)
    (F d).map f ≠ 0 → ∀ i, b X i ≤ b M i ∧
      (b X i = b M i → IsIso ((F i).map f)) ∧ (Mono ((F i).map f) → b M i ≤ b X i) := by
  intro F b deg i
  obtain ⟨fm, _⟩ := dual d M cm sm
  obtain ⟨fx, _, _, _, transfer⟩ := dual d X cx sx
  have := fm i
  have hxf := fx i
  have onto : Function.Surjective ((F i).map f).hom :=
    (ModuleCat.epi_iff_surjective _).mp (transfer M cm sm f deg i)
  refine ⟨LinearMap.finrank_le_finrank_of_surjective onto, ?_, ?_⟩
  · intro hi
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hi.symm).mpr onto, onto⟩
  · intro hi
    have inj : Function.Injective ((F i).map f).hom := (ModuleCat.mono_iff_injective _).mp hi
    exact LinearMap.finrank_le_finrank_of_injective inj

/-- Reflection in the middle dimension supplies every remaining rank. -/
lemma degree_criterion (dual : H1) {M X : TopCat.{0}} {d : ℕ}
    (cm : SimplyConnectedSpace M) (cx : SimplyConnectedSpace X)
    (sm : IsClosedSmoothManifold d M) (sx : IsClosedSmoothManifold d X)
    (f : M ⟶ X) :
    let F := fun i : ℕ => (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj
      (ModuleCat.of ℚ (ULift.{0} ℚ))
    (F d).map f ≠ 0 →
    (∀ i, i ≤ d/2 → Module.finrank ℚ ((F i).obj X) = Module.finrank ℚ ((F i).obj M)) →
    RationalHomologyEquivalence f := by
  intro F deg low i
  obtain ⟨_, _, am, dm, _⟩ := dual d M cm sm
  obtain ⟨_, _, ax, dx, _⟩ := dual d X cx sx
  apply (degree_bounds dual cm cx sm sx f deg i).2.1
  by_cases h : d < i
  · exact (ax i h).trans (am i h).symm
  by_cases l : i ≤ d/2
  · exact low i l
  exact (dx i (by omega)).trans ((low _ (by omega)).trans (dm i (by omega)).symm)

lemma small_rep {I : Type*} (admissible : I → Prop) (cost : I → ℕ)
    (n : ℕ) (initial : ∃ i, admissible i)
    (step : ∀ i, admissible i → n < cost i → ∃ j, admissible j ∧ cost j < cost i) :
    ∃ i, admissible i ∧ cost i ≤ n := by
  classical
  have ex : ∃ k, ∃ i, admissible i ∧ cost i = k := by
    obtain ⟨i, hi⟩ := initial
    exact ⟨_, i, hi, rfl⟩
  obtain ⟨i, hi, eq⟩ := Nat.find_spec ex
  refine ⟨i, hi, ?_⟩
  by_contra! gt
  obtain ⟨j, hj, lt⟩ := step i hi gt
  exact lt.not_ge (eq.trans_le (Nat.find_min' ex ⟨j, hj, rfl⟩))

/-- A class killed on the old side of the trace forces a strict rank drop. -/
lemma compare_trace {A B C : ModuleCat.{u} ℚ} [Module.Finite ℚ A]
    (a : A ⟶ C) (b : B ⟶ C) (ha : Epi a) (hb : Mono b) :
    Module.finrank ℚ B ≤ Module.finrank ℚ A ∧
      (¬ Mono a → Module.finrank ℚ B < Module.finrank ℚ A) := by
  have sur : Function.Surjective a.hom := (ModuleCat.epi_iff_surjective a).mp ha
  have inj : Function.Injective b.hom := (ModuleCat.mono_iff_injective b).mp hb
  have : Module.Finite ℚ C := Module.Finite.of_surjective a.hom sur
  have ca := LinearMap.finrank_le_finrank_of_surjective sur
  have bc := LinearMap.finrank_le_finrank_of_injective inj
  refine ⟨bc.trans ca, fun bad => lt_of_le_of_lt bc (lt_of_le_of_ne ca ?_)⟩
  intro eq
  exact bad ((ModuleCat.mono_iff_injective a).mpr
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq.symm).mpr sur))

/-- First extend a correct prefix by minimizing just the next rank. The
lower bounds prevent damage to the prefix, even if later ranks increase. -/
lemma improve_prefix {I : Type*} (ok : I → Prop) (b : I → ℕ → ℕ) (c : ℕ → ℕ)
    (d : ℕ) (start : ∃ x, ok x) (lower : ∀ x, ok x → ∀ i, c i ≤ b x i)
    (improve : ∀ x, ok x → ∀ i, 2*i ≤ d → (∀ j, j < i → c j = b x j) →
      c i < b x i → ∃ y, ok y ∧ b y i < b x i ∧ ∀ j, j < i → b y j ≤ b x j) :
    ∃ x, ok x ∧ ∀ i, i ≤ d/2 → c i = b x i := by
  suffices ∀ k, k ≤ d/2 + 1 → ∃ x, ok x ∧ ∀ j, j < k → c j = b x j by
    obtain ⟨x, hx, hx'⟩ := this _ le_rfl
    exact ⟨x, hx, fun i hi => hx' i (by omega)⟩
  intro k
  induction k with
  | zero =>
    obtain ⟨x, hx⟩ := start
    exact fun _ => ⟨x, hx, by intro j hj; omega⟩
  | succ i ih =>
    intro hi
    let ready := fun x => ok x ∧ ∀ j, j < i → c j = b x j
    have step : ∀ x, ready x → c i < b x i → ∃ y, ready y ∧ b y i < b x i := by
      rintro x ⟨hx, eq⟩ bad
      obtain ⟨y, hy, lt, le⟩ := improve x hx i (by omega) eq bad
      refine ⟨y, ⟨hy, ?_⟩, lt⟩
      intro j hj
      exact le_antisymm (lower y hy j) ((le j hj).trans (eq j hj).ge)
    obtain ⟨x, ⟨hx, eq⟩, le⟩ :=
      small_rep ready (fun x => b x i) (c i) (ih (by omega)) step
    refine ⟨x, hx, fun j hj => ?_⟩
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | lt
    · exact le_antisymm (lower x hx _) le
    · exact eq j lt

/-- Induction for any family of admissible representatives over P. -/
lemma surgery_induction (dual : H1) {d : ℕ} {X P : TopCat.{0}}
    {good : ∀ M : TopCat.{0}, (M ⟶ P) → Prop}
    (cx : SimplyConnectedSpace X) (sx : IsClosedSmoothManifold d X)
    (p : P ⟶ X) (hp : RationalHomologyEquivalence p)
    (start : ∃ (M : TopCat.{0}) (f : M ⟶ P), good M f) :
    let F := fun i : ℕ => (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj
      (ModuleCat.of ℚ (ULift.{0} ℚ))
    (∀ (M : TopCat.{0}) (f : M ⟶ P), good M f →
      ∀ i, 2*i ≤ d → (∀ j, j < i → IsIso ((F j).map (f ≫ p))) →
      ¬ Mono ((F i).map (f ≫ p)) →
      ∃ (N : TopCat.{0}) (h : N ⟶ P) (T : TopCat.{0}) (a : M ⟶ T) (b : N ⟶ T),
        good N h ∧ ¬ Mono ((F i).map a) ∧
        ∀ j, j ≤ i → Epi ((F j).map a) ∧ Mono ((F j).map b)) →
    (∀ (M : TopCat.{0}) (f : M ⟶ P), good M f →
      SimplyConnectedSpace M ∧ IsClosedSmoothManifold d M ∧ (F d).map (f ≫ p) ≠ 0) →
    ∃ (M : TopCat.{0}) (f : M ⟶ P), SimplyConnectedSpace M ∧
      IsClosedSmoothManifold d M ∧ RationalHomologyEquivalence f := by
  intro F surgery valid
  let b := fun (M : TopCat.{0}) i => Module.finrank ℚ ((F i).obj M)
  let ok := fun M => ∃ f : M ⟶ P, good M f
  have lower : ∀ M, ok M → ∀ i, b X i ≤ b M i := by
    rintro M ⟨f, hf⟩ i
    obtain ⟨cm, sm, deg⟩ := valid M f hf
    exact (degree_bounds dual cm cx sm sx (f ≫ p) deg i).1
  have improve : ∀ M, ok M → ∀ i, 2*i ≤ d → (∀ j, j < i → b X j = b M j) →
      b X i < b M i → ∃ N, ok N ∧ b N i < b M i ∧ ∀ j, j < i → b N j ≤ b M j := by
    rintro M ⟨f, hf⟩ i hi eq lt
    obtain ⟨cm, sm, deg⟩ := valid M f hf
    have ranks := degree_bounds dual cm cx sm sx (f ≫ p) deg
    obtain ⟨N, g, T, a, v, hn, killed, maps⟩ :=
      surgery M f hf i hi (fun j hj => (ranks j).2.1 (eq j hj))
        (fun mono => lt.not_ge ((ranks i).2.2 mono))
    have comp (j : ℕ) (hj : j ≤ i) : b N j ≤ b M j ∧
        (¬ Mono ((F j).map a) → b N j < b M j) := by
      have := (dual d M cm sm).1 j
      exact compare_trace ((F j).map a) ((F j).map v) (maps j hj).1 (maps j hj).2
    exact ⟨N, ⟨g, hn⟩, (comp i le_rfl).2 killed, fun j hj => (comp j hj.le).1⟩
  obtain ⟨M, ⟨f, hf⟩, low⟩ := improve_prefix ok b (b X) d start lower improve
  obtain ⟨cm, sm, deg⟩ := valid M f hf
  have iso := degree_criterion dual cm cx sm sx (f ≫ p) deg low
  exact ⟨M, f, cm, sm, rat_cancel f p iso hp⟩

/-- The initial and single-surgery hypotheses combine to give a rational
equivalence from a manifold to the one space Z. -/
lemma realize_over (dual : H1) (normal : H3) (step : H4)
    {d : ℕ} {X Z : TopCat.{0}} (hd : 0 < d)
    (cx : SimplyConnectedSpace X) (sx : IsClosedSmoothManifold d X)
    (cz : SimplyConnectedSpace Z) (g : Z ⟶ X) (hg : RationalHomologyEquivalence g) :
    ∃ (M : TopCat.{0}) (f : M ⟶ Z), SimplyConnectedSpace M ∧
      IsClosedSmoothManifold d M ∧ RationalHomologyEquivalence f := by
  rcases normal d X Z g hd cx sx cz hg with ⟨h, deg⟩ | ⟨large, P, q, cp, hq, seed⟩
  · have comp := degree_criterion dual cx cx sx sx (h ≫ g) deg (fun _ _ => rfl)
    exact ⟨X, h, cx, sx, rat_cancel h g comp hg⟩
  · have hp := rat_comp hq hg
    have one := step d X P (q ≫ g) large cx sx cp hp
    have doneP : ∃ (M : TopCat.{0}) (f : M ⟶ P), SimplyConnectedSpace M ∧
        IsClosedSmoothManifold d M ∧ RationalHomologyEquivalence f := by
      refine surgery_induction dual cx sx (q ≫ g) hp seed one ?_
      rintro M f ⟨cm, t2, sc, co, deg, ⟨c, sm, _⟩, _⟩
      exact ⟨cm, ⟨t2, sc, co, c, sm⟩, deg⟩
    obtain ⟨M, f, cm, sm, hf⟩ := doneP
    exact ⟨M, f ≫ q, cm, sm, rat_comp hf hq⟩

/-- Insert the common manifold as the sole interior vertex. -/
lemma finish_span {M X Y : TopCat.{u}} {n : ℕ}
    (hx : SimplyConnectedSpace X ∧ IsClosedSmoothManifold n X)
    (hy : SimplyConnectedSpace Y ∧ IsClosedSmoothManifold n Y)
    (hm : SimplyConnectedSpace M ∧ IsClosedSmoothManifold n M)
    {p : M ⟶ X} {q : M ⟶ Y} (hp : RationalHomologyEquivalence p)
    (hq : RationalHomologyEquivalence q) : RationalZigzag (IsClosedSmoothManifold n) X Y := by
  let s : Fin 3 → TopCat.{u} := ![X, M, Y]
  refine ⟨2, s, rfl, rfl, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact hx
    · exact hm
    · exact hy
  · intro i
    fin_cases i
    · exact .inr ⟨p, hp⟩
    · exact .inl ⟨q, hq⟩

/-- Lift the common source alone and use the original endpoint spaces. -/
lemma lift_span {M A B : TopCat.{0}} {X Y : TopCat.{u}} {d : ℕ}
    (a : A ≃ₜ X) (b : B ≃ₜ Y)
    (hx : SimplyConnectedSpace X ∧ IsClosedSmoothManifold d X)
    (hy : SimplyConnectedSpace Y ∧ IsClosedSmoothManifold d Y)
    (cm : SimplyConnectedSpace M) (sm : IsClosedSmoothManifold d M)
    {f : M ⟶ A} {g : M ⟶ B} (hf : RationalHomologyEquivalence f)
    (hg : RationalHomologyEquivalence g) :
    RationalZigzag (IsClosedSmoothManifold d) X Y := by
  let N := TopCat.of (ULift.{u} M)
  let e : N ≃ₜ M := Homeomorph.ulift
  let p : N ⟶ X := TopCat.ofHom
    ⟨fun x => a (f (e x)), a.continuous.comp (f.hom.continuous.comp e.continuous)⟩
  let q : N ⟶ Y := TopCat.ofHom
    ⟨fun x => b (g (e x)), b.continuous.comp (g.hom.continuous.comp e.continuous)⟩
  have hp : RationalHomologyEquivalence p :=
    homeo_equiv e a.symm hf (fun x => a.symm_apply_apply (f (e x)))
  have hq : RationalHomologyEquivalence q :=
    homeo_equiv e b.symm hg (fun x => b.symm_apply_apply (g (e x)))
  exact finish_span hx hy
    ⟨e.toHomotopyEquiv.simplyConnectedSpace_iff.mpr cm, move_manifold e.symm sm⟩ hp hq

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_429394.main := by
  intro dual spans normal step
  rintro X Y n m ⟨cx, cy, sx, sy, z⟩
  obtain ⟨A, B, ⟨a⟩, ⟨b⟩, zz⟩ := shrink_zigzag (small_manifold sx) (small_manifold sy) z
  have ca := a.toHomotopyEquiv.simplyConnectedSpace_iff.mpr cx
  have cb := b.toHomotopyEquiv.simplyConnectedSpace_iff.mpr cy
  have sa := move_manifold a.symm sx
  have sb := move_manifold b.symm sy
  obtain ⟨Z, p, q, cz, hp, hq⟩ := common_span spans zz
  have equal := compare_dim dual ca cb sa sb hp hq
  subst m
  refine ⟨rfl, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · obtain ⟨f, hf⟩ := point_arrow cx cy sx sy
    exact finish_span ⟨cx, sx⟩ ⟨cy, sy⟩ ⟨cx, sx⟩ (rat_id X) hf
  · obtain ⟨M, f, cm, sm, hf⟩ := realize_over dual normal step pos ca sa cz p hp
    exact lift_span a b ⟨cx, sx⟩ ⟨cy, sy⟩ cm sm (rat_comp hf hp) (rat_comp hf hq)

end OMA.R_mo_429394_R1
