import OMAStatements.S_mo_129824_c2

namespace OMA.P_mo_129824_c2

open CategoryTheory Abelian OMA.S_mo_129824_c2

universe u

/-! ### Helper lemmas on chain complexes, short exact sequences, and splitting -/

private lemma dOut_zero_of_ι {R : Type u} [CommRing R] {A B : ChainComplexR R}
    (ι : ChainMap A B) (hι : ∀ n, Function.Injective (ι.f n))
    (n : ℕ) (a : A.obj n) (h : ι.f n a ∈ cycles B n) : a ∈ cycles A n := by
  cases n with
  | zero => trivial
  | succ m =>
    have hc : B.d m (ι.f (m + 1) a) = ι.f m (A.d m a) := LinearMap.congr_fun (ι.comm m) a
    have h0 : ι.f m (A.d m a) = ι.f m 0 := by
      rw [← hc, map_zero]
      exact h
    exact hι m h0

private lemma exists_splitting {R : Type u} [CommRing R] {B C : Type u}
    [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [Module.Projective R C]
    (g : B →ₗ[R] C) (hg : Function.Surjective g) :
    ∃ s : C →ₗ[R] B, g.comp s = LinearMap.id :=
  Module.projective_lifting_property g LinearMap.id hg

private lemma comm_apply {R : Type u} [CommRing R] {A B : ChainComplexR R}
    (φ : ChainMap A B) (n : ℕ) (x : A.obj (n + 1)) :
    B.d n (φ.f (n + 1) x) = φ.f n (A.d n x) :=
  LinearMap.congr_fun (φ.comm n) x

private lemma shortExact_of_split {R : Type u} [CommRing R] {A B C : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (_hg : Function.Surjective g) (hex : Function.Exact f g)
    (s : C →ₗ[R] B) (hs : g.comp s = LinearMap.id) :
    ∃ r : B →ₗ[R] A, r.comp f = LinearMap.id ∧ f.comp r + s.comp g = LinearMap.id := by
  have hmem : ∀ b : B, b - s (g b) ∈ LinearMap.range f := fun b =>
    (hex (b - s (g b))).mp (by
      have h1 : g (s (g b)) = g b := LinearMap.congr_fun hs (g b)
      simp [map_sub, h1])
  let rFun : B → A := fun b => (hmem b).choose
  have hr_spec : ∀ b : B, f (rFun b) = b - s (g b) := fun b => (hmem b).choose_spec
  let r : B →ₗ[R] A :=
    { toFun := rFun
      map_add' := fun b₁ b₂ => hf (by
        simp only [hr_spec, map_add]
        abel)
      map_smul' := fun c b => hf (by
        simp only [hr_spec, map_smul, RingHom.id_apply, smul_sub]) }
  refine ⟨r, ?_, ?_⟩
  · ext a
    apply hf
    simp only [LinearMap.comp_apply, LinearMap.id_apply, r, LinearMap.coe_mk, AddHom.coe_mk, hr_spec]
    have hgfa : g (f a) = 0 := hex.apply_apply_eq_zero a
    simp [hgfa]
  · ext b
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, r, LinearMap.coe_mk,
      AddHom.coe_mk, hr_spec]
    abel

private lemma rTensor_shortExact_of_split {R : Type u} [CommRing R]
    {A B C M : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    (s : C →ₗ[R] B) (hs : g.comp s = LinearMap.id) :
    Function.Injective (f.rTensor M) ∧ Function.Surjective (g.rTensor M) ∧
      Function.Exact (f.rTensor M) (g.rTensor M) := by
  obtain ⟨r, hr, hsum⟩ := shortExact_of_split f g hf hg hex s hs
  refine ⟨?_, ?_, ?_⟩
  · have hcomp : (r.rTensor M).comp (f.rTensor M) = LinearMap.id := by
      rw [← LinearMap.rTensor_comp, hr, LinearMap.rTensor_id]
    exact Function.LeftInverse.injective (fun x => LinearMap.congr_fun hcomp x)
  · have hcomp : (g.rTensor M).comp (s.rTensor M) = LinearMap.id := by
      rw [← LinearMap.rTensor_comp, hs, LinearMap.rTensor_id]
    exact Function.RightInverse.surjective (fun x => LinearMap.congr_fun hcomp x)
  · intro x
    constructor
    · intro hx
      refine ⟨r.rTensor M x, ?_⟩
      have h1 : (f.rTensor M) (r.rTensor M x) + (s.rTensor M) (g.rTensor M x) = x := by
        have := LinearMap.congr_fun (show (f.comp r + s.comp g).rTensor M = LinearMap.id by
          rw [hsum, LinearMap.rTensor_id]) x
        simpa [LinearMap.rTensor_add, LinearMap.rTensor_comp] using this
      rw [hx, map_zero, add_zero] at h1
      exact h1
    · rintro ⟨a, rfl⟩
      have hgf : g.comp f = 0 := by apply LinearMap.ext; intro a'; exact hex.apply_apply_eq_zero a'
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hgf, LinearMap.rTensor_zero]; rfl

private lemma lTensor_shortExact_of_split {R : Type u} [CommRing R]
    {A B C M : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    (s : C →ₗ[R] B) (hs : g.comp s = LinearMap.id) :
    Function.Injective (f.lTensor M) ∧ Function.Surjective (g.lTensor M) ∧
      Function.Exact (f.lTensor M) (g.lTensor M) := by
  obtain ⟨r, hr, hsum⟩ := shortExact_of_split f g hf hg hex s hs
  refine ⟨?_, ?_, ?_⟩
  · have hcomp : (r.lTensor M).comp (f.lTensor M) = LinearMap.id := by
      rw [← LinearMap.lTensor_comp, hr, LinearMap.lTensor_id]
    exact Function.LeftInverse.injective (fun x => LinearMap.congr_fun hcomp x)
  · have hcomp : (g.lTensor M).comp (s.lTensor M) = LinearMap.id := by
      rw [← LinearMap.lTensor_comp, hs, LinearMap.lTensor_id]
    exact Function.RightInverse.surjective (fun x => LinearMap.congr_fun hcomp x)
  · intro x
    constructor
    · intro hx
      refine ⟨r.lTensor M x, ?_⟩
      have h1 : (f.lTensor M) (r.lTensor M x) + (s.lTensor M) (g.lTensor M x) = x := by
        have := LinearMap.congr_fun (show (f.comp r + s.comp g).lTensor M = LinearMap.id by
          rw [hsum, LinearMap.lTensor_id]) x
        simpa [LinearMap.lTensor_add, LinearMap.lTensor_comp] using this
      rw [hx, map_zero, add_zero] at h1
      exact h1
    · rintro ⟨a, rfl⟩
      have hgf : g.comp f = 0 := by apply LinearMap.ext; intro a'; exact hex.apply_apply_eq_zero a'
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hgf, LinearMap.lTensor_zero]; rfl

private lemma totMap_left_shortExact {R : Type u} [CommRing R]
    {S : ShortComplex (ModuleCat.{u} R)} (P : SESProjRes S) (Q : ChainComplexR R) :
    IsShortExactChain (totMap P.ι (ChainMap.id Q)) (totMap P.π (ChainMap.id Q)) := by
  have hsplit : ∀ n, ∃ s : P.res3.complex.obj n →ₗ[R] P.res2.complex.obj n,
      (P.π.f n).comp s = LinearMap.id := fun n =>
    haveI := P.res3.proj n
    exists_splitting (P.π.f n) (P.shortExact.2.1 n)
  have hdeg : ∀ p q,
      Function.Injective ((P.ι.f p).rTensor (Q.obj q)) ∧
      Function.Surjective ((P.π.f p).rTensor (Q.obj q)) ∧
      Function.Exact ((P.ι.f p).rTensor (Q.obj q)) ((P.π.f p).rTensor (Q.obj q)) := by
    intro p q
    obtain ⟨s, hs⟩ := hsplit p
    exact rTensor_shortExact_of_split (P.ι.f p) (P.π.f p)
      (P.shortExact.1 p) (P.shortExact.2.1 p) (P.shortExact.2.2 p) s hs
  refine ⟨?_, ?_, ?_⟩
  · intro n x y hxy
    funext p
    have hp := congrFun hxy p
    exact (hdeg p.val (n - p.val)).1 hp
  · intro n z
    have hex : ∀ p : Fin (n + 1), ∃ b, (P.π.f p.val).rTensor (Q.obj (n - p.val)) b = z p :=
      fun p => (hdeg p.val (n - p.val)).2.1 (z p)
    refine ⟨fun p => (hex p).choose, ?_⟩
    funext p
    exact (hex p).choose_spec
  · intro n b
    constructor
    · intro hb
      have hex : ∀ p : Fin (n + 1), ∃ a, (P.ι.f p.val).rTensor (Q.obj (n - p.val)) a = b p :=
        fun p => ((hdeg p.val (n - p.val)).2.2 (b p)).mp (congrFun hb p)
      refine ⟨fun p => (hex p).choose, ?_⟩
      funext p
      exact (hex p).choose_spec
    · rintro ⟨a, rfl⟩
      funext p
      exact (hdeg p.val (n - p.val)).2.2.apply_apply_eq_zero (a p)

private lemma totMap_right_shortExact {R : Type u} [CommRing R]
    {T : ShortComplex (ModuleCat.{u} R)} (P : ChainComplexR R) (Q : SESProjRes T) :
    IsShortExactChain (totMap (ChainMap.id P) Q.ι) (totMap (ChainMap.id P) Q.π) := by
  have hsplit : ∀ n, ∃ s : Q.res3.complex.obj n →ₗ[R] Q.res2.complex.obj n,
      (Q.π.f n).comp s = LinearMap.id := fun n =>
    haveI := Q.res3.proj n
    exists_splitting (Q.π.f n) (Q.shortExact.2.1 n)
  have hdeg : ∀ p q,
      Function.Injective ((Q.ι.f q).lTensor (P.obj p)) ∧
      Function.Surjective ((Q.π.f q).lTensor (P.obj p)) ∧
      Function.Exact ((Q.ι.f q).lTensor (P.obj p)) ((Q.π.f q).lTensor (P.obj p)) := by
    intro p q
    obtain ⟨s, hs⟩ := hsplit q
    exact lTensor_shortExact_of_split (Q.ι.f q) (Q.π.f q)
      (Q.shortExact.1 q) (Q.shortExact.2.1 q) (Q.shortExact.2.2 q) s hs
  refine ⟨?_, ?_, ?_⟩
  · intro n x y hxy
    funext p
    have hp := congrFun hxy p
    exact (hdeg p.val (n - p.val)).1 hp
  · intro n z
    have hex : ∀ p : Fin (n + 1), ∃ b, (Q.π.f (n - p.val)).lTensor (P.obj p.val) b = z p :=
      fun p => (hdeg p.val (n - p.val)).2.1 (z p)
    refine ⟨fun p => (hex p).choose, ?_⟩
    funext p
    exact (hex p).choose_spec
  · intro n b
    constructor
    · intro hb
      have hex : ∀ p : Fin (n + 1), ∃ a, (Q.ι.f (n - p.val)).lTensor (P.obj p.val) a = b p :=
        fun p => ((hdeg p.val (n - p.val)).2.2 (b p)).mp (congrFun hb p)
      refine ⟨fun p => (hex p).choose, ?_⟩
      funext p
      exact (hex p).choose_spec
    · rintro ⟨a, rfl⟩
      funext p
      exact (hdeg p.val (n - p.val)).2.2.apply_apply_eq_zero (a p)

/-! ### Part 1a: Existence of projective resolutions and Horseshoe Lemma -/

private structure FreeStep {R : Type u} [CommRing R] (M : ModuleCat.{u} R) where
  obj : ModuleCat.{u} R
  proj : Module.Projective R obj
  map : obj →ₗ[R] M
  surj : Function.Surjective map

private noncomputable def mkFreeStep {R : Type u} [CommRing R] (M : ModuleCat.{u} R) : FreeStep M where
  obj := ModuleCat.of R (M →₀ R)
  proj := inferInstance
  map := Finsupp.linearCombination R id
  surj m := ⟨Finsupp.single m 1, by simp⟩

private noncomputable def resData {R : Type u} [CommRing R] (M : ModuleCat.{u} R) :
    ℕ → Σ K : ModuleCat.{u} R, FreeStep K
  | 0 => ⟨M, mkFreeStep M⟩
  | n + 1 =>
    let K := ModuleCat.of R (LinearMap.ker (resData M n).2.map)
    ⟨K, mkFreeStep K⟩

private noncomputable def buildProjRes {R : Type u} [CommRing R] (M : ModuleCat.{u} R) : ProjRes M where
  complex :=
    { obj := fun n => (resData M n).2.obj
      d := fun n => (LinearMap.ker (resData M n).2.map).subtype.comp (resData M (n + 1)).2.map
      d_comp_d := fun n => by
        apply LinearMap.ext; intro x
        change (LinearMap.ker (resData M n).2.map).subtype
          ((resData M (n + 1)).2.map ((resData M (n + 2)).2.map x).1) = 0
        rw [show (resData M (n + 1)).2.map ((resData M (n + 2)).2.map x).1 = 0 from
          ((resData M (n + 2)).2.map x).2]
        rfl }
  proj := fun n => (resData M n).2.proj
  aug := (resData M 0).2.map
  aug_surj := (resData M 0).2.surj
  exact0 := by
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (resData M 1).2.surj ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      exact ((resData M 1).2.map y).2
  exact_succ := fun n x => by
    constructor
    · intro hx
      have hkx : (resData M (n + 1)).2.map x = 0 :=
        Subtype.ext hx
      obtain ⟨y, hy⟩ := (resData M (n + 2)).2.surj ⟨x, hkx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      change (LinearMap.ker (resData M n).2.map).subtype
        ((resData M (n + 1)).2.map ((resData M (n + 2)).2.map y).1) = 0
      rw [show (resData M (n + 1)).2.map ((resData M (n + 2)).2.map y).1 = 0 from
        ((resData M (n + 2)).2.map y).2]
      rfl

private structure HorseshoeStage {R : Type u} [CommRing R]
    {A C : ModuleCat.{u} R}
    (P₁ : ProjRes A) (P₃ : ProjRes C) (n : ℕ) where
  target₁ : ModuleCat.{u} R
  target₂ : ModuleCat.{u} R
  target₃ : ModuleCat.{u} R
  ιT : target₁ →ₗ[R] target₂
  πT : target₂ →ₗ[R] target₃
  ιT_inj : Function.Injective ιT
  πT_surj : Function.Surjective πT
  exT : Function.Exact ιT πT
  f₁ : P₁.complex.obj n →ₗ[R] target₁
  f₂ : (P₁.complex.obj n × P₃.complex.obj n) →ₗ[R] target₂
  f₃ : P₃.complex.obj n →ₗ[R] target₃
  f₁_surj : Function.Surjective f₁
  f₂_surj : Function.Surjective f₂
  f₃_surj : Function.Surjective f₃
  ker₁_eq : ∀ x, f₁ x = 0 ↔ x ∈ LinearMap.range (P₁.complex.d n)
  ker₃_eq : ∀ z, f₃ z = 0 ↔ z ∈ LinearMap.range (P₃.complex.d n)
  comm_ι : ∀ x, f₂ (x, 0) = ιT (f₁ x)
  comm_π : ∀ x z, πT (f₂ (x, z)) = f₃ z

private lemma horseshoe_step_lift {R : Type u} [CommRing R]
    {A C : ModuleCat.{u} R}
    {P₁ : ProjRes A} {P₃ : ProjRes C} {n : ℕ}
    (st : HorseshoeStage P₁ P₃ n) :
    ∃ l : P₃.complex.obj (n + 1) →ₗ[R] (P₁.complex.obj n × P₃.complex.obj n),
      (∀ z, st.f₂ (l z) = 0) ∧ (∀ z, (l z).2 = P₃.complex.d n z) := by
  let πK : LinearMap.ker st.f₂ →ₗ[R] LinearMap.ker st.f₃ :=
    { toFun := fun y => ⟨y.1.2, by
        have := st.comm_π y.1.1 y.1.2
        have hy : st.f₂ y.1 = 0 := y.2
        simpa [hy] using this.symm⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπK_surj : Function.Surjective πK := by
    intro ⟨z, hz⟩
    have h0z : st.πT (st.f₂ (0, z)) = 0 := by rw [st.comm_π, hz]
    obtain ⟨t₁, ht₁⟩ := (st.exT _).mp h0z
    obtain ⟨x₀, hx₀⟩ := st.f₁_surj t₁
    refine ⟨⟨(-x₀, z), ?_⟩, rfl⟩
    change st.f₂ (-x₀, z) = 0
    have hsub : (-x₀, z) = (0, z) - (x₀, (0 : P₃.complex.obj n)) :=
      Prod.ext (by change -x₀ = 0 - x₀; rw [zero_sub]) (by change z = z - 0; rw [sub_zero])
    rw [hsub, map_sub, st.comm_ι, hx₀, ht₁, sub_self]
  let d₃K : P₃.complex.obj (n + 1) →ₗ[R] LinearMap.ker st.f₃ :=
    { toFun := fun z => ⟨P₃.complex.d n z, (st.ker₃_eq _).mpr ⟨z, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add _ x y)
      map_smul' := fun r x => Subtype.ext (map_smul _ r x) }
  have := P₃.proj (n + 1)
  obtain ⟨lK, hlK⟩ := Module.projective_lifting_property πK d₃K hπK_surj
  refine ⟨(LinearMap.ker st.f₂).subtype.comp lK, fun z => (lK z).2, fun z => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hlK z)

private noncomputable def horseshoeNext {R : Type u} [CommRing R]
    {A C : ModuleCat.{u} R}
    {P₁ : ProjRes A} {P₃ : ProjRes C} {n : ℕ}
    (st : HorseshoeStage P₁ P₃ n) :
    HorseshoeStage P₁ P₃ (n + 1) :=
  let hlift := horseshoe_step_lift st
  let l := hlift.choose
  let hl0 := hlift.choose_spec.1
  let hl2 := hlift.choose_spec.2
  let d₂ : (P₁.complex.obj (n + 1) × P₃.complex.obj (n + 1)) →ₗ[R]
      (P₁.complex.obj n × P₃.complex.obj n) :=
    { toFun := fun p => (P₁.complex.d n p.1, 0) + l p.2
      map_add' := fun p q => by
        apply Prod.ext
        · change P₁.complex.d n (p.1 + q.1) + (l (p.2 + q.2)).1 =
            (P₁.complex.d n p.1 + (l p.2).1) + (P₁.complex.d n q.1 + (l q.2).1)
          rw [map_add, map_add]; dsimp only [Prod.fst_add]; abel
        · change 0 + (l (p.2 + q.2)).2 = (0 + (l p.2).2) + (0 + (l q.2).2)
          rw [map_add]; dsimp only [Prod.snd_add]; abel
      map_smul' := fun r p => by
        apply Prod.ext
        · change P₁.complex.d n (r • p.1) + (l (r • p.2)).1 =
            r • (P₁.complex.d n p.1 + (l p.2).1)
          rw [map_smul, map_smul]; dsimp only [Prod.smul_fst]; rw [smul_add]
        · change 0 + (l (r • p.2)).2 = r • (0 + (l p.2).2)
          rw [map_smul]; dsimp only [Prod.smul_snd]; rw [zero_add, zero_add] }
  { target₁ := ModuleCat.of R (LinearMap.ker st.f₁)
    target₂ := ModuleCat.of R (LinearMap.ker st.f₂)
    target₃ := ModuleCat.of R (LinearMap.ker st.f₃)
    ιT :=
      { toFun := fun x => ⟨(x.1, 0), by change st.f₂ (x.1, 0) = 0; rw [st.comm_ι, x.2, map_zero]⟩
        map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (add_zero 0).symm)
        map_smul' := fun _ _ => Subtype.ext (Prod.ext rfl (smul_zero _).symm) }
    πT :=
      { toFun := fun y => ⟨y.1.2, by
          have := st.comm_π y.1.1 y.1.2
          have hy : st.f₂ y.1 = 0 := y.2
          simpa [hy] using this.symm⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    ιT_inj := fun _ _ h => Subtype.ext (congrArg (fun t => t.1.1) h)
    πT_surj := fun ⟨z, hz⟩ => by
      have h0z : st.πT (st.f₂ (0, z)) = 0 := by rw [st.comm_π, hz]
      obtain ⟨t₁, ht₁⟩ := (st.exT _).mp h0z
      obtain ⟨x₀, hx₀⟩ := st.f₁_surj t₁
      refine ⟨⟨(-x₀, z), ?_⟩, rfl⟩
      change st.f₂ (-x₀, z) = 0
      have hsub : (-x₀, z) = (0, z) - (x₀, (0 : P₃.complex.obj n)) :=
        Prod.ext (by change -x₀ = 0 - x₀; rw [zero_sub]) (by change z = z - 0; rw [sub_zero])
      rw [hsub, map_sub, st.comm_ι, hx₀, ht₁, sub_self]
    exT := fun ⟨⟨x, z⟩, hy⟩ => by
      constructor
      · intro hz
        have hz0 : z = 0 := congrArg Subtype.val hz
        subst hz0
        have hx0 : st.f₁ x = 0 := st.ιT_inj (by rw [← st.comm_ι, hy, map_zero])
        exact ⟨⟨x, hx0⟩, rfl⟩
      · rintro ⟨⟨x', _⟩, hEq⟩
        exact Subtype.ext (congrArg (fun t => t.1.2) hEq.symm)
    f₁ :=
      { toFun := fun x => ⟨P₁.complex.d n x, (st.ker₁_eq _).mpr ⟨x, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (map_add _ x y)
        map_smul' := fun r x => Subtype.ext (map_smul _ r x) }
    f₂ :=
      { toFun := fun p => ⟨d₂ p, by
          change st.f₂ ((P₁.complex.d n p.1, 0) + l p.2) = 0
          rw [map_add, st.comm_ι, (st.ker₁_eq _).mpr ⟨p.1, rfl⟩, map_zero, hl0, add_zero]⟩
        map_add' := fun p q => Subtype.ext (map_add d₂ p q)
        map_smul' := fun r p => Subtype.ext (map_smul d₂ r p) }
    f₃ :=
      { toFun := fun z => ⟨P₃.complex.d n z, (st.ker₃_eq _).mpr ⟨z, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (map_add _ x y)
        map_smul' := fun r x => Subtype.ext (map_smul _ r x) }
    f₁_surj := fun ⟨x, hx⟩ => by
      obtain ⟨w, hw⟩ := (st.ker₁_eq x).mp hx
      exact ⟨w, Subtype.ext hw⟩
    f₂_surj := fun ⟨y, hy⟩ => by
      have hπy : st.f₃ y.2 = 0 := by
        rw [← st.comm_π y.1 y.2, hy, map_zero]
      obtain ⟨z, hz⟩ := (st.ker₃_eq y.2).mp hπy
      have hdiff2 : (y - l z).2 = 0 := by change y.2 - (l z).2 = 0; rw [hl2, hz, sub_self]
      have hdiff0 : st.f₂ (y - l z) = 0 := by rw [map_sub, hy, hl0, sub_zero]
      have hdiff_eq : y - l z = ((y - l z).1, 0) := Prod.ext rfl hdiff2
      have hfx : st.f₁ (y - l z).1 = 0 :=
        st.ιT_inj (by rw [← st.comm_ι, ← hdiff_eq, hdiff0, map_zero])
      obtain ⟨x, hx⟩ := (st.ker₁_eq _).mp hfx
      refine ⟨(x, z), Subtype.ext ?_⟩
      change (P₁.complex.d n x, (0 : P₃.complex.obj n)) + l z = y
      rw [hx, ← hdiff_eq, sub_add_cancel]
    f₃_surj := fun ⟨z, hz⟩ => by
      obtain ⟨w, hw⟩ := (st.ker₃_eq z).mp hz
      exact ⟨w, Subtype.ext hw⟩
    ker₁_eq := fun x => by
      constructor
      · intro hx; exact (P₁.exact_succ n x).mp (congrArg Subtype.val hx)
      · intro hx; exact Subtype.ext ((P₁.exact_succ n x).mpr hx)
    ker₃_eq := fun z => by
      constructor
      · intro hz; exact (P₃.exact_succ n z).mp (congrArg Subtype.val hz)
      · intro hz; exact Subtype.ext ((P₃.exact_succ n z).mpr hz)
    comm_ι := fun x => Subtype.ext (Prod.ext
      (by change P₁.complex.d n x + (l 0).1 = P₁.complex.d n x; rw [map_zero]; exact add_zero _)
      (by change 0 + (l 0).2 = 0; rw [map_zero]; exact add_zero 0))
    comm_π := fun x z => Subtype.ext (by
      change 0 + (l z).2 = P₃.complex.d n z; rw [zero_add, hl2]) }

private noncomputable def horseshoeSeq {R : Type u} [CommRing R]
    {A C : ModuleCat.{u} R}
    {P₁ : ProjRes A} {P₃ : ProjRes C}
    (st0 : HorseshoeStage P₁ P₃ 0) : ∀ n, HorseshoeStage P₁ P₃ n
  | 0 => st0
  | n + 1 => horseshoeNext (horseshoeSeq st0 n)

private lemma horseshoe_exists {R : Type u} [CommRing R]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) :
    Nonempty (SESProjRes S) := by
  let P₁ : ProjRes S.X₁ := buildProjRes S.X₁
  let P₃ : ProjRes S.X₃ := buildProjRes S.X₃
  have hS_inj : Function.Injective S.f.hom := by
    have := hS.mono_f
    exact (ModuleCat.mono_iff_injective S.f).mp this
  have hS_surj : Function.Surjective S.g.hom := by
    have := hS.epi_g
    exact (ModuleCat.epi_iff_surjective S.g).mp this
  have hS_ex : Function.Exact S.f.hom S.g.hom := fun x₂ =>
    ⟨fun hx => (ShortComplex.moduleCat_exact_iff S).mp hS.exact x₂ hx,
     fun ⟨x₁, hx₁⟩ => by
       rw [← hx₁]
       exact congrArg (fun φ : S.X₁ ⟶ S.X₃ => φ.hom x₁) S.zero⟩
  have := P₃.proj 0
  let s₀ : P₃.complex.obj 0 →ₗ[R] S.X₂ :=
    (Module.projective_lifting_property S.g.hom P₃.aug hS_surj).choose
  have hs₀ : S.g.hom.comp s₀ = P₃.aug :=
    (Module.projective_lifting_property S.g.hom P₃.aug hS_surj).choose_spec
  let aug₂ : (P₁.complex.obj 0 × P₃.complex.obj 0) →ₗ[R] S.X₂ :=
    S.f.hom.comp (P₁.aug.comp (LinearMap.fst R _ _)) + s₀.comp (LinearMap.snd R _ _)
  let st0 : HorseshoeStage P₁ P₃ 0 :=
    { target₁ := S.X₁
      target₂ := S.X₂
      target₃ := S.X₃
      ιT := S.f.hom
      πT := S.g.hom
      ιT_inj := hS_inj
      πT_surj := hS_surj
      exT := hS_ex
      f₁ := P₁.aug
      f₂ := aug₂
      f₃ := P₃.aug
      f₁_surj := P₁.aug_surj
      f₂_surj := fun y => by
        obtain ⟨z, hz⟩ := P₃.aug_surj (S.g.hom y)
        have hgy : S.g.hom (y - s₀ z) = 0 := by
          have : S.g.hom (s₀ z) = P₃.aug z := LinearMap.congr_fun hs₀ z
          rw [map_sub, this, hz, sub_self]
        obtain ⟨x₁, hx₁⟩ := (hS_ex _).mp hgy
        obtain ⟨x, hx⟩ := P₁.aug_surj x₁
        refine ⟨(x, z), ?_⟩
        simp only [aug₂, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, hx, hx₁, sub_add_cancel]
      f₃_surj := P₃.aug_surj
      ker₁_eq := fun x => P₁.exact0 x
      ker₃_eq := fun z => P₃.exact0 z
      comm_ι := fun x => by simp [aug₂]
      comm_π := fun x z => by
        simp only [aug₂, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, map_add, hS_ex.apply_apply_eq_zero, zero_add]
        exact LinearMap.congr_fun hs₀ z }
  let seq := horseshoeSeq st0
  let d₂ : ∀ n, (P₁.complex.obj (n + 1) × P₃.complex.obj (n + 1)) →ₗ[R]
      (P₁.complex.obj n × P₃.complex.obj n) :=
    fun n => (LinearMap.ker (seq n).f₂).subtype.comp (seq (n + 1)).f₂
  let P₂ : ProjRes S.X₂ :=
    { complex :=
        { obj := fun n => ModuleCat.of R (P₁.complex.obj n × P₃.complex.obj n)
          d := d₂
          d_comp_d := fun n => by
            apply LinearMap.ext; intro p
            exact congrArg Subtype.val ((seq (n + 2)).f₂ p).2 }
      proj := fun n =>
        haveI := P₁.proj n
        haveI := P₃.proj n
        inferInstance
      aug := aug₂
      aug_surj := st0.f₂_surj
      exact0 := fun x => by
        constructor
        · intro hx
          obtain ⟨y, hy⟩ := (seq 1).f₂_surj ⟨x, hx⟩
          exact ⟨y, congrArg Subtype.val hy⟩
        · rintro ⟨y, rfl⟩
          exact ((seq 1).f₂ y).2
      exact_succ := fun n x => by
        constructor
        · intro hx
          have hkx : (seq (n + 1)).f₂ x = 0 := Subtype.ext hx
          obtain ⟨y, hy⟩ := (seq (n + 2)).f₂_surj ⟨x, hkx⟩
          exact ⟨y, congrArg Subtype.val hy⟩
        · rintro ⟨y, rfl⟩
          exact congrArg Subtype.val (((seq (n + 2)).f₂ y).2) }
  refine ⟨{
    res1 := P₁
    res2 := P₂
    res3 := P₃
    ι :=
      { f := fun n => LinearMap.inl R (P₁.complex.obj n) (P₃.complex.obj n)
        comm := fun n => by
          apply LinearMap.ext; intro x
          exact congrArg Subtype.val ((seq (n + 1)).comm_ι x) }
    π :=
      { f := fun n => LinearMap.snd R (P₁.complex.obj n) (P₃.complex.obj n)
        comm := fun n => by
          apply LinearMap.ext; intro p
          exact (congrArg Subtype.val ((seq (n + 1)).comm_π p.1 p.2)).symm }
    shortExact :=
      ⟨fun n _ _ h => congrArg Prod.fst h,
       fun n z => ⟨(0, z), rfl⟩,
       fun n p => by
         rcases p with ⟨x, z⟩
         constructor
         · intro hz; exact ⟨x, Prod.ext rfl hz.symm⟩
         · rintro ⟨x', hx'⟩; exact (congrArg Prod.snd hx').symm⟩
    aug_ι := fun x => st0.comm_ι x
    aug_π := fun p => (st0.comm_π p.1 p.2).symm
  }⟩

/-! ### Part 1b: Snake-lemma connecting homomorphism existence -/

private lemma connecting_exists {R : Type u} [CommRing R]
    {A B C : ChainComplexR R}
    (ι : ChainMap A B) (π : ChainMap B C)
    (hSE : IsShortExactChain ι π) (n : ℕ) :
    ∃ δ, IsConnecting ι π n δ := by
  have hι := hSE.1
  have hπ := hSE.2.1
  have hex := hSE.2.2
  have hbd_zero : ∀ (c : C.obj (n + 1)) (b : B.obj (n + 1)) (a : A.obj n),
      c ∈ cycles C (n + 1) → π.f (n + 1) b = c → ι.f n a = B.d n b → a ∈ cycles A n := by
    intro c b a hc hb ha
    apply dOut_zero_of_ι ι hι n a
    cases n with
    | zero => trivial
    | succ m =>
      change B.d m (ι.f (m + 1) a) = 0
      rw [ha]
      exact LinearMap.congr_fun (B.d_comp_d m) b
  have hwell : ∀ (c₁ c₂ : C.obj (n + 1)) (b₁ b₂ : B.obj (n + 1)) (a₁ a₂ : A.obj n),
      c₁ ∈ cycles C (n + 1) → c₂ ∈ cycles C (n + 1) →
      π.f (n + 1) b₁ = c₁ → π.f (n + 1) b₂ = c₂ →
      ι.f n a₁ = B.d n b₁ → ι.f n a₂ = B.d n b₂ →
      c₁ - c₂ ∈ LinearMap.range (C.d (n + 1)) →
      a₁ - a₂ ∈ LinearMap.range (A.d n) := by
    intro c₁ c₂ b₁ b₂ a₁ a₂ _ _ hb₁ hb₂ ha₁ ha₂ ⟨c', hc'⟩
    obtain ⟨b', hb'⟩ := hπ (n + 2) c'
    have hker : π.f (n + 1) (b₁ - b₂ - B.d (n + 1) b') = 0 := by
      have hcomm : π.f (n + 1) (B.d (n + 1) b') = C.d (n + 1) (π.f (n + 2) b') :=
        (LinearMap.congr_fun (π.comm (n + 1)) b').symm
      simp [map_sub, hb₁, hb₂, hcomm, hb', hc']
    obtain ⟨a', ha'⟩ := (hex (n + 1) _).mp hker
    refine ⟨a', ?_⟩
    apply hι n
    have h1 : ι.f n (A.d n a') = B.d n (ι.f (n + 1) a') :=
      (LinearMap.congr_fun (ι.comm n) a').symm
    have hdd : B.d n (B.d (n + 1) b') = 0 := LinearMap.congr_fun (B.d_comp_d n) b'
    rw [h1, ha', map_sub, map_sub, hdd, sub_zero, map_sub, ha₁, ha₂]
  have hpick : ∀ c : cycles C (n + 1),
      ∃ ba : B.obj (n + 1) × A.obj n, π.f (n + 1) ba.1 = c.1 ∧ ι.f n ba.2 = B.d n ba.1 := by
    intro ⟨c, hc⟩
    obtain ⟨b, hb⟩ := hπ (n + 1) c
    have hker : π.f n (B.d n b) = 0 := by
      have hcomm : π.f n (B.d n b) = C.d n (π.f (n + 1) b) :=
        (LinearMap.congr_fun (π.comm n) b).symm
      rw [hcomm, hb]
      exact hc
    obtain ⟨a, ha⟩ := (hex n _).mp hker
    exact ⟨(b, a), hb, ha⟩
  let bOf : cycles C (n + 1) → B.obj (n + 1) := fun c => (hpick c).choose.1
  let aOf : cycles C (n + 1) → A.obj n := fun c => (hpick c).choose.2
  have hbOf : ∀ c, π.f (n + 1) (bOf c) = c.1 := fun c => (hpick c).choose_spec.1
  have haOf : ∀ c, ι.f n (aOf c) = B.d n (bOf c) := fun c => (hpick c).choose_spec.2
  have hcycA : ∀ c, aOf c ∈ cycles A n := fun c =>
    hbd_zero c.1 (bOf c) (aOf c) c.2 (hbOf c) (haOf c)
  let δRaw : cycles C (n + 1) →ₗ[R] homology A n :=
    { toFun := fun c => mkH A n (aOf c) (hcycA c)
      map_add' := fun c₁ c₂ => by
        change Submodule.Quotient.mk (p := boundaries A n) ⟨aOf (c₁ + c₂), _⟩ =
          Submodule.Quotient.mk (p := boundaries A n) ⟨aOf c₁ + aOf c₂, _⟩
        rw [Submodule.Quotient.eq]
        change aOf (c₁ + c₂) - (aOf c₁ + aOf c₂) ∈ LinearMap.range (A.d n)
        exact hwell (c₁.1 + c₂.1) (c₁.1 + c₂.1) (bOf (c₁ + c₂)) (bOf c₁ + bOf c₂)
          (aOf (c₁ + c₂)) (aOf c₁ + aOf c₂) (c₁ + c₂).2 (c₁ + c₂).2
          (hbOf (c₁ + c₂)) (by simp [hbOf]) (haOf (c₁ + c₂)) (by simp [haOf])
          ⟨0, by simp⟩
      map_smul' := fun r c => by
        change Submodule.Quotient.mk (p := boundaries A n) ⟨aOf (r • c), _⟩ =
          Submodule.Quotient.mk (p := boundaries A n) ⟨r • aOf c, _⟩
        rw [Submodule.Quotient.eq]
        change aOf (r • c) - r • aOf c ∈ LinearMap.range (A.d n)
        exact hwell (r • c.1) (r • c.1) (bOf (r • c)) (r • bOf c)
          (aOf (r • c)) (r • aOf c) (r • c).2 (r • c).2
          (hbOf (r • c)) (by simp [hbOf]) (haOf (r • c)) (by simp [haOf])
          ⟨0, by simp⟩ }
  have hvanish : boundaries C (n + 1) ≤ LinearMap.ker δRaw := by
    intro c hc
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (p := boundaries A n) ⟨aOf c, _⟩ = (0 : homology A n)
    rw [Submodule.Quotient.mk_eq_zero]
    change aOf c ∈ LinearMap.range (A.d n)
    have hdiff := hwell c.1 0 (bOf c) 0 (aOf c) 0 c.2 (by simp [cycles])
      (hbOf c) (map_zero _) (haOf c) (by simp) (by
        rcases hc with ⟨y, hy⟩
        exact ⟨y, by simpa [sub_zero] using hy⟩)
    simpa using hdiff
  refine ⟨Submodule.liftQ (boundaries C (n + 1)) δRaw hvanish, ?_⟩
  intro c hc b hb a ha ha_cyc
  change Submodule.Quotient.mk (p := boundaries A n) ⟨aOf ⟨c, hc⟩, _⟩ =
    Submodule.Quotient.mk (p := boundaries A n) ⟨a, ha_cyc⟩
  rw [Submodule.Quotient.eq]
  change aOf ⟨c, hc⟩ - a ∈ LinearMap.range (A.d n)
  exact hwell c c (bOf ⟨c, hc⟩) b (aOf ⟨c, hc⟩) a hc hc
    (hbOf ⟨c, hc⟩) hb (haOf ⟨c, hc⟩) ha ⟨0, by simp⟩

/-! ### Part 2: Universal anticommutativity of the Tor connecting-map square -/

private lemma tor_anticomm {R : Type u} [CommRing R]
    {S T : ShortComplex (ModuleCat.{u} R)}
    (P : SESProjRes S) (Q : SESProjRes T) (n : ℕ)
    (δS : homology (tot P.res3.complex Q.res3.complex) (n + 2) →ₗ[R]
          homology (tot P.res1.complex Q.res3.complex) (n + 1))
    (δT : homology (tot P.res1.complex Q.res3.complex) (n + 1) →ₗ[R]
          homology (tot P.res1.complex Q.res1.complex) n)
    (δT' : homology (tot P.res3.complex Q.res3.complex) (n + 2) →ₗ[R]
           homology (tot P.res3.complex Q.res1.complex) (n + 1))
    (δS' : homology (tot P.res3.complex Q.res1.complex) (n + 1) →ₗ[R]
           homology (tot P.res1.complex Q.res1.complex) n)
    (hδS : IsConnecting (totMap P.ι (ChainMap.id Q.res3.complex))
      (totMap P.π (ChainMap.id Q.res3.complex)) (n + 1) δS)
    (hδT : IsConnecting (totMap (ChainMap.id P.res1.complex) Q.ι)
      (totMap (ChainMap.id P.res1.complex) Q.π) n δT)
    (hδT' : IsConnecting (totMap (ChainMap.id P.res3.complex) Q.ι)
      (totMap (ChainMap.id P.res3.complex) Q.π) (n + 1) δT')
    (hδS' : IsConnecting (totMap P.ι (ChainMap.id Q.res1.complex))
      (totMap P.π (ChainMap.id Q.res1.complex)) n δS')
    (x : homology (tot P.res3.complex Q.res3.complex) (n + 2)) :
    δT (δS x) = - δS' (δT' x) := by
  have hS3 := totMap_left_shortExact P Q.res3.complex
  have hT1 := totMap_right_shortExact P.res1.complex Q
  have hT3 := totMap_right_shortExact P.res3.complex Q
  have hS1 := totMap_left_shortExact P Q.res1.complex
  have hT2 := totMap_right_shortExact P.res2.complex Q
  have hS2 := totMap_left_shortExact P Q.res2.complex
  let ιP2 := totMap P.ι (ChainMap.id Q.res2.complex)
  let πP2 := totMap P.π (ChainMap.id Q.res2.complex)
  let ιQ2 := totMap (ChainMap.id P.res2.complex) Q.ι
  let πQ2 := totMap (ChainMap.id P.res2.complex) Q.π
  let ιP3 := totMap P.ι (ChainMap.id Q.res3.complex)
  let πP3 := totMap P.π (ChainMap.id Q.res3.complex)
  let ιQ1 := totMap (ChainMap.id P.res1.complex) Q.ι
  let πQ1 := totMap (ChainMap.id P.res1.complex) Q.π
  let ιQ3 := totMap (ChainMap.id P.res3.complex) Q.ι
  let πQ3 := totMap (ChainMap.id P.res3.complex) Q.π
  let ιP1 := totMap P.ι (ChainMap.id Q.res1.complex)
  let πP1 := totMap P.π (ChainMap.id Q.res1.complex)
  have hsq_πQ_ιP : ∀ k (t : (tot P.res1.complex Q.res2.complex).obj k),
      πQ2.f k (ιP2.f k t) = ιP3.f k (πQ1.f k t) := by
    intro k t; funext p
    change TensorProduct.map LinearMap.id (Q.π.f (k - p.val))
        (TensorProduct.map (P.ι.f p.val) LinearMap.id (t p)) =
      TensorProduct.map (P.ι.f p.val) LinearMap.id
        (TensorProduct.map LinearMap.id (Q.π.f (k - p.val)) (t p))
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id, LinearMap.id_comp,
      LinearMap.comp_id]
  have hsq_πQ_πP : ∀ k (t : (tot P.res2.complex Q.res2.complex).obj k),
      πP3.f k (πQ2.f k t) = πQ3.f k (πP2.f k t) := by
    intro k t; funext p
    change TensorProduct.map (P.π.f p.val) LinearMap.id
        (TensorProduct.map LinearMap.id (Q.π.f (k - p.val)) (t p)) =
      TensorProduct.map LinearMap.id (Q.π.f (k - p.val))
        (TensorProduct.map (P.π.f p.val) LinearMap.id (t p))
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id, LinearMap.id_comp,
      LinearMap.comp_id]
  have hsq_πP_ιQ : ∀ k (t : (tot P.res2.complex Q.res1.complex).obj k),
      πP2.f k (ιQ2.f k t) = ιQ3.f k (πP1.f k t) := by
    intro k t; funext p
    change TensorProduct.map (P.π.f p.val) LinearMap.id
        (TensorProduct.map LinearMap.id (Q.ι.f (k - p.val)) (t p)) =
      TensorProduct.map LinearMap.id (Q.ι.f (k - p.val))
        (TensorProduct.map (P.π.f p.val) LinearMap.id (t p))
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id, LinearMap.id_comp,
      LinearMap.comp_id]
  have hsq_ιP_ιQ : ∀ k (t : (tot P.res1.complex Q.res1.complex).obj k),
      ιP2.f k (ιQ1.f k t) = ιQ2.f k (ιP1.f k t) := by
    intro k t; funext p
    change TensorProduct.map (P.ι.f p.val) LinearMap.id
        (TensorProduct.map LinearMap.id (Q.ι.f (k - p.val)) (t p)) =
      TensorProduct.map LinearMap.id (Q.ι.f (k - p.val))
        (TensorProduct.map (P.ι.f p.val) LinearMap.id (t p))
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id, LinearMap.id_comp,
      LinearMap.comp_id]
  induction x using Submodule.Quotient.induction_on with
  | H zc =>
    rcases zc with ⟨z, hz⟩
    change δT (δS (mkH _ (n + 2) z hz)) = - δS' (δT' (mkH _ (n + 2) z hz))
    obtain ⟨a, ha⟩ := hS3.2.1 (n + 2) z
    have hda_ker : πP3.f (n + 1) ((tot P.res2.complex Q.res3.complex).d (n + 1) a) = 0 := by
      rw [← comm_apply πP3 (n + 1) a, ha]
      exact hz
    obtain ⟨b, hb⟩ := (hS3.2.2 (n + 1) _).mp hda_ker
    have hb_cyc : b ∈ cycles (tot P.res1.complex Q.res3.complex) (n + 1) :=
      dOut_zero_of_ι ιP3 hS3.1 (n + 1) b (by
        change (tot P.res2.complex Q.res3.complex).d n (ιP3.f (n + 1) b) = 0
        rw [hb]
        exact LinearMap.congr_fun ((tot P.res2.complex Q.res3.complex).d_comp_d n) a)
    obtain ⟨w, hw⟩ := hT2.2.1 (n + 2) a
    obtain ⟨c, hc⟩ := hT1.2.1 (n + 1) b
    have hdc_ker : πQ1.f n ((tot P.res1.complex Q.res2.complex).d n c) = 0 := by
      rw [← comm_apply πQ1 n c, hc]
      exact hb_cyc
    obtain ⟨y₁, hy₁⟩ := (hT1.2.2 n _).mp hdc_ker
    have hy₁_cyc : y₁ ∈ cycles (tot P.res1.complex Q.res1.complex) n :=
      dOut_zero_of_ι ιQ1 hT1.1 n y₁ (by
        cases n with
        | zero => trivial
        | succ m =>
          change (tot P.res1.complex Q.res2.complex).d m (ιQ1.f (m + 1) y₁) = 0
          rw [hy₁]
          exact LinearMap.congr_fun ((tot P.res1.complex Q.res2.complex).d_comp_d m) c)
    have hdiff_ker : πQ2.f (n + 1) ((tot P.res2.complex Q.res2.complex).d (n + 1) w - ιP2.f (n + 1) c) = 0 := by
      rw [map_sub, ← comm_apply πQ2 (n + 1) w, hw, hsq_πQ_ιP, hc, hb, sub_self]
    obtain ⟨u, hu⟩ := (hT2.2.2 (n + 1) _).mp hdiff_ker
    have hdw : (tot P.res2.complex Q.res2.complex).d (n + 1) w = ιP2.f (n + 1) c + ιQ2.f (n + 1) u := by
      rw [hu, add_sub_cancel]
    let a' := πP2.f (n + 2) w
    let u' := πP1.f (n + 1) u
    have ha'_lift : πQ3.f (n + 2) a' = z := by
      dsimp only [a']
      rw [← hsq_πQ_πP, hw, ha]
    have hda' : ιQ3.f (n + 1) u' = (tot P.res3.complex Q.res2.complex).d (n + 1) a' := by
      dsimp only [a', u']
      rw [comm_apply πP2 (n + 1) w, hdw, map_add,
        (hS2.2.2 (n + 1)).apply_apply_eq_zero c, zero_add, hsq_πP_ιQ]
    have hu'_cyc : u' ∈ cycles (tot P.res3.complex Q.res1.complex) (n + 1) :=
      dOut_zero_of_ι ιQ3 hT3.1 (n + 1) u' (by
        change (tot P.res3.complex Q.res2.complex).d n (ιQ3.f (n + 1) u') = 0
        rw [hda']
        exact LinearMap.congr_fun ((tot P.res3.complex Q.res2.complex).d_comp_d n) a')
    have hdu_ker : πP1.f n ((tot P.res2.complex Q.res1.complex).d n u) = 0 := by
      rw [← comm_apply πP1 n u]
      exact hu'_cyc
    obtain ⟨y₂, hy₂⟩ := (hS1.2.2 n _).mp hdu_ker
    have hy₂_cyc : y₂ ∈ cycles (tot P.res1.complex Q.res1.complex) n :=
      dOut_zero_of_ι ιP1 hS1.1 n y₂ (by
        cases n with
        | zero => trivial
        | succ m =>
          change (tot P.res2.complex Q.res1.complex).d m (ιP1.f (m + 1) y₂) = 0
          rw [hy₂]
          exact LinearMap.congr_fun ((tot P.res2.complex Q.res1.complex).d_comp_d m) u)
    have hsum0 : ιP2.f n (ιQ1.f n (y₁ + y₂)) = 0 := by
      rw [map_add, map_add, hsq_ιP_ιQ n y₂, hy₁, hy₂,
        ← comm_apply ιP2 n c,
        ← comm_apply ιQ2 n u,
        ← map_add, ← hdw]
      exact LinearMap.congr_fun ((tot P.res2.complex Q.res2.complex).d_comp_d n) w
    have hy_eq : y₁ = -y₂ := by
      have : y₁ + y₂ = 0 := hT1.1 n (hS2.1 n (by rwa [map_zero, map_zero]))
      exact eq_neg_of_add_eq_zero_left this
    rw [hδS z hz a ha b hb hb_cyc,
      hδT b hb_cyc c hc y₁ hy₁ hy₁_cyc,
      hδT' z hz a' ha'_lift u' hda' hu'_cyc,
      hδS' u' hu'_cyc u rfl y₂ hy₂ hy₂_cyc]
    change Submodule.Quotient.mk (p := boundaries (tot P.res1.complex Q.res1.complex) n) ⟨y₁, hy₁_cyc⟩ =
      -Submodule.Quotient.mk (p := boundaries (tot P.res1.complex Q.res1.complex) n) ⟨y₂, hy₂_cyc⟩
    change Submodule.Quotient.mk (p := boundaries (tot P.res1.complex Q.res1.complex) n) ⟨y₁, hy₁_cyc⟩ =
      Submodule.Quotient.mk (p := boundaries (tot P.res1.complex Q.res1.complex) n) ⟨-y₂, _⟩
    congr 1
    exact Subtype.ext hy_eq

/-! ### Part 3: Compatibility with single-variable connecting maps -/

private lemma aug_compat {R : Type u} [CommRing R]
    {S T : ShortComplex (ModuleCat.{u} R)}
    (P : SESProjRes S) (Q : SESProjRes T) (n : ℕ)
    (δT_tot : homology (tot P.res1.complex Q.res3.complex) (n + 1) →ₗ[R]
              homology (tot P.res1.complex Q.res1.complex) n)
    (δT_one : homology (tensorRight P.res1.complex T.X₃) (n + 1) →ₗ[R]
              homology (tensorRight P.res1.complex T.X₁) n)
    (δS_tot : homology (tot P.res3.complex Q.res1.complex) (n + 1) →ₗ[R]
              homology (tot P.res1.complex Q.res1.complex) n)
    (δS_one : homology (tensorLeft S.X₃ Q.res1.complex) (n + 1) →ₗ[R]
              homology (tensorLeft S.X₁ Q.res1.complex) n)
    (hδT_tot : IsConnecting (totMap (ChainMap.id P.res1.complex) Q.ι)
      (totMap (ChainMap.id P.res1.complex) Q.π) n δT_tot)
    (hδT_one : IsConnecting (tensorRightMap P.res1.complex T.f.hom)
      (tensorRightMap P.res1.complex T.g.hom) n δT_one)
    (hδS_tot : IsConnecting (totMap P.ι (ChainMap.id Q.res1.complex))
      (totMap P.π (ChainMap.id Q.res1.complex)) n δS_tot)
    (hδS_one : IsConnecting (tensorLeftMap S.f.hom Q.res1.complex)
      (tensorLeftMap S.g.hom Q.res1.complex) n δS_one) :
    (∀ x, mapH (augRightMap P.res1.complex Q.res1) n (δT_tot x) =
          δT_one (mapH (augRightMap P.res1.complex Q.res3) (n + 1) x)) ∧
    (∀ y, mapH (augLeftMap P.res1 Q.res1.complex) n (δS_tot y) =
          δS_one (mapH (augLeftMap P.res3 Q.res1.complex) (n + 1) y)) := by
  constructor
  · intro x
    have hT := totMap_right_shortExact P.res1.complex Q
    induction x using Submodule.Quotient.induction_on with
    | H zc =>
      rcases zc with ⟨c, hc⟩
      obtain ⟨b, hb⟩ := hT.2.1 (n + 1) c
      have hdb_ker : (totMap (ChainMap.id P.res1.complex) Q.π).f n
          ((tot P.res1.complex Q.res2.complex).d n b) = 0 := by
        rw [← comm_apply (totMap (ChainMap.id P.res1.complex) Q.π) n b, hb]
        exact hc
      obtain ⟨a, ha⟩ := (hT.2.2 n _).mp hdb_ker
      have ha_cyc : a ∈ cycles (tot P.res1.complex Q.res1.complex) n :=
        dOut_zero_of_ι (totMap (ChainMap.id P.res1.complex) Q.ι) hT.1 n a (by
          cases n with
          | zero => trivial
          | succ m =>
            change (tot P.res1.complex Q.res2.complex).d m
              ((totMap (ChainMap.id P.res1.complex) Q.ι).f (m + 1) a) = 0
            rw [ha]
            exact LinearMap.congr_fun ((tot P.res1.complex Q.res2.complex).d_comp_d m) b)
      have hcomm_π : (tensorRightMap P.res1.complex T.g.hom).f (n + 1)
          ((augRightMap P.res1.complex Q.res2).f (n + 1) b) =
          (augRightMap P.res1.complex Q.res3).f (n + 1) c := by
        rw [← hb]
        have hgen : ∀ (k : ℕ) (hk : k = 0)
            (z : TensorProduct R (P.res1.complex.obj (n + 1)) (Q.res2.complex.obj k)),
            LinearMap.lTensor (P.res1.complex.obj (n + 1)) T.g.hom
              (TensorProduct.map LinearMap.id (Q.res2.aug.comp (objCast Q.res2.complex hk)) z) =
            TensorProduct.map LinearMap.id (Q.res3.aug.comp (objCast Q.res3.complex hk))
              (TensorProduct.map LinearMap.id (Q.π.f k) z) := by
          intro k hk z; subst hk
          have hc' : (LinearMap.lTensor (P.res1.complex.obj (n + 1)) T.g.hom).comp
              (TensorProduct.map LinearMap.id (Q.res2.aug.comp (objCast Q.res2.complex rfl))) =
            (TensorProduct.map LinearMap.id (Q.res3.aug.comp (objCast Q.res3.complex rfl))).comp
              (TensorProduct.map LinearMap.id (Q.π.f 0)) := by
            apply TensorProduct.ext'; intro u v
            exact congrArg (TensorProduct.tmul R u) (Q.aug_π v).symm
          exact LinearMap.congr_fun hc' z
        exact hgen (n + 1 - (n + 1)) (Nat.sub_self (n + 1)) (b ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
      have hcomm_ι : (tensorRightMap P.res1.complex T.f.hom).f n
          ((augRightMap P.res1.complex Q.res1).f n a) =
          (tensorRight P.res1.complex T.X₂).d n
            ((augRightMap P.res1.complex Q.res2).f (n + 1) b) := by
        rw [comm_apply (augRightMap P.res1.complex Q.res2) n b, ← ha]
        have hgen : ∀ (k : ℕ) (hk : k = 0)
            (z : TensorProduct R (P.res1.complex.obj n) (Q.res1.complex.obj k)),
            LinearMap.lTensor (P.res1.complex.obj n) T.f.hom
              (TensorProduct.map LinearMap.id (Q.res1.aug.comp (objCast Q.res1.complex hk)) z) =
            TensorProduct.map LinearMap.id (Q.res2.aug.comp (objCast Q.res2.complex hk))
              (TensorProduct.map LinearMap.id (Q.ι.f k) z) := by
          intro k hk z; subst hk
          have hc' : (LinearMap.lTensor (P.res1.complex.obj n) T.f.hom).comp
              (TensorProduct.map LinearMap.id (Q.res1.aug.comp (objCast Q.res1.complex rfl))) =
            (TensorProduct.map LinearMap.id (Q.res2.aug.comp (objCast Q.res2.complex rfl))).comp
              (TensorProduct.map LinearMap.id (Q.ι.f 0)) := by
            apply TensorProduct.ext'; intro u v
            exact congrArg (TensorProduct.tmul R u) (Q.aug_ι v).symm
          exact LinearMap.congr_fun hc' z
        exact hgen (n - n) (Nat.sub_self n) (a ⟨n, Nat.lt_succ_self n⟩)
      change mapH (augRightMap P.res1.complex Q.res1) n (δT_tot (mkH _ (n + 1) c hc)) =
        δT_one (mapH (augRightMap P.res1.complex Q.res3) (n + 1) (mkH _ (n + 1) c hc))
      rw [hδT_tot c hc b hb a ha ha_cyc]
      have hc' : (augRightMap P.res1.complex Q.res3).f (n + 1) c ∈
          cycles (tensorRight P.res1.complex T.X₃) (n + 1) := by
        change (tensorRight P.res1.complex T.X₃).d n _ = 0
        rw [comm_apply (augRightMap P.res1.complex Q.res3) n c,
          show (tot P.res1.complex Q.res3.complex).d n c = 0 from hc, map_zero]
      have ha' : (augRightMap P.res1.complex Q.res1).f n a ∈
          cycles (tensorRight P.res1.complex T.X₁) n := by
        cases n with
        | zero => trivial
        | succ m =>
          change (tensorRight P.res1.complex T.X₁).d m _ = 0
          rw [comm_apply (augRightMap P.res1.complex Q.res1) m a,
            show (tot P.res1.complex Q.res1.complex).d m a = 0 from ha_cyc, map_zero]
      exact (hδT_one _ hc' _ hcomm_π _ hcomm_ι ha').symm
  · intro y
    have hS := totMap_left_shortExact P Q.res1.complex
    induction y using Submodule.Quotient.induction_on with
    | H zc =>
      rcases zc with ⟨c, hc⟩
      obtain ⟨b, hb⟩ := hS.2.1 (n + 1) c
      have hdb_ker : (totMap P.π (ChainMap.id Q.res1.complex)).f n
          ((tot P.res2.complex Q.res1.complex).d n b) = 0 := by
        rw [← comm_apply (totMap P.π (ChainMap.id Q.res1.complex)) n b, hb]
        exact hc
      obtain ⟨a, ha⟩ := (hS.2.2 n _).mp hdb_ker
      have ha_cyc : a ∈ cycles (tot P.res1.complex Q.res1.complex) n :=
        dOut_zero_of_ι (totMap P.ι (ChainMap.id Q.res1.complex)) hS.1 n a (by
          cases n with
          | zero => trivial
          | succ m =>
            change (tot P.res2.complex Q.res1.complex).d m
              ((totMap P.ι (ChainMap.id Q.res1.complex)).f (m + 1) a) = 0
            rw [ha]
            exact LinearMap.congr_fun ((tot P.res2.complex Q.res1.complex).d_comp_d m) b)
      have hcomm_π : (tensorLeftMap S.g.hom Q.res1.complex).f (n + 1)
          ((augLeftMap P.res2 Q.res1.complex).f (n + 1) b) =
          (augLeftMap P.res3 Q.res1.complex).f (n + 1) c := by
        rw [← hb]
        have haug : S.g.hom.comp P.res2.aug = P.res3.aug.comp (P.π.f 0) := by
          apply LinearMap.ext; intro z; exact (P.aug_π z).symm
        change ((LinearMap.rTensor (Q.res1.complex.obj (n + 1)) S.g.hom).comp
            (LinearMap.rTensor (Q.res1.complex.obj (n + 1)) P.res2.aug)) (b ⟨0, _⟩) =
          ((LinearMap.rTensor (Q.res1.complex.obj (n + 1)) P.res3.aug).comp
            (LinearMap.rTensor (Q.res1.complex.obj (n + 1)) (P.π.f 0))) (b ⟨0, _⟩)
        rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, haug]
      have hcomm_ι : (tensorLeftMap S.f.hom Q.res1.complex).f n
          ((augLeftMap P.res1 Q.res1.complex).f n a) =
          (tensorLeft S.X₂ Q.res1.complex).d n
            ((augLeftMap P.res2 Q.res1.complex).f (n + 1) b) := by
        rw [comm_apply (augLeftMap P.res2 Q.res1.complex) n b, ← ha]
        have haug : S.f.hom.comp P.res1.aug = P.res2.aug.comp (P.ι.f 0) := by
          apply LinearMap.ext; intro z; exact (P.aug_ι z).symm
        change ((LinearMap.rTensor (Q.res1.complex.obj n) S.f.hom).comp
            (LinearMap.rTensor (Q.res1.complex.obj n) P.res1.aug)) (a ⟨0, _⟩) =
          ((LinearMap.rTensor (Q.res1.complex.obj n) P.res2.aug).comp
            (LinearMap.rTensor (Q.res1.complex.obj n) (P.ι.f 0))) (a ⟨0, _⟩)
        rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, haug]
      change mapH (augLeftMap P.res1 Q.res1.complex) n (δS_tot (mkH _ (n + 1) c hc)) =
        δS_one (mapH (augLeftMap P.res3 Q.res1.complex) (n + 1) (mkH _ (n + 1) c hc))
      rw [hδS_tot c hc b hb a ha ha_cyc]
      have hc' : (augLeftMap P.res3 Q.res1.complex).f (n + 1) c ∈
          cycles (tensorLeft S.X₃ Q.res1.complex) (n + 1) := by
        change (tensorLeft S.X₃ Q.res1.complex).d n _ = 0
        rw [comm_apply (augLeftMap P.res3 Q.res1.complex) n c,
          show (tot P.res3.complex Q.res1.complex).d n c = 0 from hc, map_zero]
      have ha' : (augLeftMap P.res1 Q.res1.complex).f n a ∈
          cycles (tensorLeft S.X₁ Q.res1.complex) n := by
        cases n with
        | zero => trivial
        | succ m =>
          change (tensorLeft S.X₁ Q.res1.complex).d m _ = 0
          rw [comm_apply (augLeftMap P.res1 Q.res1.complex) m a,
            show (tot P.res1.complex Q.res1.complex).d m a = 0 from ha_cyc, map_zero]
      exact (hδS_one _ hc' _ hcomm_π _ hcomm_ι ha').symm

/-! ### Part 4: Non-commutativity witness over `R = ZMod 9` -/

private lemma zmod9_mod3_eq_mul3 (a : ZMod 9) :
    (a.val : ZMod 3) = 0 ↔ ∃ y : ZMod 3, (3 * y.val : ZMod 9) = a := by
  constructor
  · intro h
    fin_cases a
    · exact ⟨0, by simp [ZMod.val_zero]; rfl⟩
    · exfalso; exact (by decide : ((1 : ZMod 9).val : ZMod 3) ≠ 0) h
    · exfalso; exact (by decide : ((2 : ZMod 9).val : ZMod 3) ≠ 0) h
    · exact ⟨1, by rw [show (1 : ZMod 3).val = 1 from rfl]; simp; rfl⟩
    · exfalso; exact (by decide : ((4 : ZMod 9).val : ZMod 3) ≠ 0) h
    · exfalso; exact (by decide : ((5 : ZMod 9).val : ZMod 3) ≠ 0) h
    · exact ⟨2, by rw [show (2 : ZMod 3).val = 2 from rfl]; change (3 : ZMod 9) * (2 : ℕ) = 6; push_cast; ring⟩
    · exfalso; exact (by decide : ((7 : ZMod 9).val : ZMod 3) ≠ 0) h
    · exfalso; exact (by decide : ((8 : ZMod 9).val : ZMod 3) ≠ 0) h
  · rintro ⟨y, rfl⟩
    fin_cases y <;> decide

private lemma zmod9_mod3_eq_mul9 (a : ZMod 9) :
    (a.val : ZMod 3) = 0 ↔ ∃ b : ZMod 9, (3 : ZMod 9) * b = a := by
  constructor
  · intro h
    fin_cases a
    · exact ⟨0, by change (3 : ZMod 9) * 0 = 0; ring⟩
    · exfalso; exact (by decide : ((1 : ZMod 9).val : ZMod 3) ≠ 0) h
    · exfalso; exact (by decide : ((2 : ZMod 9).val : ZMod 3) ≠ 0) h
    · exact ⟨1, by change (3 : ZMod 9) * 1 = 3; ring⟩
    · exfalso; exact (by decide : ((4 : ZMod 9).val : ZMod 3) ≠ 0) h
    · exfalso; exact (by decide : ((5 : ZMod 9).val : ZMod 3) ≠ 0) h
    · exact ⟨2, by change (3 : ZMod 9) * 2 = 6; ring⟩
    · exfalso; exact (by decide : ((7 : ZMod 9).val : ZMod 3) ≠ 0) h
    · exfalso; exact (by decide : ((8 : ZMod 9).val : ZMod 3) ≠ 0) h
  · rintro ⟨b, rfl⟩
    fin_cases b <;> decide

private lemma zmod9_mul3_iff (a : ZMod 9) :
    (3 : ZMod 9) * a = 0 ↔ ∃ b : ZMod 9, (3 : ZMod 9) * b = a := by
  constructor
  · intro h
    fin_cases a
    · exact ⟨0, by change (3 : ZMod 9) * 0 = 0; ring⟩
    · exfalso; exact (by decide : (3 : ZMod 9) * 1 ≠ 0) h
    · exfalso; exact (by decide : (3 : ZMod 9) * 2 ≠ 0) h
    · exact ⟨1, by change (3 : ZMod 9) * 1 = 3; ring⟩
    · exfalso; exact (by decide : (3 : ZMod 9) * 4 ≠ 0) h
    · exfalso; exact (by decide : (3 : ZMod 9) * 5 ≠ 0) h
    · exact ⟨2, by change (3 : ZMod 9) * 2 = 6; ring⟩
    · exfalso; exact (by decide : (3 : ZMod 9) * 7 ≠ 0) h
    · exfalso; exact (by decide : (3 : ZMod 9) * 8 ≠ 0) h
  · rintro ⟨b, rfl⟩
    fin_cases b <;> decide

private lemma zmod9_shortExact : zmod9SES.ShortExact := by
  refine
    { exact := (ShortComplex.moduleCat_exact_iff zmod9SES).mpr fun x hx =>
        (zmod9_mod3_eq_mul3 x).mp hx
      mono_f := (ModuleCat.mono_iff_injective zmod9SES.f).mpr (fun (a b : ZMod 3) hab => by
        change (3 * a.val : ZMod 9) = (3 * b.val : ZMod 9) at hab
        have h1 : (3 * a.val : ZMod 9).val = (3 * b.val : ZMod 9).val := congrArg ZMod.val hab
        have ha := a.val_lt
        have hb := b.val_lt
        have h2 : (3 * a.val : ZMod 9).val = 3 * a.val := by
          rw [show (3 * a.val : ZMod 9) = ((3 * a.val : ℕ) : ZMod 9) by push_cast; rfl,
            ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have h3 : (3 * b.val : ZMod 9).val = 3 * b.val := by
          rw [show (3 * b.val : ZMod 9) = ((3 * b.val : ℕ) : ZMod 9) by push_cast; rfl,
            ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rw [h2, h3] at h1
        exact ZMod.val_injective 3 (by omega))
      epi_g := (ModuleCat.epi_iff_surjective zmod9SES.g).mpr (fun (b : ZMod 3) => by
        fin_cases b
        · exact ⟨(0 : ZMod 9), rfl⟩
        · exact ⟨(1 : ZMod 9), rfl⟩
        · exact ⟨(2 : ZMod 9), rfl⟩) }

private def mul3Map : ZMod 9 →ₗ[ZMod 9] ZMod 9 :=
  (3 : ZMod 9) • LinearMap.id

private def per3Complex : ChainComplexR (ZMod 9) where
  obj _ := ModuleCat.of (ZMod 9) (ZMod 9)
  d _ := mul3Map
  d_comp_d _ := by
    apply LinearMap.ext; intro x
    change (3 : ZMod 9) * ((3 : ZMod 9) * x) = 0
    have h9 : (9 : ZMod 9) = 0 := by decide
    calc (3 : ZMod 9) * ((3 : ZMod 9) * x) = 9 * x := by ring
      _ = 0 := by rw [h9, zero_mul]

private def per3Res : ProjRes zmod9SES.X₁ :=
  letI := zmod9ActMod
  { complex := per3Complex
    proj := fun _ => by change Module.Projective (ZMod 9) (ZMod 9); infer_instance
    aug := zmod9SES.g.hom
    aug_surj := fun (b : ZMod 3) => by
      fin_cases b
      · exact ⟨(0 : ZMod 9), rfl⟩
      · exact ⟨(1 : ZMod 9), rfl⟩
      · exact ⟨(2 : ZMod 9), rfl⟩
    exact0 := fun x => zmod9_mod3_eq_mul9 x
    exact_succ := fun _ x => zmod9_mul3_iff x }

private def per3MidComplex : ChainComplexR (ZMod 9) where
  obj _ := ModuleCat.of (ZMod 9) (ZMod 9 × ZMod 9)
  d n :=
    { toFun := fun p => (3 * p.1 + (-1 : ZMod 9) ^ (n + 1) * p.2, 3 * p.2)
      map_add' := fun p q => Prod.ext
        (by change 3 * (p.1 + q.1) + (-1 : ZMod 9) ^ (n + 1) * (p.2 + q.2) =
              (3 * p.1 + (-1 : ZMod 9) ^ (n + 1) * p.2) + (3 * q.1 + (-1 : ZMod 9) ^ (n + 1) * q.2); ring)
        (by change 3 * (p.2 + q.2) = 3 * p.2 + 3 * q.2; ring)
      map_smul' := fun r p => Prod.ext
        (by change 3 * (r * p.1) + (-1 : ZMod 9) ^ (n + 1) * (r * p.2) =
              r * (3 * p.1 + (-1 : ZMod 9) ^ (n + 1) * p.2); ring)
        (by change 3 * (r * p.2) = r * (3 * p.2); ring) }
  d_comp_d n := by
    apply LinearMap.ext; intro p; apply Prod.ext
    · change 3 * (3 * p.1 + (-1 : ZMod 9) ^ (n + 2) * p.2) +
          (-1 : ZMod 9) ^ (n + 1) * (3 * p.2) = 0
      rw [pow_succ ((-1 : ZMod 9)) (n + 1)]
      have h9 : (9 : ZMod 9) = 0 := by decide
      calc 3 * (3 * p.1 + (-1 : ZMod 9) ^ (n + 1) * -1 * p.2) +
            (-1 : ZMod 9) ^ (n + 1) * (3 * p.2)
          = 9 * p.1 := by ring
        _ = 0 := by rw [h9, zero_mul]
    · change 3 * (3 * p.2) = 0
      have h9 : (9 : ZMod 9) = 0 := by decide
      calc 3 * (3 * p.2) = 9 * p.2 := by ring
        _ = 0 := by rw [h9, zero_mul]

private def per3MidRes : ProjRes zmod9SES.X₂ where
  complex := per3MidComplex
  proj := fun _ => by change Module.Projective (ZMod 9) (ZMod 9 × ZMod 9); infer_instance
  aug :=
    { toFun := fun p => 3 * p.1 + p.2
      map_add' := fun p q => by
        change 3 * (p.1 + q.1) + (p.2 + q.2) = (3 * p.1 + p.2) + (3 * q.1 + q.2); ring
      map_smul' := fun r p => by
        change 3 * (r * p.1) + r * p.2 = r * (3 * p.1 + p.2); ring }
  aug_surj := fun (y : ZMod 9) => ⟨(0, y), by change (3 : ZMod 9) * 0 + y = y; ring⟩
  exact0 := fun ⟨x, z⟩ => by
    change 3 * x + z = 0 ↔ ∃ p : ZMod 9 × ZMod 9, (3 * p.1 + (-1 : ZMod 9) ^ 1 * p.2, 3 * p.2) = (x, z)
    constructor
    · intro h
      refine ⟨(0, -x), Prod.ext (by dsimp only; ring) ?_⟩
      have hz : z = -(3 * x) := eq_neg_of_add_eq_zero_right h
      dsimp only; rw [hz]; ring
    · rintro ⟨⟨a, b⟩, hab⟩
      have hx : 3 * a + (-1 : ZMod 9) ^ 1 * b = x := congrArg Prod.fst hab
      have hz : 3 * b = z := congrArg Prod.snd hab
      rw [← hx, ← hz]
      have h9 : (9 : ZMod 9) = 0 := by decide
      calc 3 * (3 * a + (-1 : ZMod 9) ^ 1 * b) + 3 * b = 9 * a := by ring
        _ = 0 := by rw [h9, zero_mul]
  exact_succ := fun n ⟨x, z⟩ => by
    change (3 * x + (-1 : ZMod 9) ^ (n + 1) * z, 3 * z) = (0, 0) ↔
      ∃ p : ZMod 9 × ZMod 9, (3 * p.1 + (-1 : ZMod 9) ^ (n + 2) * p.2, 3 * p.2) = (x, z)
    have hpow2 : (-1 : ZMod 9) ^ (n + 1) * (-1 : ZMod 9) ^ (n + 1) = 1 := by
      rw [← mul_pow]; norm_num
    constructor
    · intro h
      have h1 : 3 * x + (-1 : ZMod 9) ^ (n + 1) * z = 0 := congrArg Prod.fst h
      refine ⟨(0, (-1 : ZMod 9) ^ (n + 2) * x), Prod.ext ?_ ?_⟩
      · dsimp only
        rw [mul_zero, zero_add, ← mul_assoc, ← mul_pow, show (-1 : ZMod 9) * (-1) = 1 by ring, one_pow, one_mul]
      · dsimp only
        have hz : (-1 : ZMod 9) ^ (n + 1) * z = -(3 * x) := eq_neg_of_add_eq_zero_right h1
        have hz' : z = (-1 : ZMod 9) ^ (n + 1) * (-(3 * x)) := by
          calc z = 1 * z := (one_mul z).symm
            _ = ((-1 : ZMod 9) ^ (n + 1) * (-1 : ZMod 9) ^ (n + 1)) * z := by rw [hpow2]
            _ = (-1 : ZMod 9) ^ (n + 1) * ((-1 : ZMod 9) ^ (n + 1) * z) := by ring
            _ = (-1 : ZMod 9) ^ (n + 1) * (-(3 * x)) := by rw [hz]
        rw [hz', pow_succ]
        ring
    · rintro ⟨⟨a, b⟩, hab⟩
      have hx : 3 * a + (-1 : ZMod 9) ^ (n + 2) * b = x := congrArg Prod.fst hab
      have hz : 3 * b = z := congrArg Prod.snd hab
      rw [← hx, ← hz]
      have h9 : (9 : ZMod 9) = 0 := by decide
      apply Prod.ext
      · dsimp only; rw [pow_succ, pow_succ]
        calc 3 * (3 * a + (-1 : ZMod 9) ^ n * -1 * -1 * b) +
              (-1 : ZMod 9) ^ n * -1 * (3 * b) = 9 * a := by ring
          _ = 0 := by rw [h9, zero_mul]
      · dsimp only
        calc 3 * (3 * b) = 9 * b := by ring
          _ = 0 := by rw [h9, zero_mul]

private def per3SES : SESProjRes zmod9SES :=
  letI := zmod9ActMod
  { res1 := per3Res
    res2 := per3MidRes
    res3 := per3Res
    ι :=
      { f := fun _ => LinearMap.inl (ZMod 9) (ZMod 9) (ZMod 9)
        comm := fun n => by
          apply LinearMap.ext; intro (x : ZMod 9)
          apply Prod.ext
          · change (3 : ZMod 9) * x + (-1 : ZMod 9) ^ (n + 1) * 0 = (3 : ZMod 9) * x; ring
          · change (3 : ZMod 9) * (0 : ZMod 9) = 0; ring }
    π :=
      { f := fun _ => LinearMap.snd (ZMod 9) (ZMod 9) (ZMod 9)
        comm := fun _ => by apply LinearMap.ext; intro p; rfl }
    shortExact :=
      ⟨fun _ _ _ h => congrArg Prod.fst h,
       fun _ z => ⟨(0, z), rfl⟩,
       fun _ ⟨x, z⟩ => ⟨fun hz => ⟨x, Prod.ext rfl hz.symm⟩, fun ⟨_, hx⟩ => (congrArg Prod.snd hx).symm⟩⟩
    aug_ι := fun x =>
      (by intro a; fin_cases a <;> decide :
        ∀ a : ZMod 9, (3 * a + 0 : ZMod 9) = (3 * (a.val : ZMod 3).val : ZMod 9)) x
    aug_π := fun ⟨x, z⟩ => by
      change ((z.val : ZMod 3)) = ((3 * x + z).val : ZMod 3)
      have h : ∀ (x z : ZMod 9), (z.val : ZMod 3) = ((3 * x + z).val : ZMod 3) := by
        intro a b; fin_cases a <;> fin_cases b <;> decide
      exact h x z }

private lemma objCast_per3 {a b : ℕ} (h : a = b) :
    objCast per3Complex h = LinearMap.id := by
  subst h; rfl

private lemma objCast_per3Mid {a b : ℕ} (h : a = b) :
    objCast per3MidComplex h = LinearMap.id := by
  subst h; rfl

private lemma tp_neg_smul {M N : Type} [AddCommGroup M] [Module (ZMod 9) M]
    [AddCommGroup N] [Module (ZMod 9) N] (r : ZMod 9) (x : TensorProduct (ZMod 9) M N) :
    (-r) • x = -(r • x) :=
  eq_neg_of_add_eq_zero_left (by rw [← add_smul, neg_add_cancel, zero_smul])

private lemma zmod9_witness :
    zmod9SES.ShortExact ∧
    ∃ (P : SESProjRes zmod9SES)
      (δS : homology (tot P.res3.complex P.res3.complex) 2 →ₗ[ZMod 9]
            homology (tot P.res1.complex P.res3.complex) 1)
      (δT : homology (tot P.res1.complex P.res3.complex) 1 →ₗ[ZMod 9]
            homology (tot P.res1.complex P.res1.complex) 0)
      (δT' : homology (tot P.res3.complex P.res3.complex) 2 →ₗ[ZMod 9]
             homology (tot P.res3.complex P.res1.complex) 1)
      (δS' : homology (tot P.res3.complex P.res1.complex) 1 →ₗ[ZMod 9]
             homology (tot P.res1.complex P.res1.complex) 0)
      (x : homology (tot P.res3.complex P.res3.complex) 2),
      IsConnecting (totMap P.ι (ChainMap.id P.res3.complex))
        (totMap P.π (ChainMap.id P.res3.complex)) 1 δS ∧
      IsConnecting (totMap (ChainMap.id P.res1.complex) P.ι)
        (totMap (ChainMap.id P.res1.complex) P.π) 0 δT ∧
      IsConnecting (totMap (ChainMap.id P.res3.complex) P.ι)
        (totMap (ChainMap.id P.res3.complex) P.π) 1 δT' ∧
      IsConnecting (totMap P.ι (ChainMap.id P.res1.complex))
        (totMap P.π (ChainMap.id P.res1.complex)) 0 δS' ∧
      δT (δS x) ≠ δS' (δT' x) := by
  refine ⟨zmod9_shortExact, ?_⟩
  obtain ⟨δS, hδS⟩ := connecting_exists _ _ (totMap_left_shortExact per3SES per3Complex) 1
  obtain ⟨δT, hδT⟩ := connecting_exists _ _ (totMap_right_shortExact per3Complex per3SES) 0
  obtain ⟨δT', hδT'⟩ := connecting_exists _ _ (totMap_right_shortExact per3Complex per3SES) 1
  obtain ⟨δS', hδS'⟩ := connecting_exists _ _ (totMap_left_shortExact per3SES per3Complex) 0
  let tm (u v : ZMod 9) : TensorProduct (ZMod 9) (ZMod 9) (ZMod 9) := TensorProduct.tmul (ZMod 9) u v
  let tmL (u : ZMod 9 × ZMod 9) (v : ZMod 9) : TensorProduct (ZMod 9) (ZMod 9 × ZMod 9) (ZMod 9) :=
    TensorProduct.tmul (ZMod 9) u v
  let tmR (u : ZMod 9) (v : ZMod 9 × ZMod 9) : TensorProduct (ZMod 9) (ZMod 9) (ZMod 9 × ZMod 9) :=
    TensorProduct.tmul (ZMod 9) u v
  let z : totObj per3Complex per3Complex 2 := fun p =>
    match p.val with
    | 0 => tm 1 (-1)
    | _ => tm 1 1
  have hz : z ∈ cycles (tot per3Complex per3Complex) 2 := by
    change totDiff per3Complex per3Complex 1 z = 0
    funext ⟨p, hp⟩
    interval_cases p
    · change totDiffH per3Complex per3Complex 1 ⟨0, hp⟩ z +
        totDiffV per3Complex per3Complex 1 ⟨0, hp⟩ z = 0
      dsimp only [totDiffH, totDiffV]; rw [objCast_per3]
      change tm 3 1 + (1 : ZMod 9) • tm 1 (-3) = 0
      rw [one_smul]
      have h1 : tm 3 1 = (3 : ZMod 9) • tm 1 1 := by
        dsimp [tm]; rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have h2 : tm 1 (-3) = (-3 : ZMod 9) • tm 1 1 := by
        dsimp [tm]; rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one]
      rw [h1, h2, ← add_smul]; simp
    · change totDiffH per3Complex per3Complex 1 ⟨1, hp⟩ z +
        totDiffV per3Complex per3Complex 1 ⟨1, hp⟩ z = 0
      dsimp only [totDiffH, totDiffV]; rw [objCast_per3]
      change tm 3 1 + (-1 : ZMod 9) • tm 1 3 = 0
      rw [show (-1 : ZMod 9) • tm 1 3 = -tm 1 3 by rw [tp_neg_smul, one_smul]]
      have h1 : tm 3 1 = (3 : ZMod 9) • tm 1 1 := by
        dsimp [tm]; rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have h2 : tm 1 3 = (3 : ZMod 9) • tm 1 1 := by
        dsimp [tm]; rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one]
      rw [h1, h2, add_neg_cancel]
  let a : totObj per3MidComplex per3Complex 2 := fun p =>
    match p.val with
    | 0 => tmL (0, 1) (-1)
    | _ => tmL (0, 1) 1
  have ha : (totMap per3SES.π (ChainMap.id per3Complex)).f 2 a = z := by
    funext ⟨p, hp⟩; interval_cases p <;> rfl
  let b : totObj per3Complex per3Complex 1 := fun p =>
    match p.val with
    | 0 => tm (-1) 1
    | _ => tm 1 1
  have hb : (totMap per3SES.ι (ChainMap.id per3Complex)).f 1 b =
      (tot per3MidComplex per3Complex).d 1 a := by
    funext ⟨p, hp⟩
    interval_cases p
    · change TensorProduct.map (LinearMap.inl (ZMod 9) (ZMod 9) (ZMod 9)) LinearMap.id (b ⟨0, hp⟩) =
        totDiffH per3MidComplex per3Complex 1 ⟨0, hp⟩ a +
        totDiffV per3MidComplex per3Complex 1 ⟨0, hp⟩ a
      dsimp only [totDiffH, totDiffV]; rw [objCast_per3]
      change tmL (-1, 0) 1 = tmL (-1, 3) 1 + (1 : ZMod 9) • tmL (0, 1) (-3)
      rw [one_smul]
      have hsplit : tmL (-1, 3) 1 = tmL (-1, 0) 1 + tmL (0, 3) 1 := by
        rw [← TensorProduct.add_tmul]; congr 1
      have h3 : tmL (0, 1) (-3) = -tmL (0, 3) 1 := by
        have h1 : tmL (0, 3) 1 = (3 : ZMod 9) • tmL (0, 1) 1 := by
          dsimp [tmL]; rw [TensorProduct.smul_tmul']
          apply congrArg (fun p => TensorProduct.tmul (ZMod 9) p (1 : ZMod 9))
          apply Prod.ext <;> simp
        have h2 : tmL (0, 1) (-3) = (-3 : ZMod 9) • tmL (0, 1) 1 := by
          dsimp [tmL]; rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one]
        rw [h1, h2]
        exact tp_neg_smul 3 _
      rw [hsplit, h3, add_assoc, add_neg_cancel, add_zero]
    · change TensorProduct.map (LinearMap.inl (ZMod 9) (ZMod 9) (ZMod 9)) LinearMap.id (b ⟨1, hp⟩) =
        totDiffH per3MidComplex per3Complex 1 ⟨1, hp⟩ a +
        totDiffV per3MidComplex per3Complex 1 ⟨1, hp⟩ a
      dsimp only [totDiffH, totDiffV]; rw [objCast_per3]
      change tmL (1, 0) 1 = tmL (1, 3) 1 + (-1 : ZMod 9) • tmL (0, 1) 3
      rw [show (-1 : ZMod 9) • tmL (0, 1) 3 = -tmL (0, 1) 3 by rw [tp_neg_smul, one_smul]]
      have hsplit : tmL (1, 3) 1 = tmL (1, 0) 1 + tmL (0, 3) 1 := by
        rw [← TensorProduct.add_tmul]; congr 1
      have h3 : tmL (0, 1) 3 = tmL (0, 3) 1 := by
        have h1 : tmL (0, 3) 1 = (3 : ZMod 9) • tmL (0, 1) 1 := by
          dsimp [tmL]; rw [TensorProduct.smul_tmul']
          apply congrArg (fun p => TensorProduct.tmul (ZMod 9) p (1 : ZMod 9))
          apply Prod.ext <;> simp
        have h2 : tmL (0, 1) 3 = (3 : ZMod 9) • tmL (0, 1) 1 := by
          dsimp [tmL]; rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one]
        rw [h1, h2]
      rw [hsplit, h3, add_assoc, add_neg_cancel, add_zero]
  have hS_se := totMap_left_shortExact per3SES per3Complex
  have hb_cyc : b ∈ cycles (tot per3Complex per3Complex) 1 :=
    dOut_zero_of_ι _ hS_se.1 1 b (by
      change (tot per3MidComplex per3Complex).d 0 _ = 0
      rw [hb]; exact LinearMap.congr_fun ((tot per3MidComplex per3Complex).d_comp_d 0) a)
  let c : totObj per3Complex per3MidComplex 1 := fun p =>
    match p.val with
    | 0 => tmR (-1) (0, 1)
    | _ => tmR 1 (0, 1)
  have hc : (totMap (ChainMap.id per3Complex) per3SES.π).f 1 c = b := by
    funext ⟨p, hp⟩; interval_cases p <;> rfl
  let y₁ : totObj per3Complex per3Complex 0 := fun _ => tm 1 1
  have hy₁ : (totMap (ChainMap.id per3Complex) per3SES.ι).f 0 y₁ =
      (tot per3Complex per3MidComplex).d 0 c := by
    funext ⟨p, hp⟩; interval_cases p
    change tmR 1 (1, 0) =
      totDiffH per3Complex per3MidComplex 0 ⟨0, Nat.succ_pos 0⟩ c +
      totDiffV per3Complex per3MidComplex 0 ⟨0, Nat.succ_pos 0⟩ c
    dsimp only [totDiffH, totDiffV]
    rw [objCast_per3Mid]
    change tmR 1 (1, 0) = tmR 3 (0, 1) + (1 : ZMod 9) • tmR (-1) (-1, 3)
    rw [one_smul]
    have hsplit : tmR (-1) (-1, 3) = tmR (-1) (-1, 0) + tmR (-1) (0, 3) := by
      rw [← TensorProduct.tmul_add]; congr 1
    have hflip : tmR (-1) (-1, 0) = tmR 1 (1, 0) := by
      have h1 : tmR (-1) (-1, 0) = (-1 : ZMod 9) • tmR 1 (-1, 0) := by
        dsimp [tmR]; rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have h2 : (-1 : ZMod 9) • tmR 1 (-1, 0) = tmR 1 (1, 0) := by
        dsimp [tmR]; rw [← TensorProduct.tmul_smul]
        apply congrArg (TensorProduct.tmul (ZMod 9) (1 : ZMod 9))
        apply Prod.ext <;> simp
      rw [h1, h2]
    have h3 : tmR 3 (0, 1) = -tmR (-1) (0, 3) := by
      have h1 : tmR (-1) (0, 3) = (-3 : ZMod 9) • tmR 1 (0, 1) := by
        have ha1 : tmR (-1) (0, 3) = (-1 : ZMod 9) • tmR 1 (0, 3) := by
          dsimp [tmR]; rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have ha2 : tmR 1 (0, 3) = (3 : ZMod 9) • tmR 1 (0, 1) := by
          dsimp [tmR]; rw [← TensorProduct.tmul_smul]
          apply congrArg (TensorProduct.tmul (ZMod 9) (1 : ZMod 9))
          apply Prod.ext <;> simp
        rw [ha1, ha2, smul_smul, show (-1 : ZMod 9) * 3 = -3 by ring]
      have h2 : tmR 3 (0, 1) = (3 : ZMod 9) • tmR 1 (0, 1) := by
        dsimp [tmR]; rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h1, h2, tp_neg_smul 3 _, neg_neg]
    rw [hsplit, hflip, h3]
    abel
  have hy₁_cyc : y₁ ∈ cycles (tot per3Complex per3Complex) 0 := trivial
  have hS_val : δS (mkH (tot per3Complex per3Complex) 2 z hz) =
      mkH (tot per3Complex per3Complex) 1 b hb_cyc :=
    hδS z hz a ha b hb hb_cyc
  have hT_val : δT (mkH (tot per3Complex per3Complex) 1 b hb_cyc) =
      mkH (tot per3Complex per3Complex) 0 y₁ hy₁_cyc :=
    hδT b hb_cyc c hc y₁ hy₁ hy₁_cyc
  have hpath1 : δT (δS (mkH (tot per3Complex per3Complex) 2 z hz)) =
      mkH (tot per3Complex per3Complex) 0 y₁ hy₁_cyc := by
    rw [hS_val, hT_val]
  have hanti : δT (δS (mkH (tot per3Complex per3Complex) 2 z hz)) =
      - δS' (δT' (mkH (tot per3Complex per3Complex) 2 z hz)) :=
    tor_anticomm per3SES per3SES 0 δS δT δT' δS' hδS hδT hδT' hδS'
      (mkH (tot per3Complex per3Complex) 2 z hz)
  refine ⟨per3SES, δS, δT, δT', δS', mkH (tot per3Complex per3Complex) 2 z hz,
    hδS, hδT, hδT', hδS', ?_⟩
  intro heq
  have h2zero : (2 : ZMod 9) • mkH (tot per3Complex per3Complex) 0 y₁ hy₁_cyc = 0 := by
    let u0 : homology (tot per3Complex per3Complex) 0 := mkH (tot per3Complex per3Complex) 0 y₁ hy₁_cyc
    have h2u : (2 : ZMod 9) • u0 = u0 + u0 := by
      rw [show (2 : ZMod 9) = 1 + 1 by ring, add_smul, one_smul]
    change (2 : ZMod 9) • u0 = 0
    rw [h2u]
    dsimp only [u0]
    rw [← hpath1]
    exact Eq.trans (congrArg₂ (· + ·) heq hanti) (add_neg_cancel _)
  let q3 : ZMod 9 →+* ZMod 3 := ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3)
  letI := zmod9ActMod
  have hq3 : q3 3 = 0 := by decide
  let bil : ZMod 9 →ₗ[ZMod 9] ZMod 9 →ₗ[ZMod 9] ZMod 3 :=
    { toFun := fun r =>
        { toFun := fun s => q3 (r * s)
          map_add' := fun s₁ s₂ => by rw [mul_add, map_add]
          map_smul' := fun c s => by
            change q3 (r * (c * s)) = q3 c * q3 (r * s)
            rw [← map_mul]; congr 1; ring }
      map_add' := fun r₁ r₂ => by
        apply LinearMap.ext; intro s
        change q3 ((r₁ + r₂) * s) = q3 (r₁ * s) + q3 (r₂ * s)
        rw [add_mul, map_add]
      map_smul' := fun c r => by
        apply LinearMap.ext; intro s
        change q3 ((c * r) * s) = q3 c * q3 (r * s)
        rw [← map_mul]; congr 1; ring }
  let φ : totObj per3Complex per3Complex 0 →ₗ[ZMod 9] ZMod 3 :=
    { toFun := fun u => TensorProduct.lift bil (u ⟨0, Nat.succ_pos 0⟩)
      map_add' := fun u v => map_add _ _ _
      map_smul' := fun r u => (TensorProduct.lift bil).map_smul r (u ⟨0, Nat.succ_pos 0⟩) }
  have hφ_bd : boundaries (tot per3Complex per3Complex) 0 ≤
      LinearMap.ker (φ.comp (cycles (tot per3Complex per3Complex) 0).subtype) := by
    intro w hw
    rcases hw with ⟨t, ht⟩
    rw [LinearMap.mem_ker]
    let t' : totObj per3Complex per3Complex 1 := t
    let t1 : TensorProduct (ZMod 9) (ZMod 9) (ZMod 9) := t' ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩
    let t0 : TensorProduct (ZMod 9) (ZMod 9) (ZMod 9) := t' ⟨0, Nat.succ_pos 1⟩
    have hval0 : φ w.1 = TensorProduct.lift bil
        (LinearMap.rTensor (ZMod 9) mul3Map t1 +
         (-1 : ZMod 9) ^ 0 • LinearMap.lTensor (ZMod 9) mul3Map t0) := by
      have h0 : (tot per3Complex per3Complex).d 0 t = w.1 := ht
      have h1 : totDiffH per3Complex per3Complex 0 ⟨0, Nat.succ_pos 0⟩ t' +
          totDiffV per3Complex per3Complex 0 ⟨0, Nat.succ_pos 0⟩ t' =
          w.1 ⟨0, Nat.succ_pos 0⟩ := congrFun h0 ⟨0, Nat.succ_pos 0⟩
      change TensorProduct.lift bil (w.1 ⟨0, Nat.succ_pos 0⟩) = _
      rw [← h1]
      dsimp only [totDiffH, totDiffV]
      rw [objCast_per3, objCast_per3]
      rfl
    rw [show (φ.comp (cycles (tot per3Complex per3Complex) 0).subtype) w = φ w.1 from rfl, hval0,
      map_add, map_smul]
    have hH : ∀ u : TensorProduct (ZMod 9) (ZMod 9) (ZMod 9),
        TensorProduct.lift bil (LinearMap.rTensor (ZMod 9) mul3Map u) = 0 := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul r s =>
        change q3 (((3 : ZMod 9) * r) * s) = 0
        simp only [map_mul, hq3, zero_mul]
      | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, add_zero]
    have hV : ∀ u : TensorProduct (ZMod 9) (ZMod 9) (ZMod 9),
        TensorProduct.lift bil (LinearMap.lTensor (ZMod 9) mul3Map u) = 0 := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul r s =>
        change q3 (r * ((3 : ZMod 9) * s)) = 0
        simp only [map_mul, hq3, zero_mul, mul_zero]
      | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, add_zero]
    rw [hH t1, hV t0, smul_zero, add_zero]
  let ψ : homology (tot per3Complex per3Complex) 0 →ₗ[ZMod 9] ZMod 3 :=
    Submodule.liftQ _ (φ.comp (cycles (tot per3Complex per3Complex) 0).subtype) hφ_bd
  have hval : ψ ((2 : ZMod 9) • mkH (tot per3Complex per3Complex) 0 y₁ hy₁_cyc) = 0 := by
    rw [h2zero, map_zero]
  rw [map_smul] at hval
  have hy1_val : ψ (mkH (tot per3Complex per3Complex) 0 y₁ hy₁_cyc) = (1 : ZMod 3) := by
    change q3 ((1 : ZMod 9) * (1 : ZMod 9)) = (1 : ZMod 3)
    decide
  rw [hy1_val] at hval
  exact (by decide : (2 : ZMod 9) • (1 : ZMod 3) ≠ 0) hval

end OMA.P_mo_129824_c2

theorem OMA.solution : type_of% @OMA.S_mo_129824_c2.main :=
  ⟨@OMA.P_mo_129824_c2.horseshoe_exists,
   @OMA.P_mo_129824_c2.connecting_exists,
   @OMA.P_mo_129824_c2.tor_anticomm,
   @OMA.P_mo_129824_c2.aug_compat,
   OMA.P_mo_129824_c2.zmod9_witness,
   fun hS hT _ _ _ _ h₁ h₂ h₁' _ x => by
     subst h₁ h₂ h₁'
     exact CategoryTheory.Abelian.Ext.comp_assoc hS.extClass x hT.extClass rfl rfl rfl⟩
