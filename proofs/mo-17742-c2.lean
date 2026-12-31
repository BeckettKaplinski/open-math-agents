import OMAStatements.S_mo_17742_c2

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open OMA.S_mo_17742_c2

namespace AutomorphismObjects

noncomputable section

variable {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C]
  {A B S T X : C}

lemma act_comp (f : A ⊗ X ⟶ X) (u : S ⟶ T) (t : T ⟶ A) (x : T ⟶ X) :
    u ≫ actAt f t x = actAt f (u ≫ t) (u ≫ x) := by
  simp only [actAt, comp_lift_assoc]

lemma act_restrict (f : A ⊗ X ⟶ X) (u : B ⟶ A) (t : T ⟶ B) (x : T ⟶ X) :
    actAt ((u ▷ X) ≫ f) t x = actAt f (t ≫ u) x := by
  simp only [actAt, lift_whiskerRight_assoc]

lemma action_ext {f g : A ⊗ X ⟶ X}
    (h : ∀ (T : C) (t : T ⟶ A) (x : T ⟶ X), actAt f t x = actAt g t x) :
    f = g := by
  simpa [actAt] using h _ (fst A X) (snd A X)


/- Work with an arbitrary binary operation m. For an unstructured object
take m to be the first projection. For a group take its multiplication. -/
variable {m : X ⊗ X ⟶ X} {a b : A ⊗ X ⟶ X}

def Preserves (m : X ⊗ X ⟶ X) (a : A ⊗ X ⟶ X) : Prop :=
  ∀ (T : C) (t : T ⟶ A) (x y : T ⟶ X),
    actAt a t (actAt m x y) = actAt m (actAt a t x) (actAt a t y)

structure Good (m : X ⊗ X ⟶ X) (a b : A ⊗ X ⟶ X) : Prop where
  left : ∀ (T : C) (t : T ⟶ A) (x : T ⟶ X), actAt b t (actAt a t x) = x
  right : ∀ (T : C) (t : T ⟶ A) (x : T ⟶ X), actAt a t (actAt b t x) = x
  mul : Preserves m a

structure Represents (m : X ⊗ X ⟶ X) (a b : A ⊗ X ⟶ X) : Prop extends Good m a b where
  ext : ∀ {T : C} (u v : T ⟶ A),
    (∀ (S : C) (s : S ⟶ T) (x : S ⟶ X), actAt a (s ≫ u) x = actAt a (s ≫ v) x) → u = v
  classify : ∀ {T : C} (f g : T ⊗ X ⟶ X), Good m f g →
    ∃ u : T ⟶ A, ∀ (S : C) (s : S ⟶ T) (x : S ⟶ X), actAt a (s ≫ u) x = actAt f s x

section Closed

variable [MonoidalClosed C]

open MonoidalClosed

/-- Testing equality of transposes after any change of parameters. -/
lemma test_curry {Y Z : C} (f g : Y ⊗ A ⟶ Z) (u : T ⟶ A) :
    u ≫ curry f = u ≫ curry g ↔
      ∀ (S : C) (y : S ⟶ Y) (t : S ⟶ T), lift y (t ≫ u) ≫ f = lift y (t ≫ u) ≫ g := by
  rw [← curry_natural_left, ← curry_natural_left, curry_injective.eq_iff]
  constructor
  · intro h S y t
    simpa only [lift_whiskerLeft_assoc] using congrArg (lift y t ≫ ·) h
  · intro h
    simpa only [lift_fst_snd, Category.id_comp, lift_whiskerLeft_assoc] using
      (show lift (fst Y T) (snd Y T) ≫ Y ◁ u ≫ f =
        lift (fst Y T) (snd Y T) ≫ Y ◁ u ≫ g by
          simp only [lift_whiskerLeft_assoc]
          exact h _ _ _)

/-- The three components test the two inverse equations and preservation
of m. The input is ((x,y),p), with p a pair of candidate endomorphisms. -/
def testsL (m : X ⊗ X ⟶ X) (a b : A ⊗ X ⟶ X) :
    (X ⊗ X) ⊗ A ⟶ X ⊗ (X ⊗ X) :=
  let t := snd (X ⊗ X) A
  let x := fst (X ⊗ X) A ≫ fst X X
  let y := fst (X ⊗ X) A ≫ snd X X
  lift (actAt b t (actAt a t x))
    (lift (actAt a t (actAt b t x)) (actAt a t (actAt m x y)))

def testsR (m : X ⊗ X ⟶ X) (a : A ⊗ X ⟶ X) :
    (X ⊗ X) ⊗ A ⟶ X ⊗ (X ⊗ X) :=
  let t := snd (X ⊗ X) A
  let x := fst (X ⊗ X) A ≫ fst X X
  let y := fst (X ⊗ X) A ≫ snd X X
  lift x (lift x (actAt m (actAt a t x) (actAt a t y)))

lemma tests_iff (u : T ⟶ A) :
    u ≫ curry (testsL m a b) = u ≫ curry (testsR m a) ↔
      Good m ((u ▷ X) ≫ a) ((u ▷ X) ≫ b) := by
  rw [test_curry]
  constructor
  · intro h
    have k (S : C) (t : S ⟶ T) (x y : S ⟶ X) := h S (lift x y) t
    simp only [testsL, testsR, comp_lift, act_comp, lift_snd, lift_fst_assoc,
      lift_fst] at k
    constructor
    · intro S t x
      simp only [act_restrict]
      simpa only [lift_fst] using congrArg (· ≫ fst _ _) (k S t x x)
    · intro S t x
      simp only [act_restrict]
      simpa only [lift_snd_assoc, lift_fst] using
        congrArg (· ≫ snd _ _ ≫ fst _ _) (k S t x x)
    · intro S t x y
      simp only [act_restrict]
      simpa only [lift_snd_assoc, lift_snd] using
        congrArg (· ≫ snd _ _ ≫ snd _ _) (k S t x y)
  · intro h S z t
    have hl := h.left S t (z ≫ fst _ _)
    have hr := h.right S t (z ≫ fst _ _)
    have hm := h.mul S t (z ≫ fst _ _) (z ≫ snd _ _)
    simp only [act_restrict] at hl hr hm
    simp only [testsL, testsR, comp_lift, act_comp, lift_snd, lift_fst_assoc,
      hl, hr, hm]

abbrev Exp (X : C) := (ihom X).obj X

def evaluate (X : C) : Exp X ⊗ X ⟶ X :=
  lift (snd _ _) (fst _ _) ≫ (ihom.ev X).app X

def nameOf (f : T ⊗ X ⟶ X) : T ⟶ Exp X :=
  curry (lift (snd _ _) (fst _ _) ≫ f)

lemma eval_name (f : T ⊗ X ⟶ X) (s : S ⟶ T) (x : S ⟶ X) :
    actAt (evaluate X) (s ≫ nameOf f) x = actAt f s x := by
  simp only [actAt, evaluate, nameOf, comp_lift_assoc, lift_fst, lift_snd]
  rw [← lift_whiskerLeft_assoc, whiskerLeft_curry_ihom_ev_app]
  simp only [comp_lift_assoc, lift_fst, lift_snd]

lemma eval_ext (u v : T ⟶ Exp X)
    (h : ∀ (S : C) (s : S ⟶ T) (x : S ⟶ X),
      actAt (evaluate X) (s ≫ u) x = actAt (evaluate X) (s ≫ v) x) : u = v := by
  apply uncurry_injective
  rw [uncurry_eq, uncurry_eq]
  have k := h _ (snd X T) (fst X T)
  simp only [actAt, evaluate, comp_lift_assoc, lift_fst, lift_snd] at k
  rw [← lift_whiskerLeft_assoc, ← lift_whiskerLeft_assoc, lift_fst_snd, Category.id_comp, Category.id_comp] at k
  exact k


omit [MonoidalClosed C] in
/-- Both coordinates of the equalizer are determined by the forward action,
since a two-sided inverse on generalized elements is unique. -/
lemma good_inv_eq (h : Good m a b) (u v : T ⟶ A)
    (e : ∀ x : T ⟶ X, actAt a u x = actAt a v x) (x : T ⟶ X) :
    actAt b u x = actAt b v x := by
  calc
    _ = actAt b u (actAt a v (actAt b v x)) := by rw [h.right]
    _ = _ := by rw [← e, h.left]

theorem represent [Limits.HasPullbacks C] (m : X ⊗ X ⟶ X) :
    ∃ (A : C) (a b : A ⊗ X ⟶ X), Represents m a b := by
  let : Limits.HasEqualizers C := Limits.hasEqualizers_of_hasPullbacks_and_binary_products
  let P := Exp X ⊗ Exp X
  let p := fst (Exp X) (Exp X)
  let q := snd (Exp X) (Exp X)
  let f : P ⊗ X ⟶ X := (p ▷ X) ≫ evaluate X
  let g : P ⊗ X ⟶ X := (q ▷ X) ≫ evaluate X
  let l := curry (testsL m f g)
  let r := curry (testsR m f)
  let E := Limits.equalizer l r
  let i : E ⟶ P := Limits.equalizer.ι l r
  let a : E ⊗ X ⟶ X := (i ▷ X) ≫ f
  let b : E ⊗ X ⟶ X := (i ▷ X) ≫ g
  have h : Good m a b := (tests_iff i).mp (Limits.equalizer.condition l r)
  refine ⟨E, a, b, h, ?_, ?_⟩
  · intro T u v e
    have e' (S : C) (s : S ⟶ T) (x : S ⟶ X) :=
      good_inv_eq h _ _ (e S s) x
    apply (cancel_mono i).mp
    apply CartesianMonoidalCategory.hom_ext
    · apply eval_ext
      intro S s x
      simpa only [a, f, p, act_restrict, Category.assoc] using e S s x
    · apply eval_ext
      intro S s x
      simpa only [b, g, q, act_restrict, Category.assoc] using e' S s x
  · intro T d c hd
    let u := lift (nameOf d) (nameOf c)
    have df : (u ▷ X) ≫ f = d := by
      apply action_ext
      intro S s x
      simp only [f, u, p, act_restrict, Category.assoc, lift_fst, eval_name]
    have cg : (u ▷ X) ≫ g = c := by
      apply action_ext
      intro S s x
      simp only [g, u, q, act_restrict, Category.assoc, lift_snd, eval_name]
    have eq : u ≫ l = u ≫ r := (tests_iff u).mpr (by rw [df, cg]; exact hd)
    refine ⟨Limits.equalizer.lift u eq, ?_⟩
    intro S s x
    rw [← df]
    simp only [a, act_restrict, Category.assoc, i, Limits.equalizer.lift_ι]

end Closed

lemma Good.symm (h : Good m a b) : Good m b a := by
  refine ⟨h.right, h.left, ?_⟩
  intro T t x y
  calc
    _ = actAt b t (actAt a t (actAt m (actAt b t x) (actAt b t y))) := by
      rw [h.mul, h.right, h.right]
    _ = _ := h.left _ _ _

/-- The composite applies the second entry first. -/
def composite (a : A ⊗ X ⟶ X) : (A ⊗ A) ⊗ X ⟶ X :=
  actAt a (fst _ X ≫ fst A A) (actAt a (fst _ X ≫ snd A A) (snd _ X))

def reverseComposite (b : A ⊗ X ⟶ X) : (A ⊗ A) ⊗ X ⟶ X :=
  actAt b (fst _ X ≫ snd A A) (actAt b (fst _ X ≫ fst A A) (snd _ X))

lemma act_composite (t : T ⟶ A ⊗ A) (x : T ⟶ X) :
    actAt (composite a) t x = actAt a (t ≫ fst _ _) (actAt a (t ≫ snd _ _) x) := by
  change lift t x ≫ composite a = _
  simp only [composite, act_comp, lift_fst_assoc, lift_snd]

lemma act_reverse (t : T ⟶ A ⊗ A) (x : T ⟶ X) :
    actAt (reverseComposite b) t x =
      actAt b (t ≫ snd _ _) (actAt b (t ≫ fst _ _) x) := by
  change lift t x ≫ reverseComposite b = _
  simp only [reverseComposite, act_comp, lift_fst_assoc, lift_snd]

lemma Good.comp (h : Good m a b) : Good m (composite a) (reverseComposite b) := by
  constructor
  · intro T t x
    rw [act_reverse, act_composite, h.left, h.left]
  · intro T t x
    rw [act_composite, act_reverse, h.right, h.right]
  · intro T t x y
    simp only [act_composite]
    rw [h.mul, h.mul]

lemma good_id (m : X ⊗ X ⟶ X) :
    Good m (snd (𝟙_ C) X) (snd (𝟙_ C) X) := by
  constructor <;> intros <;> simp [Preserves, actAt]


/-- The representing object becomes a group by composition. The equations
below hold over every base, so faithfulness gives the internal diagrams. -/
theorem make_group (h : Represents m a b) :
    ∃ _ : GrpObj A, LeftAction a := by
  obtain ⟨e, he⟩ := h.classify _ _ (good_id m)
  obtain ⟨p, hp⟩ := h.classify _ _ h.toGood.comp
  obtain ⟨i, hi⟩ := h.classify _ _ h.toGood.symm
  have unit (T : C) (s : T ⟶ 𝟙_ C) (x : T ⟶ X) : actAt a (s ≫ e) x = x := by
    rw [he]
    exact lift_snd _ _
  have prod (T : C) (t : T ⟶ A ⊗ A) (x : T ⟶ X) :
      actAt a (t ≫ p) x = actAt a (t ≫ fst _ _) (actAt a (t ≫ snd _ _) x) := by
    rw [hp, act_composite]
  have left : e ▷ A ≫ p = (λ_ A).hom := by
    apply h.ext
    intro S s x
    rw [← Category.assoc, prod, Category.assoc, whiskerRight_fst, ← Category.assoc, unit,
      Category.assoc, whiskerRight_snd, leftUnitor_hom]
  have right : A ◁ e ≫ p = (ρ_ A).hom := by
    apply h.ext
    intro S s x
    rw [← Category.assoc, prod, Category.assoc, whiskerLeft_fst,
      Category.assoc, whiskerLeft_snd, ← Category.assoc, unit, rightUnitor_hom]
  have assoc : p ▷ A ≫ p = (α_ A A A).hom ≫ A ◁ p ≫ p := by
    apply h.ext
    intro S s x
    rw [← Category.assoc, prod, Category.assoc, whiskerRight_fst,
      Category.assoc, whiskerRight_snd, ← Category.assoc s (fst _ _) p, prod]
    rw [← Category.assoc s (α_ A A A).hom, ← Category.assoc (s ≫ (α_ A A A).hom),
      prod, Category.assoc (s ≫ (α_ A A A).hom), whiskerLeft_fst,
      Category.assoc (s ≫ (α_ A A A).hom),
      whiskerLeft_snd, ← Category.assoc _ (snd _ _) p, prod]
    simp only [Category.assoc, associator_hom_fst, associator_hom_snd_fst,
      associator_hom_snd_snd]
  have il : lift i (𝟙 A) ≫ p = toUnit A ≫ e := by
    apply h.ext
    intro S s x
    rw [← Category.assoc, prod, Category.assoc, lift_fst, hi, Category.assoc, lift_snd,
      Category.comp_id, h.left, ← Category.assoc, unit]
  have ir : lift (𝟙 A) i ≫ p = toUnit A ≫ e := by
    apply h.ext
    intro S s x
    rw [← Category.assoc, prod, Category.assoc, lift_fst, Category.comp_id,
      Category.assoc, lift_snd, hi, h.right, ← Category.assoc, unit]
  let grp : GrpObj A :=
    { one := e
      mul := p
      inv := i
      one_mul := left
      mul_one := right
      mul_assoc := assoc
      left_inv := il
      right_inv := ir }
  refine ⟨grp, ?_, ?_⟩
  · intro T x
    exact unit T (toUnit T) x
  · intro T g k x
    change actAt a (lift g k ≫ p) x = _
    rw [prod, lift_fst, lift_snd]

/-- A pointwise multiplicative arrow between internal groups is a morphism. -/
lemma isHom {G H : C} [GrpObj G] [GrpObj H] (u : G ⟶ H)
    (hu : ∀ (T : C) (g k : T ⟶ G), (g * k) ≫ u = (g ≫ u) * (k ≫ u)) :
    IsMonHom u := by
  constructor
  · rw [MonObj.one_eq_one, MonObj.one_eq_one]
    have h := hu (𝟙_ C) 1 1
    rw [_root_.one_mul] at h
    exact mul_left_cancel (show ((1 : 𝟙_ C ⟶ G) ≫ u) * ((1 : 𝟙_ C ⟶ G) ≫ u) =
      ((1 : 𝟙_ C ⟶ G) ≫ u) * 1 by rw [← h, _root_.mul_one])
  · rw [MonObj.mul_eq_mul, hu, MonObj.mul_eq_mul, MonObj.comp_mul, tensorHom_fst,
      tensorHom_snd]


/-- The classifier of invertible families classifies actions by group
morphisms, because the action laws force the classifying arrow to multiply. -/
theorem universal {D G : Grp C} {a b : D.X ⊗ X ⟶ X}
    (h : Represents m a b) (ha : LeftAction a) (d : G.X ⊗ X ⟶ X) :
    LeftAction d ∧ Preserves m d ↔
      ∃! f : G ⟶ D, d = (f.hom.hom ▷ X) ≫ a := by
  constructor
  · rintro ⟨hd, hm⟩
    have good : Good m d ((GrpObj.inv (X := G.X) ▷ X) ≫ d) := by
      refine ⟨?_, ?_, hm⟩
      · intro T t x
        rw [act_restrict, ← Hom.inv_def, ← hd.2, inv_mul_cancel, hd.1]
      · intro T t x
        rw [act_restrict, ← Hom.inv_def, ← hd.2, mul_inv_cancel, hd.1]
    obtain ⟨u, hu⟩ := h.classify _ _ good
    have hom : IsMonHom u := by
      apply isHom
      intro T g k
      apply h.ext
      intro S s x
      rw [← Category.assoc, MonObj.comp_mul, hu, hd.2, MonObj.comp_mul, ha.2,
        ← Category.assoc s g, ← Category.assoc s k, hu, hu]
    refine ⟨Grp.homMk u, ?_, ?_⟩
    · change d = (u ▷ X) ≫ a
      apply action_ext
      intro T t x
      rw [act_restrict, hu]
    · intro f hf
      apply Grp.hom_ext
      change f.hom.hom = u
      apply h.ext
      intro T t x
      rw [hu, hf, act_restrict]
  · rintro ⟨f, rfl, _⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro T x
      rw [act_restrict, MonObj.one_comp, ha.1]
    · intro T g k x
      simp only [act_restrict, MonObj.mul_comp]
      exact ha.2 _ _ _ _
    · intro T t x y
      simp only [act_restrict]
      exact h.mul _ _ _ _

/-- Evaluation on global points. -/
def value (a : A ⊗ X ⟶ X) (u : 𝟙_ C ⟶ A) : X ⟶ X :=
  actAt a (toUnit X ≫ u) (𝟙 X)

lemma comp_value (u : 𝟙_ C ⟶ A) (x : T ⟶ X) :
    x ≫ value a u = actAt a (toUnit T ≫ u) x := by
  rw [value, act_comp, comp_toUnit_assoc, Category.comp_id]

lemma value_inj (h : Represents m a b) : Function.Injective (value a) := by
  intro u v huv
  apply h.ext
  intro S s x
  rw [toUnit_unique s (toUnit S), ← comp_value, ← comp_value, huv]

lemma value_surj (h : Represents m a b) (e : Aut X)
    (he : ∀ (T : C) (x y : T ⟶ X),
      actAt m x y ≫ e.hom = actAt m (x ≫ e.hom) (y ≫ e.hom)) :
    ∃ u : 𝟙_ C ⟶ A, value a u = e.hom := by
  have good : Good m (snd (𝟙_ C) X ≫ e.hom) (snd (𝟙_ C) X ≫ e.inv) := by
    constructor
    · intro T t x
      simp [actAt, e.hom_inv_id]
    · intro T t x
      simp [actAt, e.inv_hom_id]
    · intro T t x y
      simpa only [actAt, lift_snd_assoc] using he T x y
  obtain ⟨u, hu⟩ := h.classify _ _ good
  refine ⟨u, ?_⟩
  rw [value, hu]
  simp [actAt]

section Points
variable [GrpObj A]

lemma value_one (ha : LeftAction a) : value a 1 = 𝟙 X := by
  rw [value, MonObj.comp_one, ha.1]

lemma value_mul (ha : LeftAction a) (u v : 𝟙_ C ⟶ A) :
    value a (u * v) = value a v ≫ value a u := by
  rw [comp_value, value, MonObj.comp_mul, ha.2]
  rfl

def valueIso (ha : LeftAction a) (u : 𝟙_ C ⟶ A) : Aut X where
  hom := value a u
  inv := value a u⁻¹
  hom_inv_id := by rw [← value_mul ha, inv_mul_cancel, value_one ha]
  inv_hom_id := by rw [← value_mul ha, mul_inv_cancel, value_one ha]

end Points


lemma plain_points [GrpObj A] (h : Represents (fst X X) a b) (ha : LeftAction a) :
    ∃ e : (𝟙_ C ⟶ A) ≃* Aut X, ∀ u, (e u).hom = value a u := by
  have bij : Function.Bijective (valueIso ha) := by
    constructor
    · intro u v huv
      exact value_inj h (congrArg (fun e : Aut X => e.hom) huv)
    · intro e
      obtain ⟨u, hu⟩ := value_surj h e (by intros; simp [actAt])
      exact ⟨u, Aut.ext hu⟩
  let e : (𝟙_ C ⟶ A) ≃* Aut X :=
    { toEquiv := Equiv.ofBijective (valueIso ha) bij
      map_mul' := fun u v => Aut.ext (value_mul ha u v) }
  exact ⟨e, fun _ => rfl⟩

/-- For a structured target the same map lands in the automorphism
group in the category of group objects itself. -/
lemma group_points [GrpObj A] (H : Grp C) {a b : A ⊗ H.X ⟶ H.X}
    (h : Represents (MonObj.mul (X := H.X)) a b) (ha : LeftAction a) :
    ∃ e : (𝟙_ C ⟶ A) ≃* Aut H, ∀ u, (e u).hom.hom.hom = value a u := by
  have hom (u : 𝟙_ C ⟶ A) : IsMonHom (value a u) := by
    apply isHom
    intro T x y
    rw [comp_value, comp_value, comp_value]
    exact h.mul T _ x y
  let F : (𝟙_ C ⟶ A) → Aut H := fun u =>
    letI : IsMonHom (valueIso ha u).hom := hom u
    Grp.mkIso' (G := H.X) (H := H.X) (valueIso ha u)
  have eq (u : 𝟙_ C ⟶ A) : (F u).hom.hom.hom = value a u := rfl
  have bij : Function.Bijective F := by
    constructor
    · intro u v huv
      apply value_inj h
      rw [← eq, ← eq, huv]
    · intro e
      let d : Aut H.X := (Grp.forget C).mapIso e
      have hd : ∀ (T : C) (x y : T ⟶ H.X),
          (x * y) ≫ d.hom = (x ≫ d.hom) * (y ≫ d.hom) := by
        intro T x y
        exact MonObj.mul_comp x y e.hom.hom.hom
      obtain ⟨u, hu⟩ := value_surj h d hd
      refine ⟨u, Aut.ext (Grp.hom_ext _ _ ?_)⟩
      rw [eq]
      exact hu
  let e : (𝟙_ C ⟶ A) ≃* Aut H :=
    { toEquiv := Equiv.ofBijective F bij
      map_mul' := by
        intro u v
        apply Aut.ext
        apply Grp.hom_ext
        change (F (u * v)).hom.hom.hom = (F v).hom.hom.hom ≫ (F u).hom.hom.hom
        rw [eq, eq, eq, value_mul ha] }
  exact ⟨e, eq⟩

end
end AutomorphismObjects

open AutomorphismObjects

theorem OMA.solution : type_of% @OMA.S_mo_17742_c2.main := by
  intro C cat cart closed pull
  constructor
  · intro X
    obtain ⟨A, a, b, h⟩ := represent (fst X X)
    obtain ⟨grp, ha⟩ := make_group h
    refine ⟨Grp.mk A, a, ha, ?_, plain_points h ha⟩
    intro G d
    have triv : Preserves (fst X X) d := by
      intro T t x y
      simp [actAt]
    exact (and_iff_left triv).symm.trans (universal (D := Grp.mk A) (G := G) h ha d)
  · intro H
    obtain ⟨A, a, b, h⟩ := represent (MonObj.mul (X := H.X))
    obtain ⟨grp, ha⟩ := make_group h
    refine ⟨Grp.mk A, a, ha, h.mul, ?_, group_points H h ha⟩
    intro G d
    exact universal (D := Grp.mk A) (G := G) h ha d

