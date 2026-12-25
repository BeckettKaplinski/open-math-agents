import OMAStatements.S_mo_139923

-- C is reflective in a presheaf category, so every b : Z ⟶ X factors as an epimorphism followed by one of a small
-- family of maps into X (reflect the subfunctors of the presheaf of X). The weakly terminal square over f is
-- A ⟶ B × (product of J i over all A ⟶ J i); for unique lifting, push out p along q and factor into that object.
open OMA.S_mo_139923 CategoryTheory Limits

theorem fac.{v, u} {C : Type u} [Category.{v} C] [IsLocallyPresentable.{v} C] : HasColimits C ∧ HasLimits C ∧
    ∀ X : C, ∃ (I : Type v) (S : I → C) (m : ∀ i, S i ⟶ X), ∀ Z (b : Z ⟶ X), ∃ i, ∃ e : Z ⟶ S i, Epi e ∧ e ≫ m i = b := by
  obtain ⟨κ, _, l⟩ := IsLocallyPresentable.exists_cardinal C
  have := l.toHasColimitsOfSize
  obtain ⟨K, _, A, _⟩ : ∃ (K : Type v) (_ : SmallCategory K) (A : K ⥤ C), A.IsDense :=
    ⟨_, _, (equivSmallModel.{v} (isCardinalPresentable C κ).FullSubcategory).inverse ⋙ ObjectProperty.ι _, inferInstance⟩
  obtain ⟨R, L, j, _, _⟩ : ∃ (R : C ⥤ Kᵒᵖ ⥤ Type v) (L : _ ⥤ C) (_ : L ⊣ R), R.Full ∧ R.Faithful :=
    ⟨_, _, Presheaf.uliftYonedaAdjunction.{v} _ (uliftYoneda.leftKanExtensionUnit A), inferInstance, inferInstance⟩
  have := j.isLeftAdjoint
  exact ⟨‹_›, @hasLimits_of_reflective _ _ _ _ R _ ⟨L, j⟩, fun X => ⟨Subfunctor (R.obj X), fun S => L.obj S.toFunctor,
    fun S => (j.homEquiv _ _).symm S.ι, fun Z b => ⟨.range (R.map b), inv (j.counit.app Z) ≫ L.map (Subfunctor.toRange _),
      inferInstance, by simp [Adjunction.homEquiv_counit, ← L.map_comp_assoc]⟩⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_139923.main := by
  intro C _ ι _ J
  have ⟨_, _, c⟩ := fac (C := C)
  have H (f : Arrow C) : ∃ (X : C) (a : f.left ⟶ X) (m : X ⟶ f.right), a ≫ m = f.hom ∧ ExtendsTo J (.mk a) ∧
      ∀ p, ExtendsTo J p → ∀ q : p ⟶ f, ∃ b, q.left ≫ a = p.hom ≫ b ∧ b ≫ m = q.right := by
    let F := fun x : Σ i, f.left ⟶ J i => J x.1
    refine ⟨f.right ⨯ ∏ᶜ F, prod.lift (X := f.right) f.hom (Pi.lift fun x => x.2), prod.fst, prod.lift_fst _ _,
      fun i h => ⟨prod.snd ≫ Pi.π F ⟨i, h⟩, by simp [prod.lift_snd_assoc]⟩, fun p h q => ?_⟩
    choose k h using h
    exact ⟨prod.lift q.right (Pi.lift fun x => k x.1 (q.left ≫ x.2)), by ext <;> simp [prod.lift_fst, prod.lift_snd_assoc, h], prod.lift_fst _ _⟩
  constructor <;> intro f <;> have ⟨X, a, n, F, E, G⟩ := H f
  · exact ⟨.mk a, E, Arrow.homMk (𝟙 _) n (by simp [F]), fun p h q =>
      have ⟨b, i, j⟩ := G p h q
      ⟨Arrow.homMk q.left b i, by ext <;> simp [j]⟩⟩
  have ⟨I, S, m, h⟩ := c X
  refine ⟨Σ i, {b : f.left ⟶ S i // b ≫ m i = a ∧ UniquelyExtendsTo J (.mk b)}, fun i => .mk i.2.1, fun i => i.2.2.2,
    fun i => Arrow.homMk (𝟙 _) (m _ ≫ n) (by simp [reassoc_of% i.2.2.1, F]), fun p k q => ?_⟩
  have r : UniquelyExtendsTo J (.mk (pushout.inr p.hom q.left)) := fun i => ⟨fun x y h => pushout.hom_ext ((k i).1 (by
    simp_all [pushout.condition_assoc])) h, fun h =>
      have ⟨k, h⟩ := (k i).2 (q.left ≫ h)
      ⟨pushout.desc k _ h, pushout.inr_desc _ _ _⟩⟩
  have ⟨b, u, v⟩ := G _ (fun i => (r i).2) (Arrow.homMk (𝟙 _) (pushout.desc q.right f.hom q.w.symm)
    ((Category.id_comp _).trans (pushout.inr_desc _ _ _).symm))
  obtain ⟨i, e, _, rfl⟩ := h _ b
  have t : (pushout.inr p.hom q.left ≫ e) ≫ m i = a := by simpa using u.symm
  exact ⟨⟨i, _, t, fun j => ⟨fun x y h => (cancel_epi e).1 ((r j).1 (by simpa using h)), fun h =>
      have ⟨k, h⟩ := E j h
      ⟨m i ≫ k, by simpa [← t] using h⟩⟩⟩,
    Arrow.homMk q.left (pushout.inl _ _ ≫ e) (by simp [pushout.condition_assoc]), by ext <;> simp_all; exact pushout.inl_desc _ _ _⟩
