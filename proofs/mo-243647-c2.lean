import OMAStatements.S_mo_243647_c2

open CategoryTheory CategoryTheory.Limits OMA.S_mo_243647_c2

variable {C : Type 1} [Category.{0} C] {R B : C}

private noncomputable def evalPair [HasBinaryProduct B B] {Z : C}
    (k : B ⨯ B ⟶ Z) : PairTest B Z where
  run _ a b := prod.lift a b ≫ k
  natural u a b := by rw [← Category.assoc, prod.comp_lift]

private lemma complete_epi (l r : R ⟶ B) [HasBinaryProduct B B] [HasBinaryCoproduct R R] :
    Complete l r ↔ Epi (coprod.desc (prod.lift l r) (prod.lift r l)) := by
  constructor
  · intro h
    constructor
    intro Z f g e
    have e₁ := congrArg (fun k : R ⨿ R ⟶ Z => coprod.inl ≫ k) e
    have e₂ := congrArg (fun k : R ⨿ R ⟶ Z => coprod.inr ≫ k) e
    simp only [coprod.inl_desc_assoc, coprod.inr_desc_assoc] at e₁ e₂
    have w := h Z (evalPair f) (evalPair g) e₁ e₂ (B ⨯ B) prod.fst prod.snd
    simpa [evalPair] using w
  · intro h Z f g e₁ e₂ T a b
    have rep (k : PairTest B Z) {S : C} (x y : S ⟶ B) :
        prod.lift x y ≫ k.run (B ⨯ B) prod.fst prod.snd = k.run S x y := by
      rw [← k.natural, prod.lift_fst, prod.lift_snd]
    rw [← rep f a b, ← rep g a b]
    congr 1
    apply (cancel_epi (coprod.desc (prod.lift l r) (prod.lift r l))).mp
    apply coprod.hom_ext
    · simpa only [coprod.inl_desc_assoc, rep] using e₁
    · simpa only [coprod.inr_desc_assoc, rep] using e₂

private lemma weak_iff {P : C} (l r : R ⟶ B) (p q : P ⟶ R)
    (h : WeakMatching l r p q) :
    SpanTransitive l r ↔ Related l r (p ≫ l) (q ≫ r) := by
  constructor
  · intro t
    exact t P _ (q ≫ l) _ ⟨p, rfl, h.1⟩ ⟨q, rfl, rfl⟩
  · rintro ⟨z, hz, hz'⟩ T a b c ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
    obtain ⟨u, hu, hu'⟩ := h.2 T x y (hx'.trans hy.symm)
    exact ⟨u ≫ z, by rw [Category.assoc, hz, ← Category.assoc, hu, hx],
      by rw [Category.assoc, hz', ← Category.assoc, hu', hy']⟩

private def pointTest {Y : Type} (P : Y → Y → Prop) : PairTest Y Prop where
  run _ a b := TypeCat.ofHom fun t => P (a t) (b t)
  natural _ _ _ := rfl

private lemma set_complete {X Y : Type} (l r : X → Y) :
    Complete (TypeCat.ofHom l) (TypeCat.ofHom r) ↔
      ∀ a b, RelSet l r a b ∨ RelSet l r b a := by
  constructor
  · intro h a b
    have e := h Prop (pointTest (fun s t => RelSet l r s t ∨ RelSet l r t s))
      (pointTest (fun _ _ => True))
      (by ext x; exact iff_true_intro (Or.inl ⟨x, rfl, rfl⟩))
      (by ext x; exact iff_true_intro (Or.inr ⟨x, rfl, rfl⟩))
      Unit (TypeCat.ofHom fun _ => a) (TypeCat.ofHom fun _ => b)
    exact (congrArg (fun k : Unit ⟶ Prop => k ()) e).mpr trivial
  · intro h Z f g e₁ e₂ T a b
    ext t
    let u : Unit ⟶ T := TypeCat.ofHom fun _ => t
    suffices u ≫ f.run T a b = u ≫ g.run T a b from
      congrArg (fun k : Unit ⟶ Z => k ()) this
    rw [← f.natural, ← g.natural]
    have step (s v : X ⟶ Y) (e : f.run X s v = g.run X s v) (x : X)
        (ha : s x = a t) (hb : v x = b t) :
        f.run Unit (u ≫ a) (u ≫ b) = g.run Unit (u ≫ a) (u ≫ b) := by
      let w : Unit ⟶ X := TypeCat.ofHom fun _ => x
      have ea : u ≫ a = w ≫ s := by ext; exact ha.symm
      have eb : u ≫ b = w ≫ v := by ext; exact hb.symm
      rw [ea, eb, f.natural, g.natural, e]
    rcases h (a t) (b t) with ⟨x, hx, hy⟩ | ⟨x, hx, hy⟩
    · exact step _ _ e₁ x hx hy
    · exact step _ _ e₂ x hy hx

private lemma set_trans {X Y : Type} (l r : X → Y) :
    SpanTransitive (TypeCat.ofHom l) (TypeCat.ofHom r) ↔
      ∀ a b c, RelSet l r a b → RelSet l r b c → RelSet l r a c := by
  constructor
  · rintro h a b c ⟨x, rfl, rfl⟩ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hw'⟩ := h Unit (TypeCat.ofHom fun _ => l x)
      (TypeCat.ofHom fun _ => r x) (TypeCat.ofHom fun _ => r y)
      ⟨TypeCat.ofHom fun _ => x, rfl, rfl⟩
      ⟨TypeCat.ofHom fun _ => y, by ext; exact hy, rfl⟩
    exact ⟨w (), congrArg (fun k : Unit ⟶ Y => k ()) hw,
      congrArg (fun k : Unit ⟶ Y => k ()) hw'⟩
  · rintro h T a b c ⟨x, rfl, rfl⟩ ⟨y, hy, rfl⟩
    have H (t : T) := h (l (x t)) (r (x t)) (r (y t)) ⟨x t, rfl, rfl⟩
      ⟨y t, congrArg (fun k : T ⟶ Y => k t) hy, rfl⟩
    unfold RelSet at H
    choose w hw hw' using H
    exact ⟨TypeCat.ofHom w, by ext t; exact hw t, by ext t; exact hw' t⟩

theorem OMA.solution : type_of% @OMA.S_mo_243647_c2.main := by
  refine ⟨fun l r => complete_epi l r, fun l r p q => weak_iff l r p q, ?_,
    fun l r => ⟨set_complete l r, set_trans l r⟩⟩
  intro D inst X Y l r pb
  apply weak_iff
  exact ⟨pullback.condition, fun _ x y e =>
    ⟨pullback.lift x y e, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩⟩
