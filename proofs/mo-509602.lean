import OMAStatements.S_mo_509602
import Mathlib
open OMA.S_mo_509602 Function
-- K: a pointwise lifting criterion that proves all four systems. M: if one system sits inside another, the two agree.
-- The classification then only has to find which of the four systems contains the given one.
lemma K {A B X Y : Type} {l : A → B} {r : X → Y} (i : Injective l ∨ Injective r) (s : Surjective l ∨ Bijective r) : Lifts l r := fun u v h => by
  have t b : ∃! x, r x = v b ∧ ∀ a, l a = b → u a = x := by
    have := congrFun h
    simp only [comp_apply] at this
    by_cases c : ∃ a, l a = b
    · obtain ⟨a, rfl⟩ := c
      exact ⟨u a, by grind [Injective], by grind⟩
    · have s := s.resolve_left fun s => c (s b)
      obtain ⟨x, e⟩ := s.2 (v b)
      exact ⟨x, by grind, fun y t => s.1 (t.1.trans e.symm)⟩
  choose d p q using t
  exact ⟨d, by grind, fun e i => funext fun b => q b _ ⟨congrFun i.2 b, by rintro a rfl; exact (congrFun i.1 a).symm⟩⟩
lemma M {L R P Q : MapClass} (h : IsOFS L R) (g : IsOFS P Q) (p : ∀ A B (f : A → B), L f → P f) (q : ∀ A B (f : A → B), R f → Q f) (A B) (f : A → B) : (L f ↔ P f) ∧ (R f ↔ Q f) := by
  obtain ⟨X, l, r, a, b, rfl⟩ := h.2.2.2.1 f
  have u {x y} := (h.2.2.2.2 l r a b l r rfl).unique (y₁ := x) (y₂ := y)
  constructor
  · refine ⟨p _ _ _, fun c => h.2.1 _ _ a (h.1 _ ?_).1⟩
    obtain ⟨d, ⟨e, i⟩, _⟩ := g.2.2.2.2 _ _ c (q _ _ _ b) l id rfl
    exact bijective_iff_has_inverse.2 ⟨d, congrFun (u (x := d ∘ r) (y := id) ⟨e, by rw [← comp_assoc, i]; rfl⟩ ⟨rfl, rfl⟩), congrFun i⟩
  · refine ⟨q _ _ _, fun c => h.2.2.1 _ _ (h.1 _ ?_).2 b⟩
    obtain ⟨d, ⟨e, i⟩, _⟩ := g.2.2.2.2 _ _ (p _ _ _ a) c id r rfl
    exact bijective_iff_has_inverse.2 ⟨d, congrFun e, congrFun (u (x := l ∘ d) (y := id) ⟨by rw [comp_assoc, e]; rfl, i⟩ ⟨rfl, rfl⟩)⟩

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_509602.main := by
  have a : IsOFS (fun {A B : Type} (_ : A → B) => True) (fun {A B : Type} (f : A → B) => Bijective f) := 
    ⟨fun _ h => ⟨trivial, h⟩, fun _ _ _ _ => trivial, fun _ _ h g => g.comp h,
      fun f => ⟨_, f, id, trivial, bijective_id, rfl⟩,
      fun _ _ _ h => K (.inr h.1) (.inr h)⟩
  have b : IsOFS (fun {A B : Type} (f : A → B) => Bijective f) (fun {A B : Type} (_ : A → B) => True) :=
    ⟨fun _ h => ⟨h, trivial⟩, fun _ _ h g => g.comp h, fun _ _ _ _ => trivial, 
      fun f => ⟨_, id, f, bijective_id, trivial, rfl⟩,
      fun _ _ h _ => K (.inl h.1) (.inl h.2)⟩
  have c : IsOFS (fun {A B : Type} (f : A → B) => Surjective f)
      (fun {A B : Type} (f : A → B) => Injective f) :=
    ⟨fun _ h => ⟨h.2, h.1⟩, fun _ _ h g => g.comp h, fun _ _ h g => g.comp h, 
      fun f => ⟨_, Set.rangeFactorization f, Subtype.val, Set.rangeFactorization_surjective, Subtype.val_injective, rfl⟩,
      fun _ _ h g => K (.inr g) (.inl h)⟩
  have d : IsOFS (fun {A B : Type} (_ : A → B) => Nonempty B → Nonempty A)
      (fun {A B : Type} (f : A → B) => Bijective f ∨ IsEmpty A) := by
    refine ⟨fun f h => ⟨fun ⟨b⟩ => ⟨(h.2 b).choose⟩, .inl h⟩, fun _ _ h g => h ∘ g, fun f g h i => ?_, fun {A B} f => ?_, fun l r h i u => ?_⟩
    · obtain h | h := h
      · exact i.imp (·.comp h) fun h => ⟨h.1 ∘ f⟩
      · exact .inr h
    · by_cases h : Nonempty A
      · exact ⟨_, f, id, fun _ => h, .inl bijective_id, rfl⟩
      · exact ⟨_, id, f, id, .inr (not_nonempty_iff.1 h), rfl⟩
    · obtain i | i := i
      · exact K (.inr i.1) (.inr i) u
      · have := u.isEmpty
        exact K (.inl isEmptyElim) (.inl fun b => (isEmptyElim (h ⟨b⟩).some)) u
  refine ⟨fun L R h => ?_, a, b, c, d⟩
  have H {A B X Y : Type} := @h.2.2.2.2 A B X Y
  by_cases i : ∀ A B (l : A → B), L l → Nonempty B → Nonempty A
  · by_cases j : ∀ A B (l : A → B), R l → Injective l
    · by_cases k : ∀ A B (l : A → B), L l → Surjective l
      · exact .inr (.inr (.inl (M h c k j)))
      · refine .inr (.inr (.inr (M h d i fun X Y r q => ?_)))
        simp only [Surjective] at k
        push Not at k
        obtain ⟨A, B, l, p, b, k⟩ := k
        refine or_iff_not_imp_right.2 fun e => ⟨j _ _ _ q, fun y => ?_⟩
        obtain ⟨x⟩ := not_isEmpty_iff.1 e
        obtain ⟨d, ⟨_, z⟩, _⟩ := H _ _ p q (fun _ => x) (fun t => if t = b then y else r x) (by ext; simp [k])
        exact ⟨d b, by simpa using congrFun z b⟩
    · suffices q : ∀ A B (l : A → B), L l → Bijective l from .inr (.inl fun A B f => by simpa using M h b q (by simp) A B f)
      intro A B l p
      simp only [Injective] at j
      push Not at j
      obtain ⟨X, Y, r, q, x, y, j, n⟩ := j
      refine ⟨fun s t e => ?_, fun s => ?_⟩
      · obtain ⟨d, ⟨z, _⟩, _⟩ := H _ _ p q (fun t => if t = s then x else y) (fun _ => r x) (by ext; simp [apply_ite r, j])
        have := congrFun z s
        have := congrFun z t
        grind
      · have := congrFun ((H _ _ p q (fun _ => x) (fun _ => r x) rfl).unique (y₁ := fun _ => x) (y₂ := fun t => if t ∈ Set.range l then x else y) ⟨rfl, rfl⟩ ⟨by ext; simp, by ext; simp [apply_ite r, j]⟩) s
        grind
  · suffices q : ∀ A B (l : A → B), R l → Bijective l from .inl fun A B f => by simpa using M h a (by simp) q A B f
    intro X Y r q
    push Not at i
    obtain ⟨A, B, l, p, ⟨b⟩, i⟩ := i
    refine ⟨fun x y e => ?_, fun y => ?_⟩
    · exact congrFun ((H _ _ p q i.elim (fun _ => r x) (funext i.elim)).unique (y₁ := fun _ => x) (y₂ := fun _ => y) ⟨funext i.elim, rfl⟩ ⟨funext i.elim, by simp [e]; rfl⟩) b
    · obtain ⟨d, ⟨_, z⟩, _⟩ := H _ _ p q i.elim (fun _ => y) (funext i.elim)
      exact ⟨d b, congrFun z b⟩
