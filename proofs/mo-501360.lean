import OMAStatements.S_mo_501360
import Mathlib

-- Credit: @pankajarm
-- Idea: separatedness is one unique-factorization condition E. The counterexample is an honest line with doubled
-- origin over the opens of a point: sections over T are maps T -> Bool, covered by its two constant sections.

open OMA.S_mo_501360

def E {C : SiteData} {F G : PSh C} (f : PShHom F G) := ∀ T (x y : F.sec T), f.app x = f.app y →
  ∃ S, ∃ p : C.Hom S T, C.IsClosedImm p ∧ F.res p x = F.res p y ∧
    ∀ U (u : C.Hom U T), F.res u x = F.res u y → ∃! a, C.comp a p = u

lemma X {C : SiteData} {F G H : PSh C} {f : PShHom F H} {g : PShHom G H} {T} {s t : (fiberProd f g).sec T}
    (h : s.1.1 = t.1.1) (i : s.1.2 = t.1.2) : s = t := Subtype.ext (Prod.ext h i)

lemma e {C : SiteData} {F G : PSh C} (f : PShHom F G) : IsSeparated f ↔ E f := by
  constructor
  · intro h T x y i
    obtain ⟨S, p, c, l, j, u⟩ := h T ⟨(x, y), i⟩
    obtain rfl : l = F.res p x := congrArg (·.1.1) j
    refine ⟨S, p, c, congrArg (·.1.2) j, fun U v k => ?_⟩
    obtain ⟨a, m, n⟩ := u U v (F.res v x) (X rfl k)
    exact ⟨a, m.1, fun b o => n b o (by rw [← F.res_comp, o])⟩
  · intro h T s
    obtain ⟨S, p, c, j, u⟩ := h T _ _ s.2
    refine ⟨S, p, c, _, X rfl j, fun U v x k => ?_⟩
    obtain rfl : x = F.res v s.1.1 := congrArg (·.1.1) k
    obtain ⟨a, rfl, n⟩ := u U v (congrArg (·.1.2) k)
    exact ⟨a, ⟨rfl, (F.res_comp ..).symm⟩, fun b o _ => n b o⟩

lemma B {C : SiteData} {F G H : PSh C} {f : PShHom F G} (g : PShHom H G) (h : E f) : E (fiberProdSnd f g) :=
  fun T x y i =>
    have ⟨S, p, c, k, u⟩ := h T x.1.1 y.1.1 (x.2.trans ((congrArg g.app i).trans y.2.symm))
    ⟨S, p, c, X k (congrArg (H.res p) i), fun U v j => u U v (congrArg (·.1.1) j)⟩

def D : SiteData where
  Obj := Prop
  Hom X Y := PLift (X → Y)
  id _ := ⟨id⟩
  comp f g := ⟨g.1 ∘ f.1⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  IsOpenImm _ := True
  IsClosedImm {X Y} _ := X = Y
  open_id _ := ⟨⟩
  closed_comp := .trans
  IsCover {T _} c := T → ∃ i, (c i).1
  cover_id _ h := ⟨⟨⟩, h⟩

def L : PSh D where
  sec T := T → Bool
  res f s := s ∘ f.1
  res_id _ := rfl
  res_comp _ _ _ := rfl

theorem OMA.solution : type_of% @OMA.S_mo_501360.main := by
  simp only [IsLocallySeparated, e]
  refine ⟨fun C F G H f g h T x y i => h T x y (congrArg g.app i), fun _ _ _ _ h T x y _ => h T x y rfl,
    fun _ _ _ _ ⟨c, h⟩ => ⟨c, fun i T x y _ => h i T x y rfl⟩,
    fun C F _ _ h => ⟨⟨Unit, fun _ => F, fun _ => ⟨id, fun _ _ => rfl⟩, fun _ T s => ⟨T, _, C.open_id T, s, (F.res_id s).symm,
      fun U u x h => ⟨u, ⟨C.comp_id u, h.symm⟩, fun a h _ => (C.comp_id a).symm.trans h⟩⟩,
      fun T s => ⟨_, _, C.cover_id T, fun _ => ⟨(), s, (F.res_id s).symm⟩⟩⟩, fun _ => h⟩,
    fun _ _ _ _ _ g => B g, ?_, ?_, fun _ _ _ _ _ g ⟨c, h⟩ => ⟨c, fun i T x y k => h i T x y (congrArg g.app k)⟩, D, L, ?_, ?_⟩
  · intro C F G K f g ⟨c, h⟩
    refine ⟨⟨c.Idx, fun i => fiberProd (pshComp (c.map i) f) g, fun i => ⟨fun q => ⟨((c.map i).app q.1.1, q.1.2), q.2⟩,
      fun u q => X ((c.map i).nat u q.1.1) rfl⟩, fun i T s => ?_, fun T s => ?_⟩, fun i => B g (h i)⟩
    · obtain ⟨S, p, o, l, k, u⟩ := c.rep_open i T s.1.1
      refine ⟨S, p, o, ⟨(l, K.res p s.1.2), by simp [pshComp, k, f.nat, s.2, g.nat]⟩, X k rfl, fun U v x j => ?_⟩
      obtain ⟨a, ⟨rfl, m⟩, n⟩ := u U v x.1.1 (congrArg (·.1.1) j)
      exact ⟨a, ⟨rfl, X m ((K.res_comp ..).symm.trans (congrArg (·.1.2) j).symm)⟩, fun b y z => n b y (congrArg (·.1.1) z)⟩
    · obtain ⟨ι, w, o, k⟩ := c.covers T s.1.1
      exact ⟨ι, w, o, fun a => have ⟨i, x, y⟩ := k a; ⟨i, ⟨(x, K.res _ s.1.2), by simp [pshComp, y, f.nat, s.2, g.nat]⟩, X y rfl⟩⟩
  · intro C F G H f g h i T x y j
    obtain ⟨S, p, c, k, u⟩ := i T (f.app x) (f.app y) j
    obtain ⟨R, q, d, l, w⟩ := h S (F.res p x) (F.res p y) (by rw [f.nat, f.nat, k])
    refine ⟨R, C.comp q p, C.closed_comp d c, by rw [F.res_comp, F.res_comp, l], fun U v m => ?_⟩
    obtain ⟨a, rfl, n⟩ := u U v (by rw [← f.nat, m, f.nat])
    obtain ⟨b, rfl, o⟩ := w U a (by rw [← F.res_comp, m, F.res_comp])
    exact ⟨b, (C.comp_assoc ..).symm, fun t z => o t (n _ ((C.comp_assoc ..).trans z))⟩
  · exact ⟨⟨Bool, fun _ => terminalPSh D, fun i => ⟨fun _ _ => i, fun _ _ => rfl⟩,
      fun i T s => ⟨∃ h, i = s h, ⟨fun h => h.1⟩, ⟨⟩, (), funext fun h => h.2, fun U u _ k => ⟨⟨fun z => ⟨u.1 z, congrFun k z⟩⟩, ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩⟩,
      fun T s => ⟨PLift T, fun _ => ⟨T, D.id T⟩, fun h => ⟨⟨h⟩, h⟩, fun h => ⟨s h.1, (), rfl⟩⟩⟩, fun _ T _ _ _ => ⟨T, D.id T, rfl, rfl, fun U u _ => ⟨u, rfl, fun _ h => h⟩⟩⟩
  · intro h
    have ⟨_, _, h, k, _⟩ := h True (fun _ => true) (fun _ => false) rfl
    cases congrFun k (Eq.mpr h ⟨⟩)
