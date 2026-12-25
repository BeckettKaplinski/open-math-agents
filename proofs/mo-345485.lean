import OMAStatements.S_mo_345485
import Mathlib

-- One lemma (clos) covers coproducts and coequalizers: the diagram shape is the full comma category over the apex.
open OMA.S_mo_345485

lemma epi {C : SmallCat} {K E X a b p} (h : IsCoequalizer C (K := K) (E := E) (X := X) a b p) : IsEpi C p := fun u v e =>
  (h.2 _ (C.comp u p) (by rw [C.comp_assoc, C.comp_assoc, h.1])).unique rfl e.symm

lemma pre {C : SmallCat} {F K E X a b p q} (h : IsCoequalizer C (K := K) (E := E) (X := X) a b p) (e : IsEpi C (X := F) q) :
    IsCoequalizer C (C.comp a q) (C.comp b q) p :=
  ⟨by rw [← C.comp_assoc, ← C.comp_assoc, h.1], fun Z f i => h.2 Z f (e _ _ (by simpa only [C.comp_assoc] using i))⟩

lemma clos {C : SmallCat} {G X} {I : Type} (F : I → C.Obj) (h : ∀ i, ColimClosure C G (F i)) (L : ∀ i, C.Hom (F i) X)
    (u : ∀ Z (d : ∀ i, C.Hom (F i) Z), (∀ i j f, C.comp (L j) f = L i → C.comp (d j) f = d i) → ∃! u, ∀ i, C.comp u (L i) = d i) : ColimClosure C G X :=
  .colim (I := ⟨I, fun i j => {f // C.comp (L j) f = L i}, fun _ => ⟨_, C.comp_id _⟩, fun g f => ⟨C.comp g.1 f.1, by rw [← C.comp_assoc, g.2, f.2]⟩,
    fun _ => Subtype.ext (C.id_comp _), fun _ => Subtype.ext (C.comp_id _), fun _ _ _ => Subtype.ext (C.comp_assoc ..)⟩)
    ⟨F, Subtype.val, fun _ => rfl, fun _ _ => rfl⟩ h ⟨⟨L, Subtype.property⟩, fun Z d => u Z d.leg fun _ _ f e => d.comm ⟨f, e⟩⟩

lemma gen {C G} (h : HasEffectiveEpiGen C G) : IsTwoStepColimGen C G ∧ IsColimGenerator C G := by
  have H : IsTwoStepColimGen C G := fun X => by
    obtain ⟨E, p, e, K, a, b, _, i⟩ := h X
    obtain ⟨F, q, f, _, _, _, _, j⟩ := h K
    exact ⟨F, E, _, _, p, f, e, pre i (epi j)⟩
  have c {E} : IsCoprodOf C G E → ColimClosure C G E := fun ⟨I, F, h, i, u⟩ => clos F (fun j => .base (h j)) i fun Z d _ => u Z d
  refine ⟨H, fun X => ?_⟩
  obtain ⟨F, E, a, b, p, f, e, i, u⟩ := H X
  refine clos (fun i => cond i E F) (fun i => by cases i; exacts [c f, c e]) (fun | true => p | false => C.comp p a) fun Z d g => ?_
  obtain ⟨v, w, x⟩ := u Z (d true) ((g false true a rfl).trans (g false true b i.symm).symm)
  exact ⟨v, fun | true => w | false => by rw [← C.comp_assoc, w]; exact g false true a rfl, fun y z => x y (z true)⟩

lemma hc {A} {R : A → A → Type} {f g k l : A} (a : f = k) (b : g = l) (x : R f g) : HEq (hom2Cast a b x) x := by
  cases a; cases b; rfl

lemma wh (B : Strict2Cat) {W X Y Z u v} (γ : B.Hom2 (x := Y) (y := Z) u v) (p : B.Hom1 X Y) (a : B.Hom1 W X) :
    HEq (B.rwhisker (B.rwhisker γ p) a) (B.rwhisker γ (B.comp1 p a)) := by
  rw [← B.rwhisker_comp1]
  exact hc ..

lemma epi2 {B : Strict2Cat} {K E X a b p} (h : Is2Coequalizer B (K := K) (E := E) (X := X) a b p) : Is2Epi B p := by
  obtain ⟨h, i, j⟩ := h
  refine ⟨fun u v e => (i _ (B.comp1 u p) (by rw [B.comp1_assoc, B.comp1_assoc, h])).unique rfl e.symm,
    fun α β e => (j _ _ _ (B.rwhisker α p) (eq_of_heq ?_)).unique rfl e.symm⟩
  refine (hc ..).trans ((wh ..).trans (.trans ?_ ((hc ..).trans (wh ..)).symm))
  rw [h]

lemma pre2 {B : Strict2Cat} {F K E X a b p q} (h : Is2Coequalizer B (K := K) (E := E) (X := X) a b p) (e : Is2Epi B (X := F) q) :
    Is2Coequalizer B (B.comp1 a q) (B.comp1 b q) p := by
  obtain ⟨h, i, j⟩ := h
  refine ⟨by rw [← B.comp1_assoc, ← B.comp1_assoc, h], fun Z f k => i Z f (e.1 _ _ (by simpa only [B.comp1_assoc] using k)),
    fun Z u v α k => j Z u v α (eq_of_heq ((hc ..).trans (.trans ?_ (hc ..).symm)))⟩
  have w {s t s' t'} (β : B.Hom2 (x := K) (y := Z) s t) (γ : B.Hom2 s' t') (m : s = s') (n : t = t') (l : HEq (B.rwhisker β q) (B.rwhisker γ q)) : HEq β γ := by
    subst m n
    exact heq_of_eq (e.2 _ _ (eq_of_heq l))
  refine w _ _ (by rw [B.comp1_assoc, h, B.comp1_assoc]) (by rw [B.comp1_assoc, h, B.comp1_assoc]) ((wh ..).trans (.trans ?_ (wh ..).symm))
  exact (hc ..).symm.trans ((heq_of_eq k).trans (hc ..))

lemma gen2 {B G} (h : HasEffective2EpiGen B G) : IsTwoStep2ColimGen B G ∧ Is2ColimGenerator B G := by
  have H : IsTwoStep2ColimGen B G := fun X => by
    obtain ⟨E, p, e, K, a, b, _, i⟩ := h X
    obtain ⟨F, q, f, _, _, _, _, j⟩ := h K
    exact ⟨F, E, _, _, p, f, e, pre2 i (epi2 j)⟩
  refine ⟨H, fun X => ?_⟩
  obtain ⟨F, E, a, b, p, ⟨_, f, i, j⟩, ⟨_, g, k, l⟩, h⟩ := H X
  exact .coeq2 a b p (.coprod2 f (fun x => .base (i x)) j) (.coprod2 g (fun x => .base (k x)) l) h

lemma fin2 : HasEffective2EpiGen finSetBool2Cat fun n : ℕ => n = 1 := fun n =>
  ⟨n, id, ⟨Fin n, fun _ => (1 : ℕ), fun _ => rfl, fun i _ => i, fun Z f => ⟨fun i => f i 0, fun i => funext fun j => by rw [Subsingleton.elim j 0]; rfl, fun u h => funext fun i => congrFun (h i) 0⟩,
    fun Z u v α => ⟨⟨⟨funext fun i => congrFun (α i).1.down 0⟩, fun i => (α i).2 0⟩, fun i => Prod.ext (Subsingleton.elim _ _) (funext fun j => by rw [Subsingleton.elim j 0]; rfl),
      fun γ h => Prod.ext (Subsingleton.elim _ _) (funext fun i => congrFun (congrArg Prod.snd (h i)) 0)⟩⟩,
    n, id, id, ⟨rfl, fun T a b h => ⟨a, ⟨rfl, h⟩, fun _ h => h.1⟩⟩, rfl, fun Z f _ => ⟨f, rfl, fun _ h => h⟩, fun Z u v α _ => ⟨α, rfl, fun _ h => h⟩⟩

lemma fin1 : HasEffectiveEpiGen finSetCat fun n : ℕ => n = 1 := fun n =>
  let ⟨E, p, ⟨I, F, h, i, u, _⟩, K, a, b, k, q, c, _⟩ := fin2 n
  ⟨E, p, ⟨I, F, h, i, u⟩, K, a, b, k, q, c⟩

lemma walk {b} (h : ColimClosure walkingArrowCat (· = false) b) : b = false := by
  induction h with
  | base h => exact h
  | @colim I D X h c i =>
    obtain ⟨c, h⟩ := c
    obtain ⟨u, -⟩ := h false ⟨fun j => ⟨fun k => (i j).symm.trans k⟩, fun _ => rfl⟩
    exact Bool.eq_false_iff.2 fun h => by simpa using u.down h

theorem OMA.solution : type_of% @OMA.S_mo_345485.main := by
  have n : ¬IsColimGenerator walkingArrowCat (· = false) := fun h => by simpa using walk (h true)
  exact ⟨fun C E X p ⟨_, _, _, _, h⟩ => epi h, fun _ _ _ _ _ _ _ _ _ => pre, fun _ _ => gen, fun C E X p ⟨_, _, _, _, h⟩ => epi2 h, fun _ _ _ _ _ _ _ _ _ => pre2,
    fun _ _ => gen2, ⟨fin1, (gen fin1).2⟩, ⟨⟨(1 : ℕ), id, ⟨⟨rfl⟩, fun _ => true⟩, ⟨⟨rfl⟩, fun _ => false⟩, fun h => by simpa using congrFun (congrArg Prod.snd h) 0⟩, fin2, (gen2 fin2).2⟩,
    fun X => ⟨false, ⟨nofun⟩, ⟨Unit, fun _ => false, fun _ => rfl, fun _ => ⟨nofun⟩, fun Z f => ⟨f (), fun _ => rfl, fun _ h => h ()⟩⟩, fun _ _ _ => Subsingleton.elim (α := PLift _) _ _⟩, fun h => n (gen h).2, n⟩
