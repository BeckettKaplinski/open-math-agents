import OMAStatements.S_mo_264294
import Mathlib

-- One reindexing construction (un) out of a simplex shape with an arbitrary relation serves both directions:
-- the shape is the ordered sum of two copies of [n], and J / cut identify it with [2n+1].
open OMA.S_mo_264294

variable {C : SmallCat} {n m : ℕ}

abbrev J (a : Fin (n+1) ⊕ Fin (n+1)) : Fin (2*n+1+1) := a.elim (fun i : Fin (n+1) => ⟨n-i, by omega⟩) fun i : Fin (n+1) => ⟨n+1+i, by omega⟩
def cut (k : Fin (2*n+1+1)) : Fin (n+1) ⊕ Fin (n+1) :=
  if h : k.1 ≤ n then .inl ⟨n-k, by omega⟩ else .inr ⟨k-(n+1), by omega⟩
lemma jc (i : Fin (2*n+1+1)) : J (cut i) = i := by
  unfold cut; split <;> ext1 <;> simp <;> omega
abbrev rel (a b : Fin (n+1) ⊕ Fin (n+1)) := (J a).1 ≤ (J b).1

structure N (C : SmallCat) {A : Type} (r : A → A → Prop) where
  o : A → C.Obj
  m : ∀ {a b}, r a b → C.Hom (o a) (o b)
  i : ∀ a h, m h = C.id (o a)
  c : ∀ {a b c} (h : r a b) (g : r b c) k, m k = C.comp (m h) (m g)

def un {A} {r : A → A → Prop} (f : N C r) (e : Fin (m+1) ⊕ Fin (m+1) → A) (h : ∀ a b, rel a b → r (e a) (e b)) : NerveSimplex (twArrCat C) m where
  obj i := ⟨f.o (e (.inl i)), f.o (e (.inr i)), f.m (h _ _ (by simp; omega))⟩
  map {i j} g := ⟨f.m (h _ _ (by simp; omega)), f.m (h _ _ (by simpa)), by dsimp; rw [← f.c _ _ (h _ _ (by simp; omega)), ← f.c]⟩
  map_id i := by simp [twArrCat, f.i]
  map_comp h g := by simp [twArrCat]; exact ⟨f.c .., f.c ..⟩

lemma uc {A} {r : A → A → Prop} (f : N C r) {e e' : Fin (m+1) ⊕ Fin (m+1) → A} (h) (k : e = e') : un f e h = un f e' (k ▸ h) := by
  cases k; rfl

def sm (t : NerveSimplex (twArrCat C) n) : N C (rel (n := n)) where
  o a := a.elim (fun i => (t.obj i).1) fun i => (t.obj i).2
  m {a b} h := match a, b with
  | .inl i, .inl j => (t.map (by simp at h; omega)).u
  | .inr i, .inr j => (t.map (by simpa using h)).v
  | .inl i, .inr j => C.comp (C.comp (t.map (i := 0) i.1.zero_le).u (t.obj 0).mor) (t.map j.1.zero_le).v
  | .inr i, .inl j => by simp at h; omega
  i a _ := by
    cases a
    exacts [congrArg TwHom.u (t.map_id _), congrArg TwHom.v (t.map_id _)]
  c := by
    rintro (i | i) (j | j) (k | k) h g l <;> simp at h g l <;> try omega
    · exact congrArg TwHom.u (t.map_comp ..)
    · have := congrArg TwHom.u (t.map_comp (i := 0) (k := i) j.1.zero_le (by omega))
      simp_all [twArrCat, C.comp_assoc]
    · have := congrArg TwHom.v (t.map_comp (i := 0) (k := k) j.1.zero_le (by omega))
      simp_all [twArrCat, C.comp_assoc]
    · exact congrArg TwHom.v (t.map_comp ..)

def fl (t : NerveSimplex (twArrCat C) n) : NerveSimplex C (2*n+1) where
  obj k := (sm t).o (cut k)
  map h := (sm t).m (by simpa [jc])
  map_id _ := (sm t).i ..
  map_comp _ _ := (sm t).c ..
def nr (f : NerveSimplex C m) : N C (fun i j : Fin (m+1) => i.1 ≤ j.1) :=
  ⟨f.obj, f.map, fun i _ => f.map_id i, fun h g _ => f.map_comp h g⟩

def uf (f : NerveSimplex C (2*n+1)) : NerveSimplex (twArrCat C) n :=
  un (nr f) J fun _ _ => id

lemma ne {D : SmallCat} {f g : NerveSimplex D m} (o : f.obj = g.obj)
    (h : ∀ (i j : Fin (m+1)) (h : i.1 ≤ j.1), HEq (f.map h) (g.map h)) : f = g := by
  cases f; cases g; cases o
  congr
  ext
  exact eq_of_heq (h ..)

lemma q1 (f : NerveSimplex C (2*n+1)) : fl (uf f) = f := by
  have o : ∀ a i, J a = i → (sm (uf f)).o a = f.obj i := by rintro (a | a) _ rfl <;> rfl
  have : ∀ a b i j k (h : i.1 ≤ j.1), J a = i → J b = j → HEq ((sm (uf f)).m (a := a) (b := b) k) (f.map h) := by
    rintro (a | a) (b | b) _ _ k h rfl rfl
    · rfl
    · apply heq_of_eq
      change C.comp (C.comp (f.map _) (f.map _)) (f.map _) = _
      erw [← f.map_comp, ← f.map_comp]
    · simp at h; omega
    · rfl
  exact ne (funext fun i => o _ _ (jc i)) fun i j h => this _ _ _ _ _ _ (jc i) (jc j)

lemma q2 (t : NerveSimplex (twArrCat C) n) : uf (fl t) = t := by
  have o i : (sm t).m (by simp; omega : rel (.inl i) (.inr i)) = (t.obj i).mor := (t.map (i := 0) i.1.zero_le).comm
  refine (uc (sm t) (e := fun a => cut (J a)) (e' := id) (by simp [jc]) (funext ?_)).trans (ne (funext fun i => ?_) fun i j h => ?_)
  · rintro (a | a) <;> simp [cut, Fin.ext_iff] <;> omega
  · simp only [un, id, o]; rfl
  · have : ∀ M N (_ : M = (t.obj i).mor) (_ : N = (t.obj j).mor) p, HEq (⟨(t.map h).u, (t.map h).v, p⟩ : TwHom ⟨_, _, M⟩ ⟨_, _, N⟩) (t.map h) := by
      rintro _ _ rfl rfl _; rfl
    exact this _ _ (o i) (o j) _
lemma q3 {k} (a : MonoMap m k) (f : NerveSimplex C (2*k+1)) :
    uf ((simpTwArr (nerve C)).map a f) = (nerve (twArrCat C)).map a (uf f) := by
  refine uc (nr f) (e := fun s => (edgewiseMap a).fn (J s)) (e' := fun s => J (s.map a.fn a.fn)) (fun _ _ h => (edgewiseMap a).mono h) (funext ?_)
  rintro (i | i) <;> ext1 <;> simp [edgewiseMap, show m - (m - i.1) = i by omega, show ¬ m + 1 + i.1 ≤ m by omega]

theorem OMA.solution : type_of% @OMA.S_mo_264294.main := 
  ⟨fun C => ⟨fun n => (⟨uf, fl, q1, q2⟩ : NerveSimplex C _ ≃ _).symm, fun a x => (Equiv.symm_apply_eq _).2 ((q3 a _).trans (congrArg _ (q2 x))).symm⟩,
   fun C d _ _ _ _ _ _ => ⟨strictToHtpy C, fun a => ⟨a.u, a.v, by rw [← a.h_src, d _ _ a.h, SSet1.d1_s0, a.h_tgt]⟩, fun _ => rfl, fun ⟨u, v, h, p, q⟩ => by subst q; simp [strictToHtpy, ← d _ _ h]⟩,
  ⟨(nomatch ·.3), ⟨⟨⟩, ⟨⟩, none, rfl, rfl⟩, fun h => (h ⟨⟨⟩, ⟨⟩, none, rfl, rfl⟩).elim (nomatch ·.3)⟩, ⟨false, false, ⟨⟩⟩, ⟨false, true, ⟨⟩⟩, ⟨⟨⟩, ⟨⟩, rfl⟩, nofun⟩
