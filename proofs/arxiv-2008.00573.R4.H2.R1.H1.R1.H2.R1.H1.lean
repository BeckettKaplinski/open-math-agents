import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1

/-!
# The marked degree-three-through-five box

Normalize the counts up to exchange of colors. Six repeatable
groups leave finitely many profiles. Most are realized by scripts
at the two-slot boundary, and the remaining seven profiles by
direct signed certificates. This uses gp10's strip checker, gp1's
duality lemma and the flag predicates of xa1 (#400782).
-/

namespace Flux
open Finset
def wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ := fun {_} [_] a i => (if a false=i then 1 else 0)+(if a true=i then 1 else 0)
def W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop := fun {V F} [_] [_] L C =>
    (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r∈L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b, z (r.1 b) (r.2 false)=z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j=z i k) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b, z (r.1 false) (r.2 b)=z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j=z k j) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b c, z (r.1 b) (r.2 c)=z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j=z k l)

abbrev Rect (V F : Type) := (Bool → V) × (Bool → F)
def O {V F : Type} (L : List (Rect V F)) : Prop :=
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
def P (x y : ℕ) (I J : Multiset ℕ) : Prop :=
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List (Rect V F)) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧ W L C ∧ O L

variable {V F : Type} (L : List (Rect V F))
abbrev Side := Fin L.length × Bool × Bool
def cell (a : Side L) : V × F := ((L.get a.1).1 a.2.1,(L.get a.1).2 a.2.2)
def present (x : V) (y : F) := ∃ a, cell L a = (x,y)
theorem splitList {α : Type} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ i, f (l.get i) := by
  have h : univ.val.map (f ∘ l.get) = (l.map f : Multiset ℕ) := by
    rw [← List.toFinset_finRange,List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange _)]
    have u : List.map (f ∘ l.get) (List.finRange l.length) = l.map f := by
      rw [← List.ofFn_eq_map,← List.map_ofFn,List.ofFn_get]
    exact congrArg (fun a : List ℕ => (a : Multiset ℕ)) u
  exact (congrArg Multiset.sum h).symm

structure Pairing (T : List (Rect V F)) where
  mate : Side T → Side T
  inv : Function.Involutive mate
  same : ∀ a, cell T (mate a) = cell T a
  up : Side T → Bool
  turn : ∀ a, up (mate a) = !up a

theorem evenCells [DecidableEq V] [DecidableEq F] {L : List (Rect V F)} (D : Pairing L) (x : V) (y : F) :
    Even (L.map fun r => wt r.1 x * wt r.2 y).sum := by
  let w : Side L → ℕ := fun a => if cell L a = (x,y) then 1 else 0
  have h : (L.map fun r => wt r.1 x * wt r.2 y).sum = ∑ a, w a := by
    rw [splitList,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,w,cell,Prod.mk.injEq,wt]
    by_cases u : (L.get i).1 false = x <;> by_cases v : (L.get i).1 true = x <;>
      by_cases a : (L.get i).2 false = y <;> by_cases b : (L.get i).2 true = y <;>
      simp only [u,v,a,b] <;> simp
  rw [h]
  let u : Side L → ℕ := fun a => if D.up a then w a else 0
  refine ⟨∑ a, u a, ?_⟩
  calc
    _ = ∑ a, (u (D.mate a) + u a) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [u,w,D.turn,D.same]
      cases D.up a <;> simp
    _ = _ := by
      rw [sum_add_distrib]
      exact congrArg (· + ∑ a, u a) (Equiv.sum_comp (D.inv.toPerm _) u)

theorem pairing {α β : Type} [Fintype α] (f : α → β) (g : β → β)
    (inv : Function.Involutive g) (up : β → Bool) (flip : ∀ a, up (g a) = !up a)
    (counts : univ.val.map f = univ.val.map (g ∘ f)) :
    ∃ b : α → α, Function.Involutive b ∧ ∀ a, f (b a) = g (f a) := by
  classical
  have hh (k : β) : Fintype.card {a // f a = k} = Fintype.card {a // (g ∘ f) a = k} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have hc := congrArg (Multiset.count k) counts
    rw [Multiset.count_map,Multiset.count_map] at hc
    simp only [eq_comm (a := k)] at hc
    exact hc
  let e := Equiv.ofFiberEquiv (f := f) (g := g ∘ f)
    (fun k => Fintype.equivOfCardEq (hh k))
  have he (a : α) : g (f (e a)) = f a :=
    (Fintype.equivOfCardEq (hh (f a)) ⟨a,rfl⟩).property
  have hf (a : α) : f (e a) = g (f a) := by rw [← he a,inv]
  have hk (a : α) : f (e.symm a) = g (f a) := by
    simpa using (he (e.symm a)).symm
  let b (a : α) := if up (f a) then e a else e.symm a
  have hb (a : α) : f (b a) = g (f a) := by unfold b; split <;> first | exact hf a | exact hk a
  refine ⟨b,?_,hb⟩
  intro a
  have h : up (f (b a)) = !up (f a) := by rw [hb,flip]
  change (if up (f (b a)) then e (b a) else e.symm (b a)) = a
  rw [h]
  cases u : up (f a) <;> simp [b,u]

def bag {α β : Type} (t : List α) (f : α → Multiset β) : Multiset β :=
  (t.map f).sum
@[simp] theorem bag_append {α β : Type} (a b : List α) (f : α → Multiset β) :
    bag (a++b) f = bag a f + bag b f := by simp [bag]

theorem asSum {α β : Type} [Fintype α] (f : α → β) :
    univ.val.map f = ∑ a, ({f a} : Multiset β) := by
  change _ = (univ.val.map _).sum
  generalize (@univ α _).val = m
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m h => simp [h]

theorem bagSum {α β : Type} (t : List α) (f : α → Multiset β) :
    bag t f = ∑ i, f (t.get i) := by
  have h : univ.val.map (f ∘ t.get) = (t.map f : Multiset (Multiset β)) := by
    rw [← List.toFinset_finRange,List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange _)]
    have u : List.map (f ∘ t.get) (List.finRange t.length) = t.map f := by
      rw [← List.ofFn_eq_map,← List.map_ofFn,List.ofFn_get]
    exact congrArg (fun a : List (Multiset β) => (a : Multiset (Multiset β))) u
  exact (congrArg Multiset.sum h).symm

structure Tile (V F : Type) where
  rect : Rect V F
  pin : Bool → Bool → ℕ × Bool

abbrev Key (V F : Type) := (V × F) × ℕ
abbrev Signed (V F : Type) := Key V F × Bool
def rev (s : Signed V F) : Signed V F := (s.1, !s.2)
@[simp] theorem revrev (s : Signed V F) : rev (rev s) = s := by simp [rev]
namespace Tile
variable (q : Tile V F)
def port (b c : Bool) : Signed V F :=
  (((q.rect.1 b,q.rect.2 c),(q.pin b c).1),(q.pin b c).2)
def ports : Multiset (Signed V F) := univ.val.map fun p : Bool × Bool => q.port p.1 p.2
def col (ink : Key V F → Bool) (b c : Bool) : Bool :=
  if (q.port b c).2 then ink (q.port b c).1 else !(ink (q.port b c).1)
def legal (ink : Key V F → Bool) : Prop :=
  (∀ b, q.col ink b true ≠ q.col ink b false) ∧ (∀ c, q.col ink true c ≠ q.col ink false c)
end Tile

variable (T : List (Tile V F))
def board := T.map Tile.rect
def ix : Fin (board T).length ≃ Fin T.length := finCongr (List.length_map ..)
def code (a : Side (board T)) := (T.get (ix T a.1)).port a.2.1 a.2.2
theorem code_cell (a : Side (board T)) : (code T a).1.1 = cell (board T) a := by
  have h : a.1.val < (T.map Tile.rect).length := a.1.isLt
  change _ = (((T.map Tile.rect)[a.1.val]'h).1 a.2.1,((T.map Tile.rect)[a.1.val]'h).2 a.2.2)
  rw [List.getElem_map]
  rfl
theorem accounting : univ.val.map (code T) = bag T Tile.ports := by
  rw [asSum,Fintype.sum_prod_type,bagSum,← Equiv.sum_comp (ix T)]
  apply sum_congr rfl
  intro i _
  rw [Tile.ports,asSum]
  rfl

def Shut : Prop :=
  (bag T Tile.ports).Nodup ∧ bag T Tile.ports = (bag T Tile.ports).map rev

theorem ink_exists (h : Shut T) (ho : ¬ O (board T)) :
    ∃ ink, ∀ q ∈ T, Tile.legal q ink := by
  classical
  rw [Shut,← accounting] at h
  have inj : Function.Injective (code T) :=
    fun a b => (Multiset.nodup_map_iff_inj_on univ.nodup).mp h.1 a (mem_univ _) b (mem_univ _)
  obtain ⟨f,hf,eq⟩ := pairing (code T) rev revrev Prod.snd (fun _ => rfl) (by
    rw [← Multiset.map_map]; exact h.2)
  have same (a) : cell (board T) (f a) = cell (board T) a := by
    rw [← code_cell,← code_cell,eq]; rfl
  have free (a) : f a ≠ a := by
    intro ha
    have := congrArg Prod.snd (eq a)
    rw [ha] at this
    simp [rev] at this
  have H : ∃ s : Side (board T) → Bool,
      (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
      (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, f a ≠ a → s (f a) ≠ s a := by
    by_contra he
    exact ho ⟨f,hf,same,he⟩
  obtain ⟨s,sr,sc,sf⟩ := H
  let ink := fun k : Key V F => decide (∃ a, code T a = (k,true) ∧ s a = true)
  have up (a) (ha : (code T a).2 = true) : ink (code T a).1 = s a := by
    apply Bool.eq_iff_iff.mpr
    simp only [ink,decide_eq_true_eq]
    constructor
    · rintro ⟨b,hb,hs⟩
      have e : b = a := inj (hb.trans (Prod.ext rfl ha.symm))
      exact e ▸ hs
    · intro hs
      exact ⟨a,Prod.ext rfl ha,hs⟩
  have read (a) : (if (code T a).2 then ink (code T a).1 else !(ink (code T a).1)) = s a := by
    split
    · exact up _ ‹_›
    · have hfa : (code T (f a)).2 = true := by rw [eq]; simp_all only [rev,Bool.not_eq_true']
      have e := up (f a) hfa
      rw [eq] at e
      change ink (code T a).1 = _ at e
      rw [e]
      have := sf a (free a)
      cases u : s (f a) <;> cases v : s a <;> simp_all only [ne_eq,not_true_eq_false,Bool.not_false,Bool.not_true]
  refine ⟨ink,?_⟩
  intro q hq
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hq
  let j := (ix T).symm i
  have e (b c : Bool) : (T.get i).col ink b c = s (j,b,c) := by
    have H := read (j,b,c)
    simp only [code,j,Equiv.apply_symm_apply] at H
    exact H
  constructor
  · intro b; rw [e,e]; exact sr j b false
  · intro c; rw [e,e]; exact sc j false c

theorem Shut.even [DecidableEq V] [DecidableEq F] (h : Shut T) (x : V) (y : F) :
    Even ((board T).map fun r => wt r.1 x * wt r.2 y).sum := by
  rw [Shut,← accounting] at h
  obtain ⟨f,hf,eq⟩ := pairing (code T) rev revrev Prod.snd (fun _ => rfl) (by
    rw [← Multiset.map_map]; exact h.2)
  apply evenCells (L := board T) ⟨f,hf,?_,fun a => (code T a).2,?_⟩
  · intro a; rw [← code_cell,← code_cell,eq]; rfl
  · intro a; rw [eq]; rfl
/- The direction on a side is the direction of the exposed edge, both before
   and after the move. It is opposite to traversal around a consumed side. -/
abbrev Edge (V F : Type) := Key V F × Bool
def Edge.flip (e : Edge V F) : Edge V F := (e.1,!e.2)
def paint (t : Bool) (z : Key V F → Bool) (e : Edge V F) : Bool :=
  if t && !e.2 then !(z e.1) else z e.1
namespace Tile
variable (q : Tile V F)
def edge (b c : Bool) : Edge V F :=
  ((q.port b c).1, (q.port b c).2 == (b == c))
def flat (w : Edge V F → Bool) := ∀ b c, w (q.edge b c) = w (q.edge false false)
theorem flat_of_legal {z : Key V F → Bool} (h : q.legal z) : q.flat (paint true z) := by
  have e (b c : Bool) :
      paint true z (q.edge b c) = if b = c then q.col z b c else !(q.col z b c) := by
    have aux (k : Key V F) (s b c : Bool) :
        paint true z (k,s == (b == c)) =
        if b = c then (if s then z k else !(z k)) else !(if s then z k else !(z k)) := by
      cases b <;> cases c <;> cases s <;> simp [paint]
    exact aux _ _ b c
  intro b c
  have u := h.1 false
  have v := h.2 false
  have d := h.1 true
  rw [e,e]
  cases b <;> cases c <;>
    cases a : q.col z false false <;> cases b : q.col z true false <;>
    cases c : q.col z false true <;> cases d' : q.col z true true <;> simp_all
end Tile

variable {A E : Type}
structure Live (A E : Type) where
  id : A
  due : ℕ
  l : E
  r : E
structure Birth (A E : Type) where
  id : A
  deg : ℕ
  root : E
structure Corner (A E : Type) where
  id : A
  l : E
  r : E
def Live.cost (w : E → Bool) (x : Live A E) := if w x.l || w x.r then x.due else 0
def Birth.cost (w : E → Bool) (x : Birth A E) := if w x.root then x.deg else 0
def Corner.cost (w : E → Bool) (x : Corner A E) := if w x.l then 1 else (0 : ℕ)
def Live.gap (w p : E → Bool) (x : Live A E) := if w x.l = w x.r then 0 else 2 * x.due + (p x.l).toNat
def Live.bill [DecidableEq A] (a : A) (x : Live A E) := if x.id = a then x.due else 0
def Birth.bill [DecidableEq A] (a : A) (x : Birth A E) := if x.id = a then x.deg else 0
def Corner.bill [DecidableEq A] (a : A) (x : Corner A E) := if x.id = a then 1 else (0 : ℕ)
def total {α : Type} (M : Multiset α) (f : α → ℕ) := (M.map f).sum
@[simp] theorem total_add {α : Type} (M N : Multiset α) (f : α → ℕ) :
    total (M + N) f = total M f + total N f := by simp [total]
@[simp] theorem total_single {α : Type} (x : α) (f : α → ℕ) :
    total ({x} : Multiset α) f = f x := by simp [total]
@[simp] theorem total_zero {α : Type} (f : α → ℕ) :
    total 0 f = 0 := by simp [total]

variable [DecidableEq A]
abbrev Front (A E : Type) := Multiset (Live A E)
abbrev Born (A E : Type) := Multiset (Birth A E)
abbrev Spent (A E : Type) := Multiset (Corner A E)
def Sync (C : Spent A E) (w : E → Bool) := ∀ x ∈ C, w x.l = w x.r
structure Funds (X Y : Front A E) (B : Born A E) (C : Spent A E) : Prop where
  pay : ∀ a, total Y (Live.bill a) + total C (Corner.bill a) =
    total X (Live.bill a) + total B (Birth.bill a)
  cost : ∀ w, Sync C w → total Y (Live.cost w) + total C (Corner.cost w) ≤
    total X (Live.cost w) + total B (Birth.cost w)
  gap : ∀ w p, Sync C w → total Y (Live.gap w p) ≤ total X (Live.gap w p)

namespace Funds
variable {X Y Z U : Front A E} {B D : Born A E} {C G : Spent A E}
theorem append (h : Funds X Y B C) (k : Funds Y Z D G) : Funds X Z (B+D) (C+G) := by
  constructor
  · intro a; simp only [total_add]; have := h.pay a; have := k.pay a; omega
  · intro w hw
    simp only [total_add]
    have := h.cost w (fun x hx => hw x (Multiset.mem_add.mpr (.inl hx)))
    have := k.cost w (fun x hx => hw x (Multiset.mem_add.mpr (.inr hx)))
    omega
  · intro w p hw
    exact (k.gap w p (fun x hx => hw x (Multiset.mem_add.mpr (.inr hx)))).trans
      (h.gap w p (fun x hx => hw x (Multiset.mem_add.mpr (.inl hx))))
theorem join (h : Funds X Y B C) (k : Funds Z U D G) :
    Funds (X+Z) (Y+U) (B+D) (C+G) := by
  constructor
  · intro a; simp only [total_add]; have := h.pay a; have := k.pay a; omega
  · intro w hw
    simp only [total_add]
    have := h.cost w (fun x hx => hw x (Multiset.mem_add.mpr (.inl hx)))
    have := k.cost w (fun x hx => hw x (Multiset.mem_add.mpr (.inr hx)))
    omega
  · intro w p hw
    simp only [total_add]
    exact Nat.add_le_add (h.gap w p (fun x hx => hw x (Multiset.mem_add.mpr (.inl hx))))
      (k.gap w p (fun x hx => hw x (Multiset.mem_add.mpr (.inr hx))))
theorem idle (X : Front A E) : Funds X X 0 0 := by constructor <;> simp
theorem frame (h : Funds X Y B C) (Z : Front A E) :
    Funds (X+Z) (Y+Z) B C := by simpa using h.join (idle Z)

variable (a : A) (r : ℕ) (u v s t : E)
theorem start : Funds 0 {⟨a,r,u,v⟩} {⟨a,r+1,u⟩} ({⟨a,u,v⟩} : Spent A E) := by
  constructor
  · intro i; simp [Live.bill,Corner.bill,Birth.bill]; split <;> simp
  · intro w h; simp [Live.cost,Corner.cost,Birth.cost,h _ (Multiset.mem_singleton_self _)]; split <;> simp
  · intro w p h; simp [Live.gap,h _ (Multiset.mem_singleton_self _)]
theorem stop : Funds {⟨a,1,u,v⟩} 0 0 ({⟨a,u,v⟩} : Spent A E) := by
  constructor
  · intro i; simp [Live.bill,Corner.bill]
  · intro w h; simp [Live.cost,Corner.cost,h _ (Multiset.mem_singleton_self _)]
  · intro w p h; simp
theorem left : Funds {⟨a,r+1,u,v⟩} {⟨a,r,s,v⟩} 0 ({⟨a,u,s⟩} : Spent A E) := by
  constructor
  · intro i; simp [Live.bill,Corner.bill]; split <;> simp
  · intro w h
    have e : w u = w s := h _ (Multiset.mem_singleton_self _)
    cases p : w s <;> cases q : w v <;> simp [Live.cost,Corner.cost,e,p,q]
  · intro w p h
    have e : w u = w s := h _ (Multiset.mem_singleton_self _)
    cases h₁ : p s <;> cases h₂ : p u <;> simp [Live.gap,e,h₁,h₂] <;> split <;> omega
theorem right : Funds {⟨a,r+1,u,v⟩} {⟨a,r,u,s⟩} 0 ({⟨a,v,s⟩} : Spent A E) := by
  constructor
  · intro i; simp [Live.bill,Corner.bill]; split <;> simp
  · intro w h
    have e : w v = w s := h _ (Multiset.mem_singleton_self _)
    cases p : w s <;> cases q : w u <;> simp [Live.cost,Corner.cost,e,p,q]
  · intro w p h
    have e : w v = w s := h _ (Multiset.mem_singleton_self _)
    simp [Live.gap,e]; split <;> omega
end Funds
def census [Fintype A] (d : A → ℕ) (r : A → E) : Born A E :=
  univ.val.map fun a => ⟨a,d a,r a⟩
theorem total_trivial {α : Type} (m : Multiset α) (f : α → ℕ) :
    total m f = 0 ↔ ∀ x ∈ m, f x = 0 := by
  simp [total,Multiset.sum_eq_zero_iff]
theorem census_pay [Fintype A] (d : A → ℕ) (r : A → E) (i : A) :
    total (census d r) (Birth.bill i) = d i := by
  unfold total census
  rw [Multiset.map_map]
  change (∑ a, if a = i then d a else 0) = d i
  simp

def Live.mirror (f : E → E) (x : Live A E) : Live A E := ⟨x.id,x.due,f x.r,f x.l⟩
theorem total_mirror (X : Front A E) (f : E → E) (a : A) :
    total (X.map (Live.mirror f)) (Live.bill a) = total X (Live.bill a) := by
  unfold total
  rw [Multiset.map_map]
  rfl
omit [DecidableEq A] in
theorem total_mirror_cost (X : Front A E) (f : E → E) (w : E → Bool) (hf : ∀ e, w (f e) = w e) :
    total (X.map (Live.mirror f)) (Live.cost w) = total X (Live.cost w) := by
  unfold total
  rw [Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro x _
  simp [Live.mirror,Live.cost,hf,Bool.or_comm]
theorem Funds.closing [Fintype A] {d : A → ℕ} {r : A → E} {C : Spent A E}
    {f : E → E} {X : Front A E}
    (h : Funds X (X.map (Live.mirror f)) (census d r) C) (i : A) :
    total C (Corner.bill i) = d i := by
  have e := h.pay i
  rw [total_mirror,census_pay] at e
  omega
theorem Funds.reject [Fintype A] {d : A → ℕ} {r : A → E} {C : Spent A E}
    {f : E → E} {X : Front A E}
    (h : Funds X (X.map (Live.mirror f)) (census d r) C) (w : E → Bool)
    (hf : ∀ e, w (f e) = w e) (hw : Sync C w) (hr : ∀ a, w (r a) = false) :
    ∀ x ∈ C, w x.l = false ∧ w x.r = false := by
  have e := h.cost w hw
  have ez : total (census d r) (Birth.cost w) = 0 := by
    rw [total_trivial]
    simp [census,Birth.cost,hr]
  rw [total_mirror_cost _ _ _ hf,ez] at e
  have e' : total C (Corner.cost w) = 0 := by omega
  intro x hx
  have := (total_trivial _ _).mp e' x hx
  rw [← hw x hx]
  cases he : w x.l <;> simp [Corner.cost,he] at this ⊢

namespace Tile
variable (q : Tile V F)
def rowAt (b : Bool) : Corner V (Edge V F) := ⟨q.rect.1 b,q.edge b false,q.edge b true⟩
def colAt (c : Bool) : Corner F (Edge V F) := ⟨q.rect.2 c,q.edge false c,q.edge true c⟩
def rows : Spent V (Edge V F) := {q.rowAt false} + {q.rowAt true}
def cols : Spent F (Edge V F) := {q.colAt false} + {q.colAt true}
end Tile
theorem bag_mem {α β : Type} (l : List α) (f : α → Multiset β) (x : β) :
    x ∈ bag l f ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp [bag]
  | cons a l h =>
    rw [show bag (a::l) f = f a + bag l f by simp [bag]]
    simp [h,or_and_right,exists_or]
theorem sync_rows {w : Edge V F → Bool}
    (h : ∀ q ∈ T, ∀ b, w (Tile.edge q b false) = w (Tile.edge q b true)) :
    Sync (bag T Tile.rows) w := by
  intro x hx
  obtain ⟨q,hq,hh⟩ := (bag_mem ..).mp hx
  simp [Tile.rows] at hh
  rcases hh with rfl|rfl
  · exact h q hq false
  · exact h q hq true
theorem sync_cols {w : Edge V F → Bool}
    (h : ∀ q ∈ T, ∀ c, w (Tile.edge q false c) = w (Tile.edge q true c)) :
    Sync (bag T Tile.cols) w := by
  intro x hx
  obtain ⟨q,hq,hh⟩ := (bag_mem ..).mp hx
  simp [Tile.cols] at hh
  rcases hh with rfl|rfl
  · exact h q hq false
  · exact h q hq true
theorem row_bill [DecidableEq V] (i : V) :
    total (bag T Tile.rows) (Corner.bill i) = ((board T).map fun q => wt q.1 i).sum := by
  induction T with
  | nil => simp [bag,board]
  | cons q T ih =>
    rw [show bag (q::T) Tile.rows = q.rows + bag T Tile.rows by simp [bag],total_add,ih]
    simp [Tile.rows,Tile.rowAt,total,Corner.bill,board,wt]
theorem col_bill [DecidableEq F] (i : F) :
    total (bag T Tile.cols) (Corner.bill i) = ((board T).map fun q => wt q.2 i).sum := by
  induction T with
  | nil => simp [bag,board]
  | cons q T ih =>
    rw [show bag (q::T) Tile.cols = q.cols + bag T Tile.cols by simp [bag],total_add,ih]
    simp [Tile.cols,Tile.colAt,total,Corner.bill,board,wt]
def Touch (i : V) (j : F) : Prop := ∃ q ∈ T, ∃ b c, q.rect.1 b = i ∧ q.rect.2 c = j
def Solid : Prop := ∀ t z, (∀ q ∈ T, Tile.flat q (paint t z)) →
    t = false ∧ ∃ v, ∀ q ∈ T, ∀ b c, paint t z (Tile.edge q b c) = v
variable [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
structure Web (d : V → ℕ) (u : F → ℕ) : Prop where
  shut : Shut T
  solid : Solid T
  rows : ∃ (X : Front V (Edge V F)) (r : V → Edge V F),
    (∀ i, (r i).1.1.1 = i) ∧
    Funds X (X.map (Live.mirror Edge.flip)) (census d r) (bag T Tile.rows)
  cols : ∃ (X : Front F (Edge V F)) (r : F → Edge V F),
    (∀ j, (r j).1.1.2 = j) ∧
    Funds X (X.map (Live.mirror Edge.flip)) (census u r) (bag T Tile.cols)

namespace Web
variable {T} {d : V → ℕ} {u : F → ℕ} (H : Web T d u)
include H
theorem rowTest (z : V → F → Bool)
    (h : ∀ q ∈ board T, ∀ b, z (q.1 b) (q.2 false) = z (q.1 b) (q.2 true)) :
    ∃ f : V → Bool, ∀ i j, Touch T i j → z i j = f i := by
  obtain ⟨X,r,hr,hx⟩ := H.rows
  let f := fun i => z i (r i).1.1.2
  let w : Edge V F → Bool := fun e => z e.1.1.1 e.1.1.2 != f e.1.1.1
  have hw : Sync (bag T Tile.rows) w := by
    apply sync_rows
    intro q hq b
    have e := h q.rect (List.mem_map_of_mem hq) b
    change (z (q.rect.1 b) (q.rect.2 false) != _) = (z (q.rect.1 b) (q.rect.2 true) != _)
    rw [e]; rfl
  have he := hx.reject w (fun _ => rfl) hw (by intro a; simp [w,hr,f])
  refine ⟨f,?_⟩
  rintro _ _ ⟨q,hq,b,c,rfl,rfl⟩
  have ha := he (q.rowAt b) ((bag_mem ..).mpr ⟨q,hq,by cases b <;> simp [Tile.rows]⟩)
  have : w (q.edge b c) = false := by cases c; exact ha.1; exact ha.2
  simpa [w,Tile.edge,Tile.port] using this
theorem colTest (z : V → F → Bool)
    (h : ∀ q ∈ board T, ∀ b, z (q.1 false) (q.2 b) = z (q.1 true) (q.2 b)) :
    ∃ f : F → Bool, ∀ i j, Touch T i j → z i j = f j := by
  obtain ⟨X,r,hr,hx⟩ := H.cols
  let f := fun j => z (r j).1.1.1 j
  let w : Edge V F → Bool := fun e => z e.1.1.1 e.1.1.2 != f e.1.1.2
  have hw : Sync (bag T Tile.cols) w := by
    apply sync_cols
    intro q hq b
    have e := h q.rect (List.mem_map_of_mem hq) b
    change (z (q.rect.1 false) (q.rect.2 b) != _) = (z (q.rect.1 true) (q.rect.2 b) != _)
    rw [e]; rfl
  have he := hx.reject w (fun _ => rfl) hw (by intro a; simp [w,hr,f])
  refine ⟨f,?_⟩
  rintro _ _ ⟨q,hq,b,c,rfl,rfl⟩
  have ha := he (q.colAt c) ((bag_mem ..).mpr ⟨q,hq,by cases c <;> simp [Tile.cols]⟩)
  have : w (q.edge b c) = false := by cases b; exact ha.1; exact ha.2
  simpa [w,Tile.edge,Tile.port] using this
theorem valid : W (board T) (Touch T) ∧ O (board T) := by
  refine ⟨⟨Shut.even T H.shut,?_,?_,?_,?_⟩,?_⟩
  · intro r h b c
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact ⟨q,hq,b,c,rfl,rfl⟩
  · intro z hz i j k a b
    obtain ⟨_,h⟩ := H.rowTest z hz
    exact (h i j a).trans (h i k b).symm
  · intro z hz j i k a b
    obtain ⟨_,h⟩ := H.colTest z hz
    exact (h i j a).trans (h k j b).symm
  · intro z hz
    obtain ⟨_,v,h⟩ := H.solid false (fun k => z k.1.1 k.1.2)
      (fun q hq => hz q.rect (List.mem_map_of_mem hq))
    rintro _ _ _ _ ⟨p,hp,b,c,rfl,rfl⟩ ⟨q,hq,i,j,rfl,rfl⟩
    exact (h p hp b c).trans (h q hq i j).symm
  · by_contra ho
    obtain ⟨z,hz⟩ := ink_exists T H.shut ho
    exact Bool.noConfusion (H.solid true z (fun q hq => q.flat_of_legal (hz q hq))).1

theorem degree : (∀ i, ((board T).map fun q => wt q.1 i).sum = d i) ∧
    ∀ j, ((board T).map fun q => wt q.2 j).sum = u j := by
  obtain ⟨_,_,_,h⟩ := H.rows
  obtain ⟨_,_,_,k⟩ := H.cols
  exact ⟨fun i => (row_bill T i).symm.trans (h.closing i),
    fun j => (col_bill T j).symm.trans (k.closing j)⟩
theorem marked {i : V} {j : F} {I J : Multiset ℕ} (h : Touch T i j)
    (hi : univ.val.map d = d i ::ₘ I) (hj : univ.val.map u = u j ::ₘ J) :
    P (d i) (u j) I J := by
  obtain ⟨e,f⟩ := H.degree
  refine ⟨V,F,inferInstance,inferInstance,inferInstance,inferInstance,board T,Touch T,
    i,j,?_,?_,e i,f j,h,H.valid⟩
  · exact (congrArg (fun g : V → ℕ => univ.val.map g) (funext e)).trans hi
  · exact (congrArg (fun g : F → ℕ => univ.val.map g) (funext f)).trans hj
end Web
section seam
omit [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
def Agree (X : Front A E) (w : E → Bool) := ∀ x ∈ X, w x.l = w x.r
def EvenTone (X : Front A E) (w : E → Bool) (b : Bool) :=
  ∀ x ∈ X, w x.l = b ∧ w x.r = b
def Separate (X : Front A (Edge V F)) :=
  ∀ x ∈ X, ∀ y ∈ X, x.l.1 ≠ y.r.1
def Rim (X : Front V (Edge V F)) (Y : Front F (Edge V F)) : Prop :=
  Separate X ∧ Separate Y ∧ X ≠ 0 ∧
  ∀ w, Agree X w → Agree Y w → ∃ b, EvenTone X w b

theorem mirror_agree (z : Key V F → Bool) (t : Bool) (x y : Edge V F) :
    paint t z (Edge.flip y) = paint t z (Edge.flip x) ↔ paint t z x = paint t z y := by
  cases t <;> cases a : x.2 <;> cases b : y.2 <;> cases c : z x.1 <;> cases d : z y.1 <;> simp [Edge.flip,paint,a,b,c,d]
theorem total_fun_add {α : Type} (m : Multiset α) (f g : α → ℕ) :
    total m (fun x => f x + g x) = total m f + total m g := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [total,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    omega
theorem Funds.agree {X : Front A (Edge V F)} {B : Born A (Edge V F)} {C : Spent A (Edge V F)}
    (h : Funds X (X.map (Live.mirror Edge.flip)) B C) (hs : Separate X)
    (t : Bool) (z : Key V F → Bool) (hw : Sync C (paint t z)) : Agree X (paint t z) := by
  classical
  let w := paint t z
  let p : Edge V F → Bool := fun e => decide (∃ x ∈ X, e.1 = x.r.1)
  let diff := fun x : Live A (Edge V F) => if w x.l = w x.r then 0 else 1
  have eq : total (X.map (Live.mirror Edge.flip)) (Live.gap w p) =
      total X (Live.gap w p) + total X diff := by
    rw [← total_fun_add]
    simp only [total,Multiset.map_map]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro x hx
    have pl : p x.l = false := by
      simp only [p,decide_eq_false_iff_not]
      rintro ⟨y,hy,e⟩
      exact hs x hx y hy e
    have pr : p (Edge.flip x.r) = true := decide_eq_true ⟨x,hx,rfl⟩
    simp only [Function.comp_apply,Live.mirror,Live.gap,pl,pr,diff,w,mirror_agree]
    split <;> simp
  have hh := h.gap w p hw
  have e : total X diff = 0 := by omega
  intro x hx
  have := (total_trivial _ _).mp e x hx
  simpa [diff,w] using this

def Flood (T : List (Tile V F)) (X Y : Front V (Edge V F)) :=
  ∀ w, (∀ q ∈ T, Tile.flat q w) → ∀ b, EvenTone X w b →
    EvenTone Y w b ∧ ∀ q ∈ T, ∀ i j, w (q.edge i j) = b

theorem Flood.append {a b : List (Tile V F)} {X Y Z : Front V (Edge V F)}
    (h : Flood a X Y) (k : Flood b Y Z) : Flood (a++b) X Z := by
  intro w hw i hi
  obtain ⟨hy,ha⟩ := h w (fun q hq => hw _ (List.mem_append_left _ hq)) i hi
  obtain ⟨hz,hb⟩ := k w (fun q hq => hw _ (List.mem_append_right _ hq)) i hy
  exact ⟨hz,fun q hq => (List.mem_append.mp hq).elim (ha q) (hb q)⟩
theorem flood_one (q : Tile V F) (X Y : Front V (Edge V F))
    (touch : ∃ x ∈ X, ∃ i j, q.edge i j = x.l ∨ q.edge i j = x.r)
    (cover : ∀ w b, EvenTone X w b → (∀ i j, w (q.edge i j) = b) → EvenTone Y w b) :
    Flood [q] X Y := by
  intro w hw b hb
  have eq := hw q (by simp)
  obtain ⟨x,hx,i,j,h⟩ := touch
  have hh : w (q.edge i j) = b := by
    rcases h with h|h
    · rw [h]; exact (hb x hx).1
    · rw [h]; exact (hb x hx).2
  have all (u v) := (eq u v).trans ((eq i j).symm.trans hh)
  exact ⟨cover w b hb all,by simpa using all⟩

omit [DecidableEq A] in
theorem funds_sync (w : Edge V F → Bool) (h : ∀ q ∈ T, Tile.flat q w) :
    Sync (bag T Tile.rows) w ∧ Sync (bag T Tile.cols) w :=
  ⟨sync_rows T (fun q hq i => (h q hq i false).trans (h q hq i true).symm),
   sync_cols T (fun q hq j => (h q hq false j).trans (h q hq true j).symm)⟩
end seam
omit [Fintype V] [Fintype F] in
theorem close_flat {X : Front V (Edge V F)} {Y : Front F (Edge V F)}
    {B : Born V (Edge V F)} {D : Born F (Edge V F)}
    (rim : Rim X Y)
    (hx : Funds X (X.map (Live.mirror Edge.flip)) B (bag T Tile.rows))
    (hy : Funds Y (Y.map (Live.mirror Edge.flip)) D (bag T Tile.cols))
    (go : Flood T X (X.map (Live.mirror Edge.flip))) : Solid T := by
  intro t z hz
  obtain ⟨hr,hc⟩ := funds_sync T _ hz
  obtain ⟨sx,sy,ne,chain⟩ := rim
  obtain ⟨b,hb⟩ := chain _ (hx.agree sx t z hr) (hy.agree sy t z hc)
  obtain ⟨hout,hall⟩ := go _ hz b hb
  refine ⟨?_,b,hall⟩
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero ne
  have e := (hb _ hx).2.trans (hout _ (Multiset.mem_map.mpr ⟨x,hx,rfl⟩)).1.symm
  cases t
  · rfl
  · cases p : x.r.2 <;> simp [Live.mirror,Edge.flip,paint,p] at e
section flow
omit [Fintype V] [Fintype F]
structure Boundary (V F : Type) where
  row : Front V (Edge V F)
  col : Front F (Edge V F)
  keys : Multiset (Key V F)
def Boundary.reflect (X : Boundary V F) : Boundary V F :=
  ⟨X.row.map (Live.mirror Edge.flip),X.col.map (Live.mirror Edge.flip),X.keys⟩
def Boundary.plus (X Z : Boundary V F) : Boundary V F :=
  ⟨X.row+Z.row,X.col+Z.col,X.keys+Z.keys⟩
def tag (b : Bool) (M : Multiset (Key V F)) : Multiset (Signed V F) := M.map (fun k => (k,b))
def pairs (M : Multiset (Key V F)) := tag true M + tag false M
omit [DecidableEq V] [DecidableEq F] in
@[simp] theorem tag_add (b : Bool) (M N : Multiset (Key V F)) :
    tag b (M+N) = tag b M + tag b N := by simp [tag]
omit [DecidableEq V] [DecidableEq F] in
@[simp] theorem pairs_add (M N : Multiset (Key V F)) : pairs (M+N) = pairs M + pairs N := by
  simp only [pairs,tag_add]; ac_rfl
omit [DecidableEq V] [DecidableEq F] in
theorem shut_pairs {R : Multiset (Key V F)} (h : R.Nodup)
    (e : bag T Tile.ports = pairs R) : Shut T := by
  rw [Shut,e]
  constructor
  · rw [pairs,Multiset.nodup_add]
    refine ⟨h.map (fun _ _ hh => congrArg Prod.fst hh),h.map (fun _ _ hh => congrArg Prod.fst hh),?_⟩
    rw [Multiset.disjoint_left]
    simp [tag]
  · unfold pairs tag
    simp only [Multiset.map_add,Multiset.map_map,Function.comp_def,rev,Bool.not_true,Bool.not_false]
    exact add_comm _ _

structure Run (X Y : Boundary V F) (B : Born V (Edge V F)) (D : Born F (Edge V F))
    (R : Multiset (Key V F)) : Prop where
  rows : Funds X.row Y.row B (bag T Tile.rows)
  cols : Funds X.col Y.col D (bag T Tile.cols)
  balance : bag T Tile.ports + tag false Y.keys = pairs R + tag false X.keys
  spread : Flood T X.row Y.row

namespace Run
variable {T} {X Y Z : Boundary V F} {B B' : Born V (Edge V F)} {D D' : Born F (Edge V F)}
  {R R' : Multiset (Key V F)}
theorem idle (X : Boundary V F) : Run [] X X 0 0 0 := by
  refine ⟨by simpa [bag] using (Funds.idle X.row),by simpa [bag] using (Funds.idle X.col),
    by simp [bag,pairs,tag],?_⟩
  intro w _ b hb; exact ⟨hb,by simp⟩
theorem append {U : List (Tile V F)} (h : Run T X Y B D R) (k : Run U Y Z B' D' R') :
    Run (T++U) X Z (B+B') (D+D') (R+R') := by
  refine ⟨by rw [bag_append]; exact h.rows.append k.rows,
    by rw [bag_append]; exact h.cols.append k.cols,?_,h.spread.append k.spread⟩
  rw [bag_append,pairs_add,add_assoc,k.balance,add_comm (pairs R'),← add_assoc,h.balance]
  ac_rfl
theorem frame (h : Run T X Y B D R) (Z : Boundary V F) : Run T (X.plus Z) (Y.plus Z) B D R := by
  refine ⟨h.rows.frame _,h.cols.frame _,?_,?_⟩
  · simp only [Boundary.plus,tag_add,← add_assoc,h.balance]
  intro w hw b hb
  obtain ⟨hy,ht⟩ := h.spread w hw b (fun x hx => hb x (Multiset.mem_add.mpr (.inl hx)))
  refine ⟨?_,ht⟩
  intro x hx
  rcases Multiset.mem_add.mp hx with hx|hx
  · exact hy x hx
  · exact hb x (Multiset.mem_add.mpr (.inr hx))
theorem one (q : Tile V F) (rx : Funds X.row Y.row B q.rows)
    (ry : Funds X.col Y.col D q.cols)
    (e : q.ports + tag false Y.keys = pairs R + tag false X.keys)
    (touch : ∃ x ∈ X.row, ∃ i j, q.edge i j = x.l ∨ q.edge i j = x.r)
    (cover : ∀ w b, EvenTone X.row w b → (∀ i j, w (q.edge i j) = b) → EvenTone Y.row w b) :
    Run [q] X Y B D R :=
  ⟨by simpa [bag] using rx,by simpa [bag] using ry,by simpa [bag] using e,
    flood_one q _ _ touch cover⟩

theorem closed (h : Run T X X.reflect B D R) (nd : R.Nodup) : Shut T :=
  shut_pairs T nd (add_right_cancel h.balance)
end Run
end flow
theorem Run.web {T : List (Tile V F)} {X : Boundary V F}
    {r : V → Edge V F} {s : F → Edge V F} {R : Multiset (Key V F)}
    {d : V → ℕ} {u : F → ℕ}
    (h : Run T X X.reflect (census d r) (census u s) R) (nd : R.Nodup)
    (rim : Rim X.row X.col) (hr : ∀ i, (r i).1.1.1 = i) (hs : ∀ j, (s j).1.1.2 = j) :
    Web T d u :=
  ⟨h.closed nd,close_flat T rim h.rows h.cols h.spread,⟨_,_,hr,h.rows⟩,⟨_,_,hs,h.cols⟩⟩
section localMoves
omit [Fintype V] [Fintype F]
theorem Funds.swapCorner {X Y : Front A E} {B : Born A E} {a : A} {u v : E}
    (h : Funds X Y B {⟨a,u,v⟩}) : Funds X Y B {⟨a,v,u⟩} := by
  constructor
  · intro i; simpa [Corner.bill] using h.pay i
  · intro w hw
    have eq : w v = w u := hw _ (Multiset.mem_singleton_self _)
    simpa [Corner.cost,eq] using h.cost w (by simpa [Sync] using eq.symm)
  · intro w p hw
    have eq : w v = w u := hw _ (Multiset.mem_singleton_self _)
    exact h.gap w p (by simpa [Sync] using eq.symm)

omit [DecidableEq V] [DecidableEq F] in
theorem Tile.unroll (q : Tile V F) :
    q.ports = {q.port false false} + {q.port true false} +
      {q.port true true} + {q.port false true} := by
  rw [Tile.ports,asSum,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ac_rfl

omit [DecidableEq V] [DecidableEq F] in
theorem single_tag (b : Bool) (x : Key V F) : tag b {x} = {(x,b)} := by simp [tag]

def square (x y : V) (i j : F) (s t u v : ℕ × Bool) : Tile V F :=
  ⟨(fun b => if b then y else x,fun b => if b then j else i),
    fun b c => if b then if c then u else t else if c then v else s⟩

def side (x : V) (i : F) (k : ℕ) (dir : Bool) : Edge V F := (((x,i),k),dir)
theorem Run.black1 (x y : V) (i j : F) (s t u v : ℕ) (n0 : ℕ) (e0 : Edge V F) (n1 : ℕ) (n2 : ℕ) (n3 : ℕ) (e3 : Edge V F)  :
    Run [square x y i j (s,true) (t,true) (u,true) (v,false)]
      ⟨{⟨x,n0+1,e0,(side x j v true)⟩},{⟨j,n3+1,(side x j v true),e3⟩},{(side x j v true).1}⟩
      ⟨{⟨x,n0,e0,(side x i s true)⟩} + {⟨y,n2,(side y i t false),(side y j u true)⟩},{⟨i,n1,(side x i s true),(side y i t false)⟩} + {⟨j,n3,(side y j u true),e3⟩},{(side x i s true).1} + {(side y i t false).1} + {(side y j u true).1}⟩
      ({⟨y,n2+1,(side y i t false)⟩}) ({⟨i,n1+1,(side x i s true)⟩}) ({(side x i s true).1} + {(side y i t false).1} + {(side y j u true).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.right x n0 e0 (side x j v true) (side x i s true)).swapCorner.join (Funds.start y n2 (side y i t false) (side y j u true))
  · simpa only [add_zero,zero_add] using! (Funds.start i n1 (side x i s true) (side y i t false)).join (Funds.left j n3 (side x j v true) e3 (side y j u true))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨x,n0+1,e0,(side x j v true)⟩,by simp,false,true,.inr rfl⟩
  · intro w b he hq
    have p0 : w (side x i s true) = b := hq false false
    have p1 : w (side y i t false) = b := hq true false
    have p2 : w (side y j u true) = b := hq true true
    have p3 : w (side x j v true) = b := hq false true
    have u0 := he ⟨x,n0+1,e0,(side x j v true)⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    simp only [EvenTone,Multiset.mem_add,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl|rfl <;> constructor <;> assumption
theorem Run.black2 (x y : V) (i j : F) (s t u v : ℕ) (n0 : ℕ) (e0 : Edge V F) (n1 : ℕ) (n2 : ℕ) (e2 : Edge V F)  :
    Run [square x y i j (s,true) (t,true) (u,false) (v,false)]
      ⟨{⟨x,n0+1,e0,(side x j v true)⟩} + {⟨y,n2+1,(side y j u false),e2⟩},{⟨j,1,(side x j v true),(side y j u false)⟩},{(side y j u false).1} + {(side x j v true).1}⟩
      ⟨{⟨x,n0,e0,(side x i s true)⟩} + {⟨y,n2,(side y i t false),e2⟩},{⟨i,n1,(side x i s true),(side y i t false)⟩},{(side x i s true).1} + {(side y i t false).1}⟩
      (0) ({⟨i,n1+1,(side x i s true)⟩}) ({(side x i s true).1} + {(side y i t false).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.right x n0 e0 (side x j v true) (side x i s true)).swapCorner.join (Funds.left y n2 (side y j u false) e2 (side y i t false)).swapCorner
  · simpa only [add_zero,zero_add] using! (Funds.start i n1 (side x i s true) (side y i t false)).join (Funds.stop j (side x j v true) (side y j u false))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨y,n2+1,(side y j u false),e2⟩,by simp,true,true,.inl rfl⟩
  · intro w b he hq
    have p0 : w (side x i s true) = b := hq false false
    have p1 : w (side y i t false) = b := hq true false
    have p2 : w (side y j u false) = b := hq true true
    have p3 : w (side x j v true) = b := hq false true
    have u0 := he ⟨x,n0+1,e0,(side x j v true)⟩ (by simp)
    have u1 := he ⟨y,n2+1,(side y j u false),e2⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    obtain ⟨u1a,u1b⟩ := u1
    simp only [EvenTone,Multiset.mem_add,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl|rfl <;> constructor <;> assumption
theorem Run.black3 (x y : V) (i j : F) (s t u v : ℕ) (n0 : ℕ) (e0 : Edge V F) (n1 : ℕ) (e1 : Edge V F)  :
    Run [square x y i j (s,true) (t,false) (u,false) (v,false)]
      ⟨{⟨x,n0+1,e0,(side x j v true)⟩} + {⟨y,1,(side y j u false),(side y i t true)⟩},{⟨i,n1+1,(side y i t true),e1⟩} + {⟨j,1,(side x j v true),(side y j u false)⟩},{(side y i t true).1} + {(side y j u false).1} + {(side x j v true).1}⟩
      ⟨{⟨x,n0,e0,(side x i s true)⟩},{⟨i,n1,(side x i s true),e1⟩},{(side x i s true).1}⟩
      (0) (0) ({(side x i s true).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.right x n0 e0 (side x j v true) (side x i s true)).swapCorner.join (Funds.stop y (side y j u false) (side y i t true)).swapCorner
  · simpa only [add_zero,zero_add] using! (Funds.left i n1 (side y i t true) e1 (side x i s true)).swapCorner.join (Funds.stop j (side x j v true) (side y j u false))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨y,1,(side y j u false),(side y i t true)⟩,by simp,true,false,.inr rfl⟩
  · intro w b he hq
    have p0 : w (side x i s true) = b := hq false false
    have p1 : w (side y i t true) = b := hq true false
    have p2 : w (side y j u false) = b := hq true true
    have p3 : w (side x j v true) = b := hq false true
    have u0 := he ⟨x,n0+1,e0,(side x j v true)⟩ (by simp)
    have u1 := he ⟨y,1,(side y j u false),(side y i t true)⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    obtain ⟨u1a,u1b⟩ := u1
    simp only [EvenTone,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl; constructor <;> assumption
theorem Run.blackDigon (x : V) (i j : F) (s t u v : ℕ) (n0 : ℕ) (n1 : ℕ)  :
    Run [square x x i j (s,true) (t,true) (u,false) (v,false)]
      ⟨{⟨x,n0+2,(side x j u false),(side x j v true)⟩},{⟨j,1,(side x j v true),(side x j u false)⟩},{(side x j u false).1} + {(side x j v true).1}⟩
      ⟨{⟨x,n0,(side x i t false),(side x i s true)⟩},{⟨i,n1,(side x i s true),(side x i t false)⟩},{(side x i s true).1} + {(side x i t false).1}⟩
      (0) ({⟨i,n1+1,(side x i s true)⟩}) ({(side x i s true).1} + {(side x i t false).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! ((Funds.right x (n0+1) (side x j u false) (side x j v true) (side x i s true)).swapCorner.append (Funds.left x n0 (side x j u false) (side x i s true) (side x i t false)).swapCorner)
  · simpa only [add_zero,zero_add] using! (Funds.start i n1 (side x i s true) (side x i t false)).join (Funds.stop j (side x j v true) (side x j u false))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨x,n0+2,(side x j u false),(side x j v true)⟩,by simp,true,true,.inl rfl⟩
  · intro w b he hq
    have p0 : w (side x i s true) = b := hq false false
    have p1 : w (side x i t false) = b := hq true false
    have p2 : w (side x j u false) = b := hq true true
    have p3 : w (side x j v true) = b := hq false true
    have u0 := he ⟨x,n0+2,(side x j u false),(side x j v true)⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    simp only [EvenTone,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl; constructor <;> assumption
theorem Run.white1 (x y : V) (i j : F) (s t u v : ℕ) (n0 : ℕ) (e0 : Edge V F) (n1 : ℕ) (e1 : Edge V F) (n2 : ℕ) (n3 : ℕ)  :
    Run [square x y i j (s,false) (t,true) (u,true) (v,true)]
      ⟨{⟨x,n0+1,(side x i s false),e0⟩},{⟨i,n1+1,e1,(side x i s false)⟩},{(side x i s false).1}⟩
      ⟨{⟨x,n0,(side x j v false),e0⟩} + {⟨y,n2,(side y i t false),(side y j u true)⟩},{⟨i,n1,e1,(side y i t false)⟩} + {⟨j,n3,(side y j u true),(side x j v false)⟩},{(side y i t false).1} + {(side y j u true).1} + {(side x j v false).1}⟩
      ({⟨y,n2+1,(side y i t false)⟩}) ({⟨j,n3+1,(side y j u true)⟩}) ({(side y i t false).1} + {(side y j u true).1} + {(side x j v false).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.left x n0 (side x i s false) e0 (side x j v false)).join (Funds.start y n2 (side y i t false) (side y j u true))
  · simpa only [add_zero,zero_add] using! (Funds.right i n1 e1 (side x i s false) (side y i t false)).join (Funds.start j n3 (side y j u true) (side x j v false)).swapCorner
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨x,n0+1,(side x i s false),e0⟩,by simp,false,false,.inl rfl⟩
  · intro w b he hq
    have p0 : w (side x i s false) = b := hq false false
    have p1 : w (side y i t false) = b := hq true false
    have p2 : w (side y j u true) = b := hq true true
    have p3 : w (side x j v false) = b := hq false true
    have u0 := he ⟨x,n0+1,(side x i s false),e0⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    simp only [EvenTone,Multiset.mem_add,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl|rfl <;> constructor <;> assumption
theorem Run.white2 (x y : V) (i j : F) (s t u v : ℕ) (n1 : ℕ) (e1 : Edge V F) (n2 : ℕ) (n3 : ℕ) (e3 : Edge V F)  :
    Run [square x y i j (s,false) (t,true) (u,true) (v,false)]
      ⟨{⟨x,1,(side x i s false),(side x j v true)⟩},{⟨i,n1+1,e1,(side x i s false)⟩} + {⟨j,n3+1,(side x j v true),e3⟩},{(side x i s false).1} + {(side x j v true).1}⟩
      ⟨{⟨y,n2,(side y i t false),(side y j u true)⟩},{⟨i,n1,e1,(side y i t false)⟩} + {⟨j,n3,(side y j u true),e3⟩},{(side y i t false).1} + {(side y j u true).1}⟩
      ({⟨y,n2+1,(side y i t false)⟩}) (0) ({(side y i t false).1} + {(side y j u true).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.stop x (side x i s false) (side x j v true)).join (Funds.start y n2 (side y i t false) (side y j u true))
  · simpa only [add_zero,zero_add] using! (Funds.right i n1 e1 (side x i s false) (side y i t false)).join (Funds.left j n3 (side x j v true) e3 (side y j u true))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨x,1,(side x i s false),(side x j v true)⟩,by simp,false,false,.inl rfl⟩
  · intro w b he hq
    have p0 : w (side x i s false) = b := hq false false
    have p1 : w (side y i t false) = b := hq true false
    have p2 : w (side y j u true) = b := hq true true
    have p3 : w (side x j v true) = b := hq false true
    have u0 := he ⟨x,1,(side x i s false),(side x j v true)⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    simp only [EvenTone,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl; constructor <;> assumption
theorem Run.white3 (x y : V) (i j : F) (s t u v : ℕ) (n1 : ℕ) (e1 : Edge V F) (n2 : ℕ) (e2 : Edge V F)  :
    Run [square x y i j (s,false) (t,true) (u,false) (v,false)]
      ⟨{⟨x,1,(side x i s false),(side x j v true)⟩} + {⟨y,n2+1,(side y j u false),e2⟩},{⟨i,n1+1,e1,(side x i s false)⟩} + {⟨j,1,(side x j v true),(side y j u false)⟩},{(side x i s false).1} + {(side y j u false).1} + {(side x j v true).1}⟩
      ⟨{⟨y,n2,(side y i t false),e2⟩},{⟨i,n1,e1,(side y i t false)⟩},{(side y i t false).1}⟩
      (0) (0) ({(side y i t false).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.stop x (side x i s false) (side x j v true)).join (Funds.left y n2 (side y j u false) e2 (side y i t false)).swapCorner
  · simpa only [add_zero,zero_add] using! (Funds.right i n1 e1 (side x i s false) (side y i t false)).join (Funds.stop j (side x j v true) (side y j u false))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨x,1,(side x i s false),(side x j v true)⟩,by simp,false,false,.inl rfl⟩
  · intro w b he hq
    have p0 : w (side x i s false) = b := hq false false
    have p1 : w (side y i t false) = b := hq true false
    have p2 : w (side y j u false) = b := hq true true
    have p3 : w (side x j v true) = b := hq false true
    have u0 := he ⟨x,1,(side x i s false),(side x j v true)⟩ (by simp)
    have u1 := he ⟨y,n2+1,(side y j u false),e2⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    obtain ⟨u1a,u1b⟩ := u1
    simp only [EvenTone,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl; constructor <;> assumption
theorem Run.whiteDigon (x y : V) (i : F) (s t u v : ℕ) (n1 : ℕ) (n2 : ℕ)  :
    Run [square x y i i (s,false) (t,true) (u,true) (v,false)]
      ⟨{⟨x,1,(side x i s false),(side x i v true)⟩},{⟨i,n1+2,(side x i v true),(side x i s false)⟩},{(side x i s false).1} + {(side x i v true).1}⟩
      ⟨{⟨y,n2,(side y i t false),(side y i u true)⟩},{⟨i,n1,(side y i u true),(side y i t false)⟩},{(side y i t false).1} + {(side y i u true).1}⟩
      ({⟨y,n2+1,(side y i t false)⟩}) (0) ({(side y i t false).1} + {(side y i u true).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.stop x (side x i s false) (side x i v true)).join (Funds.start y n2 (side y i t false) (side y i u true))
  · simpa only [add_zero,zero_add] using! ((Funds.right i (n1+1) (side x i v true) (side x i s false) (side y i t false)).append (Funds.left i n1 (side x i v true) (side y i t false) (side y i u true)))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨x,1,(side x i s false),(side x i v true)⟩,by simp,false,false,.inl rfl⟩
  · intro w b he hq
    have p0 : w (side x i s false) = b := hq false false
    have p1 : w (side y i t false) = b := hq true false
    have p2 : w (side y i u true) = b := hq true true
    have p3 : w (side x i v true) = b := hq false true
    have u0 := he ⟨x,1,(side x i s false),(side x i v true)⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    simp only [EvenTone,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl; constructor <;> assumption
end localMoves
namespace Band
section
omit [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
structure Gate (V F : Type) where
  x : V
  y : F
  s : ℕ
  t : ℕ
def Gate.cut (a : Gate V F) : Boundary V F :=
  ⟨{⟨a.x,2,side a.x a.y a.t false,side a.x a.y a.s true⟩},
    {⟨a.y,2,side a.x a.y a.s true,side a.x a.y a.t false⟩},
    {((a.x,a.y),a.s)} + {((a.x,a.y),a.t)}⟩
def Gate.swap (a : Gate V F) : Gate V F := ⟨a.x,a.y,a.t,a.s⟩
theorem Gate.swap_cut (a : Gate V F) : a.swap.cut.reflect = a.cut := by
  simp [Boundary.reflect,Gate.swap,Gate.cut,Live.mirror,Edge.flip,side]
  exact Multiset.cons_swap _ _ 0
theorem Gate.rim (a : Gate V F) (h : a.s ≠ a.t) : Rim a.swap.cut.row a.swap.cut.col := by
  refine ⟨by simp [Separate,Gate.swap,Gate.cut,side,h],by simp [Separate,Gate.swap,Gate.cut,side,Ne.symm h],
    by simp [Gate.swap,Gate.cut],?_⟩
  intro w hx _
  have e := hx _ (Multiset.mem_singleton_self _)
  exact ⟨_,fun x h => by obtain rfl := Multiset.mem_singleton.mp h; exact ⟨rfl,e.symm⟩⟩
def anchor (d : A → ℕ) (r : A → E) (i : A) : Birth A E := ⟨i,d i,r i⟩
abbrev Demand := Set (ℕ × ℕ)
def Covers (T : List (Tile V F)) (d : V → ℕ) (t : F → ℕ) (Q : Demand) :=
  ∀ p ∈ Q, ∃ i j, d i = p.1 ∧ t j = p.2 ∧ Touch T i j

theorem Covers.append {T U : List (Tile V F)} {d : V → ℕ} {t : F → ℕ} {Q W : Demand}
    (h : Covers T d t Q) (k : Covers U d t W) : Covers (T++U) d t (Q ∪ W) := by
  intro p hp
  rcases hp with hp|hp
  · obtain ⟨i,j,e,f,q,hq,a,b,r,s⟩ := h p hp
    exact ⟨i,j,e,f,q,List.mem_append_left _ hq,a,b,r,s⟩
  · obtain ⟨i,j,e,f,q,hq,a,b,r,s⟩ := k p hp
    exact ⟨i,j,e,f,q,List.mem_append_right _ hq,a,b,r,s⟩

def Chunk (I J : Multiset ℕ) (Q : Demand) :=
  ∀ {V F : Type} [DecidableEq V] [DecidableEq F]
    (d : V → ℕ) (t : F → ℕ) (M : Multiset V) (N : Multiset F),
    M.Nodup → N.Nodup → M.map d = I → N.map t = J →
    ∀ lo : ℕ, ∃ hi : ℕ, lo ≤ hi ∧ ∃ y : Gate V F, y.s ≠ y.t ∧
    ∀ x : Gate V F, ∃ (T : List (Tile V F)) (R : Multiset (Key V F)) (r : V → Edge V F) (s : F → Edge V F),
      Run T x.cut y.cut (M.map (anchor d r)) (N.map (anchor t s)) R ∧
      R.Nodup ∧ (∀ k ∈ R, lo ≤ k.2 ∧ k.2 < hi) ∧
      (∀ i ∈ M, (r i).1.1.1 = i) ∧ (∀ j ∈ N, (s j).1.1.2 = j) ∧ Covers T d t Q
end
theorem splitMap (d : A → ℕ) {m : Multiset A} {I J : Multiset ℕ} (eq : m.map d = I+J) :
    ∃ u w : Multiset A, m = u+w ∧ u.map d = I ∧ w.map d = J := by
  induction I using Multiset.induction_on generalizing m with
  | empty => exact ⟨0,m,by simp,by simp,by simpa using eq⟩
  | cons a I ih =>
    rw [Multiset.cons_add] at eq
    obtain ⟨b,hb,eb,eq'⟩ := (Multiset.map_eq_cons ..).mpr eq
    obtain ⟨u,w,eu,hu,hw⟩ := ih eq'
    exact ⟨b ::ₘ u,w,by rw [Multiset.cons_add,← eu,Multiset.cons_erase hb],by simp [hu,eb],hw⟩

theorem splice {m n : Multiset A} (h : Disjoint m n)
    (d : A → ℕ) (r s : A → E) (P : A → E → Prop)
    (hr : ∀ a ∈ m, P a (r a)) (hs : ∀ a ∈ n, P a (s a)) :
    ∃ w, (m+n).map (anchor d w) = m.map (anchor d r) + n.map (anchor d s) ∧
      ∀ a ∈ m+n, P a (w a) := by
  let w := fun a => if a ∈ m then r a else s a
  have aux (a) (ha : a ∈ n) : a ∉ m := fun hm => Multiset.disjoint_left.mp h hm ha
  refine ⟨w,?_,?_⟩
  · rw [Multiset.map_add]
    apply congrArg₂ (· + ·)
    · exact Multiset.map_congr rfl (fun a ha => by simp [anchor,w,ha])
    · exact Multiset.map_congr rfl (fun a ha => by simp [anchor,w,aux a ha])
  · intro a ha
    rcases Multiset.mem_add.mp ha with hm|hn
    · simpa [w,hm] using hr a hm
    · simpa [w,aux a hn] using hs a hn

namespace Chunk
variable {I J K L : Multiset ℕ} {Q W : Demand}
theorem append (h : Chunk I J Q) (k : Chunk K L W) :
    Chunk (I+K) (J+L) (Q ∪ W) := by
  intro V F _ _ d t M N hm hn ex ey lo
  obtain ⟨a,c,rfl,ea,ec⟩ := splitMap d ex
  obtain ⟨b,e,rfl,eb,ee⟩ := splitMap t ey
  obtain ⟨ha,hc,hac⟩ := Multiset.nodup_add.mp hm
  obtain ⟨hb,he,hbe⟩ := Multiset.nodup_add.mp hn
  obtain ⟨mid,lm,y,_,p⟩ := h d t a b ha hb ea eb lo
  obtain ⟨hi,mh,z,hz,q⟩ := k d t c e hc he ec ee mid
  refine ⟨hi,lm.trans mh,z,hz,?_⟩
  intro x
  obtain ⟨T,R,r,s,u,nd,bR,hr,hs,hT⟩ := p x
  obtain ⟨U,S,r',s',u',nd',bS,hr',hs',hU⟩ := q y
  obtain ⟨v,ev,hv⟩ := splice hac d r r' (fun i x => x.1.1.1 = i) hr hr'
  obtain ⟨f,ef,hf⟩ := splice hbe t s s' (fun j x => x.1.1.2 = j) hs hs'
  refine ⟨T++U,R+S,v,f,?_,?_,?_,hv,hf,hT.append hU⟩
  · rw [ev,ef]
    exact u.append u'
  · rw [Multiset.nodup_add]
    refine ⟨nd,nd',Multiset.disjoint_left.mpr ?_⟩
    intro i hr0 hs0
    exact (Nat.not_lt.mpr (bS i hs0).1) (bR i hr0).2
  · intro i hi
    rcases Multiset.mem_add.mp hi with hi|hi
    · exact ⟨(bR i hi).1,lt_of_lt_of_le (bR i hi).2 mh⟩
    · exact ⟨lm.trans (bS i hi).1,(bS i hi).2⟩

theorem map_list (l : List ℕ) : univ.val.map l.get = (l : Multiset ℕ) := by
  rw [← List.toFinset_finRange,List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange _)]
  change ((List.map l.get (List.finRange l.length) : List ℕ) : Multiset ℕ) = _
  rw [← List.ofFn_eq_map,List.ofFn_get]

theorem close {x y : ℕ} (h : Chunk (x ::ₘ I) (y ::ₘ J) Q) (hq : (x,y) ∈ Q) : P x y I J := by
  let d := (x ::ₘ I).toList.get
  let t := (y ::ₘ J).toList.get
  have ed : univ.val.map d = x ::ₘ I := (map_list _).trans (Multiset.coe_toList _)
  have et : univ.val.map t = y ::ₘ J := (map_list _).trans (Multiset.coe_toList _)
  obtain ⟨_,_,a,ha,g⟩ := h d t univ.val univ.val univ.nodup univ.nodup ed et 0
  obtain ⟨T,R,r,s,run,nd,_,hr,hs,c⟩ := g a.swap
  rw [← a.swap_cut] at run
  have web : Web T d t := Run.web (r:=r) (s:=s) run nd (a.rim ha)
    (fun i => hr i (mem_univ i)) (fun j => hs j (mem_univ j))
  obtain ⟨i,j,ei,ej,touch⟩ := c _ hq
  change d i = x at ei
  change t j = y at ej
  have ex : univ.val.map d = d i ::ₘ I := ed.trans (by rw [ei])
  have ey : univ.val.map t = t j ::ₘ J := et.trans (by rw [ej])
  exact ei ▸ ej ▸ web.marked touch ex ey
end Chunk
end Band
namespace Tape
omit [Fintype V] [Fintype F]
section slots
omit [DecidableEq V] [DecidableEq F]
abbrev Pin := ℕ × ℕ
structure Slot where
  white : Bool
  name : ℕ
  due : ℕ
  l : Pin
  r : Pin
  deriving DecidableEq
def Slot.flip (x : Slot) : Slot := ⟨x.white,x.name,x.due,x.r,x.l⟩
variable (v : ℕ → V) (f : ℕ → F)
def atom (x : Slot) : Boundary V F :=
  if x.white then
    ⟨0,{⟨f x.name,x.due,side (v x.l.1) (f x.name) x.l.2 true,
             side (v x.r.1) (f x.name) x.r.2 false⟩},{((v x.r.1,f x.name),x.r.2)}⟩
  else
    ⟨{⟨v x.name,x.due,side (v x.name) (f x.l.1) x.l.2 false,
             side (v x.name) (f x.r.1) x.r.2 true⟩},0,{((v x.name,f x.r.1),x.r.2)}⟩

def read : List Slot → Boundary V F
  | [] => ⟨0,0,0⟩
  | x::xs => (atom v f x).plus (read xs)
theorem plus_assoc (X Y Z : Boundary V F) :
    (X.plus Y).plus Z = X.plus (Y.plus Z) := by simp [Boundary.plus,add_assoc]
theorem plus_comm (X Y : Boundary V F) :
    X.plus Y = Y.plus X := by simp [Boundary.plus,add_comm]
theorem read_append (l m : List Slot) :
    read v f (l++m) = (read v f l).plus (read v f m) := by
  induction l with
  | nil => simp [read,Boundary.plus]
  | cons x l ih => simp [read,ih,plus_assoc]
theorem read_perm {l m : List Slot} (h : List.Perm l m) : read v f l = read v f m := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [read,ih]
  | swap a b l =>
    simp only [read,← plus_assoc]
    rw [plus_comm (atom v f b)]
  | trans _ _ i j => exact i.trans j

structure New where
  white : Bool
  name : ℕ
  deg : ℕ
  p : Pin
  deriving DecidableEq
def vr (x : New) : Born V (Edge V F) :=
  if x.white then 0 else {⟨v x.name,x.deg,side (v x.name) (f x.p.1) x.p.2 false⟩}
def fr (x : New) : Born F (Edge V F) :=
  if x.white then {⟨f x.name,x.deg,side (v x.p.1) (f x.name) x.p.2 true⟩} else 0
abbrev Ticket := ℕ × ℕ × ℕ
def entry (x : Ticket) : Key V F := ((v x.1,f x.2.1),x.2.2)

end slots
variable (v : ℕ → V) (f : ℕ → F)
section
def Realize (l m : List Slot) (b : List New) (r : List Ticket) : Prop :=
  ∃ T, Run T (read v f l) (read v f m) (bag b (vr v f)) (bag b (fr v f))
    ((r.map (entry v f) : List (Key V F)) : Multiset _)
theorem Realize.nil (l : List Slot) : Realize v f l l [] [] :=
  ⟨[],by simpa [bag] using Run.idle (read v f l)⟩
variable {v f} {l m n : List Slot} {b d : List New} {r s : List Ticket}
theorem Realize.append (h : Realize v f l m b r) (k : Realize v f m n d s) :
    Realize v f l n (b++d) (r++s) := by
  obtain ⟨T,h⟩ := h
  obtain ⟨U,k⟩ := k
  exact ⟨T++U,by simpa only [bag_append,List.map_append,Multiset.coe_add] using h.append k⟩
theorem Realize.frame (h : Realize v f l m b r) (z : List Slot) :
    Realize v f (l++z) (m++z) b r := by
  obtain ⟨T,h⟩ := h
  exact ⟨T,by rw [read_append,read_append]; exact h.frame _⟩
theorem Realize.perm {l' m' : List Slot} (h : Realize v f l m b r)
    (i : List.Perm l l') (j : List.Perm m m') : Realize v f l' m' b r := by
  unfold Realize at *
  rwa [← read_perm v f i,← read_perm v f j]
end
theorem coe_push {α : Type} (a : α) (l : List α) :
    ((a::l : List α) : Multiset α) = {a} + (l : Multiset α) := by simp
theorem coe_empty {α : Type} : (([] : List α) : Multiset α) = 0 := rfl
theorem Realize.black1 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (n2 : ℕ) (n3 : ℕ) (e3 : Pin)  :
    Realize v f [⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,n3 + 1,(x,w),e3⟩]
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),e3⟩]
      [⟨true,i,n1 + 1,(x,s)⟩,⟨false,y,n2 + 1,(i,t)⟩] [(x,i,s),(y,i,t),(y,j,u)] := by
  have h := (Run.black1 (v x) (v y) (f i) (f j) s t u w n0 (side (v x) (f e0.1) e0.2 false) n1 n2 n3 (side (v e3.1) (f j) e3.2 false)).frame ⟨0,0,{((v e3.1,f j),e3.2)}⟩
  refine ⟨[square (v x) (v y) (f i) (f j) (s,true) (t,true) (u,true) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.black2 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (n2 : ℕ) (e2 : Pin)  :
    Realize v f [⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,n2 + 1,(j,u),e2⟩]
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),(y,t)⟩,⟨false,y,n2,(i,t),e2⟩]
      [⟨true,i,n1 + 1,(x,s)⟩] [(x,i,s),(y,i,t)] := by
  have h := (Run.black2 (v x) (v y) (f i) (f j) s t u w n0 (side (v x) (f e0.1) e0.2 false) n1 n2 (side (v y) (f e2.1) e2.2 true)).frame ⟨0,0,{((v y,f e2.1),e2.2)}⟩
  refine ⟨[square (v x) (v y) (f i) (f j) (s,true) (t,true) (u,false) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.black3 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (e1 : Pin)  :
    Realize v f [⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,1,(j,u),(i,t)⟩,⟨true,i,n1 + 1,(y,t),e1⟩]
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),e1⟩]
      [] [(x,i,s)] := by
  have h := (Run.black3 (v x) (v y) (f i) (f j) s t u w n0 (side (v x) (f e0.1) e0.2 false) n1 (side (v e1.1) (f i) e1.2 false)).frame ⟨0,0,{((v e1.1,f i),e1.2)}⟩
  refine ⟨[square (v x) (v y) (f i) (f j) (s,true) (t,false) (u,false) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.blackDigon (x i j s t u w : ℕ) (n0 : ℕ) (n1 : ℕ)  :
    Realize v f [⟨false,x,n0 + 2,(j,u),(j,w)⟩,⟨true,j,1,(x,w),(x,u)⟩]
      [⟨false,x,n0,(i,t),(i,s)⟩,⟨true,i,n1,(x,s),(x,t)⟩]
      [⟨true,i,n1 + 1,(x,s)⟩] [(x,i,s),(x,i,t)] := by
  have h := (Run.blackDigon (v x) (f i) (f j) s t u w n0 n1)
  refine ⟨[square (v x) (v x) (f i) (f j) (s,true) (t,true) (u,false) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.white1 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (n3 : ℕ)  :
    Realize v f [⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,n0 + 1,(i,s),e0⟩]
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),(x,w)⟩,⟨false,x,n0,(j,w),e0⟩]
      [⟨false,y,n2 + 1,(i,t)⟩,⟨true,j,n3 + 1,(y,u)⟩] [(y,i,t),(y,j,u),(x,j,w)] := by
  have h := (Run.white1 (v x) (v y) (f i) (f j) s t u w n0 (side (v x) (f e0.1) e0.2 true) n1 (side (v e1.1) (f i) e1.2 true) n2 n3).frame ⟨0,0,{((v x,f e0.1),e0.2)}⟩
  refine ⟨[square (v x) (v y) (f i) (f j) (s,false) (t,true) (u,true) (w,true)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.white2 (x i y j s t u w : ℕ) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (n3 : ℕ) (e3 : Pin)  :
    Realize v f [⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,1,(i,s),(j,w)⟩,⟨true,j,n3 + 1,(x,w),e3⟩]
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),e3⟩]
      [⟨false,y,n2 + 1,(i,t)⟩] [(y,i,t),(y,j,u)] := by
  have h := (Run.white2 (v x) (v y) (f i) (f j) s t u w n1 (side (v e1.1) (f i) e1.2 true) n2 n3 (side (v e3.1) (f j) e3.2 false)).frame ⟨0,0,{((v e3.1,f j),e3.2)}⟩
  refine ⟨[square (v x) (v y) (f i) (f j) (s,false) (t,true) (u,true) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.white3 (x i y j s t u w : ℕ) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (e2 : Pin)  :
    Realize v f [⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,1,(i,s),(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,n2 + 1,(j,u),e2⟩]
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),e2⟩]
      [] [(y,i,t)] := by
  have h := (Run.white3 (v x) (v y) (f i) (f j) s t u w n1 (side (v e1.1) (f i) e1.2 true) n2 (side (v y) (f e2.1) e2.2 true)).frame ⟨0,0,{((v y,f e2.1),e2.2)}⟩
  refine ⟨[square (v x) (v y) (f i) (f j) (s,false) (t,true) (u,false) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.whiteDigon (x i y s t u w : ℕ) (n1 : ℕ) (n2 : ℕ)  :
    Realize v f [⟨true,i,n1 + 2,(x,w),(x,s)⟩,⟨false,x,1,(i,s),(i,w)⟩]
      [⟨true,i,n1,(y,u),(y,t)⟩,⟨false,y,n2,(i,t),(i,u)⟩]
      [⟨false,y,n2 + 1,(i,t)⟩] [(y,i,t),(y,i,u)] := by
  have h := (Run.whiteDigon (v x) (v y) (f i) s t u w n1 n2)
  refine ⟨[square (v x) (v y) (f i) (f i) (s,false) (t,true) (u,true) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
section
omit [DecidableEq V] [DecidableEq F]
def Slot.rekey (σ : ℕ → ℕ) (a : Slot) : Slot :=
  ⟨a.white,a.name,a.due,(a.l.1,σ a.l.2),(a.r.1,σ a.r.2)⟩
def New.rekey (σ : ℕ → ℕ) (a : New) : New :=
  ⟨a.white,a.name,a.deg,(a.p.1,σ a.p.2)⟩
def reissue (σ : ℕ → ℕ) (a : Ticket) : Ticket := (a.1,a.2.1,σ a.2.2)
def Sound (l m : List Slot) (b : List New) (r : List Ticket) : Prop :=
  ∀ (V F : Type) [DecidableEq V] [DecidableEq F] (v : ℕ → V) (f : ℕ → F) (σ : ℕ → ℕ),
    Realize v f (l.map (Slot.rekey σ)) (m.map (Slot.rekey σ)) (b.map (New.rekey σ)) (r.map (reissue σ))
variable {l m n : List Slot} {b d : List New} {r s : List Ticket}
theorem Sound.nil (l : List Slot) : Sound l l [] [] :=
  fun _ _ [_] [_] _ _ _ => Realize.nil _ _ _
theorem Sound.append (h : Sound l m b r) (k : Sound m n d s) :
    Sound l n (b++d) (r++s) := by
  intro V F _ _ v f σ
  rw [List.map_append,List.map_append]
  exact (h V F v f σ).append (k V F v f σ)
theorem Sound.frame (h : Sound l m b r) (z : List Slot) :
    Sound (l++z) (m++z) b r := by
  intro V F _ _ v f σ
  rw [List.map_append,List.map_append]
  exact (h V F v f σ).frame _
theorem Sound.perm {l' m' : List Slot} (h : Sound l m b r)
    (i : List.Perm l l') (j : List.Perm m m') : Sound l' m' b r :=
  fun V F [_] [_] v f σ => (h V F v f σ).perm (i.map _) (j.map _)
end
structure Act where
  src : List Slot
  dst : List Slot
  add : List New
  emit : List Ticket
  legal : Sound src dst add emit

structure Result where
  dst : List Slot
  add : List New
  emit : List Ticket
  deriving DecidableEq

def play : List Slot → List (ℕ × Act) → Option Result
  | l, [] => some ⟨l,[],[]⟩
  | l, (i,q) :: qs =>
    let h := l.rotate i
    if h.take q.src.length = q.src then
      (play (q.dst ++ h.drop q.src.length) qs).map fun k =>
        ⟨k.dst,q.add ++ k.add,q.emit ++ k.emit⟩
    else none

theorem play_sound {l : List Slot} {p : List (ℕ × Act)} {a : Result} (h : play l p = some a) :
    Sound l a.dst a.add a.emit := by
  induction p generalizing l a with
  | nil =>
    simp only [play,Option.some.injEq] at h
    subst a
    exact Sound.nil _
  | cons op tail ih =>
    rcases op with ⟨i,q⟩
    rw [play] at h
    split at h
    · rename_i he
      obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
      have run : Sound (q.src ++ (l.rotate i).drop q.src.length)
          (q.dst ++ (l.rotate i).drop q.src.length) q.add q.emit := Sound.frame q.legal _
      have e := List.take_append_drop q.src.length (l.rotate i)
      rw [he] at e
      rw [e] at run
      exact Sound.append (Sound.perm run (List.rotate_perm ..) (.refl _)) (ih hb)
    · contradiction
def Act.black1 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (n2 : ℕ) (n3 : ℕ) (e3 : Pin) : Act :=
  ⟨[⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,n3 + 1,(x,w),e3⟩],
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),e3⟩],
      [⟨true,i,n1 + 1,(x,s)⟩,⟨false,y,n2 + 1,(i,t)⟩], [(x,i,s),(y,i,t),(y,j,u)],
   fun _ _ [_] [_] v f σ => Realize.black1 v f x i y j (σ s) (σ t) (σ u) (σ w) n0 (e0.1,σ e0.2) n1 n2 n3 (e3.1,σ e3.2)⟩
def Act.black2 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (n2 : ℕ) (e2 : Pin) : Act :=
  ⟨[⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,n2 + 1,(j,u),e2⟩],
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),(y,t)⟩,⟨false,y,n2,(i,t),e2⟩],
      [⟨true,i,n1 + 1,(x,s)⟩], [(x,i,s),(y,i,t)],
   fun _ _ [_] [_] v f σ => Realize.black2 v f x i y j (σ s) (σ t) (σ u) (σ w) n0 (e0.1,σ e0.2) n1 n2 (e2.1,σ e2.2)⟩
def Act.black3 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (e1 : Pin) : Act :=
  ⟨[⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,1,(j,u),(i,t)⟩,⟨true,i,n1 + 1,(y,t),e1⟩],
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),e1⟩],
      [], [(x,i,s)],
   fun _ _ [_] [_] v f σ => Realize.black3 v f x i y j (σ s) (σ t) (σ u) (σ w) n0 (e0.1,σ e0.2) n1 (e1.1,σ e1.2)⟩
def Act.blackDigon (x i j s t u w : ℕ) (n0 : ℕ) (n1 : ℕ) : Act :=
  ⟨[⟨false,x,n0 + 2,(j,u),(j,w)⟩,⟨true,j,1,(x,w),(x,u)⟩],
      [⟨false,x,n0,(i,t),(i,s)⟩,⟨true,i,n1,(x,s),(x,t)⟩],
      [⟨true,i,n1 + 1,(x,s)⟩], [(x,i,s),(x,i,t)],
   fun _ _ [_] [_] v f σ => Realize.blackDigon v f x i j (σ s) (σ t) (σ u) (σ w) n0 n1⟩
def Act.white1 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (n3 : ℕ) : Act :=
  ⟨[⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,n0 + 1,(i,s),e0⟩],
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),(x,w)⟩,⟨false,x,n0,(j,w),e0⟩],
      [⟨false,y,n2 + 1,(i,t)⟩,⟨true,j,n3 + 1,(y,u)⟩], [(y,i,t),(y,j,u),(x,j,w)],
   fun _ _ [_] [_] v f σ => Realize.white1 v f x i y j (σ s) (σ t) (σ u) (σ w) n0 (e0.1,σ e0.2) n1 (e1.1,σ e1.2) n2 n3⟩
def Act.white2 (x i y j s t u w : ℕ) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (n3 : ℕ) (e3 : Pin) : Act :=
  ⟨[⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,1,(i,s),(j,w)⟩,⟨true,j,n3 + 1,(x,w),e3⟩],
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),e3⟩],
      [⟨false,y,n2 + 1,(i,t)⟩], [(y,i,t),(y,j,u)],
   fun _ _ [_] [_] v f σ => Realize.white2 v f x i y j (σ s) (σ t) (σ u) (σ w) n1 (e1.1,σ e1.2) n2 n3 (e3.1,σ e3.2)⟩
def Act.white3 (x i y j s t u w : ℕ) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (e2 : Pin) : Act :=
  ⟨[⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,1,(i,s),(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,n2 + 1,(j,u),e2⟩],
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),e2⟩],
      [], [(y,i,t)],
   fun _ _ [_] [_] v f σ => Realize.white3 v f x i y j (σ s) (σ t) (σ u) (σ w) n1 (e1.1,σ e1.2) n2 (e2.1,σ e2.2)⟩
def Act.whiteDigon (x i y s t u w : ℕ) (n1 : ℕ) (n2 : ℕ) : Act :=
  ⟨[⟨true,i,n1 + 2,(x,w),(x,s)⟩,⟨false,x,1,(i,s),(i,w)⟩],
      [⟨true,i,n1,(y,u),(y,t)⟩,⟨false,y,n2,(i,t),(i,u)⟩],
      [⟨false,y,n2 + 1,(i,t)⟩], [(y,i,t),(y,i,u)],
   fun _ _ [_] [_] v f σ => Realize.whiteDigon v f x i y (σ s) (σ t) (σ u) (σ w) n1 n2⟩
end Tape
omit [Fintype V] [Fintype F] in
theorem Run.touch {T : List (Tile V F)} {X : Boundary V F} {B : Born V (Edge V F)}
    {D : Born F (Edge V F)} {R : Multiset (Key V F)}
    (h : Run T X X.reflect B D R) {k : Key V F} (hk : k ∈ R) :
    Touch T k.1.1 k.1.2 := by
  have hb : bag T Tile.ports = pairs R := add_right_cancel h.balance
  have hm : (k,true) ∈ bag T Tile.ports := by
    rw [hb]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨k,hk,rfl⟩))
  obtain ⟨q,hq,he⟩ := (bag_mem ..).mp hm
  obtain ⟨p,_,e⟩ := Multiset.mem_map.mp he
  exact ⟨q,hq,p.1,p.2,congrArg (fun a => a.1.1.1) e,congrArg (fun a => a.1.1.2) e⟩
omit [Fintype V] [Fintype F] in
theorem Run.open_touch {T : List (Tile V F)} {X Y : Boundary V F} {B : Born V (Edge V F)}
    {D : Born F (Edge V F)} {R : Multiset (Key V F)}
    (h : Run T X Y B D R) {k : Key V F} (hk : k ∈ R) :
    Touch T k.1.1 k.1.2 := by
  have hm : (k,true) ∈ bag T Tile.ports + tag false Y.keys := by
    rw [h.balance]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
      (Multiset.mem_map.mpr ⟨k,hk,rfl⟩))))
  rcases Multiset.mem_add.mp hm with hm|hm
  · obtain ⟨q,hq,he⟩ := (bag_mem ..).mp hm
    obtain ⟨p,_,e⟩ := Multiset.mem_map.mp he
    exact ⟨q,hq,p.1,p.2,congrArg (fun a => a.1.1.1) e,congrArg (fun a => a.1.1.2) e⟩
  · simp [tag] at hm
namespace Tape
open Band
omit [Fintype V] [Fintype F]
theorem allocate (d : A → ℕ) {M : Multiset A} (nd : M.Nodup)
    (B : List New) (e : M.map d = (B.map New.deg : Multiset ℕ)) :
    ∃ g : A → New, M.map g = (B : Multiset New) ∧ ∀ a ∈ M, (g a).deg = d a := by
  induction B generalizing M with
  | nil =>
    have h := congrArg Multiset.card e
    simp at h
    subst M
    exact ⟨fun _ => ⟨false,0,0,(0,0)⟩,by simp,by simp⟩
  | cons x xs ih =>
    change M.map d = x.deg ::ₘ (xs.map New.deg : Multiset ℕ) at e
    obtain ⟨a,ha,ea,rest⟩ := (Multiset.map_eq_cons ..).mpr e
    obtain ⟨l,rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.erase_cons_head] at rest
    obtain ⟨ne,nd⟩ := Multiset.nodup_cons.mp nd
    obtain ⟨f,ef,hf⟩ := ih nd rest
    let g := fun i => if i = a then x else f i
    have gl (i) (hi : i ∈ l) : g i = f i := by
      exact if_neg (by rintro rfl; contradiction)
    refine ⟨g,?_,?_⟩
    · rw [Multiset.map_cons,Multiset.map_congr (s:=l) rfl gl,ef]
      rw [show g a = x from if_pos rfl]; rfl
    · intro i hi
      rcases Multiset.mem_cons.mp hi with rfl|hi
      · simp [g,ea]
      · rw [gl _ hi]; exact hf _ hi

theorem choose_names (d : A → ℕ) {M : Multiset A} (nd : M.Nodup)
    {B : List New} (e : M.map d = (B.map New.deg : Multiset ℕ))
    (nz : B ≠ []) (uniq : (B.map New.name).Nodup) (pos : 0 ∉ B.map New.name) :
    ∃ (g : A → New) (v : ℕ → A), M.map g = (B : Multiset New) ∧
      ∀ i ∈ M, (g i).deg = d i ∧ (g i).name ≠ 0 ∧ v (g i).name = i := by
  classical
  obtain ⟨g,hg,hd⟩ := allocate d nd B e
  have ne : M ≠ 0 := by
    intro h
    rw [h,Multiset.map_zero] at hg
    exact nz (by simpa using hg.symm)
  obtain ⟨a,_⟩ := Multiset.exists_mem_of_ne_zero ne
  let u := fun i => (g i).name
  have ec : M.map u = (B.map New.name : Multiset ℕ) := by
    change M.map u = (B : Multiset New).map New.name
    rw [← hg,Multiset.map_map]; rfl
  have hn : (M.map u).Nodup := by rw [ec]; exact Multiset.coe_nodup.mpr uniq
  have ni : 0 ∉ M.map u := by rw [ec]; exact pos
  have inv (j : ℕ) : ∃ b, ∀ i ∈ M, u i = j → b = i := by
    by_cases h : ∃ i ∈ M, u i = j
    · obtain ⟨i,hi,rfl⟩ := h
      exact ⟨i,fun k hk ek => (Multiset.nodup_map_iff_inj_on nd).mp hn _ hi _ hk ek.symm⟩
    · exact ⟨a,fun i hi e => False.elim (h ⟨i,hi,e⟩)⟩
  choose v hv using inv
  exact ⟨g,v,hg,fun i hi => ⟨hd _ hi,fun e => ni (Multiset.mem_map.mpr ⟨i,hi,e⟩),hv _ i hi rfl⟩⟩
section
omit [DecidableEq V] [DecidableEq F]
def blacks (B : List New) := B.filter fun b => !b.white
def whites (B : List New) := B.filter New.white
def numbers (R : List Ticket) := R.map fun e => e.2.2
def cc (x y s t : ℕ) : List Slot :=
  [⟨false,x,2,(y,t),(y,s)⟩,⟨true,y,2,(x,s),(x,t)⟩]
variable (v : ℕ → V) (f : ℕ → F) (σ : ℕ → ℕ)
theorem read_cc (x y s t : ℕ) :
    read v f ((cc x y s t).map (Slot.rekey σ)) =
      (Gate.mk (v x) (f y) (σ s) (σ t)).cut := by
  simp [read,cc,Slot.rekey,atom,Boundary.plus,Gate.cut]
def stampV (a : New) : Birth V (Edge V F) :=
  ⟨v a.name,a.deg,side (v a.name) (f a.p.1) (σ a.p.2) false⟩
def stampF (a : New) : Birth F (Edge V F) :=
  ⟨f a.name,a.deg,side (v a.p.1) (f a.name) (σ a.p.2) true⟩
theorem hereV (B : List New) :
    bag (B.map (New.rekey σ)) (vr v f) = (blacks B : Multiset New).map (stampV v f σ) := by
  induction B with
  | nil => simp [bag,blacks]
  | cons a l ih =>
    simp only [bag,blacks] at ih ⊢
    cases h : a.white <;> simp only [List.filter_cons,New.rekey,vr,h,coe_push,stampV,List.map_cons, List.sum_cons, Multiset.map_add, Multiset.map_singleton, Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] <;>
      simp only [zero_add,ih,stampV]
theorem hereF (B : List New) :
    bag (B.map (New.rekey σ)) (fr v f) = (whites B : Multiset New).map (stampF v f σ) := by
  induction B with
  | nil => simp [bag,whites]
  | cons a l ih =>
    simp only [bag,whites] at ih ⊢
    cases h : a.white <;> simp only [List.filter_cons,New.rekey,fr,h,coe_push,stampF,List.map_cons, List.sum_cons, Multiset.map_add, Multiset.map_singleton, Bool.false_eq_true,if_false,if_true] <;>
      simp only [zero_add,ih,stampF]
end
omit [DecidableEq A] in
theorem dispatch {l : List New} {M : Multiset A} {g : A → New} {u : ℕ → A}
    {d : A → ℕ} (hg : M.map g = (l : Multiset New))
    (he : ∀ i ∈ M, (g i).deg = d i ∧ u (g i).name = i)
    (p : New → E) (id : E → A) (hp : ∀ a, id (p a) = u a.name) :
    ∃ r : A → E, (l : Multiset New).map (fun a => Birth.mk (u a.name) a.deg (p a)) =
      M.map (anchor d r) ∧ ∀ i ∈ M, id (r i) = i := by
  refine ⟨p ∘ g,?_,fun i hi => (hp _).trans (he i hi).2⟩
  rw [← hg,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i hi
  simp only [Function.comp_apply,anchor,(he i hi).1,(he i hi).2]
omit [DecidableEq A] in
theorem lookup {l : List New} {M : Multiset A} {g : A → New} {u : ℕ → A}
    {d : A → ℕ} (hg : M.map g = (l : Multiset New))
    (he : ∀ i ∈ M, (g i).deg = d i ∧ u (g i).name = i) (a : New) (ha : a ∈ l) :
    d (u a.name) = a.deg := by
  have h : a ∈ M.map g := hg.symm ▸ (show a ∈ (l : Multiset New) from ha)
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp h
  rw [(he i hi).2,(he i hi).1]
omit [DecidableEq A] in
theorem refill {M : Multiset A} {g : A → New} {u : ℕ → A}
    {d : A → ℕ} (he : ∀ i ∈ M, (g i).deg = d i ∧ (g i).name ≠ 0 ∧ u (g i).name = i)
    (a : A) :
    ∀ i ∈ M, (g i).deg = d i ∧ (fun n => if n = 0 then a else u n) (g i).name = i :=
  fun i hi => ⟨(he i hi).1,by simp [(he i hi).2.1,(he i hi).2.2]⟩
section
omit [DecidableEq V] [DecidableEq F]
def rebase (lo s t i : ℕ) := if i = 0 then s else if i = 1 then t else lo + i

theorem issues (v : ℕ → V) (f : ℕ → F)
    (lo s t : ℕ) {R : List Ticket} (nd : (numbers R).Nodup) (nz : ∀ i ∈ numbers R, 2 ≤ i) :
    let S := (((R.map (reissue (rebase lo s t))).map (entry v f)) : Multiset (Key V F))
    S.Nodup ∧ ∀ k ∈ S, lo ≤ k.2 ∧ k.2 < lo + (numbers R).sum + 1 := by
  intro S
  have eq : S.map Prod.snd = ((numbers R).map (fun i => lo+i) : Multiset ℕ) := by
    change ((R.map (reissue (rebase lo s t))).map (entry v f) |>.map Prod.snd : Multiset ℕ) = _
    simp only [numbers,List.map_map]
    apply congrArg (fun l : List ℕ => (l : Multiset ℕ))
    apply List.map_congr_left
    intro k hk
    have n := nz k.2.2 (List.mem_map.mpr ⟨k,hk,rfl⟩)
    simp [entry,reissue,rebase,show k.2.2 ≠ 0 by omega,show k.2.2 ≠ 1 by omega]
  constructor
  · apply Multiset.Nodup.of_map Prod.snd
    rw [eq]
    exact Multiset.coe_nodup.mpr (nd.map (fun _ _ h => Nat.add_left_cancel h))
  · intro k hk
    have := Multiset.mem_map.mpr (show ∃ a ∈ S, Prod.snd a = k.2 from ⟨k,hk,rfl⟩)
    rw [eq] at this
    obtain ⟨i,hi,e⟩ := List.mem_map.mp this
    have h : i ≤ (numbers R).sum := Multiset.le_sum_of_mem (show i ∈ (numbers R : Multiset ℕ) from hi)
    omega

def evidence (B : List New) (R : List Ticket) (p : ℕ × ℕ) :=
  ∃ a ∈ blacks B, ∃ b ∈ whites B, a.deg = p.1 ∧ b.deg = p.2 ∧
    ∃ e ∈ R, e.1 = a.name ∧ e.2.1 = b.name
end
def ready (B : List New) (R : List Ticket) :=
  blacks B ≠ [] ∧ whites B ≠ [] ∧
  ((blacks B).map New.name).Nodup ∧ 0 ∉ (blacks B).map New.name ∧
  ((whites B).map New.name).Nodup ∧ 0 ∉ (whites B).map New.name ∧
  (numbers R).Nodup ∧ ∀ i ∈ numbers R, 2 ≤ i

theorem realizeCC {B : List New} {R : List Ticket} {x y s t : ℕ} {Q : Demand}
    (h : Sound (cc 0 0 0 1) (cc x y s t) B R)
    (hx : x ≠ 0) (hy : y ≠ 0) (hs : 2 ≤ s) (ht : 2 ≤ t) (st : s ≠ t)
    (valid : ready B R) (marks : ∀ p ∈ Q, evidence B R p) :
    Chunk ((blacks B).map New.deg : Multiset ℕ) ((whites B).map New.deg : Multiset ℕ) Q := by
  intro V F _ _ d u M N nm nn em en lo
  obtain ⟨b,w,bn,bp,wn,wp,rn,rp⟩ := valid
  obtain ⟨g,v,hg,eg⟩ := choose_names d nm em b bn bp
  obtain ⟨j,f,hj,ej⟩ := choose_names u nn en w wn wp
  let out : Gate V F := ⟨v x,f y,lo+s,lo+t⟩
  refine ⟨lo + (numbers R).sum + 1,by omega,out,fun eq => st (Nat.add_left_cancel eq),?_⟩
  intro a
  let V' := fun i => if i = 0 then a.x else v i
  let F' := fun i => if i = 0 then a.y else f i
  let σ := rebase lo a.s a.t
  obtain ⟨T,run⟩ := h V F V' F' σ
  rw [read_cc,read_cc,hereV,hereF] at run
  have ein : Gate.mk (V' 0) (F' 0) (σ 0) (σ 1) = a := rfl
  have eout : Gate.mk (V' x) (F' y) (σ s) (σ t) = out := by
    simp [V',F',hx,hy,σ,rebase,out,show s ≠ 0 by omega,show t ≠ 0 by omega,
      show s ≠ 1 by omega,show t ≠ 1 by omega]
  rw [ein,eout] at run
  have rv := refill eg a.x
  have sf := refill ej a.y
  obtain ⟨r,er,hr⟩ := dispatch (u:=V') hg rv (fun b => (stampV V' F' σ b).root)
    (fun e => e.1.1.1) (fun _ => rfl)
  obtain ⟨z,ez,hz⟩ := dispatch (u:=F') hj sf (fun b => (stampF V' F' σ b).root)
    (fun e => e.1.1.2) (fun _ => rfl)
  change (blacks B : Multiset New).map (stampV V' F' σ) = _ at er
  change (whites B : Multiset New).map (stampF V' F' σ) = _ at ez
  rw [er,ez] at run
  obtain ⟨nd,limit⟩ := issues V' F' lo a.s a.t rn rp
  refine ⟨T,_,r,z,run,nd,limit,hr,hz,?_⟩
  intro p hp
  obtain ⟨l,hl,m,hm,el,em',k,hk,kl,km⟩ := marks p hp
  refine ⟨V' l.name,F' m.name,(lookup (u:=V') hg rv l hl).trans el,(lookup (u:=F') hj sf m hm).trans em',?_⟩
  rw [← kl,← km]
  exact run.open_touch (k := entry V' F' (reissue σ k))
    (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨k,hk,rfl⟩,rfl⟩)
def guess (n x y : ℕ) (a b : Slot) (rest : List Slot) : Option Act :=
  let s := 3*n
  let t := s+1
  let u := s+2
  if x ≠ 0 ∧ y ≠ 0 then
    if a.white then
      some (Act.white1 b.name a.name n n a.r.2 s t u (b.due-1) b.r (a.due-1) a.l (x-1) (y-1))
    else
      some (Act.black1 a.name n n b.name s t u a.r.2 (a.due-1) a.l (y-1) (x-1) (b.due-1) b.r)
  else if x = 0 ∧ y = 0 then
    match rest with
    | c::d::_ =>
      if a.white then
        some (Act.white3 b.name a.name d.name c.name a.r.2 s c.r.2 b.r.2
          (a.due-1) a.l (d.due-1) d.r)
      else
        some (Act.black3 a.name d.name c.name b.name s c.r.2 b.r.2 a.r.2
          (a.due-1) a.l (d.due-1) d.r)
    | _ => none
  else if a.white then
    match rest with
    | [] => some (Act.whiteDigon b.name a.name n a.r.2 s t b.r.2 (a.due-2) (x-1))
    | c::_ => some (Act.white2 b.name a.name n c.name a.r.2 s t b.r.2
        (a.due-1) a.l (x-1) (c.due-1) c.r)
  else
    match rest with
    | [] => some (Act.blackDigon a.name n b.name s t b.r.2 a.r.2 (a.due-2) (y-1))
    | c::_ => some (Act.black2 a.name n c.name b.name s t b.r.2 a.r.2
        (a.due-1) a.l (y-1) (c.due-1) c.r)

def decode (n i : ℕ) : List Slot → Option Act
  | a::b::l => guess n (i/32%32) (i/1024) a b l
  | _ => none
def normalize (l : List Slot) :=
  match l with
  | a::_ => if a.white then l.rotate 1 else l
  | [] => []
theorem normalize_perm (l : List Slot) : List.Perm (normalize l) l := by
  cases l with
  | nil => exact List.Perm.refl _
  | cons a l =>
    simp only [normalize]
    split
    · exact List.rotate_perm _ _
    · exact List.Perm.refl _

def replay : ℕ → List Slot → List ℕ → Option Result
  | _, l, [] => some ⟨l,[],[]⟩
  | n, l, i :: tail =>
    let h := l.rotate (i%32)
    match decode n i h with
    | none => none
    | some q =>
      if h.take q.src.length = q.src then
        (replay (n+1) (normalize (q.dst ++ h.drop q.src.length)) tail).map fun k =>
          ⟨k.dst,q.add ++ k.add,q.emit ++ k.emit⟩
      else none

theorem replay_sound {n : ℕ} {l : List Slot} {p : List ℕ} {a : Result}
    (h : replay n l p = some a) : Sound l a.dst a.add a.emit := by
  induction p generalizing n l a with
  | nil =>
    simp only [replay,Option.some.injEq] at h
    subst a; exact Sound.nil _
  | cons i tail ih =>
    rw [replay] at h
    split at h
    · contradiction
    · rename_i q _
      split at h
      · rename_i he
        obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
        have run : Sound (q.src ++ (l.rotate (i%32)).drop q.src.length)
            (q.dst ++ (l.rotate (i%32)).drop q.src.length) q.add q.emit := Sound.frame q.legal _
        have e := List.take_append_drop q.src.length (l.rotate (i%32))
        rw [he] at e
        rw [e] at run
        exact Sound.append (Sound.perm run (List.rotate_perm ..) (normalize_perm _).symm) (ih hb)
      · contradiction

def hits (Q : List (ℕ × ℕ)) (B : List New) (R : List Ticket) :=
  ∀ p ∈ Q, evidence B R p
instance (B : List New) (R : List Ticket) : Decidable (ready B R) := by unfold ready; infer_instance
instance (B : List New) (R : List Ticket) (p : ℕ × ℕ) : Decidable (evidence B R p) := by
  unfold evidence; infer_instance
instance (Q : List (ℕ × ℕ)) (B : List New) (R : List Ticket) : Decidable (hits Q B R) := by
  unfold hits; infer_instance
def accepts (I J : List ℕ) (Q : List (ℕ × ℕ)) (a : Result) :=
  match a.dst with
  | [b,c] =>
    let s := b.r.2
    let t := b.l.2
    decide (b.name ≠ 0 ∧ c.name ≠ 0 ∧ 2 ≤ s ∧ 2 ≤ t ∧ s ≠ t ∧
      [b,c] = cc b.name c.name s t ∧ ready a.add a.emit ∧
      (blacks a.add).map New.deg = I ∧ (whites a.add).map New.deg = J ∧ hits Q a.add a.emit)
  | _ => false
def check (I J : List ℕ) (Q : List (ℕ × ℕ)) (p : List ℕ) :=
  (replay 1 (cc 0 0 0 1) p).any (accepts I J Q)
theorem check_sound {I J : List ℕ} {Q : List (ℕ × ℕ)} (p : List ℕ)
    (h : check I J Q p = true) : Chunk I J {q | q ∈ Q} := by
  unfold check at h
  cases e : replay 1 (cc 0 0 0 1) p with
  | none => simp [e] at h
  | some a =>
    have run := replay_sound e
    rw [e] at h
    change accepts I J Q a = true at h
    unfold accepts at h
    split at h
    · rename_i b c l
      obtain ⟨hb,hc,hs,ht,st,eq,hv,hi,hj,hm⟩ := of_decide_eq_true h
      rw [l,eq] at run
      rw [← hi,← hj]
      intro V F _ _ d t
      exact realizeCC (Q:={q | q ∈ Q}) run hb hc hs ht st hv hm d t
    · contradiction
end Tape
end Flux
namespace Five
abbrev State := ℕ × ℕ × ℕ × ℕ × ℕ
def bad : List State := [(0, 1, 1, 0, 0), (1, 1, 0, 0, 1), (1, 1, 1, 1, 0), (2, 1, 0, 0, 0), (2, 1, 0, 1, 1), (2, 2, 1, 0, 0), (3, 1, 0, 1, 0)]
def seeds : List State := [(0, 1, 1, 1, 1), (0, 1, 2, 2, 0), (0, 1, 2, 3, 1), (0, 1, 3, 4, 0), (0, 2, 1, 0, 2), (0, 2, 1, 1, 3), (0, 2, 2, 0, 0), (0, 3, 1, 0, 4), (1, 0, 0, 1, 0), (1, 0, 0, 2, 1), (1, 0, 1, 3, 0), (1, 0, 1, 4, 1), (1, 0, 2, 5, 0), (1, 0, 2, 6, 1), (1, 1, 0, 1, 2), (1, 1, 1, 2, 1), (1, 1, 2, 3, 0), (1, 1, 2, 4, 1), (1, 1, 3, 5, 0), (1, 2, 0, 0, 3), (1, 2, 0, 1, 4), (1, 2, 1, 0, 1), (1, 2, 1, 1, 2), (1, 2, 2, 1, 0), (1, 3, 0, 0, 5), (1, 3, 1, 0, 3), (1, 3, 1, 1, 4), (2, 1, 0, 2, 2), (2, 1, 1, 2, 0), (2, 2, 0, 0, 2), (2, 2, 0, 1, 3), (2, 2, 1, 1, 1), (2, 3, 0, 0, 4), (2, 3, 0, 1, 5), (2, 3, 1, 0, 2), (2, 3, 1, 1, 3), (2, 3, 2, 0, 0), (2, 4, 1, 0, 4), (3, 1, 0, 2, 1), (3, 2, 0, 0, 1), (3, 2, 0, 1, 2), (3, 2, 1, 1, 0), (3, 3, 0, 0, 3), (3, 3, 0, 1, 4), (3, 3, 1, 0, 1), (3, 3, 1, 1, 2), (3, 4, 1, 0, 3), (3, 4, 1, 1, 4), (4, 1, 0, 2, 0), (4, 2, 0, 0, 0), (4, 2, 0, 1, 1), (4, 3, 0, 0, 2), (4, 3, 0, 1, 3), (4, 3, 1, 0, 0), (4, 3, 1, 1, 1), (4, 4, 0, 0, 4), (4, 4, 1, 0, 2), (4, 4, 1, 1, 3), (4, 5, 1, 0, 4), (5, 2, 0, 1, 0), (5, 3, 0, 0, 1), (5, 3, 1, 1, 0), (6, 3, 0, 0, 0), (6, 3, 0, 1, 1), (6, 4, 1, 0, 0), (7, 3, 0, 1, 0)]
open Flux Flux.Band Flux.Tape
def left (p a _b e _q : ℕ) : Multiset ℕ :=
  Multiset.replicate (2*p+a) 3 + Multiset.replicate e 4 + Multiset.replicate a 5
def right (p _a b _e q : ℕ) : Multiset ℕ :=
  Multiset.replicate b 3 + Multiset.replicate q 4 + Multiset.replicate (2*p+b) 5
def Full (X Y : Multiset ℕ) :=
  ∀ x ∈ X, ∀ y ∈ Y, ∃ Q, Chunk X Y Q ∧ (x,y) ∈ Q
def Sol (p a b e q : ℕ) := Full (left p a b e q) (right p a b e q)

theorem complete1 {p a b e q : ℕ} {I J : List ℕ} {Q : List (ℕ × ℕ)}
    (h : Chunk (I : Multiset ℕ) (J : Multiset ℕ) {z | z ∈ Q})
    (u : left p a b e q = (I : Multiset ℕ)) (v : right p a b e q = (J : Multiset ℕ))
    (c : ∀ x ∈ I, ∀ y ∈ J, (x,y) ∈ Q) :
    Sol p a b e q := by
  unfold Sol
  rw [u,v]
  exact fun x hx y hy => ⟨_,h,c x (Multiset.mem_coe.mp hx) y (Multiset.mem_coe.mp hy)⟩

theorem complete2 {p a b e q : ℕ} {I J K L : List ℕ} {Q R : List (ℕ × ℕ)}
    (h : Chunk (I : Multiset ℕ) (J : Multiset ℕ) {z | z ∈ Q})
    (g : Chunk (K : Multiset ℕ) (L : Multiset ℕ) {z | z ∈ R})
    (u : left p a b e q = (I : Multiset ℕ)) (v : right p a b e q = (J : Multiset ℕ))
    (w : (K : Multiset ℕ) = (I : Multiset ℕ)) (z : (L : Multiset ℕ) = (J : Multiset ℕ))
    (c : ∀ x ∈ I, ∀ y ∈ J, (x,y) ∈ Q ∨ (x,y) ∈ R) :
    Sol p a b e q := by
  unfold Sol
  rw [u,v]
  rw [w,z] at g
  intro x hx y hy
  rcases c x (Multiset.mem_coe.mp hx) y (Multiset.mem_coe.mp hy) with l|r
  · exact ⟨_,h,l⟩
  · exact ⟨_,g,r⟩

theorem complete3 {p a b e q : ℕ} {I J K L M N : List ℕ} {Q R T : List (ℕ × ℕ)}
    (h : Chunk (I : Multiset ℕ) (J : Multiset ℕ) {z | z ∈ Q})
    (g : Chunk (K : Multiset ℕ) (L : Multiset ℕ) {z | z ∈ R})
    (i : Chunk (M : Multiset ℕ) (N : Multiset ℕ) {z | z ∈ T})
    (u : left p a b e q = (I : Multiset ℕ)) (v : right p a b e q = (J : Multiset ℕ))
    (w : (K : Multiset ℕ) = (I : Multiset ℕ)) (z : (L : Multiset ℕ) = (J : Multiset ℕ))
    (s : (M : Multiset ℕ) = (I : Multiset ℕ)) (t : (N : Multiset ℕ) = (J : Multiset ℕ))
    (c : ∀ x ∈ I, ∀ y ∈ J, (x,y) ∈ Q ∨ (x,y) ∈ R ∨ (x,y) ∈ T) :
    Sol p a b e q := by
  unfold Sol
  rw [u,v]
  rw [w,z] at g
  rw [s,t] at i
  intro x hx y hy
  rcases c x (Multiset.mem_coe.mp hx) y (Multiset.mem_coe.mp hy) with l|r|v
  · exact ⟨_,h,l⟩
  · exact ⟨_,g,r⟩
  · exact ⟨_,i,v⟩

set_option maxHeartbeats 10000000 in
theorem small (p a b e q : ℕ) (x : 0 < p+a) (y : 0 < p+b) (s : e+2*a=q+2*b+p)
    (n0 : ¬ (2 ≤ e ∧ 2 ≤ q))
    (n1 : ¬ (2 ≤ a ∧ 2 ≤ b))
    (n2 : ¬ (2 ≤ p ∧ 2 ≤ e))
    (n3 : ¬ (5 ≤ p ∧ 3 ≤ a))
    (n4 : ¬ (3 ≤ b ∧ 5 ≤ e))
    (n5 : ¬ (3 ≤ a ∧ 5 ≤ q)) :
    (p,a,b,e,q) ∈ bad ∨ (p,a,b,e,q) ∈ seeds := by
  by_cases h : q ≤ 1
  · by_cases h : q ≤ 0
    · by_cases h : p ≤ 1
      · by_cases h : b ≤ 1
        · by_cases h : a ≤ 0
          · by_cases h : b ≤ 0
            · have z : (p,a,b,e,q) = (1, 0, 0, 1, 0) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (1, 0, 1, 3, 0) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
          · by_cases h : p ≤ 0
            · have z : (p,a,b,e,q) = (0, 1, 1, 0, 0) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (1, 1, 1, 1, 0) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
        · by_cases h : p ≤ 0
          · by_cases h : b ≤ 2
            · have z : (p,a,b,e,q) = (0, 1, 2, 2, 0) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (0, 1, 3, 4, 0) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
          · by_cases h : a ≤ 0
            · have z : (p,a,b,e,q) = (1, 0, 2, 5, 0) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (1, 1, 2, 3, 0) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
      · by_cases h : p ≤ 3
        · by_cases h : p ≤ 2
          · by_cases h : a ≤ 1
            · have z : (p,a,b,e,q) = (2, 1, 0, 0, 0) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (2, 2, 1, 0, 0) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
          · by_cases h : a ≤ 1
            · have z : (p,a,b,e,q) = (3, 1, 0, 1, 0) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (3, 2, 1, 1, 0) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
        · by_cases h : p ≤ 4
          · by_cases h : a ≤ 2
            · have z : (p,a,b,e,q) = (4, 2, 0, 0, 0) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (4, 3, 1, 0, 0) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
          · have z : (p,a,b,e,q) = (5, 2, 0, 1, 0) := by
              simp only [Prod.mk.injEq]; omega
            rw [z]
            decide
    · by_cases h : p ≤ 1
      · by_cases h : e ≤ 2
        · by_cases h : b ≤ 0
          · by_cases h : a ≤ 0
            · have z : (p,a,b,e,q) = (1, 0, 0, 2, 1) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (1, 1, 0, 0, 1) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
          · by_cases h : p ≤ 0
            · have z : (p,a,b,e,q) = (0, 1, 1, 1, 1) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · by_cases h : a ≤ 1
              · have z : (p,a,b,e,q) = (1, 1, 1, 2, 1) := by
                  simp only [Prod.mk.injEq]; omega
                rw [z]
                decide
              · have z : (p,a,b,e,q) = (1, 2, 1, 0, 1) := by
                  simp only [Prod.mk.injEq]; omega
                rw [z]
                decide
        · by_cases h : a ≤ 0
          · by_cases h : b ≤ 1
            · have z : (p,a,b,e,q) = (1, 0, 1, 4, 1) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (1, 0, 2, 6, 1) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
          · by_cases h : p ≤ 0
            · have z : (p,a,b,e,q) = (0, 1, 2, 3, 1) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (1, 1, 2, 4, 1) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
      · by_cases h : b ≤ 0
        · by_cases h : p ≤ 2
          · have z : (p,a,b,e,q) = (2, 1, 0, 1, 1) := by
              simp only [Prod.mk.injEq]; omega
            rw [z]
            decide
          · by_cases h : p ≤ 3
            · have z : (p,a,b,e,q) = (3, 2, 0, 0, 1) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (4, 2, 0, 1, 1) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
        · by_cases h : p ≤ 2
          · have z : (p,a,b,e,q) = (2, 2, 1, 1, 1) := by
              simp only [Prod.mk.injEq]; omega
            rw [z]
            decide
          · by_cases h : p ≤ 3
            · have z : (p,a,b,e,q) = (3, 3, 1, 0, 1) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (4, 3, 1, 1, 1) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
  · by_cases h : e ≤ 0
    · by_cases h : p ≤ 2
      · by_cases h : p ≤ 1
        · by_cases h : p ≤ 0
          · by_cases h : a ≤ 2
            · have z : (p,a,b,e,q) = (0, 2, 1, 0, 2) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (0, 3, 1, 0, 4) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
          · by_cases h : a ≤ 2
            · have z : (p,a,b,e,q) = (1, 2, 0, 0, 3) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (1, 3, 1, 0, 3) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
        · by_cases h : b ≤ 0
          · by_cases h : a ≤ 2
            · have z : (p,a,b,e,q) = (2, 2, 0, 0, 2) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (2, 3, 0, 0, 4) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
          · by_cases h : a ≤ 3
            · have z : (p,a,b,e,q) = (2, 3, 1, 0, 2) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (2, 4, 1, 0, 4) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
      · by_cases h : b ≤ 0
        · by_cases h : p ≤ 3
          · have z : (p,a,b,e,q) = (3, 3, 0, 0, 3) := by
              simp only [Prod.mk.injEq]; omega
            rw [z]
            decide
          · by_cases h : a ≤ 3
            · have z : (p,a,b,e,q) = (4, 3, 0, 0, 2) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (4, 4, 0, 0, 4) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
        · by_cases h : p ≤ 3
          · have z : (p,a,b,e,q) = (3, 4, 1, 0, 3) := by
              simp only [Prod.mk.injEq]; omega
            rw [z]
            decide
          · by_cases h : a ≤ 4
            · have z : (p,a,b,e,q) = (4, 4, 1, 0, 2) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (4, 5, 1, 0, 4) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
    · by_cases h : p ≤ 2
      · by_cases h : b ≤ 0
        · by_cases h : p ≤ 1
          · by_cases h : a ≤ 1
            · have z : (p,a,b,e,q) = (1, 1, 0, 1, 2) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (1, 2, 0, 1, 4) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
          · have z : (p,a,b,e,q) = (2, 2, 0, 1, 3) := by
              simp only [Prod.mk.injEq]; omega
            rw [z]
            decide
        · by_cases h : a ≤ 2
          · by_cases h : p ≤ 0
            · have z : (p,a,b,e,q) = (0, 2, 1, 1, 3) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (1, 2, 1, 1, 2) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
          · by_cases h : p ≤ 1
            · have z : (p,a,b,e,q) = (1, 3, 1, 1, 4) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (2, 3, 1, 1, 3) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
      · by_cases h : b ≤ 0
        · by_cases h : p ≤ 3
          · by_cases h : a ≤ 2
            · have z : (p,a,b,e,q) = (3, 2, 0, 1, 2) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (3, 3, 0, 1, 4) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
          · have z : (p,a,b,e,q) = (4, 3, 0, 1, 3) := by
              simp only [Prod.mk.injEq]; omega
            rw [z]
            decide
        · by_cases h : p ≤ 3
          · by_cases h : a ≤ 3
            · have z : (p,a,b,e,q) = (3, 3, 1, 1, 2) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
            · have z : (p,a,b,e,q) = (3, 4, 1, 1, 4) := by
                simp only [Prod.mk.injEq]; omega
              rw [z]
              decide
          · have z : (p,a,b,e,q) = (4, 4, 1, 1, 3) := by
              simp only [Prod.mk.injEq]; omega
            rw [z]
            decide

set_option maxHeartbeats 3000000 in
theorem seed0 : Sol 0 1 1 1 1 :=
  complete2
    (check_sound (I:=[4, 3, 5]) (J:=[4, 5, 3]) (Q:=[(3, 4), (3, 5), (4, 4), (4, 5), (5, 3), (5, 5)]) [4225, 1, 5216, 2, 161, 3072] (by decide))
    (check_sound (I:=[4, 3, 5]) (J:=[5, 3, 4]) (Q:=[(3, 3), (3, 4), (3, 5), (4, 3), (4, 5), (5, 3), (5, 4), (5, 5)]) [5248, 3169, 2, 163, 4096, 1] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed1 : Sol 0 1 2 2 0 :=
  complete1
    (check_sound (I:=[5, 4, 3, 4]) (J:=[3, 5, 3, 5]) (Q:=[(3, 3), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [3233, 1, 5120, 129, 3168, 5122, 129, 0] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed2 : Sol 0 1 2 3 1 :=
  complete2
    (check_sound (I:=[4, 3, 4, 4, 5]) (J:=[5, 4, 3, 5, 3]) (Q:=[(3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 5)]) [5249, 4192, 3, 131, 3074, 131, 5120, 1, 161, 3072] (by decide))
    (check_sound (I:=[5, 4, 4, 3, 4]) (J:=[3, 4, 5, 3, 5]) (Q:=[(3, 3), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4)]) [3232, 2, 4096, 129, 5120, 129, 3168, 5122, 129, 0] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed3 : Sol 0 1 3 4 0 :=
  complete1
    (check_sound (I:=[4, 3, 5, 4, 4, 4]) (J:=[5, 3, 5, 3, 3, 5]) (Q:=[(3, 3), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [5248, 2, 3169, 161, 5122, 2, 3200, 131, 3072, 5122, 131, 1] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed4 : Sol 0 2 1 0 2 :=
  complete1
    (check_sound (I:=[3, 5, 3, 5]) (J:=[5, 4, 3, 4]) (Q:=[(3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 3169, 161, 4096, 1] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed5 : Sol 0 2 1 1 3 :=
  complete2
    (check_sound (I:=[3, 4, 5, 3, 5]) (J:=[5, 4, 4, 3, 4]) (Q:=[(3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 3), (5, 4)]) [5217, 1, 129, 4096, 161, 4096, 3169, 161, 4096, 1] (by decide))
    (check_sound (I:=[3, 5, 4, 3, 5]) (J:=[5, 4, 4, 3, 4]) (Q:=[(3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (5, 3), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 4225, 97, 3072, 163, 4096, 1] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed6 : Sol 0 2 2 0 0 :=
  complete1
    (check_sound (I:=[3, 5, 3, 5]) (J:=[5, 3, 5, 3]) (Q:=[(3, 3), (3, 5), (5, 3), (5, 5)]) [5217, 1, 161, 3072, 5217, 1, 161, 3072] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed7 : Sol 0 3 1 0 4 :=
  complete1
    (check_sound (I:=[3, 5, 3, 5, 3, 5]) (J:=[5, 4, 4, 4, 3, 4]) (Q:=[(3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 4192, 163, 4098, 99, 3074, 161, 4098, 2] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed8 : Sol 1 0 0 1 0 :=
  complete1
    (check_sound (I:=[3, 4, 3]) (J:=[5, 5]) (Q:=[(3, 5), (4, 5)]) [5217, 1, 129, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed9 : Sol 1 0 0 2 1 :=
  complete1
    (check_sound (I:=[3, 4, 3, 4]) (J:=[5, 5, 4]) (Q:=[(3, 4), (3, 5), (4, 4), (4, 5)]) [5217, 1, 129, 5120, 97, 4225, 1] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed10 : Sol 1 0 1 3 0 :=
  complete1
    (check_sound (I:=[3, 4, 4, 3, 4]) (J:=[5, 5, 3, 5]) (Q:=[(3, 3), (3, 5), (4, 3), (4, 5)]) [5217, 1, 129, 5120, 129, 3169, 5122, 131, 1] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed11 : Sol 1 0 1 4 1 :=
  complete1
    (check_sound (I:=[3, 4, 4, 4, 3, 4]) (J:=[5, 5, 4, 3, 5]) (Q:=[(3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5)]) [5217, 1, 129, 5120, 129, 4225, 3074, 99, 5120, 129, 0] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed12 : Sol 1 0 2 5 0 :=
  complete1
    (check_sound (I:=[3, 4, 4, 4, 4, 3, 4]) (J:=[5, 5, 3, 5, 3, 5]) (Q:=[(3, 3), (3, 5), (4, 3), (4, 5)]) [5217, 1, 129, 5120, 129, 3201, 5122, 131, 3074, 99, 5120, 131, 1] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed13 : Sol 1 0 2 6 1 :=
  complete2
    (check_sound (I:=[3, 4, 3, 4, 4, 4, 4, 4]) (J:=[5, 5, 4, 5, 3, 3, 5]) (Q:=[(3, 4), (3, 5), (4, 3), (4, 4), (4, 5)]) [5217, 1, 129, 5120, 97, 4224, 2, 5249, 1, 3201, 129, 3072, 5122, 129, 0] (by decide))
    (check_sound (I:=[4, 4, 3, 4, 4, 4, 3, 4]) (J:=[4, 5, 3, 5, 5, 3, 5]) (Q:=[(3, 3), (3, 5), (4, 3), (4, 4), (4, 5)]) [4225, 1, 5249, 3168, 3, 131, 5122, 2, 129, 5120, 129, 3169, 5122, 129, 0] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed14 : Sol 1 1 0 1 2 :=
  complete1
    (check_sound (I:=[3, 5, 3, 3, 4]) (J:=[5, 4, 4, 5]) (Q:=[(3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 4193, 97, 5120, 131, 1] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed15 : Sol 1 1 1 2 1 :=
  complete3
    (check_sound (I:=[3, 4, 3, 4, 3, 5]) (J:=[5, 5, 4, 5, 3]) (Q:=[(3, 4), (3, 5), (4, 4), (4, 5), (5, 3), (5, 5)]) [5217, 1, 129, 5120, 97, 4225, 1, 5217, 1, 161, 3072] (by decide))
    (check_sound (I:=[4, 5, 3, 3, 4, 3]) (J:=[4, 3, 5, 5, 5]) (Q:=[(3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [4225, 1, 3233, 1, 5120, 97, 5217, 1, 129, 5120, 97] (by decide))
    (check_sound (I:=[3, 5, 3, 4, 4, 3]) (J:=[5, 3, 5, 4, 5]) (Q:=[(3, 3), (3, 5), (4, 4), (4, 5), (5, 3), (5, 5)]) [5217, 1, 161, 3072, 5216, 2, 129, 4096, 129, 5120, 97] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed16 : Sol 1 1 2 3 0 :=
  complete1
    (check_sound (I:=[5, 3, 3, 4, 4, 3, 4]) (J:=[3, 5, 5, 5, 3, 5]) (Q:=[(3, 3), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [3233, 1, 5120, 97, 5216, 2, 129, 5120, 129, 3169, 5122, 131, 1] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed17 : Sol 1 1 2 4 1 :=
  complete2
    (check_sound (I:=[3, 4, 3, 4, 4, 3, 4, 5]) (J:=[5, 5, 4, 5, 3, 5, 3]) (Q:=[(3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 5)]) [5217, 1, 129, 5120, 97, 4225, 1, 5249, 1, 3168, 131, 5122, 2, 161, 3072] (by decide))
    (check_sound (I:=[5, 4, 3, 3, 4, 4, 3, 4]) (J:=[3, 4, 5, 5, 5, 3, 5]) (Q:=[(3, 3), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4)]) [3232, 2, 4096, 129, 5120, 97, 5217, 1, 129, 5120, 129, 3168, 5122, 129, 0] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed18 : Sol 1 1 3 5 0 :=
  complete1
    (check_sound (I:=[4, 3, 4, 4, 3, 4, 3, 4, 5]) (J:=[5, 3, 5, 5, 5, 3, 5, 3]) (Q:=[(3, 3), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [5248, 2, 3168, 131, 5122, 2, 129, 5120, 97, 5248, 2, 3168, 131, 5120, 1, 161, 3072] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed19 : Sol 1 2 0 0 3 :=
  complete1
    (check_sound (I:=[3, 5, 3, 3, 5, 3]) (J:=[5, 4, 4, 4, 5]) (Q:=[(3, 4), (3, 5), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 4193, 97, 4096, 161, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed20 : Sol 1 2 0 1 4 :=
  complete1
    (check_sound (I:=[3, 4, 5, 3, 3, 5, 3]) (J:=[5, 4, 4, 4, 4, 5]) (Q:=[(3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [5217, 1, 129, 4096, 161, 4096, 4193, 97, 4096, 161, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed21 : Sol 1 2 1 0 1 :=
  complete1
    (check_sound (I:=[3, 5, 3, 3, 5, 3]) (J:=[5, 4, 5, 3, 5]) (Q:=[(3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 5217, 97, 3072, 161, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed22 : Sol 1 2 1 1 2 :=
  complete2
    (check_sound (I:=[3, 4, 5, 3, 3, 5, 3]) (J:=[5, 4, 4, 5, 3, 5]) (Q:=[(3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 129, 4096, 161, 4096, 5217, 97, 3072, 163, 0, 5120, 97] (by decide))
    (check_sound (I:=[4, 3, 5, 3, 3, 5, 3]) (J:=[5, 3, 5, 4, 4, 5]) (Q:=[(3, 3), (3, 4), (3, 5), (4, 3), (4, 5), (5, 3), (5, 4), (5, 5)]) [5249, 3168, 3, 163, 5120, 1, 4192, 99, 4098, 161, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed23 : Sol 1 2 2 1 0 :=
  complete1
    (check_sound (I:=[4, 3, 5, 3, 3, 5, 3]) (J:=[5, 3, 5, 5, 3, 5]) (Q:=[(3, 3), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [5248, 2, 3169, 161, 5120, 1, 5217, 97, 3072, 161, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed24 : Sol 1 3 0 0 5 :=
  complete1
    (check_sound (I:=[3, 5, 3, 3, 5, 3, 3, 5]) (J:=[5, 4, 4, 5, 4, 4, 4]) (Q:=[(3, 4), (3, 5), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 4193, 97, 5120, 161, 0, 4192, 4098, 99, 161, 4096, 1] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed25 : Sol 1 3 1 0 3 :=
  complete1
    (check_sound (I:=[3, 5, 3, 5, 3, 3, 5, 3]) (J:=[5, 4, 3, 5, 4, 4, 5]) (Q:=[(3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 3169, 161, 5122, 2, 4192, 99, 4098, 163, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed26 : Sol 1 3 1 1 4 :=
  complete2
    (check_sound (I:=[3, 4, 5, 3, 5, 3, 3, 5, 3]) (J:=[5, 4, 4, 3, 5, 4, 4, 5]) (Q:=[(3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 129, 4096, 161, 4096, 3169, 161, 5120, 1, 4192, 99, 4098, 161, 0, 5120, 97] (by decide))
    (check_sound (I:=[4, 5, 5, 3, 3, 3, 3, 5, 3]) (J:=[4, 3, 4, 4, 5, 5, 4, 5]) (Q:=[(3, 4), (3, 5), (4, 3), (4, 4), (5, 3), (5, 4), (5, 5)]) [4225, 1, 3232, 2, 4096, 161, 4096, 5217, 97, 5120, 99, 97, 4096, 161, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed27 : Sol 2 1 0 2 2 :=
  complete1
    (check_sound (I:=[3, 4, 5, 3, 3, 3, 3, 4]) (J:=[5, 4, 4, 5, 5, 5]) (Q:=[(3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [5217, 1, 129, 4096, 161, 4096, 5217, 97, 5120, 97, 97, 5122, 129, 0] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed28 : Sol 2 1 1 2 0 :=
  complete1
    (check_sound (I:=[4, 3, 5, 3, 3, 3, 3, 4]) (J:=[5, 3, 5, 5, 5, 5]) (Q:=[(3, 3), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [5248, 2, 3169, 161, 5120, 1, 5216, 99, 5122, 99, 97, 5120, 129, 0] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed29 : Sol 2 2 0 0 2 :=
  complete1
    (check_sound (I:=[3, 5, 3, 3, 3, 3, 5, 3]) (J:=[5, 4, 5, 5, 4, 5]) (Q:=[(3, 4), (3, 5), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 5217, 97, 5120, 97, 97, 4098, 163, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed30 : Sol 2 2 0 1 3 :=
  complete1
    (check_sound (I:=[3, 4, 5, 3, 3, 3, 3, 5, 3]) (J:=[5, 4, 4, 5, 5, 4, 5]) (Q:=[(3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [5217, 1, 129, 4096, 161, 4096, 5217, 97, 5120, 99, 97, 4096, 163, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed31 : Sol 2 2 1 1 1 :=
  complete2
    (check_sound (I:=[4, 3, 5, 3, 3, 3, 3, 5, 3]) (J:=[5, 3, 5, 5, 5, 4, 5]) (Q:=[(3, 3), (3, 4), (3, 5), (4, 3), (4, 5), (5, 3), (5, 4), (5, 5)]) [5249, 1, 3169, 161, 5120, 1, 5217, 97, 5120, 99, 97, 4096, 161, 0, 5120, 97] (by decide))
    (check_sound (I:=[3, 5, 3, 4, 3, 3, 3, 5, 3]) (J:=[5, 5, 5, 3, 5, 4, 5]) (Q:=[(3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [5216, 2, 161, 5120, 5217, 129, 3170, 101, 5124, 1, 99, 4096, 161, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed32 : Sol 2 3 0 0 4 :=
  complete1
    (check_sound (I:=[3, 5, 3, 3, 5, 3, 3, 3, 5, 3]) (J:=[5, 4, 4, 5, 4, 5, 4, 5]) (Q:=[(3, 4), (3, 5), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 4193, 97, 5120, 161, 0, 4192, 5122, 97, 97, 4098, 163, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed33 : Sol 2 3 0 1 5 :=
  complete1
    (check_sound (I:=[3, 4, 5, 3, 3, 5, 3, 3, 3, 5, 3]) (J:=[5, 4, 4, 4, 5, 4, 5, 4, 5]) (Q:=[(3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [5217, 1, 129, 4096, 161, 4096, 4193, 97, 5120, 161, 0, 4192, 5122, 97, 97, 4098, 161, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed34 : Sol 2 3 1 0 2 :=
  complete1
    (check_sound (I:=[3, 5, 3, 5, 3, 3, 3, 3, 5, 3]) (J:=[5, 4, 3, 5, 5, 5, 4, 5]) (Q:=[(3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 3169, 161, 5122, 2, 5217, 97, 5120, 99, 97, 4096, 161, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed35 : Sol 2 3 1 1 3 :=
  complete2
    (check_sound (I:=[3, 4, 5, 3, 5, 3, 3, 3, 3, 5, 3]) (J:=[5, 4, 4, 3, 5, 5, 5, 4, 5]) (Q:=[(3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 129, 4096, 161, 4096, 3169, 161, 5120, 1, 5217, 97, 5120, 97, 97, 4098, 161, 0, 5120, 97] (by decide))
    (check_sound (I:=[4, 5, 5, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[4, 3, 4, 5, 5, 4, 5, 5, 5]) (Q:=[(3, 4), (3, 5), (4, 3), (4, 4), (5, 3), (5, 4), (5, 5)]) [4225, 1, 3232, 2, 4096, 161, 5120, 5217, 97, 4194, 101, 5124, 97, 5120, 97, 0, 163, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed36 : Sol 2 3 2 0 0 :=
  complete1
    (check_sound (I:=[3, 5, 3, 5, 3, 3, 3, 3, 5, 3]) (J:=[5, 3, 5, 5, 5, 3, 5, 5]) (Q:=[(3, 3), (3, 5), (5, 3), (5, 5)]) [5217, 1, 161, 3072, 5217, 1, 161, 5120, 5217, 97, 3168, 5122, 99, 0, 161, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed37 : Sol 2 4 1 0 4 :=
  complete1
    (check_sound (I:=[3, 5, 3, 5, 3, 5, 3, 3, 3, 3, 5, 3]) (J:=[5, 4, 3, 4, 5, 4, 5, 5, 4, 5]) (Q:=[(3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 3169, 161, 4098, 2, 5217, 1, 161, 4096, 5216, 99, 5122, 97, 97, 4098, 163, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed38 : Sol 3 1 0 2 1 :=
  complete2
    (check_sound (I:=[3, 4, 3, 3, 5, 3, 3, 3, 3, 4]) (J:=[5, 5, 5, 4, 5, 5, 5]) (Q:=[(3, 4), (3, 5), (4, 5), (5, 4), (5, 5)]) [5217, 1, 129, 5120, 97, 5217, 1, 161, 4096, 5216, 99, 5122, 99, 97, 5120, 129, 0] (by decide))
    (check_sound (I:=[4, 3, 4, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 5, 5, 4, 5, 5, 5]) (Q:=[(3, 4), (3, 5), (4, 4), (4, 5), (5, 5)]) [5248, 2, 5217, 129, 5120, 97, 4193, 97, 5122, 101, 97, 5120, 1, 163, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed39 : Sol 3 2 0 0 1 :=
  complete1
    (check_sound (I:=[5, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 4, 5, 5, 5, 5, 5]) (Q:=[(3, 4), (3, 5), (5, 4), (5, 5)]) [5281, 4192, 3, 5219, 5124, 97, 99, 99, 5120, 101, 97, 5122, 4, 163, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed40 : Sol 3 2 0 1 2 :=
  complete1
    (check_sound (I:=[3, 4, 5, 3, 3, 3, 3, 3, 5, 3, 3]) (J:=[5, 4, 5, 5, 4, 5, 5, 5]) (Q:=[(3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [5217, 1, 129, 4096, 161, 5120, 5216, 99, 4195, 97, 5122, 97, 5120, 165, 97, 0, 3, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed41 : Sol 3 2 1 1 0 :=
  complete2
    (check_sound (I:=[5, 3, 3, 3, 3, 5, 3, 3, 3, 3, 4]) (J:=[5, 3, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 3), (3, 5), (4, 5), (5, 3), (5, 5)]) [5281, 1, 3168, 5217, 5124, 101, 3, 97, 161, 5122, 2, 5217, 97, 5120, 97, 97, 5122, 129, 0] (by decide))
    (check_sound (I:=[3, 5, 4, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 5, 5, 5, 3, 5, 5, 5]) (Q:=[(3, 3), (3, 5), (4, 3), (4, 5), (5, 5)]) [5216, 2, 161, 5120, 5248, 99, 5219, 97, 3074, 97, 5124, 97, 5120, 99, 3, 161, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed42 : Sol 3 3 0 0 3 :=
  complete1
    (check_sound (I:=[3, 5, 3, 3, 5, 3, 3, 3, 3, 5, 3, 3]) (J:=[5, 4, 4, 5, 5, 5, 4, 5, 5]) (Q:=[(3, 4), (3, 5), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 4193, 97, 5120, 161, 0, 5217, 5122, 99, 97, 4192, 5122, 165, 97, 0, 3, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed43 : Sol 3 3 0 1 4 :=
  complete1
    (check_sound (I:=[3, 4, 5, 3, 3, 5, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 4, 4, 4, 5, 5, 5, 4, 5, 5]) (Q:=[(3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [5217, 1, 129, 4096, 161, 4096, 4193, 97, 5120, 161, 0, 5217, 5122, 99, 97, 4195, 97, 5120, 1, 161, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed44 : Sol 3 3 1 0 1 :=
  complete1
    (check_sound (I:=[3, 5, 3, 3, 3, 3, 5, 3, 3, 3, 3, 5]) (J:=[5, 4, 5, 5, 5, 5, 5, 3, 5]) (Q:=[(3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 5217, 97, 5120, 97, 97, 5122, 161, 0, 5217, 5122, 97, 97, 3169, 5124, 161, 0, 0] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed45 : Sol 3 3 1 1 2 :=
  complete2
    (check_sound (I:=[3, 4, 5, 3, 3, 3, 3, 5, 3, 3, 3, 3, 5]) (J:=[5, 4, 4, 5, 5, 5, 5, 5, 3, 5]) (Q:=[(3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 129, 4096, 161, 4096, 5217, 97, 5120, 99, 97, 5120, 163, 1, 5216, 5122, 99, 97, 3171, 161, 5120, 1, 3] (by decide))
    (check_sound (I:=[4, 5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[4, 3, 4, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 5), (4, 3), (4, 4), (5, 3), (5, 4), (5, 5)]) [4225, 1, 3233, 1, 4096, 161, 5120, 5217, 97, 5217, 5124, 97, 97, 97, 5124, 101, 97, 5122, 4, 161, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed46 : Sol 3 4 1 0 3 :=
  complete1
    (check_sound (I:=[3, 5, 3, 5, 3, 5, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 4, 3, 4, 5, 5, 5, 4, 5, 5, 5]) (Q:=[(3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 3169, 161, 4098, 2, 5217, 1, 161, 5120, 5216, 99, 4193, 97, 5120, 101, 97, 5122, 4, 163, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed47 : Sol 3 4 1 1 4 :=
  complete2
    (check_sound (I:=[3, 4, 5, 3, 5, 3, 5, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 4, 4, 3, 4, 5, 5, 5, 4, 5, 5, 5]) (Q:=[(3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 129, 4096, 161, 4096, 3169, 161, 4096, 1, 5217, 1, 161, 5120, 5217, 97, 4192, 101, 5122, 101, 5124, 101, 3, 161, 0, 5120, 97] (by decide))
    (check_sound (I:=[4, 5, 5, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[4, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 4), (3, 5), (4, 3), (4, 4), (5, 3), (5, 4), (5, 5)]) [4224, 2, 3232, 2, 4096, 161, 4096, 4192, 163, 5122, 99, 5122, 97, 5218, 101, 5124, 101, 5124, 99, 99, 99, 5124, 4, 161, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed48 : Sol 4 1 0 2 0 :=
  complete1
    (check_sound (I:=[3, 5, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4]) (J:=[5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 5), (4, 5), (5, 5)]) [5217, 1, 161, 5120, 5217, 97, 5219, 97, 5120, 101, 97, 5120, 97, 131, 5124, 4, 99, 5122, 129, 0] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed49 : Sol 4 2 0 0 0 :=
  complete1
    (check_sound (I:=[3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 5), (5, 5)]) [5217, 1, 161, 5120, 5216, 99, 5218, 101, 5122, 101, 97, 5120, 97, 99, 5122, 1, 163, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed50 : Sol 4 2 0 1 1 :=
  complete2
    (check_sound (I:=[3, 4, 3, 3, 5, 3, 3, 3, 3, 3, 5, 3, 3]) (J:=[5, 5, 5, 5, 5, 4, 5, 5, 5]) (Q:=[(3, 4), (3, 5), (4, 5), (5, 5)]) [5217, 1, 129, 5120, 97, 5217, 1, 161, 5120, 5216, 4193, 97, 97, 5124, 101, 5124, 161, 97, 0, 2, 5120, 97] (by decide))
    (check_sound (I:=[3, 4, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 4, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [5217, 1, 129, 4096, 161, 5120, 5217, 97, 5218, 101, 5124, 101, 97, 5122, 97, 5120, 99, 3, 163, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed51 : Sol 4 3 0 0 2 :=
  complete1
    (check_sound (I:=[3, 5, 3, 5, 3, 3, 3, 3, 3, 3, 3, 5, 3, 3]) (J:=[5, 4, 4, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 4), (3, 5), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 4193, 161, 5120, 97, 5120, 99, 5218, 101, 5122, 101, 97, 5120, 101, 5124, 161, 99, 3, 2, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed52 : Sol 4 3 0 1 3 :=
  complete1
    (check_sound (I:=[3, 4, 5, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [5217, 1, 129, 4096, 161, 4096, 4193, 161, 5120, 97, 5120, 99, 5216, 101, 5124, 97, 99, 5124, 97, 99, 5122, 1, 163, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed53 : Sol 4 3 1 0 0 :=
  complete1
    (check_sound (I:=[3, 5, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 3, 5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 3), (3, 5), (5, 3), (5, 5)]) [5217, 1, 161, 3072, 5217, 1, 161, 5120, 5217, 97, 5217, 5124, 97, 99, 99, 5120, 101, 5124, 99, 0, 161, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed54 : Sol 4 3 1 1 1 :=
  complete2
    (check_sound (I:=[3, 4, 3, 3, 5, 3, 3, 3, 3, 5, 3, 3, 3, 3, 5]) (J:=[5, 5, 5, 4, 5, 5, 5, 5, 5, 3, 5]) (Q:=[(3, 3), (3, 4), (3, 5), (4, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 129, 5120, 97, 5216, 2, 161, 4096, 5216, 99, 5122, 99, 97, 5120, 161, 0, 5217, 5122, 99, 97, 3169, 5124, 161, 0, 0] (by decide))
    (check_sound (I:=[4, 5, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[4, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 5), (4, 3), (4, 4), (5, 3), (5, 4), (5, 5)]) [4224, 2, 3233, 1, 5120, 97, 5216, 2, 161, 5120, 5216, 99, 5216, 101, 5124, 97, 99, 5124, 97, 99, 5122, 1, 163, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed55 : Sol 4 4 0 0 4 :=
  complete1
    (check_sound (I:=[3, 5, 3, 3, 5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 4), (3, 5), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 4193, 97, 4096, 161, 0, 4096, 161, 5120, 5217, 97, 5219, 97, 5120, 101, 97, 5120, 97, 5120, 97, 0, 163, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed56 : Sol 4 4 1 0 2 :=
  complete1
    (check_sound (I:=[3, 5, 3, 5, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 4, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 3169, 161, 4098, 2, 5217, 1, 161, 5120, 5217, 97, 5218, 101, 5124, 101, 5124, 99, 97, 5124, 99, 0, 163, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed57 : Sol 4 4 1 1 3 :=
  complete1
    (check_sound (I:=[3, 5, 3, 4, 5, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 4, 3, 5, 4, 4, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 3169, 129, 5120, 1, 161, 4096, 4193, 161, 5120, 97, 5120, 99, 5216, 101, 5124, 101, 97, 5122, 101, 5124, 101, 3, 161, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed58 : Sol 4 5 1 0 4 :=
  complete1
    (check_sound (I:=[3, 5, 3, 5, 3, 5, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 4, 3, 4, 5, 4, 4, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 3169, 161, 4098, 2, 5217, 1, 161, 4096, 4192, 163, 5122, 99, 5122, 97, 5216, 5122, 101, 99, 99, 5120, 97, 99, 5122, 1, 161, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed59 : Sol 5 2 0 1 0 :=
  complete1
    (check_sound (I:=[3, 4, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 5), (4, 5), (5, 5)]) [5217, 1, 129, 5120, 97, 5216, 2, 161, 5120, 5217, 97, 5216, 5122, 99, 99, 99, 5122, 97, 5120, 97, 0, 161, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed60 : Sol 5 3 0 0 1 :=
  complete1
    (check_sound (I:=[3, 5, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 4), (3, 5), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 5217, 97, 5120, 97, 161, 5122, 99, 5122, 97, 5219, 97, 5120, 101, 97, 5120, 97, 99, 5122, 1, 163, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed61 : Sol 5 3 1 1 0 :=
  complete1
    (check_sound (I:=[4, 3, 5, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 3), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [5248, 2, 3169, 161, 5120, 1, 5216, 99, 5122, 97, 161, 5122, 99, 5122, 97, 5216, 5122, 97, 97, 5124, 99, 97, 97, 5122, 4, 161, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed62 : Sol 6 3 0 0 0 :=
  complete1
    (check_sound (I:=[3, 5, 3, 3, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 5), (5, 5)]) [5217, 1, 161, 5120, 5216, 99, 5218, 101, 5122, 101, 161, 5120, 97, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 97, 97, 97, 5124, 4, 163, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed63 : Sol 6 3 0 1 1 :=
  complete2
    (check_sound (I:=[3, 4, 3, 3, 5, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 4), (3, 5), (4, 5), (5, 4), (5, 5)]) [5217, 1, 129, 5120, 97, 5217, 1, 161, 4096, 5216, 99, 5122, 97, 161, 5122, 99, 5122, 97, 5216, 101, 5122, 97, 5120, 101, 97, 97, 5124, 1, 163, 0, 5120, 97] (by decide))
    (check_sound (I:=[3, 4, 5, 3, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [5216, 2, 129, 4096, 161, 5120, 5217, 97, 5216, 101, 5122, 161, 5120, 99, 99, 5120, 97, 99, 5122, 101, 5124, 101, 5124, 101, 97, 97, 5124, 1, 161, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed64 : Sol 6 4 1 0 0 :=
  complete1
    (check_sound (I:=[3, 5, 3, 5, 3, 3, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 3), (3, 5), (5, 3), (5, 5)]) [5217, 1, 161, 3072, 5217, 1, 161, 5120, 5217, 97, 5217, 5124, 97, 99, 163, 5120, 97, 5120, 97, 99, 5122, 101, 5124, 101, 97, 5122, 97, 5120, 97, 0, 163, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem seed65 : Sol 7 3 0 1 0 :=
  complete1
    (check_sound (I:=[3, 4, 3, 3, 5, 3, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(3, 5), (4, 5), (5, 5)]) [5217, 1, 129, 5120, 97, 5216, 2, 161, 5120, 5217, 97, 5216, 5122, 99, 163, 5120, 99, 99, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 101, 5124, 99, 0, 163, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)


theorem plus {p a b e q i j k l m : ℕ} {Q}
    (chunk : Chunk (left i j k l m) (right i j k l m) Q)
    (old : Sol p a b e q)
    (a1 : 0 < j → 0 < a) (b1 : 0 < k → 0 < b) (e1 : 0 < l → 0 < e)
    (q1 : 0 < m → 0 < q) (p1 : 0 < i → 0 < p) :
    Sol (p+i) (a+j) (b+k) (e+l) (q+m) := by
  have X : left (p+i) (a+j) (b+k) (e+l) (q+m) = left p a b e q + left i j k l m := by
    simp only [left, show 2*(p+i)+(a+j)=2*p+a+(2*i+j) by omega, Multiset.replicate_add]
    ac_rfl
  have Y : right (p+i) (a+j) (b+k) (e+l) (q+m) = right p a b e q + right i j k l m := by
    simp only [right, show 2*(p+i)+(b+k)=2*p+b+(2*i+k) by omega, Multiset.replicate_add]
    ac_rfl
  unfold Sol
  rw [X,Y]
  intro x hx y hy
  have ux : x ∈ left p a b e q := by
    simp only [left,Multiset.mem_add,Multiset.mem_replicate] at hx ⊢
    omega
  have uy : y ∈ right p a b e q := by
    simp only [right,Multiset.mem_add,Multiset.mem_replicate] at hy ⊢
    omega
  obtain ⟨D,h,hD⟩ := old x ux y uy
  exact ⟨_,h.append chunk,Or.inl hD⟩


def ok (s : State) := Sol s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
set_option maxHeartbeats 1800000 in
theorem allSeeds : ∀ t ∈ seeds, ok t := by
  simp only [seeds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const, and_true]
  exact ⟨seed0,seed1,seed2,seed3,seed4,seed5,seed6,seed7,seed8,seed9,seed10,seed11,seed12,seed13,seed14,seed15,seed16,seed17,seed18,seed19,seed20,seed21,seed22,seed23,seed24,seed25,seed26,seed27,seed28,seed29,seed30,seed31,seed32,seed33,seed34,seed35,seed36,seed37,seed38,seed39,seed40,seed41,seed42,seed43,seed44,seed45,seed46,seed47,seed48,seed49,seed50,seed51,seed52,seed53,seed54,seed55,seed56,seed57,seed58,seed59,seed60,seed61,seed62,seed63,seed64,seed65⟩

theorem base {p a b e q : ℕ} (h : (p,a,b,e,q) ∈ seeds) : Sol p a b e q :=
  allSeeds _ h

theorem pay0 : ∃ Q, Chunk (left 0 0 0 1 1) (right 0 0 0 1 1) Q := by
  rw [show left 0 0 0 1 1 = (↑([4] : List ℕ)) by decide,
      show right 0 0 0 1 1 = (↑([4] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[4]) (J:=[4]) (Q:=[]) [4225, 1] (by decide))⟩

theorem rescue0 (p a b e q : ℕ) (h : 2 ≤ e ∧ 2 ≤ q)
    (r : (p, a, b, (e-1), (q-1)) ∈ bad) :
    (p,a,b,e,q) ∈ bad ∨ (p,a,b,e,q) ∈ seeds := by
  simp only [bad,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at r
  rcases r with r|r|r|r|r|r|r
  · omega
  · omega
  · omega
  · omega
  · have h : (p,a,b,e,q) = (2, 1, 0, 2, 2) := by simp only [Prod.mk.injEq]; omega
    rw [h]
    decide
  · omega
  · omega


theorem pay1 : ∃ Q, Chunk (left 0 1 1 0 0) (right 0 1 1 0 0) Q := by
  rw [show left 0 1 1 0 0 = (↑([3, 5] : List ℕ)) by decide,
      show right 0 1 1 0 0 = (↑([5, 3] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 5]) (J:=[5, 3]) (Q:=[]) [5216, 2, 161, 3072] (by decide))⟩

theorem rescue1 (p a b e q : ℕ) (h : 2 ≤ a ∧ 2 ≤ b)
    (r : (p, (a-1), (b-1), e, q) ∈ bad) :
    (p,a,b,e,q) ∈ bad ∨ (p,a,b,e,q) ∈ seeds := by
  simp only [bad,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at r
  rcases r with r|r|r|r|r|r|r
  · have h : (p,a,b,e,q) = (0, 2, 2, 0, 0) := by simp only [Prod.mk.injEq]; omega
    rw [h]
    decide
  · omega
  · have h : (p,a,b,e,q) = (1, 2, 2, 1, 0) := by simp only [Prod.mk.injEq]; omega
    rw [h]
    decide
  · omega
  · omega
  · have h : (p,a,b,e,q) = (2, 3, 2, 0, 0) := by simp only [Prod.mk.injEq]; omega
    rw [h]
    decide
  · omega


theorem pay2 : ∃ Q, Chunk (left 1 0 0 1 0) (right 1 0 0 1 0) Q := by
  rw [show left 1 0 0 1 0 = (↑([3, 4, 3] : List ℕ)) by decide,
      show right 1 0 0 1 0 = (↑([5, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 4, 3]) (J:=[5, 5]) (Q:=[]) [5216, 2, 129, 5120, 97] (by decide))⟩

theorem rescue2 (p a b e q : ℕ) (h : 2 ≤ p ∧ 2 ≤ e)
    (r : ((p-1), a, b, (e-1), q) ∈ bad) :
    (p,a,b,e,q) ∈ bad ∨ (p,a,b,e,q) ∈ seeds := by
  simp only [bad,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at r
  rcases r with r|r|r|r|r|r|r
  · omega
  · omega
  · have h : (p,a,b,e,q) = (2, 1, 1, 2, 0) := by simp only [Prod.mk.injEq]; omega
    rw [h]
    decide
  · omega
  · have h : (p,a,b,e,q) = (3, 1, 0, 2, 1) := by simp only [Prod.mk.injEq]; omega
    rw [h]
    decide
  · omega
  · have h : (p,a,b,e,q) = (4, 1, 0, 2, 0) := by simp only [Prod.mk.injEq]; omega
    rw [h]
    decide


theorem pay3 : ∃ Q, Chunk (left 4 2 0 0 0) (right 4 2 0 0 0) Q := by
  rw [show left 4 2 0 0 0 = (↑([3, 5, 3, 3, 3, 3, 3, 3, 3, 5, 3, 3] : List ℕ)) by decide,
      show right 4 2 0 0 0 = (↑([5, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 5, 3, 3, 3, 3, 3, 3, 3, 5, 3, 3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[]) [5217, 1, 161, 5120, 5217, 97, 5218, 101, 5124, 101, 97, 5122, 101, 5124, 161, 99, 3, 2, 5120, 97] (by decide))⟩

theorem rescue3 (p a b e q : ℕ) (h : 5 ≤ p ∧ 3 ≤ a)
    (r : ((p-4), (a-2), b, e, q) ∈ bad) :
    (p,a,b,e,q) ∈ bad ∨ (p,a,b,e,q) ∈ seeds := by
  simp only [bad,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at r
  rcases r with r|r|r|r|r|r|r
  · omega
  · have h : (p,a,b,e,q) = (5, 3, 0, 0, 1) := by simp only [Prod.mk.injEq]; omega
    rw [h]
    decide
  · have h : (p,a,b,e,q) = (5, 3, 1, 1, 0) := by simp only [Prod.mk.injEq]; omega
    rw [h]
    decide
  · have h : (p,a,b,e,q) = (6, 3, 0, 0, 0) := by simp only [Prod.mk.injEq]; omega
    rw [h]
    decide
  · have h : (p,a,b,e,q) = (6, 3, 0, 1, 1) := by simp only [Prod.mk.injEq]; omega
    rw [h]
    decide
  · have h : (p,a,b,e,q) = (6, 4, 1, 0, 0) := by simp only [Prod.mk.injEq]; omega
    rw [h]
    decide
  · have h : (p,a,b,e,q) = (7, 3, 0, 1, 0) := by simp only [Prod.mk.injEq]; omega
    rw [h]
    decide


theorem pay4 : ∃ Q, Chunk (left 0 0 2 4 0) (right 0 0 2 4 0) Q := by
  rw [show left 0 0 2 4 0 = (↑([4, 4, 4, 4] : List ℕ)) by decide,
      show right 0 0 2 4 0 = (↑([5, 3, 3, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[4, 4, 4, 4]) (J:=[5, 3, 3, 5]) (Q:=[]) [5249, 1, 3200, 131, 3074, 5122, 129, 0] (by decide))⟩

theorem rescue4 (p a b e q : ℕ) (h : 3 ≤ b ∧ 5 ≤ e)
    (r : (p, a, (b-2), (e-4), q) ∈ bad) :
    (p,a,b,e,q) ∈ bad ∨ (p,a,b,e,q) ∈ seeds := by
  simp only [bad,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at r
  rcases r with r|r|r|r|r|r|r
  · omega
  · omega
  · have h : (p,a,b,e,q) = (1, 1, 3, 5, 0) := by simp only [Prod.mk.injEq]; omega
    rw [h]
    decide
  · omega
  · omega
  · omega
  · omega


theorem pay5 : ∃ Q, Chunk (left 0 2 0 0 4) (right 0 2 0 0 4) Q := by
  rw [show left 0 2 0 0 4 = (↑([5, 3, 3, 5] : List ℕ)) by decide,
      show right 0 2 0 0 4 = (↑([4, 4, 4, 4] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 3, 3, 5]) (J:=[4, 4, 4, 4]) (Q:=[]) [4256, 2, 4193, 4098, 99, 161, 4098, 2] (by decide))⟩

theorem rescue5 (p a b e q : ℕ) (h : 3 ≤ a ∧ 5 ≤ q)
    (r : (p, (a-2), b, e, (q-4)) ∈ bad) :
    (p,a,b,e,q) ∈ bad ∨ (p,a,b,e,q) ∈ seeds := by
  simp only [bad,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at r
  rcases r with r|r|r|r|r|r|r
  · omega
  · have h : (p,a,b,e,q) = (1, 3, 0, 0, 5) := by simp only [Prod.mk.injEq]; omega
    rw [h]
    decide
  · omega
  · omega
  · have h : (p,a,b,e,q) = (2, 3, 0, 1, 5) := by simp only [Prod.mk.injEq]; omega
    rw [h]
    decide
  · omega
  · omega

set_option maxHeartbeats 2000000 in
theorem solve (n : ℕ) :
    ∀ (p a b e q : ℕ), p+a+b+e+q=n → 0 < p+a → 0 < p+b → e+2*a=q+2*b+p →
      (p,a,b,e,q) ∉ bad → Sol p a b e q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p a b e q hn x y s hb
    subst n
    by_cases h0 : 2 ≤ e ∧ 2 ≤ q
    · by_cases h : (p, a, b, (e-1), (q-1)) ∈ bad
      · exact base ((rescue0 _ _ _ _ _ h0 h).resolve_left hb)
      have z := ih _ (show p+a+b+(e-1)+(q-1) < p+a+b+e+q by omega)
        p a b (e-1) (q-1) rfl (by omega) (by omega) (by omega) h
      obtain ⟨_,pay⟩ := pay0
      have j := plus pay z (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [Nat.add_zero p, Nat.add_zero a, Nat.add_zero b, show e-1+1=e by omega, show q-1+1=q by omega] at j
    by_cases h1 : 2 ≤ a ∧ 2 ≤ b
    · by_cases h : (p, (a-1), (b-1), e, q) ∈ bad
      · exact base ((rescue1 _ _ _ _ _ h1 h).resolve_left hb)
      have z := ih _ (show p+(a-1)+(b-1)+e+q < p+a+b+e+q by omega)
        p (a-1) (b-1) e q rfl (by omega) (by omega) (by omega) h
      obtain ⟨_,pay⟩ := pay1
      have j := plus pay z (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [Nat.add_zero p, show a-1+1=a by omega, show b-1+1=b by omega, Nat.add_zero e, Nat.add_zero q] at j
    by_cases h2 : 2 ≤ p ∧ 2 ≤ e
    · by_cases h : ((p-1), a, b, (e-1), q) ∈ bad
      · exact base ((rescue2 _ _ _ _ _ h2 h).resolve_left hb)
      have z := ih _ (show (p-1)+a+b+(e-1)+q < p+a+b+e+q by omega)
        (p-1) a b (e-1) q rfl (by omega) (by omega) (by omega) h
      obtain ⟨_,pay⟩ := pay2
      have j := plus pay z (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [show p-1+1=p by omega, Nat.add_zero a, Nat.add_zero b, show e-1+1=e by omega, Nat.add_zero q] at j
    by_cases h3 : 5 ≤ p ∧ 3 ≤ a
    · by_cases h : ((p-4), (a-2), b, e, q) ∈ bad
      · exact base ((rescue3 _ _ _ _ _ h3 h).resolve_left hb)
      have z := ih _ (show (p-4)+(a-2)+b+e+q < p+a+b+e+q by omega)
        (p-4) (a-2) b e q rfl (by omega) (by omega) (by omega) h
      obtain ⟨_,pay⟩ := pay3
      have j := plus pay z (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [show p-4+4=p by omega, show a-2+2=a by omega, Nat.add_zero b, Nat.add_zero e, Nat.add_zero q] at j
    by_cases h4 : 3 ≤ b ∧ 5 ≤ e
    · by_cases h : (p, a, (b-2), (e-4), q) ∈ bad
      · exact base ((rescue4 _ _ _ _ _ h4 h).resolve_left hb)
      have z := ih _ (show p+a+(b-2)+(e-4)+q < p+a+b+e+q by omega)
        p a (b-2) (e-4) q rfl (by omega) (by omega) (by omega) h
      obtain ⟨_,pay⟩ := pay4
      have j := plus pay z (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [Nat.add_zero p, Nat.add_zero a, show b-2+2=b by omega, show e-4+4=e by omega, Nat.add_zero q] at j
    by_cases h5 : 3 ≤ a ∧ 5 ≤ q
    · by_cases h : (p, (a-2), b, e, (q-4)) ∈ bad
      · exact base ((rescue5 _ _ _ _ _ h5 h).resolve_left hb)
      have z := ih _ (show p+(a-2)+b+e+(q-4) < p+a+b+e+q by omega)
        p (a-2) b e (q-4) rfl (by omega) (by omega) (by omega) h
      obtain ⟨_,pay⟩ := pay5
      have j := plus pay z (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [Nat.add_zero p, show a-2+2=a by omega, Nat.add_zero b, Nat.add_zero e, show q-4+4=q by omega] at j
    exact base ((small p a b e q x y s h0 h1 h2 h3 h4 h5).resolve_left hb)
end Five

namespace FirstLayer
def field (N k : ℕ) : ℕ := N / 32^k % 32
abbrev Axis := ℕ → Bool → ℕ
def here (X : Axis) (i : ℕ) : ℕ := X (i/4) (i/2%2 == 1)
def other (X : Axis) (i : ℕ) : ℕ := X (i/4) (!(i/2%2 == 1))
def src (Y : Axis) (i : ℕ) : ℕ := Y (i/4) (i%2 == 1)
def dst (Y : Axis) (i : ℕ) : ℕ := Y (i/4) (!(i%2 == 1))
def bytes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, c => c%256 :: bytes n (c/256)
def cuts : List ℕ → ℕ → List (List ℕ)
  | [], _ => []
  | d::D, c => bytes d c :: cuts D (c/256^d)
def path (X Y : Axis) (r finish : ℕ) : ℕ → List ℕ → Bool
  | a, [] => a == finish
  | a, i::I => here X i == r && src Y i == a && path X Y r finish (dst Y i) I
def ringOK (X Y : Axis) (r : ℕ) (I : List ℕ) : Bool :=
  path X Y r (src Y (I.headD 0)) (src Y (I.headD 0)) I
def value (s : List ℕ) : ℕ := (s.map (fun a => 128^a)).sum
def darts (e : ℕ) : List ℕ := (List.range e).flatMap fun i => [2*i,2*i+1]
def turn (X Y : Axis) (e : ℕ) (S : List (List ℕ)) : Bool :=
  let l := S.flatten.map (·/2)
  l.length < 128 && (2*e < 128) && value l == value (darts e) &&
  S.zipIdx.all (fun p => ringOK X Y p.2 p.1)
def front (X Y : Axis) (ranks : ℕ) (S : List (List ℕ)) : Bool :=
  S.zipIdx.all fun p =>
    ((1 < p.2) || p.1.any (fun i => src Y i == p.2)) &&
    (p.2 == 0 || p.1.any (fun i => field ranks (other X i) < field ranks p.2))
def axis (N b : ℕ) : Axis := fun k u => field N (4*k+b+if u then 1 else 0)
def check (D F : List ℕ) (N r a b : ℕ) : Bool :=
  let e := D.length+F.length
  let S := cuts D a
  let X := axis N 0
  let Y := axis N 2
  turn X Y e S && front X Y r S && turn Y X e (cuts F b)

theorem splitZero (l : List ℕ) : ∃ k, ∃ r : List ℕ, l.Perm (List.replicate k 0 ++ r.map Nat.succ) := by
  induction l with
  | nil => exact ⟨0,[],List.Perm.refl _⟩
  | cons a l ih =>
    obtain ⟨k,r,h⟩ := ih
    cases a with
    | zero => exact ⟨k+1,r,by rw [List.replicate_succ,List.cons_append]; exact h.cons _⟩
    | succ a =>
      refine ⟨k,a::r,?_⟩
      rw [List.map_cons]
      exact (h.cons _).trans (List.perm_middle.symm)

theorem value_split (l : List ℕ) (k : ℕ) (r : List ℕ)
    (h : l.Perm (List.replicate k 0 ++ r.map Nat.succ)) :
    value l = k + 128 * value r := by
  have hu : value (r.map Nat.succ) = 128 * value r := by
    clear h
    induction r with
    | nil => rfl
    | cons a r ih =>
      simp only [value,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih, pow_succ]
      ring
  unfold value at hu ⊢
  rw [(h.map _).sum_eq,List.map_append,List.sum_append,hu]
  simp

theorem value_perm_aux (v : ℕ) (l s : List ℕ) (hl : l.length < 128) (hs : s.length < 128)
    (h1 : value l = v) (h2 : value s = v) : l.Perm s := by
  induction v using Nat.strong_induction_on generalizing l s with
  | h v ih =>
    by_cases hv : v = 0
    · have hn (a : List ℕ) (he : value a = v) : a = [] := by
        cases a with
        | nil => rfl
        | cons b a =>
          simp only [value,List.map_cons,List.sum_cons,hv] at he
          have hp : 0 < 128^b := by positivity
          omega
      rw [hn l h1,hn s h2]
    obtain ⟨k,a,ha⟩ := splitZero l
    obtain ⟨j,b,hb⟩ := splitZero s
    have ea := value_split l k a ha
    have eb := value_split s j b hb
    have la := ha.length_eq
    have lb := hb.length_eq
    simp only [List.length_append,List.length_replicate,List.length_map] at la lb
    have eq : k=j := by omega
    subst j
    have p := ih (value a) (by omega) a b (by omega) (by omega) rfl (by omega)
    exact ha.trans ((List.Perm.append_left _ (p.map _)).trans hb.symm)

theorem turn_elim {X Y : Axis} {e : ℕ} {S : List (List ℕ)} (h : turn X Y e S) :
    (S.flatten.map (·/2)).Perm (darts e) ∧
      ∀ I r, (I,r) ∈ S.zipIdx → ringOK X Y r I := by
  simp only [turn,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  refine ⟨value_perm_aux _ _ _ h.1.1.1 ?_ h.1.2 rfl,fun I r hp => h.2 (I,r) hp⟩
  simpa [darts,List.length_flatMap,mul_comm] using h.1.1.2

theorem bytes_len (d c : ℕ) : (bytes d c).length = d := by
  induction d generalizing c <;> simp [bytes, *]

theorem cut_lengths (D : List ℕ) (a : ℕ) : (cuts D a).map List.length = D := by
  induction D generalizing a <;> simp [cuts,bytes_len, *]

theorem path_here {X Y : Axis} {r b a : ℕ} {I : List ℕ} (h : path X Y r b a I) :
    ∀ t ∈ I, here X t = r := by
  induction I generalizing a with
  | nil => simp
  | cons t I ih =>
    simp only [path,Bool.and_eq_true,beq_iff_eq] at h
    exact List.forall_mem_cons.mpr ⟨h.1.1,ih h.2⟩

theorem path_sum {X Y : Axis} {r b a : ℕ} {I : List ℕ} (h : path X Y r b a I) (f : ℕ → ℕ) :
    (I.map (f ∘ src Y)).sum + f b = (I.map (f ∘ dst Y)).sum + f a := by
  induction I generalizing a with
  | nil => simp [path] at h; simp [h]
  | cons t I ih =>
    simp only [path,Bool.and_eq_true,beq_iff_eq] at h
    have he := ih h.2
    simp only [List.map_cons,List.sum_cons,Function.comp_apply,h.1.2]
    omega

theorem path_color {X Y : Axis} {r b a : ℕ} {I : List ℕ} (h : path X Y r b a I) (z : ℕ → Bool)
    (hz : ∀ t ∈ I, z (src Y t) = z (dst Y t)) :
    ∀ t ∈ I, z (src Y t) = z a ∧ z (dst Y t) = z a := by
  induction I generalizing a with
  | nil => simp
  | cons t I ih =>
    simp only [path,Bool.and_eq_true,beq_iff_eq] at h
    rw [List.forall_mem_cons] at hz ⊢
    have eq := hz.1.symm.trans (congrArg z h.1.2)
    exact ⟨⟨congrArg z h.1.2,eq⟩,by rw [← eq]; exact ih h.2 hz.2⟩

section
variable {X Y : Axis} {e : ℕ} {S : List (List ℕ)}
def useEnd (X : Axis) (d : ℕ) := X (d/2) (d%2 == 1)
theorem end_here (X : Axis) (i : ℕ) : here X i = useEnd X (i/2) := by
  unfold here useEnd
  rw [Nat.div_div_eq_div_mul]
theorem use0 (X : Axis) (i : ℕ) : useEnd X (2*i) = X i false := by
  unfold useEnd
  rw [show 2*i/2=i by omega,show 2*i%2=0 by omega]
  rfl
theorem use1 (X : Axis) (i : ℕ) : useEnd X (2*i+1) = X i true := by
  unfold useEnd
  rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega]
  rfl

theorem inTurn (h : turn X Y e S) (i) (hi : i ∈ S.flatten) : i/4 < e := by
  have hh := (turn_elim h).1.mem_iff.mp (List.mem_map_of_mem (f:=fun x => x/2) hi)
  simp only [darts,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at hh
  obtain ⟨k,hk,hk'⟩ := hh
  omega

theorem atIndex (h : turn X Y e S) (k : ℕ) (hk : k < e) (b : Bool) :
    ∃ i ∈ S.flatten, i/4 = k ∧ here X i = X k b := by
  have hd : 2*k + (if b then 1 else 0) ∈ darts e := by
    apply List.mem_flatMap.mpr
    exact ⟨k,List.mem_range.mpr hk,by cases b <;> simp⟩
  obtain ⟨i,hi,he⟩ := List.mem_map.mp ((turn_elim h).1.mem_iff.mpr hd)
  refine ⟨i,hi,?_,?_⟩
  · cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at he <;> omega
  rw [end_here,he]
  cases b <;> simp [use0,use1]

theorem segment (h : turn X Y e S) (i) (hi : i ∈ S.flatten) :
    ∃ I, (I,here X i) ∈ S.zipIdx ∧ i ∈ I := by
  obtain ⟨I,hI,hi⟩ := List.mem_flatten.mp hi
  rw [← List.zipIdx_map_fst 0 S] at hI
  obtain ⟨⟨J,k⟩,hj,rfl⟩ := List.mem_map.mp hI
  have he := path_here ((turn_elim h).2 J k hj) i hi
  exact ⟨J,he.symm ▸ hj,hi⟩

theorem bounded (h : turn X Y e S) (k : ℕ) (hk : k < e) (b : Bool) :
    X k b < S.length := by
  obtain ⟨i,hi,_,he⟩ := atIndex h k hk b
  obtain ⟨I,hI,_⟩ := segment h i hi
  simpa [he] using (List.mem_zipIdx hI).2.1

theorem sums (h : turn X Y e S) (f : ℕ → ℕ → ℕ) :
    ((List.range e).map (fun k => f k (X k false) + f k (X k true))).sum =
    (S.flatten.map (fun i => f (i/4) (here X i))).sum := by
  let g := fun i => f (i/2) (useEnd X i)
  have hp := ((turn_elim h).1.map g).sum_eq
  rw [List.map_map] at hp
  have he : (fun i => f (i/4) (here X i)) = (g ∘ (fun i => i/2)) := by
    funext i
    simp only [Function.comp_apply,g,Nat.div_div_eq_div_mul,end_here]
  rw [he,hp]
  unfold darts
  generalize List.range e = L
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_nil,List.sum_nil,add_zero,ih]
    simp [g,use0,use1,show 2*a/2 = a by omega,show (2*a+1)/2 = a by omega]
end

section
variable {X Y : Axis} {e : ℕ} {S : List (List ℕ)}
theorem even_aux (k : ℕ) (hr : ∀ I r, (I,r) ∈ S.zipIdx k → ringOK X Y r I)
    (f g : ℕ → ℕ) :
    Even (S.flatten.map fun i => f (here X i) * (g (src Y i) + g (dst Y i))).sum := by
  induction S generalizing k with
  | nil => exact ⟨0,rfl⟩
  | cons I S ih =>
    simp only [List.zipIdx_cons,List.mem_cons] at hr
    have hc := hr I k (.inl rfl)
    have hw := path_sum hc g
    have eq : (I.map (g ∘ src Y)).sum = (I.map (g ∘ dst Y)).sum := by omega
    rw [List.flatten_cons,List.map_append,List.sum_append]
    refine Even.add ?_ (ih (k+1) (fun J r h => hr J r (.inr h)))
    have em : (I.map fun i => f (here X i) * (g (src Y i) + g (dst Y i))) =
        I.map fun i => f k * ((g ∘ src Y) i + (g ∘ dst Y) i) := by
      exact List.map_congr_left fun i hi => by simp [path_here hc i hi]
    rw [em,List.sum_map_mul_left,List.sum_map_add,eq,mul_add]
    exact ⟨_,rfl⟩

theorem even_edges (h : turn X Y e S) (f g : ℕ → ℕ) :
    Even ((List.range e).map fun k =>
      (f (X k false) + f (X k true)) * (g (Y k false) + g (Y k true))).sum := by
  have hs := sums h (fun k i => f i * (g (Y k false) + g (Y k true)))
  simp only [← add_mul] at hs
  rw [hs]
  have he : (fun i => g (Y (i/4) false) + g (Y (i/4) true)) =
      fun i => g (src Y i) + g (dst Y i) := by
    funext i
    unfold src dst
    cases (i%2 == 1) <;> simp [add_comm]
  have hf := congrArg (fun u : ℕ → ℕ => (S.flatten.map fun i => f (here X i) * u i).sum) he
  exact hf.symm ▸ even_aux 0 (turn_elim h).2 f g

def Inc (X Y : Axis) (e r s : ℕ) := ∃ k < e, ∃ b c, X k b = r ∧ Y k c = s
theorem link (h : turn X Y e S) (z : ℕ → ℕ → Bool)
    (hz : ∀ k < e, ∀ b, z (X k b) (Y k false) = z (X k b) (Y k true))
    {r s t} (hs : Inc X Y e r s) (ht : Inc X Y e r t) : z r s = z r t := by
  have hp (s : ℕ) (hs : Inc X Y e r s) :
      ∃ I, (I,r) ∈ S.zipIdx ∧ z r s = z r (src Y (I.headD 0)) := by
    obtain ⟨k,hk,b,c,hb,hc⟩ := hs
    obtain ⟨i,hi,eq,hi'⟩ := atIndex h k hk b
    obtain ⟨I,hI,hii⟩ := segment h i hi
    rw [hi',hb] at hI
    have hr := (turn_elim h).2 I r hI
    have hc' : ∀ j ∈ I, z r (src Y j) = z r (dst Y j) := by
      intro j hj
      have hj' := inTurn h j (List.mem_flatten.mpr ⟨I,by
        rw [← List.zipIdx_map_fst 0 S]
        exact List.mem_map.mpr ⟨(I,r),hI,rfl⟩,hj⟩)
      have he := hz _ hj' (j/2%2 == 1)
      change z (here X j) _ = z (here X j) _ at he
      rw [path_here hr j hj] at he
      unfold src dst
      cases (j%2 == 1)
      · exact he
      exact he.symm
    refine ⟨I,hI,?_⟩
    obtain ⟨a,d⟩ := path_color hr (z r) hc' i hii
    unfold src at a
    unfold dst at d
    rw [eq] at a d
    rw [← hc]
    cases c <;> cases he : (i%2 == 1) <;> simp only [he,Bool.not_true,Bool.not_false] at a d <;>
      first | exact a | exact d
  obtain ⟨I,hI,hi⟩ := hp s hs
  obtain ⟨J,hJ,hj⟩ := hp t ht
  rw [List.mem_zipIdx_iff_getElem?] at hI hJ
  have : I = J := Option.some.inj (hI.symm.trans hJ)
  exact hi.trans (this.symm ▸ hj.symm)
end

section
variable {X Y : Axis} {e ranks : ℕ} {S : List (List ℕ)}
theorem front_spec (h : turn X Y e S) (hf : front X Y ranks S) (r : ℕ) (hr : r < S.length) :
    (r ≤ 1 → Inc X Y e r r) ∧ (r ≠ 0 →
      ∃ k < e, ∃ b, X k b = r ∧ field ranks (X k (!b)) < field ranks r) := by
  have hm : (S[r],r) ∈ S.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hr)
  have hc := (turn_elim h).2 _ _ hm
  have ha := List.all_eq_true.mp hf (S[r],r) hm
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at ha
  constructor
  · intro hl
    obtain ⟨i,hi,hu⟩ := ha.1.resolve_left (by omega)
    have hi' := inTurn h i (List.mem_flatten.mpr ⟨_,List.getElem_mem hr,hi⟩)
    exact ⟨_,hi',(i/2%2 == 1),(i%2 == 1),path_here hc i hi,hu⟩
  intro hl
  obtain ⟨i,hi,hu⟩ := ha.2.resolve_left hl
  have hi' := inTurn h i (List.mem_flatten.mpr ⟨_,List.getElem_mem hr,hi⟩)
  exact ⟨_,hi',(i/2%2 == 1),path_here hc i hi,hu⟩

theorem whole (h : turn X Y e S) (hf : front X Y ranks S) (z : ℕ → ℕ → Bool)
    (hz : ∀ k < e, ∀ b c, z (X k b) (Y k c) = z (X k false) (Y k false))
    {r s} (hs : Inc X Y e r s) : z r s = z 0 0 := by
  have row {r s t} (a : Inc X Y e r s) (b : Inc X Y e r t) := link h z (fun k hk b => (hz k hk b false).trans (hz k hk b true).symm) a b
  generalize hv : field ranks r = v
  induction v using Nat.strong_induction_on generalizing r s with
  | h v ih =>
    have hr : r < S.length := by
      obtain ⟨k,hk,b,_,rfl,_⟩ := hs
      exact bounded h k hk b
    obtain ⟨root,step⟩ := front_spec h hf r hr
    by_cases h0 : r = 0
    · subst r
      exact row hs (root (by decide))
    obtain ⟨k,hk,b,he,hlt⟩ := step h0
    have nxt : Inc X Y e (X k (!b)) (Y k false) := ⟨k,hk,!b,false,rfl,rfl⟩
    exact (row hs (show Inc X Y e r (Y k false) from ⟨k,hk,b,false,he,rfl⟩)).trans
      ((by rw [← he]; exact (hz k hk b false).trans (hz k hk (!b) false).symm :
        z r (Y k false) = z (X k (!b)) (Y k false)).trans
          (ih _ (hlt.trans_eq hv) nxt rfl))
end

def cnt (X : Axis) (e r : ℕ) : ℕ := ((List.range e).map fun k =>
  (if X k false = r then 1 else 0) + (if X k true = r then 1 else 0)).sum

theorem cnt_segments {X Y : Axis} {S : List (List ℕ)} (k r : ℕ)
    (hr : ∀ I j, (I,j) ∈ S.zipIdx k → ringOK X Y j I) :
    (S.flatten.map fun i => if here X i = r then 1 else 0).sum =
    (S.zipIdx k |>.map fun p => if p.2 = r then p.1.length else 0).sum := by
  induction S generalizing k with
  | nil => rfl
  | cons I S ih =>
    simp only [List.zipIdx_cons,List.mem_cons] at hr
    have hc := hr I k (.inl rfl)
    rw [List.flatten_cons,List.map_append,List.sum_append,List.zipIdx_cons,List.map_cons,
      List.sum_cons,ih (k+1) (fun J j hj => hr J j (.inr hj))]
    have he : (I.map fun i => if here X i = r then 1 else 0) =
        I.map fun _ => if k = r then (1 : ℕ) else 0 := by
      exact List.map_congr_left fun i hi => by simp [path_here hc i hi]
    rw [he]
    by_cases hk : k = r <;> simp [hk]

theorem sum_segments (S : List (List ℕ)) (k r : ℕ) :
    (S.zipIdx k |>.map fun p => if p.2 = r then p.1.length else 0).sum =
    if k ≤ r then (S.map List.length)[r-k]?.getD 0 else 0 := by
  induction S generalizing k with
  | nil => simp
  | cons I S ih =>
    rw [List.zipIdx_cons,List.map_cons,List.sum_cons,ih]
    rcases lt_trichotomy r k with h|h|h
    · simp [show k ≠ r by omega,show ¬ k+1 ≤ r by omega,show ¬ k ≤ r by omega]
    · subst k; simp
    rw [if_pos (show k+1 ≤ r by omega),if_pos (show k ≤ r by omega)]
    simp only [if_neg (show k ≠ r by omega),zero_add,List.map_cons]
    rw [show r-k = (r-(k+1))+1 by omega,List.getElem?_cons_succ]

theorem cnt_cuts {X Y : Axis} {D : List ℕ} {e a : ℕ} (h : turn X Y e (cuts D a)) (r : ℕ) :
    cnt X e r = D[r]?.getD 0 := by
  unfold cnt
  rw [sums h (fun _ i => if i=r then 1 else 0), cnt_segments 0 r (turn_elim h).2,sum_segments]
  simp [cut_lengths]

def idx {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some i => i.val+1
def label (n i : ℕ) : Option (Fin n) :=
  if h : i-1 < n ∧ i ≠ 0 then some ⟨i-1,h.1⟩ else none

theorem idx_label {n i : ℕ} (h : i < n+1) : idx (label n i) = i := by
  cases i with
  | zero => simp [label,idx]
  | succ i => simp [label,idx,show i<n by omega]

theorem label_idx {n : ℕ} (i : Option (Fin n)) : label n (idx i) = i := by
  cases i <;> simp [idx,label]

theorem range_bound {X Y : Axis} {e n a : ℕ} {D : List ℕ}
    (h : turn X Y e (cuts D a)) (hd : D.length=n+1) (k : ℕ) (hk : k < e) (b : Bool) :
    idx (label n (X k b)) = X k b := by
  apply idx_label
  have he := congrArg List.length (cut_lengths D a)
  rw [List.length_map,hd] at he
  exact he ▸ bounded h k hk b

theorem multiset_ofFn {n : ℕ} (f : Fin n → ℕ) :
    Finset.univ.val.map f = (List.ofFn f : Multiset ℕ) := by
  rw [← List.toFinset_finRange,List.ofFn_eq_map,List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange _)]
  rfl

theorem degree_bag {n : ℕ} {D : List ℕ} {a : ℕ} (hd : D.length=n)
    (f : Option (Fin n) → ℕ) (he : ∀ i, f i = (a::D)[idx i]?.getD 0) :
    f none = a ∧ Finset.univ.val.map (f ∘ some) = (D : Multiset ℕ) := by
  subst n
  constructor
  · simp [he,idx]
  rw [multiset_ofFn]
  have hf : f ∘ some = D.get := by
    funext i
    simp [he,idx,List.get_eq_getElem]
  rw [hf,List.ofFn_get]

theorem count_label {X Y : Axis} {e n a : ℕ} {D : List ℕ}
    (h : turn X Y e (cuts D a)) (hd : D.length=n+1) (r : Option (Fin n)) :
    ((List.range e).map fun k =>
      (if label n (X k false) = r then 1 else 0) + (if label n (X k true) = r then 1 else 0)).sum =
      D[idx r]?.getD 0 := by
  rw [← cnt_cuts h]
  unfold cnt
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  have he (b) : label n (X k b) = r ↔ X k b = idx r := by
    constructor
    · intro eq
      exact (range_bound h hd k (List.mem_range.mp hk) b).symm.trans (congrArg idx eq)
    intro eq
    rw [eq,label_idx]
  simp only [he]
def wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ := fun {_} [_] a i => (if a false=i then 1 else 0)+(if a true=i then 1 else 0)
def W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop := fun {V F} [_] [_] L C =>
    (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r∈L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b, z (r.1 b) (r.2 false)=z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j=z i k) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b, z (r.1 false) (r.2 b)=z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j=z k j) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b c, z (r.1 b) (r.2 c)=z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j=z k l)
def T : ℕ → ℕ → ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop := fun a b x y A B =>
    ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none=a ∧ t none=b ∧
    Finset.univ.val.map (d ∘ some)=(if x=0 then 0 else x ::ₘ A) ∧
    Finset.univ.val.map (t ∘ some)=(if y=0 then 0 else y ::ₘ B) ∧
    (if i.isSome then d i=x ∧ x ≠ 0 else x=0) ∧
    (if j.isSome then t j=y ∧ y ≠ 0 else y=0) ∧
    C none none ∧ C i j ∧ W L C


open Finset

abbrev Rect (V F : Type) := (Bool → V) × (Bool → F)
def O {V F : Type} (L : List (Rect V F)) : Prop :=
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
def P (x y : ℕ) (I J : Multiset ℕ) : Prop :=
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List (Rect V F)) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧ W L C ∧ O L

theorem boolChain {a b c : Bool} (h : b ≠ a) (g : c ≠ b) : a=c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem exSingle {V F : Type} (L : List (Rect V F)) (i : Fin L.length)
    (h : ((L.get i).1 false,(L.get i).2 false) = ((L.get i).1 true,(L.get i).2 true)) :
    O L := by
  let p := (i,false,false)
  let q := (i,true,true)
  refine ⟨Equiv.swap p q,Equiv.swap_apply_self _ _,?_,?_⟩
  · intro a
    by_cases hp : a = p
    · subst a; rw [Equiv.swap_apply_left]; exact h.symm
    by_cases hq : a = q
    · subst a; rw [Equiv.swap_apply_right]; exact h
    rw [Equiv.swap_apply_of_ne_of_ne hp hq]
  rintro ⟨s,hs,ht,hb⟩
  have he := hb p (by simp [p,q])
  rw [Equiv.swap_apply_left] at he
  exact he (boolChain (hs i false false) (ht i false true)).symm

theorem exTwo {V F : Type} (L : List (Rect V F)) (i j : Fin L.length)
    (a b c d : Bool) (hij : i ≠ j)
    (h : ((L.get i).1 a,(L.get i).2 b) = ((L.get j).1 c,(L.get j).2 d))
    (g : ((L.get i).1 (!a),(L.get i).2 (!b)) = ((L.get j).1 (!c),(L.get j).2 d)) :
    O L := by
  let p := (i,a,b)
  let q := (j,c,d)
  let u := (i,!a,!b)
  let v := (j,!c,d)
  let w := fun z => if z=p then q else if z=q then p else if z=u then v else if z=v then u else z
  have pq : p ≠ q := by simp [p,q,hij]
  have up : u ≠ p := by simp [p,u]
  have uq : u ≠ q := by simp [u,q,hij]
  have vp : v ≠ p := by simp [v,p,Ne.symm hij]
  have vq : v ≠ q := by simp [v,q]
  have vu : v ≠ u := by simp [v,u,Ne.symm hij]
  have wp : w p = q := if_pos rfl
  have wq : w q = p := by simp [w,pq.symm]
  have wu : w u = v := by simp [w,up,uq]
  have wv : w v = u := by simp [w,vp,vq,vu]
  have fix (z) (hp : z ≠ p) (hq : z ≠ q) (hu : z ≠ u) (hv : z ≠ v) :
      w z = z := by simp [w,hp,hq,hu,hv]
  refine ⟨w,?_,?_,?_⟩
  · intro z
    by_cases hp : z=p
    · rw [hp,wp,wq]
    by_cases hq : z=q
    · rw [hq,wq,wp]
    by_cases hu : z=u
    · rw [hu,wu,wv]
    by_cases hv : z=v
    · rw [hv,wv,wu]
    rw [fix z hp hq hu hv,fix z hp hq hu hv]
  · intro z
    by_cases hp : z=p
    · rw [hp,wp]; exact h.symm
    by_cases hq : z=q
    · rw [hq,wq]; exact h
    by_cases hu : z=u
    · rw [hu,wu]; exact g.symm
    by_cases hv : z=v
    · rw [hv,wv]; exact g
    rw [fix z hp hq hu hv]
  rintro ⟨s,hs,ht,hb⟩
  have e := hb p (wp.symm ▸ pq.symm)
  have f := hb u (wu.symm ▸ vu)
  rw [wp] at e
  rw [wu] at f
  have eq : s p = s u := boolChain (hs i a b) (ht i a (!b))
  exact f ((boolChain e (ht j c d)).symm.trans eq)

theorem exAlt {V F : Type} (L : List (Rect V F)) (i j : Fin L.length)
    (a b c d : Bool) (hij : i ≠ j)
    (h : ((L.get i).1 a,(L.get i).2 b) = ((L.get j).1 c,(L.get j).2 d))
    (g : ((L.get i).1 (!a),(L.get i).2 (!b)) = ((L.get j).1 c,(L.get j).2 (!d))) :
    O L := by
  let p := (i,a,b)
  let q := (j,c,d)
  let u := (i,!a,!b)
  let v := (j,c,!d)
  let w := fun z => if z=p then q else if z=q then p else if z=u then v else if z=v then u else z
  have pq : p ≠ q := by simp [p,q,hij]
  have up : u ≠ p := by simp [p,u]
  have uq : u ≠ q := by simp [u,q,hij]
  have vp : v ≠ p := by simp [v,p,Ne.symm hij]
  have vq : v ≠ q := by simp [v,q]
  have vu : v ≠ u := by simp [v,u,Ne.symm hij]
  have wp : w p = q := if_pos rfl
  have wq : w q = p := by simp [w,pq.symm]
  have wu : w u = v := by simp [w,up,uq]
  have wv : w v = u := by simp [w,vp,vq,vu]
  have fix (z) (hp : z ≠ p) (hq : z ≠ q) (hu : z ≠ u) (hv : z ≠ v) :
      w z = z := by simp [w,hp,hq,hu,hv]
  refine ⟨w,?_,?_,?_⟩
  · intro z
    by_cases hp : z=p
    · rw [hp,wp,wq]
    by_cases hq : z=q
    · rw [hq,wq,wp]
    by_cases hu : z=u
    · rw [hu,wu,wv]
    by_cases hv : z=v
    · rw [hv,wv,wu]
    rw [fix z hp hq hu hv,fix z hp hq hu hv]
  · intro z
    by_cases hp : z=p
    · rw [hp,wp]; exact h.symm
    by_cases hq : z=q
    · rw [hq,wq]; exact h
    by_cases hu : z=u
    · rw [hu,wu]; exact g.symm
    by_cases hv : z=v
    · rw [hv,wv]; exact g
    rw [fix z hp hq hu hv]
  rintro ⟨s,hs,ht,hb⟩
  have e := hb p (wp.symm ▸ pq.symm)
  have f := hb u (wu.symm ▸ vu)
  rw [wp] at e
  rw [wu] at f
  have eq : s p = s u := boolChain (hs i a b) (ht i a (!b))
  exact f ((boolChain e (hs j c d)).symm.trans eq)

theorem optionMap {n : ℕ} (f : Option (Fin n) → ℕ) :
    univ.val.map f = f none ::ₘ univ.val.map (f ∘ some) := by
  let e : Fin n ↪ Option (Fin n) := Function.Embedding.some
  have h : (univ : Finset (Option (Fin n))) = Finset.cons none (univ.map e) (by simp [e]) := by
    ext x
    cases x <;> simp [e]
  rw [h,Finset.cons_val,Finset.map_val,Multiset.map_cons,Multiset.map_map]
  rfl

def packed (n m e : ℕ) (X Y : Axis) :=
  (List.range e).map fun k => (label n ∘ X k, label m ∘ Y k)

set_option maxHeartbeats 1200000 in
theorem build {X Y : Axis} {x y a b e u v ranks : ℕ} {A B : List ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h : turn X Y e (cuts (a::x::A) u)) (hf : front X Y ranks (cuts (a::x::A) u))
    (g : turn Y X e (cuts (b::y::B) v)) :
    T a b x y A B ∧
    (O (packed (x::A).length (y::B).length e X Y) → P x y (a ::ₘ ↑A) (b ::ₘ ↑B)) := by
  let n := (x::A).length
  let m := (y::B).length
  let R := fun k => (label n ∘ X k, label m ∘ Y k)
  let L := (List.range e).map R
  let C := fun i : Option (Fin n) => fun j : Option (Fin m) => Inc X Y e (idx i) (idx j)
  let i : Option (Fin n) := some ⟨0,by simp [n]⟩
  let j : Option (Fin m) := some ⟨0,by simp [m]⟩
  let d := fun p => (L.map fun r => wt r.1 p).sum
  let t := fun q => (L.map fun r => wt r.2 q).sum
  have de (p) : d p = (a::x::A)[idx p]?.getD 0 := by
    simpa only [d,L,List.map_map,Function.comp_def,R,wt] using
      count_label h (n:=n) rfl p
  have te (q) : t q = (b::y::B)[idx q]?.getD 0 := by
    simpa only [t,L,List.map_map,Function.comp_def,R,wt] using
      count_label g (n:=m) rfl q
  obtain ⟨da,dA⟩ := degree_bag (D:=x::A) rfl d de
  obtain ⟨tb,tB⟩ := degree_bag (D:=y::B) rfl t te
  have mr (r) (hr : r ≤ 1) := (front_spec h hf r (by
    have eq := congrArg List.length (cut_lengths (a::x::A) u)
    simp only [List.length_map,List.length_cons] at eq
    omega)).1 hr
  have hm (k) (hk : k < e) : R k ∈ L := List.mem_map_of_mem (List.mem_range.mpr hk)
  have web : W L C := by
    refine ⟨?_,?_,?_,?_,?_⟩

    · intro p q
      simpa only [L,List.map_map,Function.comp_def,R,wt] using
        even_edges h (fun r => if label n r = p then 1 else 0)
          (fun s => if label m s = q then 1 else 0)
    · intro r hr c d
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
      exact ⟨k,List.mem_range.mp hk,c,d,(range_bound h rfl k (List.mem_range.mp hk) c).symm,
        (range_bound g rfl k (List.mem_range.mp hk) d).symm⟩
    · intro z hz p q r hq hr
      simpa only [label_idx] using link h (fun i j => z (label n i) (label m j))
        (fun k hk c => hz _ (hm k hk) c) hq hr
    · intro z hz p q r hq hr
      have tr {i j} (hi : C i j) : Inc Y X e (idx j) (idx i) := by
        obtain ⟨k,hk,u,w,hu,hw⟩ := hi
        exact ⟨k,hk,w,u,hw,hu⟩
      simpa only [label_idx] using link g (fun j i => z (label n i) (label m j))
        (fun k hk c => hz _ (hm k hk) c) (tr hq) (tr hr)
    intro z hz p q r s hq hr
    have hw {i j} (hi : C i j) : z i j = z (label n 0) (label m 0) := by
      simpa only [label_idx] using whole h hf (fun i j => z (label n i) (label m j))
        (fun k hk c d => hz _ (hm k hk) c d) hi
    exact (hw hq).trans (hw hr).symm

  constructor
  · refine ⟨n,m,L,C,i,j,da,tb,?_,?_,?_,?_,mr 0 (by decide),mr 1 le_rfl,web⟩
    · rw [if_neg hx]; exact dA
    · rw [if_neg hy]; exact tB
    · exact show d i = x ∧ x ≠ 0 from ⟨by rw [de]; rfl,hx⟩
    · exact show t j = y ∧ y ≠ 0 from ⟨by rw [te]; rfl,hy⟩
  intro ho
  refine ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,L,C,i,j,?_,?_,?_,?_,mr 1 le_rfl,web,ho⟩
  · change univ.val.map d = _
    rw [optionMap,da,dA,← Multiset.cons_coe]
    exact Multiset.cons_swap _ _ _
  · change univ.val.map t = _
    rw [optionMap,tb,tB,← Multiset.cons_coe]
    exact Multiset.cons_swap _ _ _
  · change d i = x
    rw [de]; rfl
  change t j = y
  rw [te]; rfl

theorem swap {x y a b : ℕ} {A B : Multiset ℕ} (h : T a b x y A B) :
    T b a y x B A := by
  obtain ⟨n,m,L,C,i,j,ha,hb,hA,hB,hx,hy,h0,h1,he,hc,hl,hr,hg⟩ := h
  refine ⟨m,n,L.map Prod.swap,fun i j => C j i,j,i,?_,?_,?_,?_,?_,?_,h0,h1,?_,?_,?_,?_,?_⟩
  · simpa only [List.map_map,Function.comp_def,Prod.fst_swap,Prod.snd_swap] using hb
  · simpa only [List.map_map,Function.comp_def,Prod.fst_swap,Prod.snd_swap] using ha
  · simpa only [List.map_map,Function.comp_def,Prod.fst_swap,Prod.snd_swap] using hB
  · simpa only [List.map_map,Function.comp_def,Prod.fst_swap,Prod.snd_swap] using hA
  · simpa only [List.map_map,Function.comp_def,Prod.fst_swap,Prod.snd_swap] using hy
  · simpa only [List.map_map,Function.comp_def,Prod.fst_swap,Prod.snd_swap] using hx
  · intro p q
    simp only [List.map_map,Function.comp_def,Prod.fst_swap,Prod.snd_swap]
    simpa only [mul_comm] using he q p
  · intro r hr c d
    obtain ⟨r,hr2,rfl⟩ := List.mem_map.mp hr
    exact hc r hr2 d c
  · intro z hz p q r h1 h2
    exact hr (fun a b => z b a) (fun t ht c => hz _ (List.mem_map_of_mem ht) c) p q r h1 h2
  · intro z hz p q r h1 h2
    exact hl (fun a b => z b a) (fun t ht c => hz _ (List.mem_map_of_mem ht) c) p q r h1 h2
  intro z hz p q r s h1 h2
  exact hg (fun a b => z b a) (fun t ht c d => hz _ (List.mem_map_of_mem ht) d c) q p s r h1 h2

def witness (D F : List ℕ) (e N r a b : ℕ) : Bool :=
  let X := axis N 0
  let Y := axis N 2
  let S := cuts D a
  turn X Y e S && front X Y r S && turn Y X e (cuts F b)

theorem found {x y a b : ℕ} {A B : List ℕ} (e N r u v : ℕ)
    (h : witness (a::x::A) (b::y::B) e N r u v)
    (hx : x ≠ 0) (hy : y ≠ 0) : T a b x y A B ∧
    (O (packed (x::A).length (y::B).length e (axis N 0) (axis N 2)) →
      P x y (a ::ₘ ↑A) (b ::ₘ ↑B)) := by
  simp only [witness,Bool.and_eq_true] at h
  exact build hx hy h.1.1 h.1.2 h.2


set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct0 : P 3 3 (↑([5] : List ℕ)) (↑([5] : List ℕ)) := by
  apply (found (x:=3) (y:=3) (a:=5) (b:=5) (A:=[]) (B:=[]) 4 36929516978831361025 32 436286257053107202 435160374259287042
    (by decide +kernel) (by decide) (by decide)).2
  exact exTwo _ ⟨3,by decide +kernel⟩ ⟨0,by decide +kernel⟩ true false false true
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct1 : P 3 5 (↑([5] : List ℕ)) (↑([3] : List ℕ)) := by
  apply (found (x:=3) (y:=5) (a:=5) (b:=3) (A:=[]) (B:=[]) 4 37778969018787992437761 32 578149662511989762 796583005954247682
    (by decide +kernel) (by decide) (by decide)).2
  exact exTwo _ ⟨2,by decide +kernel⟩ ⟨0,by decide +kernel⟩ false false false false
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct2 : P 5 3 (↑([3] : List ℕ)) (↑([5] : List ℕ)) := by
  apply (found (x:=5) (y:=3) (a:=3) (b:=5) (A:=[]) (B:=[]) 4 38997569893360993304577 32 508357019259504642 1012190630552143872
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨2,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct3 : P 5 5 (↑([3] : List ℕ)) (↑([3] : List ℕ)) := by
  apply (found (x:=5) (y:=5) (a:=3) (b:=3) (A:=[]) (B:=[]) 4 1218674094386295342112 32 1084248250342705152 796017852682931714
    (by decide +kernel) (by decide) (by decide)).2
  exact exTwo _ ⟨1,by decide +kernel⟩ ⟨0,by decide +kernel⟩ false false false false
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct4 : P 3 4 (↑([5, 3, 3] : List ℕ)) (↑([5, 5] : List ℕ)) := by
  apply (found (x:=3) (y:=4) (a:=5) (b:=5) (A:=[3, 3]) (B:=[5]) 7 1362502830204077882689896738147992109091 33824 285221397178500295259275545154564 406205893751342681815301462363136
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨2,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct5 : P 3 5 (↑([5, 3, 3] : List ℕ)) (↑([5, 4] : List ℕ)) := by
  apply (found (x:=3) (y:=5) (a:=5) (b:=5) (A:=[3, 3]) (B:=[4]) 7 89101152733971065607043552217719113792 33824 488049211955767659324982098989824 204096389015933405295522426129666
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨1,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct6 : P 5 4 (↑([3, 3, 3] : List ℕ)) (↑([5, 5] : List ℕ)) := by
  apply (found (x:=5) (y:=4) (a:=3) (b:=5) (A:=[3, 3]) (B:=[5]) 7 46323681408480357587473483903476836599905 34848 365797074416786419396195836956166 488527372218231569388942093912578
    (by decide +kernel) (by decide) (by decide)).2
  exact exTwo _ ⟨3,by decide +kernel⟩ ⟨1,by decide +kernel⟩ false false false true
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct7 : P 5 5 (↑([3, 3, 3] : List ℕ)) (↑([5, 4] : List ℕ)) := by
  apply (found (x:=5) (y:=5) (a:=3) (b:=5) (A:=[3, 3]) (B:=[4]) 7 2741573347097303607290624976708763713 66592 366353528416963489132780385999374 82876374275446854176416047107584
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨4,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct8 : P 3 3 (↑([5, 4, 3, 3] : List ℕ)) (↑([5, 5, 5] : List ℕ)) := by
  apply (found (x:=3) (y:=3) (a:=5) (b:=5) (A:=[4, 3, 3]) (B:=[5, 5]) 9 47941775361826177228930204214271750997323169560330240 1115168 2266966601778142968933902583027997574633472 2618839748047717573160585148194103813214720
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨1,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct9 : P 3 5 (↑([5, 4, 3, 3] : List ℕ)) (↑([5, 5, 3] : List ℕ)) := by
  apply (found (x:=3) (y:=5) (a:=5) (b:=5) (A:=[4, 3, 3]) (B:=[5, 3]) 9 4495717480981923882861347505807731345726598420695138 1115168 2189055106829410796364264301196253348433932 2884948508283305405192519941579864670081290
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨1,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct10 : P 4 3 (↑([5, 3, 3, 3] : List ℕ)) (↑([5, 5, 5] : List ℕ)) := by
  apply (found (x:=4) (y:=3) (a:=5) (b:=5) (A:=[3, 3, 3]) (B:=[5, 5]) 9 50983027532286049262047902419139070290712706939912228 1083424 2363261194319263340808019450923780587129608 2531045614924808147746496516218434067825664
    (by decide +kernel) (by decide) (by decide)).2
  exact exAlt _ ⟨2,by decide +kernel⟩ ⟨7,by decide +kernel⟩ false false false true
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct11 : P 4 5 (↑([5, 3, 3, 3] : List ℕ)) (↑([5, 5, 3] : List ℕ)) := by
  apply (found (x:=4) (y:=5) (a:=5) (b:=5) (A:=[3, 3, 3]) (B:=[5, 3]) 9 100321995468182241435508572473732127904579373638877188 1083424 1573465831406457368465356194650906570263554 2711718287879988652831945431093677134121984
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨4,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct12 : P 5 3 (↑([4, 3, 3, 3] : List ℕ)) (↑([5, 5, 5] : List ℕ)) := by
  apply (found (x:=5) (y:=3) (a:=4) (b:=5) (A:=[3, 3, 3]) (B:=[5, 5]) 9 4495717614787712423405565705097343802771545906020416 1082432 1578918319330220393339043150794605711202816 1927055099306260460519148022734015830230016
    (by decide +kernel) (by decide) (by decide)).2
  exact exAlt _ ⟨2,by decide +kernel⟩ ⟨3,by decide +kernel⟩ false false false true
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct13 : P 5 5 (↑([4, 3, 3, 3] : List ℕ)) (↑([5, 5, 3] : List ℕ)) := by
  apply (found (x:=5) (y:=5) (a:=4) (b:=5) (A:=[3, 3, 3]) (B:=[5, 3]) 9 1685204340138876571468945698398925990461224615248993 1116192 2972379856049779923272815214483665591212040 442710147994389972890248465664776286708488
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨3,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct14 : P 3 5 (↑([5, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5] : List ℕ)) := by
  apply (found (x:=3) (y:=5) (a:=5) (b:=5) (A:=[3, 3, 3, 3]) (B:=[5, 5]) 10 1626122939909205900604725886200603235306463910977895138308 68191296 154969803026973782280023528657403786087277530882 74619698811222886424169107479751589134117244674
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨4,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct15 : P 5 5 (↑([3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5] : List ℕ)) := by
  apply (found (x:=5) (y:=5) (a:=3) (b:=5) (A:=[3, 3, 3, 3]) (B:=[5, 5]) 10 3291944094745532383427417391403882491191711931221161280609 34670624 57357872975482291617830527504057508664011068678 114940397559601838141525704907713113435906123522
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨7,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct16 : P 3 4 (↑([5, 4, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5, 5] : List ℕ)) := by
  apply (found (x:=3) (y:=4) (a:=5) (b:=5) (A:=[4, 3, 3, 3, 3]) (B:=[5, 5, 5]) 12 172656769120067295490144290593724641655471886685980252552485364494794784 2182155296 1008581881052177897115061821080085906465747783595694302208 1082245321111648330393242376816596918470754604996694187264
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨6,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct17 : P 4 4 (↑([5, 3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5, 5] : List ℕ)) := by
  apply (found (x:=4) (y:=4) (a:=5) (b:=5) (A:=[3, 3, 3, 3, 3]) (B:=[5, 5, 5]) 12 167476875399728710242950786116017271305881938424394931601383249886119107 2182153280 1007137717180270476302121718554366893305358579025499134472 861174235413075752594035633232304757562499526276896860934
    (by decide +kernel) (by decide) (by decide)).2
  exact exAlt _ ⟨3,by decide +kernel⟩ ⟨8,by decide +kernel⟩ false true false false
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct18 : P 5 4 (↑([4, 3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5, 5] : List ℕ)) := by
  apply (found (x:=5) (y:=4) (a:=4) (b:=5) (A:=[3, 3, 3, 3, 3]) (B:=[5, 5, 5]) 12 58723980195155936693770791645808037624148527821915748108817964936987684 2182121504 909059483025915642646467302234857384420780497485931220490 639161058497195935350438404347893689623295014090199797250
    (by decide +kernel) (by decide) (by decide)).2
  exact exTwo _ ⟨8,by decide +kernel⟩ ⟨0,by decide +kernel⟩ false false false true
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct19 : P 3 3 (↑([5, 5, 3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5, 5, 5] : List ℕ)) := by
  apply (found (x:=3) (y:=3) (a:=5) (b:=5) (A:=[5, 3, 3, 3, 3, 3]) (B:=[5, 5, 5, 5]) 14 311256727490583851433431769813345424819167698844779530105565262892661215493383848102 35469199392 2534093226486943423152061176790412704360953889622939857654763361030 5809518350235811402039089451547270634308175421990781721804732761088
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨10,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct20 : P 3 5 (↑([5, 5, 3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5, 5, 3] : List ℕ)) := by
  apply (found (x:=3) (y:=5) (a:=5) (b:=5) (A:=[5, 3, 3, 3, 3, 3]) (B:=[5, 5, 5, 3]) 14 129364782345708421035068062361669887586023511815288976738176662500030390298036242498 35503769632 3590516970291679405092982597629071433089393423668418464833299552010 2751315973229868299451101924393367198225625500846371289871395065354
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨10,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct21 : P 5 3 (↑([5, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5, 5, 5] : List ℕ)) := by
  apply (found (x:=5) (y:=3) (a:=5) (b:=5) (A:=[3, 3, 3, 3, 3, 3]) (B:=[5, 5, 5, 5]) 14 66466807206749000627609231382083012388585315778191491244023790674684443925469528224 35469199424 5282940885353612742004586828465545744486121075708702892758652821504 5382503546054727272928940741288743764810733815725451248042661905920
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨8,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct22 : P 5 5 (↑([5, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5, 5, 3] : List ℕ)) := by
  apply (found (x:=5) (y:=5) (a:=5) (b:=5) (A:=[3, 3, 3, 3, 3, 3]) (B:=[5, 5, 5, 3]) 14 188002122218053350007078861746018395822095479367272244938091523531133088457449079846 36544021568 3804850190160606230828931725490324356831464616680305876317696625672 1376892328515118558808321255499003083806474776101392848903217358088
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨10,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct23 : P 4 5 (↑([5, 3, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5, 5, 5] : List ℕ)) := by
  apply (found (x:=4) (y:=5) (a:=5) (b:=5) (A:=[3, 3, 3, 3, 3, 3, 3]) (B:=[5, 5, 5, 5]) 15 320350295197514777811683378509623806166390067555164536853423865402448440106593487175091265 1171487000640 297638873418821994174215873983307535148641620076814199878600024713536262 117929042795673789639626653115563111808010936564132121353056197947830276
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨12,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct24 : P 5 5 (↑([4, 3, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5, 5, 5] : List ℕ)) := by
  apply (found (x:=5) (y:=5) (a:=4) (b:=5) (A:=[3, 3, 3, 3, 3, 3, 3]) (B:=[5, 5, 5, 5]) 15 324328882869221627624343969373290901535641382139610479757011324617847499063869376289636360 1170513921120 290385597136360075832567223485047870569903026026879566378388907856171266 401599284766784139982307828067648352193368964975683891299390769973043712
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨3,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct25 : P 3 5 (↑([5, 4, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5, 4] : List ℕ)) := by
  apply (found (x:=3) (y:=5) (a:=5) (b:=5) (A:=[4, 3, 3, 3, 3]) (B:=[5, 5, 4]) 12 224370950702523034204940682745139947588321492905340787156874448048619712 1109460032 813468583115914151345269240855490819058251416407095126528 983687788962944606760647679792745476021902609274448060416
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨3,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct26 : P 5 5 (↑([4, 3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5, 4] : List ℕ)) := by
  apply (found (x:=5) (y:=5) (a:=4) (b:=5) (A:=[3, 3, 3, 3, 3]) (B:=[5, 5, 4]) 12 57210906051701977564192697907502542035696581657369536857565689315099813 1175488576 1031181745744822803843622929007803019480878372231929401608 714159022123101238062711919959322045663311434890870925062
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨0,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct27 : P 3 5 (↑([5, 4, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5, 5, 5] : List ℕ)) := by
  apply (found (x:=3) (y:=5) (a:=5) (b:=5) (A:=[4, 3, 3, 3, 3, 3, 3]) (B:=[5, 5, 5, 5]) 15 65708895277325778447986735782812730397479651855572451017160774009719233879259653632788710 1171488050208 84034596000513393427628424933035148226712547175260447037941796761508872 277069488454531502113082923380472895198354543033261319232094995556807430
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨13,by decide +kernel⟩ (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
theorem direct28 : P 4 5 (↑([5, 3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5, 4] : List ℕ)) := by
  apply (found (x:=4) (y:=5) (a:=5) (b:=5) (A:=[3, 3, 3, 3, 3]) (B:=[5, 5, 4]) 12 112316985717171548792924574581431556413601274566770668278917766568805410 1108412480 811463155846728915531901932349455656166985554397441301012 762143798037699183529548378158412927340432564430675973892
    (by decide +kernel) (by decide) (by decide)).2
  exact exSingle _ ⟨10,by decide +kernel⟩ (by decide +kernel)

abbrev Short := ℕ × ℕ × List ℕ × List ℕ
def sh : List Short := [(3, 3, [5], [5]), (3, 5, [5], [3]), (5, 3, [3], [5]), (5, 5, [3], [3]), (3, 4, [5, 3, 3], [5, 5]), (3, 5, [5, 3, 3], [5, 4]), (5, 4, [3, 3, 3], [5, 5]), (5, 5, [3, 3, 3], [5, 4]), (3, 3, [5, 4, 3, 3], [5, 5, 5]), (3, 5, [5, 4, 3, 3], [5, 5, 3]), (4, 3, [5, 3, 3, 3], [5, 5, 5]), (4, 5, [5, 3, 3, 3], [5, 5, 3]), (5, 3, [4, 3, 3, 3], [5, 5, 5]), (5, 5, [4, 3, 3, 3], [5, 5, 3]), (3, 5, [5, 3, 3, 3, 3], [5, 5, 5]), (5, 5, [3, 3, 3, 3, 3], [5, 5, 5]), (3, 4, [5, 4, 3, 3, 3, 3], [5, 5, 5, 5]), (4, 4, [5, 3, 3, 3, 3, 3], [5, 5, 5, 5]), (5, 4, [4, 3, 3, 3, 3, 3], [5, 5, 5, 5]), (3, 3, [5, 5, 3, 3, 3, 3, 3], [5, 5, 5, 5, 5]), (3, 5, [5, 5, 3, 3, 3, 3, 3], [5, 5, 5, 5, 3]), (5, 3, [5, 3, 3, 3, 3, 3, 3], [5, 5, 5, 5, 5]), (5, 5, [5, 3, 3, 3, 3, 3, 3], [5, 5, 5, 5, 3]), (4, 5, [5, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 5, 5]), (5, 5, [4, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 5, 5]), (3, 5, [5, 4, 3, 3, 3, 3], [5, 5, 5, 4]), (5, 5, [4, 3, 3, 3, 3, 3], [5, 5, 5, 4]), (3, 5, [5, 4, 3, 3, 3, 3, 3, 3], [5, 5, 5, 5, 5]), (4, 5, [5, 3, 3, 3, 3, 3], [5, 5, 5, 4])]

theorem direct (t : Short) (ht : t ∈ sh) : P t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  simp only [sh,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact direct0
  · exact direct1
  · exact direct2
  · exact direct3
  · exact direct4
  · exact direct5
  · exact direct6
  · exact direct7
  · exact direct8
  · exact direct9
  · exact direct10
  · exact direct11
  · exact direct12
  · exact direct13
  · exact direct14
  · exact direct15
  · exact direct16
  · exact direct17
  · exact direct18
  · exact direct19
  · exact direct20
  · exact direct21
  · exact direct22
  · exact direct23
  · exact direct24
  · exact direct25
  · exact direct26
  · exact direct27
  · exact direct28

end FirstLayer
namespace Flux
variable {V F : Type}
theorem odd_swap (L : List ((Bool → V) × (Bool → F))) (h : O L) :
    O (L.map Prod.swap) := by
  obtain ⟨b,hb,he,ho⟩ := h
  let R := L.map Prod.swap
  let f : Fin L.length ≃ Fin R.length := finCongr (by simp [R])
  let j := Equiv.prodCongr f (Equiv.prodComm Bool Bool)
  refine ⟨j ∘ b ∘ j.symm,?_,?_,?_⟩
  · intro x
    simp [hb _]
  · intro x
    obtain ⟨a,rfl⟩ := j.surjective x
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    have get (i : Fin L.length) : (L.map Prod.swap).get (f i) = (L.get i).swap := by
      simp [List.get_eq_getElem,f,finCongr]
    simp only [j,Equiv.prodCongr_apply,Prod.map,Equiv.prodComm_apply,get,Prod.fst_swap,Prod.snd_swap]
    exact congrArg Prod.swap (he a)
  · rintro ⟨s,h₁,h₂,h₃⟩
    refine ho ⟨s ∘ j,fun i a c => h₂ (f i) c a,fun i a c => h₁ (f i) c a,?_⟩
    intro a ha
    have H := h₃ (j a) (by simp [ha])
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using H

theorem flipP (x y I J) (h : P x y I J) : P y x J I := by
  obtain ⟨A,B,fa,fb,ia,ib,L,C,i,j,hd,ht,hi,hj,hc,hw,ho⟩ := h
  refine ⟨B,A,fb,fa,ib,ia,L.map Prod.swap,fun y x => C x y,j,i,?_,?_,?_,?_,hc,?_,odd_swap L ho⟩
  · simpa [Function.comp_def] using ht
  · simpa [Function.comp_def] using hd
  · simpa [Function.comp_def] using hj
  · simpa [Function.comp_def] using hi
  obtain ⟨ev,cv,rv,rf,gl⟩ := hw
  refine ⟨fun a b => ?_,?_,?_,?_,?_⟩
  · simpa [Function.comp_def,Nat.mul_comm] using ev b a
  · intro p hp c d
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact cv q hq d c
  · intro z hz
    exact rf (fun a b => z b a) fun p hp => hz _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  · intro z hz
    exact rv (fun a b => z b a) fun p hp => hz _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  · intro z hz a b c d
    exact gl (fun a b => z b a) (fun p hp i j => hz _ (List.mem_map.mpr ⟨p,hp,rfl⟩) j i) b a d c

end Flux
namespace Five
open Flux Flux.Band
def Has (A B : Multiset ℕ) : Prop :=
  ∀ (x y : ℕ) (I J : Multiset ℕ), A = x ::ₘ I → B = y ::ₘ J → P x y I J

set_option maxHeartbeats 2000000 in
theorem special {p a b e q : ℕ} (h : (p,a,b,e,q) ∈ bad) :
    Has (left p a b e q) (right p a b e q) := by
  have law : ∀ z ∈ bad,
      ∀ x ∈ left z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2,
      ∀ y ∈ right z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2,
      ∃ r ∈ FirstLayer.sh, x = r.1 ∧ y = r.2.1 ∧
        left z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 = x ::ₘ (r.2.2.1 : Multiset ℕ) ∧
        right z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 = y ::ₘ (r.2.2.2 : Multiset ℕ) := by
    decide +kernel
  intro x y I J hx hy
  have u : x ∈ left p a b e q := by rw [hx]; simp
  have v : y ∈ right p a b e q := by rw [hy]; simp
  obtain ⟨r,hr,rfl,rfl,hrx,hry⟩ := law _ h x u y v
  rw [(Multiset.cons_inj_right _).mp (hx.symm.trans hrx),(Multiset.cons_inj_right _).mp (hy.symm.trans hry)]
  exact FirstLayer.direct r hr

theorem useCC (p a b e q : ℕ)
    (x : 0 < p+a) (y : 0 < p+b) (s : e+2*a=q+2*b+p) :
    Has (left p a b e q) (right p a b e q) := by
  by_cases h : (p,a,b,e,q) ∈ bad
  · exact special h
  have z := solve _ p a b e q rfl x y s h
  unfold Sol at z
  intro i j I J u v
  rw [u,v] at z
  obtain ⟨Q,hc,hd⟩ := z i (Multiset.mem_cons_self _ _) j (Multiset.mem_cons_self _ _)
  exact hc.close hd

theorem getCounts (A : Multiset ℕ) (lo : ∀ i ∈ A, 3 ≤ i) (hi : ∀ i ∈ A, i ≤ 5)
    (nq : ∃ i ∈ A, i ≠ 4) :
    ∃ d e f : ℕ, A = Multiset.replicate d 3 + Multiset.replicate e 4 + Multiset.replicate f 5 ∧
      A.card = d+e+f ∧ A.sum = 3*d+4*e+5*f ∧ 0 < d+f := by
  have eq : A = Multiset.replicate (A.count 3) 3 + Multiset.replicate (A.count 4) 4 +
      Multiset.replicate (A.count 5) 5 := by
    apply Multiset.ext.mpr
    intro i
    by_cases h : i ∈ A
    · have := lo _ h
      have := hi _ h
      interval_cases i <;> simp [Multiset.count_replicate]
    · have h' := Multiset.count_eq_zero_of_notMem h
      by_cases i3 : i = 3
      · subst i; simp [Multiset.count_replicate]
      by_cases i4 : i = 4
      · subst i; simp [Multiset.count_replicate]
      by_cases i5 : i = 5
      · subst i; simp [Multiset.count_replicate]
      simp [Multiset.count_replicate,h',Ne.symm i3,Ne.symm i4,Ne.symm i5]
  refine ⟨_,_,_,eq,?_,?_,?_⟩
  · simpa using congrArg Multiset.card eq
  · simpa [Nat.mul_comm] using congrArg Multiset.sum eq
  · obtain ⟨i,hi',ne⟩ := nq
    have := lo i hi'
    have := hi i hi'
    have := Multiset.count_pos.mpr hi'
    rcases show i = 3 ∨ i = 5 from by omega with rfl|rfl <;> omega

theorem oriented (A B : Multiset ℕ) (d e f b q r : ℕ)
    (da : A = Multiset.replicate d 3 + Multiset.replicate e 4 + Multiset.replicate f 5)
    (db : B = Multiset.replicate b 3 + Multiset.replicate q 4 + Multiset.replicate r 5)
    (nd : 0 < d+f) (nb : 0 < b+r) (df : f ≤ d)
    (sx : 3*d+4*e+5*f = 2*(d+e+f+(b+q+r)))
    (sy : 3*b+4*q+5*r = 3*d+4*e+5*f) : Has A B := by
  let p := (d-f)/2
  have pd : 2*p+f=d := by dsimp [p]; omega
  have pr : 2*p+b=r := by omega
  have ac : A = left p f b e q := by unfold left; rwa [pd]
  have bc : B = right p f b e q := by unfold right; rwa [pr]
  rw [ac,bc]
  exact useCC _ _ _ _ _ (by omega) (by omega) (by omega)

theorem box (x y : ℕ) (I J : Multiset ℕ)
    (lx : ∀ i ∈ x ::ₘ I, 3 ≤ i) (ly : ∀ i ∈ y ::ₘ J, 3 ≤ i)
    (ux : ∀ i ∈ x ::ₘ I, i ≤ 5) (uy : ∀ i ∈ y ::ₘ J, i ≤ 5)
    (nx : ∃ i ∈ x ::ₘ I, i ≠ 4) (ny : ∃ i ∈ y ::ₘ J, i ≠ 4)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = x + I.sum) :
    P x y I J := by
  obtain ⟨d,e,f,da,ca,sa,nd⟩ := getCounts _ lx ux nx
  obtain ⟨b,q,r,db,cb,sb,nb⟩ := getCounts _ ly uy ny
  simp only [Multiset.card_cons,Multiset.sum_cons] at ca sa cb sb
  rcases le_total f d with h|h
  · exact oriented _ _ _ _ _ _ _ _ da db nd nb h (by omega) (by omega) x y I J rfl rfl
  · exact flipP _ _ _ _ (oriented _ _ _ _ _ _ _ _ db da nb nd (by omega) (by omega) (by omega)
      y x J I rfl rfl)
end Five

theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1.H1 := by
  intro x y I J hx hy hi hj sx sy nx ny lx ly
  exact Five.box x y I J
    (fun i h => (Multiset.mem_cons.mp h).elim (fun e => e.symm ▸ hx) (hi i))
    (fun j h => (Multiset.mem_cons.mp h).elim (fun e => e.symm ▸ hy) (hj j))
    lx ly nx ny sx sy
