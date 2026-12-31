import Mathlib

/-!
# A small elementary description closed under colimits of monads

Source: https://mathoverflow.net/questions/266335
Credit: @czm111111

Take the Grothendieck topos Set. The proposed data are just a set of
operation symbols with a set of inputs for each, and a set of equations
with a set of variables for each. No regular cardinal or diagram on a
subcategory of presentables forms part of the data.

We use Kleisli triples for monads on Set, and all unit- and
substitution-preserving maps. In particular the arrows of the diagram
are not required to be cartesian. A graph is enough for indexing since
a cocone only tests one arrow at a time.

Polynomial carrier means a natural presentation as a sum of powers.
By Yoneda the component at a shape s must send a labeling f to the
renaming along f of the generic element at that shape. We impose
no cartesianness on the unit or multiplication for the inclusion.

The theorem gives existence and a universal property for every small
presentation, includes every polynomial carrier, and constructs small
colimits in ALL monads. Every other colimit of the diagram has the same
property. Equations may involve well-founded trees of unbounded finite
branch lengths and infinitary branching.
-/

namespace OMA.S_mo_266335

structure KMonad where
  obj : Type → Type
  ret : {X : Type} → X → obj X
  bind : {X Y : Type} → obj X → (X → obj Y) → obj Y
  left : ∀ {X Y : Type} (x : X) (f : X → obj Y), bind (ret x) f = f x
  right : ∀ {X : Type} (t : obj X), bind t ret = t
  assoc : ∀ {X Y Z : Type} (t : obj X) (f : X → obj Y) (g : Y → obj Z),
    bind (bind t f) g = bind t (fun x => bind (f x) g)

structure Arr (M N : KMonad) where
  run : {X : Type} → M.obj X → N.obj X
  unit : ∀ {X : Type} (x : X), run (M.ret x) = N.ret x
  comp : ∀ {X Y : Type} (t : M.obj X) (f : X → M.obj Y),
    run (M.bind t f) = N.bind (run t) (fun x => run (f x))

def Arr.thenMap {M N P : KMonad} (a : Arr M N) (b : Arr N P) : Arr M P where
  run := fun t => b.run (a.run t)
  unit := by intros; rw [a.unit,b.unit]
  comp := by intros; rw [a.comp,b.comp]

structure Sig where
  op : Type
  ar : op → Type

def Act (S : Sig) (M : KMonad) := ∀ s : S.op, M.obj (S.ar s)

def flat {S : Sig} {M : KMonad} (a : Act S M) {X : Type}
    (w : Σ s : S.op, S.ar s → X) : M.obj X :=
  M.bind (a w.1) (fun i => M.ret (w.2 i))

def PolyCarrier (M : KMonad) : Prop :=
  ∃ (S : Sig) (a : Act S M), ∀ X : Type, Function.Bijective (flat a (X := X))

inductive Tree (S : Sig) (X : Type) where
  | var : X → Tree S X
  | node : (s : S.op) → (S.ar s → Tree S X) → Tree S X

def interp {S : Sig} {X : Type} {M : KMonad} (a : Act S M) : Tree S X → M.obj X
  | .var x => M.ret x
  | .node s f => M.bind (a s) (fun i => interp a (f i))

structure Data where
  sig : Sig
  eqn : Type
  vars : eqn → Type
  lhs : ∀ r, Tree sig (vars r)
  rhs : ∀ r, Tree sig (vars r)

def Meets (D : Data) {M : KMonad} (a : Act D.sig M) : Prop :=
  ∀ r, interp a (D.lhs r) = interp a (D.rhs r)

def Presents (D : Data) (M : KMonad) (a : Act D.sig M) : Prop :=
  Meets D a ∧
  (∀ (X : Type) (x : M.obj X), ∃ t : Tree D.sig X, interp a t = x) ∧
  ∀ (N : KMonad) (b : Act D.sig N), Meets D b →
    ∃! f : Arr M N, ∀ s, f.run (a s) = b s

def Presented (M : KMonad) : Prop := ∃ D a, Presents D M a

structure Graph where
  V : Type
  E : V → V → Type
  obj : V → KMonad
  map : ∀ i j, E i j → Arr (obj i) (obj j)

def Cone (G : Graph) {M : KMonad} (f : ∀ i, Arr (G.obj i) M) : Prop :=
  ∀ i j e, (G.map i j e).thenMap (f j) = f i

def Colim (G : Graph) (M : KMonad) (f : ∀ i, Arr (G.obj i) M) : Prop :=
  Cone G f ∧ ∀ (N : KMonad) (g : ∀ i, Arr (G.obj i) N), Cone G g →
    ∃! a : Arr M N, ∀ i, (f i).thenMap a = g i

theorem main :
    (∀ D : Data, ∃ M a, Presents D M a) ∧
    (∀ M : KMonad, PolyCarrier M → Presented M) ∧
    (∀ G : Graph, (∀ i, Presented (G.obj i)) →
      (∃ M f, Colim G M f) ∧ (∀ M f, Colim G M f → Presented M)) := by
  sorry

end OMA.S_mo_266335
