-- corrects: mo-437433
import Mathlib

/-!
MathOverflow 437433, especially the two tensor moves and answer 437483.
We formulate the functorial product **along chosen distributive laws**.
With ordinary function order, S T → T S gives the composite T S.
A pair of monad maps acts by horizontal composition precisely when the
square of laws commutes. Taking either map to be the identity gives the
two requested moves. No canonical choice of laws or coherence on triples
is asserted. Monads and their maps are presented in Kleisli form on Set.
-/
namespace OMA.S_mo_437433_c2

structure Ops where
  F : Type → Type
  pure : {X : Type} → X → F X
  bind : {X Y : Type} → F X → (X → F Y) → F Y

structure Laws (A : Ops) : Prop where
  left : ∀ {X Y} (x : X) (f : X → A.F Y), A.bind (A.pure x) f = f x
  right : ∀ {X} (x : A.F X), A.bind x A.pure = x
  assoc : ∀ {X Y Z} (x : A.F X) (f : X → A.F Y) (g : Y → A.F Z),
    A.bind (A.bind x f) g = A.bind x (fun a => A.bind (f a) g)

structure M extends Ops where
  laws : Laws toOps

def M.map (S : M) {X Y} (f : X → Y) (x : S.F X) := S.bind x (fun a => S.pure (f a))
def M.join (S : M) {X} (x : S.F (S.F X)) := S.bind x id

structure Law (S T : M) where
  d : {X : Type} → S.F (T.F X) → T.F (S.F X)
  natural : ∀ {X Y} (f : X → Y) (x), d (S.map (T.map f) x) = T.map (S.map f) (d x)
  unitS : ∀ {X} (x : T.F X), d (S.pure x) = T.map S.pure x
  unitT : ∀ {X} (x : S.F X), d (S.map T.pure x) = T.pure x
  mulS : ∀ {X} (x : S.F (S.F (T.F X))), d (S.join x) = T.map S.join (d (S.map d x))
  mulT : ∀ {X} (x : S.F (T.F (T.F X))), d (S.map T.join x) = T.join (T.map d (d x))

variable {S T U V W R : M}

def Law.step (l : Law S T) {X Y} (f : X → T.F (S.F Y)) (s : S.F X) :=
  T.map S.join (l.d (S.map f s))

abbrev Law.product (l : Law S T) : Ops where
  F X := T.F (S.F X)
  pure x := T.pure (S.pure x)
  bind x f := T.bind x (l.step f)

def Preserves (A B : Ops) (p : ∀ {X : Type}, A.F X → B.F X) : Prop :=
  (∀ {X} (x : X), p (A.pure x) = B.pure x) ∧
  (∀ {X Y} (x : A.F X) (f : X → A.F Y), p (A.bind x f) = B.bind (p x) (fun a => p (f a)))

structure Hom (A B : M) where
  app : ∀ {X : Type}, A.F X → B.F X
  ok : Preserves A.toOps B.toOps @app

def Compatible (l : Law S T) (k : Law U V) (a : Hom S U) (b : Hom T V) : Prop :=
  ∀ {X} (x : S.F (T.F X)), b.app (T.map a.app (l.d x)) = k.d (a.app (S.map b.app x))

def tensor (a : Hom S U) (b : Hom T V) {X} (x : T.F (S.F X)) : V.F (U.F X) :=
  b.app (T.map a.app x)

def ident (A : M) : Hom A A := ⟨fun x => x, by constructor <;> intros <;> rfl⟩

theorem main :
    (∀ {A B : M} (l : Law A B), Laws l.product) ∧
    (∀ {A B C D : M} (l : Law A B) (k : Law C D) (a : Hom A C) (b : Hom B D),
      Preserves l.product k.product (@tensor _ _ _ _ a b) ↔ Compatible l k a b) ∧
    (∀ {A B : M} (l : Law A B), Compatible l l (ident A) (ident B) ∧
      ∀ {X} (x : B.F (A.F X)), tensor (ident A) (ident B) x = x) ∧
    (∀ {A B C D E G : M} (l : Law A B) (k : Law C D) (m : Law E G)
      (a : Hom A C) (b : Hom B D) (c : Hom C E) (d : Hom D G),
      Compatible l k a b → Compatible k m c d →
      ∃ (ac : Hom A E) (bd : Hom B G),
        (∀ {X} (x : A.F X), ac.app x = c.app (a.app x)) ∧
        (∀ {X} (x : B.F X), bd.app x = d.app (b.app x)) ∧
        Compatible l m ac bd ∧
        ∀ {X} (x : B.F (A.F X)), tensor ac bd x = tensor c d (tensor a b x)) := by sorry

end OMA.S_mo_437433_c2
