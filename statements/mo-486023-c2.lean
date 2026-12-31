-- corrects: mo-486023
import Mathlib

/-!
原题 https://mathoverflow.net/questions/486023
采用等式逻辑中的 Beth 可定义性给出判据。X 是变量集，i 选取参数，
E 是自由项之间的任意方程组。自由代数的同态正好是变量赋值的求值延拓。
允许无限多个待定变量，且每个表示项必须对所有代数中的所有解同时有效。
-/

namespace OMA.S_mo_486023_c2

open CategoryTheory Limits

def Solves {T : CategoryTheory.Monad (Type)} {X : Type}
    (E : T.obj X → T.obj X → Prop) {A : T.Algebra} (v : T.free.obj X ⟶ A) : Prop :=
  ∀ s t, E s t → v.f s = v.f t

def EquationalBeth (T : CategoryTheory.Monad (Type)) : Prop :=
  ∀ (X P : Type) (i : P ⟶ X) (E : T.obj X → T.obj X → Prop),
    (∀ (A : T.Algebra) (v w : T.free.obj X ⟶ A), Solves E v → Solves E w →
      (∀ p, v.f (T.η.app X (i p)) = w.f (T.η.app X (i p))) →
      ∀ x, v.f (T.η.app X x) = w.f (T.η.app X x)) →
    ∀ x : X, ∃ t : T.obj P, ∀ (A : T.Algebra) (v : T.free.obj X ⟶ A),
      Solves E v → v.f (T.η.app X x) = v.f (T.map i t)

theorem main : ∀ (T : CategoryTheory.Monad (Type))
    [PreservesFilteredColimits T.toFunctor],
    Balanced T.Algebra ↔ EquationalBeth T := by sorry

end OMA.S_mo_486023_c2
