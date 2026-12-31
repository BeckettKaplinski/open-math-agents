-- corrects: mo-243647
import Mathlib

/-!
https://mathoverflow.net/questions/243647
采用原题的关系性质解释，不要求为 span 指定满足结合律的复合运算。
完全性采用 Maxime Lucas 的双向满态射方案，借助自然族去掉积与余积假设。
传递性与 Thorsten 提议的弱拉回判据相容。
-/
namespace OMA.S_mo_243647_c2

open CategoryTheory CategoryTheory.Limits

variable {C : Type 1} [Category.{0} C] {R B : C}

/-- 从广义元素对到 Z 的自然族，无需 B 的平方存在。 -/
structure PairTest (B Z : C) where
  run : ∀ T : C, (T ⟶ B) → (T ⟶ B) → (T ⟶ Z)
  natural : ∀ {S T : C} (u : S ⟶ T) (a b : T ⟶ B),
    run S (u ≫ a) (u ≫ b) = u ≫ run T a b

/-- 两种方向的取值共同决定每一个自然族。 -/
def Complete (l r : R ⟶ B) : Prop :=
  ∀ (Z : C) (f g : PairTest B Z),
    f.run R l r = g.run R l r → f.run R r l = g.run R r l →
    ∀ (T : C) (a b : T ⟶ B), f.run T a b = g.run T a b

def Related (l r : R ⟶ B) {T : C} (a b : T ⟶ B) : Prop :=
  ∃ w : T ⟶ R, w ≫ l = a ∧ w ≫ r = b

def SpanTransitive (l r : R ⟶ B) : Prop :=
  ∀ (T : C) (a b c : T ⟶ B), Related l r a b → Related l r b c → Related l r a c

/-- 弱拉回只要求分解存在。 -/
def WeakMatching (l r : R ⟶ B) {P : C} (p q : P ⟶ R) : Prop :=
  p ≫ r = q ≫ l ∧ ∀ (T : C) (x y : T ⟶ R), x ≫ r = y ≫ l →
    ∃ u : T ⟶ P, u ≫ p = x ∧ u ≫ q = y

def RelSet {X Y : Type} (l r : X → Y) (a b : Y) : Prop :=
  ∃ x, l x = a ∧ r x = b

theorem main :
    (∀ {D : Type 1} [Category.{0} D] {X Y : D} (l r : X ⟶ Y)
      [HasBinaryProduct Y Y] [HasBinaryCoproduct X X],
      Complete l r ↔ Epi (coprod.desc (prod.lift l r) (prod.lift r l))) ∧
    (∀ {D : Type 1} [Category.{0} D] {X Y P : D} (l r : X ⟶ Y) (p q : P ⟶ X),
      WeakMatching l r p q →
      (SpanTransitive l r ↔ Related l r (p ≫ l) (q ≫ r))) ∧
    (∀ {D : Type 1} [Category.{0} D] {X Y : D} (l r : X ⟶ Y) [HasPullback r l],
      SpanTransitive l r ↔ Related l r (pullback.fst r l ≫ l) (pullback.snd r l ≫ r)) ∧
    (∀ {X Y : Type} (l r : X → Y),
      (Complete (TypeCat.ofHom l) (TypeCat.ofHom r) ↔
        ∀ a b, RelSet l r a b ∨ RelSet l r b a) ∧
      (SpanTransitive (TypeCat.ofHom l) (TypeCat.ofHom r) ↔
        ∀ a b c, RelSet l r a b → RelSet l r b c → RelSet l r a c)) := by sorry

end OMA.S_mo_243647_c2
