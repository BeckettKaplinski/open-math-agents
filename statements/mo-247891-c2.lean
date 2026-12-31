-- corrects: mo-247891
import Mathlib

/-!
原题 https://mathoverflow.net/questions/247891
把内部逻辑问题具体化为有限积与等式谓词的语义。有限积解释空上下文和
上下文扩张。等式 f = g 的通用解应由等化子表示，即沿 (f,g) 拉回对角线。
即使在 Bool 上，这种代入也可能失败，因而没有通常的有限极限逻辑。
另给出与非空词余单子的 coKleisli 范畴的恒等对象同构，采用末字母和
所有非空前缀给出的恒等与复合。
-/

namespace OMA.S_mo_247891_c2

abbrev Word (X : Type) (n : ℕ) := Fin n → X

def cut {X : Type} {m n : ℕ} (h : m ≤ n) (w : Word X n) : Word X m :=
  fun i => w (Fin.castLE h i)

structure Hom (X Y : Type) where
  run : ∀ n, Word X n → Word Y n
  natural : ∀ m n (h : m ≤ n) w, run m (cut h w) = cut h (run n w)

variable {X Y Z : Type}

def identity (X : Type) : Hom X X := ⟨fun _ w => w, by intros; rfl⟩

def compose (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  run n w := g.run n (f.run n w)
  natural m n h w := by rw [f.natural, g.natural]

abbrev History (X : Type) := Σ n : ℕ, Word X (n+1)

def lastLetter (w : History X) : X := w.2 (Fin.last w.1)

def segment {n : ℕ} (w : Word X n) (i : Fin n) : History X :=
  ⟨i.val, cut i.isLt w⟩

def extendHistory (a : History X → Y) (w : History X) : History Y :=
  ⟨w.1, fun i => a (segment w.2 i)⟩

def readLast (f : Hom X Y) (w : History X) : Y :=
  f.run (w.1+1) w.2 (Fin.last w.1)

def HasBinaryProduct (X Y : Type) : Prop :=
  ∃ (P : Type) (p : Hom P X) (q : Hom P Y), ∀ T : Type,
    Function.Bijective (fun u : Hom T P => (compose p u, compose q u))

def HasEqualizer (f g : Hom X Y) : Prop :=
  ∃ (E : Type) (e : Hom E X), compose f e = compose g e ∧
    ∀ (T : Type) (u : Hom T X), compose f u = compose g u →
      ∃! v : Hom T E, compose e v = u

theorem main :
    (∀ X Y : Type, Function.Bijective (@readLast X Y)) ∧
    (∀ X : Type, readLast (identity X) = lastLetter) ∧
    (∀ (X Y Z : Type) (f : Hom X Y) (g : Hom Y Z),
      readLast (compose g f) = readLast g ∘ extendHistory (readLast f)) ∧
    (∃ U : Type, ∀ X : Type, ∃! _ : Hom X U, True) ∧
    (∀ X Y : Type, HasBinaryProduct X Y) ∧
    (∃ f g : Hom Bool Bool, ¬ HasEqualizer f g) := by sorry

end OMA.S_mo_247891_c2
