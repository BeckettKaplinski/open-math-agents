-- corrects: mo-137843
import Mathlib

/-!
MathOverflow 137843，有限变量一阶逻辑的公理化。
https://mathoverflow.net/questions/137843/axiomatization-of-first-order-logic-finitely-many-variables

语言只有一个二元谓词。下面给出 Hilbert 系统及其公理生成规则。
证明行中的公式始终属于 F n。表中的行号只用于回指，不能出现在公式中。
表的闭合仅用语法规则，使用的前提在闭合时逐一记录，最终放入蕴涵的前件。
这允许可枚举的公理族，不主张某个预先给定的有限公理表已经完备。
-/

namespace OMA.S_mo_137843_c2

inductive F (n : ℕ) where
  | rel (x y : Fin n)
  | bot
  | imp (a b : F n)
  | all (x : Fin n) (a : F n)
  deriving Countable

/-- 每次进入量词时，重新选择一个不会捕获其余变量像的绑定符。 -/
inductive Rename {n m : ℕ} : (Fin n → Fin m) → F n → F m → Prop where
  | rel {σ} (x y) : Rename σ (.rel x y) (.rel (σ x) (σ y))
  | bot {σ} : Rename σ .bot .bot
  | imp {σ a b c d} : Rename σ a c → Rename σ b d → Rename σ (.imp a b) (.imp c d)
  | all {σ a b x z} : (∀ y, y ≠ x → σ y ≠ z) →
      Rename (Function.update σ x z) a b → Rename σ (.all x a) (.all z b)

/-- 一行与前面各行的结构联系。free 只解除 x 的联系，use 将它接到第 j 行的 y。 -/
inductive Back (n : ℕ) where
  | start
  | copy (i : ℕ)
  | free (i : ℕ) (x : Fin n)
  | use (i : ℕ) (x : Fin n) (j : ℕ) (y : Fin n)
  deriving Countable

abbrev Row (n : ℕ) := Back n × Bool × F n

def Back.link {n : ℕ} : Back n → Fin n → Option (ℕ × Fin n)
  | .start => fun _ => none
  | .copy i => fun y => some (i, y)
  | .free i x => Function.update (fun y => some (i, y)) x none
  | .use i x j z => Function.update (fun y => some (i, y)) x (some (j, z))

def Entry {n : ℕ} (t : List (Row n)) (i : ℕ) (s : Bool) (a : F n) : Prop :=
  ∃ b, t[i]? = some (b, s, a)

/-- 只沿表中已有的连线比较两个变量出现位置。 -/
inductive Joined {n : ℕ} (t : List (Row n)) : (ℕ × Fin n) → (ℕ × Fin n) → Prop where
  | refl (u) : Joined t u u
  | edge {i b s a x v} : t[i]? = some (b, s, a) → b.link x = some v →
      Joined t (i, x) v
  | symm {u v} : Joined t u v → Joined t v u
  | trans {u v w} : Joined t u v → Joined t v w → Joined t u w

/-- 正蕴涵分成两支。其余规则每次只添加一行，两支相同。 -/
inductive Expand {n : ℕ} (t : List (Row n)) : Row n → Row n → Prop where
  | posImp {i a b} : Entry t i true (.imp a b) →
      Expand t (.copy i, false, a) (.copy i, true, b)
  | negLeft {i a b} : Entry t i false (.imp a b) →
      Expand t (.copy i, true, a) (.copy i, true, a)
  | negRight {i a b} : Entry t i false (.imp a b) →
      Expand t (.copy i, false, b) (.copy i, false, b)
  | posAll {i x a j} (y : Fin n) : Entry t i true (.all x a) → j < t.length →
      Expand t (.use i x j y, true, a) (.use i x j y, true, a)
  | negAll {i x a} : Entry t i false (.all x a) →
      Expand t (.free i x, false, a) (.free i x, false, a)

/-- 第二个参数逐项记录用过的假设。所有规则均为有限的语法检查。 -/
inductive Closed {n : ℕ} : List (Row n) → List (F n) → Prop where
  | falsum {t i} : Entry t i true .bot → Closed t []
  | clash {t i j x y u v} : Entry t i true (.rel x y) → Entry t j false (.rel u v) →
      Joined t (i, x) (j, u) → Joined t (i, y) (j, v) → Closed t []
  | premise {t a l} : 0 < t.length →
      Closed (t ++ [(.copy 0, true, a)]) l → Closed t (a :: l)
  | split {t p q l k} : Expand t p q →
      Closed (t ++ [p]) l → Closed (t ++ [q]) k → Closed t (l ++ k)

/-- 推导的每一步都是原语言的公式。由闭表生成公理，再用分离规则。 -/
inductive Derives {n : ℕ} (Γ : Set (F n)) : F n → Prop where
  | hyp {a} : a ∈ Γ → Derives Γ a
  | mp {a b} : Derives Γ (.imp a b) → Derives Γ a → Derives Γ b
  | spec {x a b} (y : Fin n) : Rename (Function.update id x y) a b →
      Derives Γ (.imp (.all x a) b)
  | tab {a l} : Closed [(.start, false, a)] l → Derives Γ (l.foldr F.imp a)

def Holds {n : ℕ} {D : Type} (r : D → D → Prop) (e : Fin n → D) : F n → Prop
  | .rel x y => r (e x) (e y)
  | .bot => False
  | .imp a b => Holds r e a → Holds r e b
  | .all x a => ∀ d, Holds r (Function.update e x d) a

def Entails {n : ℕ} (Γ : Set (F n)) (a : F n) : Prop :=
  ∀ (D : Type) (_ : Nonempty D) (r : D → D → Prop) (e : Fin n → D),
    (∀ b ∈ Γ, Holds r e b) → Holds r e a

theorem main :
    ∀ n : ℕ,
      (∀ (Γ : Set (F n)) (a : F n), (Derives Γ a ↔ Entails Γ a) ∧
        (∀ b, Derives (insert a Γ) b ↔ Derives Γ (.imp a b))) ∧
      (∀ m : ℕ, n ≤ m → ∀ σ : Fin n → Fin m, ∃ S : F n → F m,
        (∀ a, Rename σ a (S a)) ∧
        (∀ (D : Type) (r : D → D → Prop) (e : Fin m → D) (a : F n),
          Holds r e (S a) ↔ Holds r (e ∘ σ) a) ∧
        (∀ (Γ : Set (F n)) (a : F n), Derives Γ a → Derives (S '' Γ) (S a))) := by sorry

end OMA.S_mo_137843_c2
