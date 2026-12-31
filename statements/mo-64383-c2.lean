-- corrects: mo-64383
import Mathlib

namespace OMA.S_mo_64383_c2

def HasPath {V : Type} (E : V → V → Prop) (s : V) (X : Set V) : Prop :=
  ∃ p : ℕ → V, p 0 = s ∧ (∀ i, E (p i) (p (i+1))) ∧ ∀ i, p i ∈ X

/-!
对每个可数正集取一个坐标，坐标的取值为该集合上的无穷词。
若两个词在任意两个位置取值相同，可在此处把前者的前缀与后者的后缀拼接。
对可数列词，先作有限次拼接，再按任意长前缀取极限。
若某个极限的值域不属于 N，这列词就给出一个禁用模式。
判据要求所有禁用模式对应的柱集不能覆盖整个乘积。
-/

abbrev Index {V : Type} (N : Set (Set V)) := {X : Set V // X ∈ N ∧ X.Countable}

def splice {V : Type} (u v : ℕ → V) (i j : ℕ) : ℕ → V :=
  fun k => if k ≤ i then u k else v (j + (k - i))

inductive Generated {V : Type} (w : ℕ → ℕ → V) : (ℕ → V) → Prop
  | single (i : ℕ) : Generated w (w i)
  | join {u v : ℕ → V} (hu : Generated w u) (hv : Generated w v)
      (i j : ℕ) (h : u i = v j) : Generated w (splice u v i j)

def Bad {V : Type} (N : Set (Set V)) (w : ℕ → ℕ → V) : Prop :=
  ∃ p : ℕ → V, Set.range p ∉ N ∧
    ∀ n : ℕ, ∃ q, Generated w q ∧ ∀ k ≤ n, q k = p k

def Boxes {V : Type} (N : Set (Set V)) (s : V) : Set (Index N → ℕ → V) :=
  {f | ∀ X, f X 0 = s ∧ ∀ k, f X k ∈ X.val}

def Forbidden {V : Type} (N : Set (Set V)) : Set (Index N → ℕ → V) :=
  ⋃ (a : ℕ → Index N) (w : ℕ → ℕ → V) (_ : Bad N w), {f | ∀ i, f (a i) = w i}

theorem main : ∀ (V : Type) (N : Set (Set V)),
    (∃ (s : V) (E : V → V → Prop),
      (∀ v, ∃ w, E v w) ∧ ∀ X, X ∈ N ↔ HasPath E s X) ↔
    Set.univ ∈ N ∧
    (∀ X : Set V, X ∈ N ↔ ∃ Y : Index N, Y.val ⊆ X) ∧
    ∃ s : V, ¬ Boxes N s ⊆ Forbidden N := by sorry

end OMA.S_mo_64383_c2
