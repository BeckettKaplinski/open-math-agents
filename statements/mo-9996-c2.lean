-- corrects: mo-9996
import Mathlib

/-!
# "Embedding" functions in groups

原题 https://mathoverflow.net/questions/9996

按群的基数取最小值，允许多个同阶的群。两个输入共用同一个编码，不要求编码单射。
对给定阶数 n，枚举至多 ⌊log₂ n⌋ 个非平凡循环因子的直积。每个因子的阶写成
d i + 2，只保留阶数乘积等于 n 的情形。检验编码时只需比较具有相同和的输入对。
首个通过检验的 n 给出最小阶，通过检验的因子表给出相应的群。

搜索上界来自奇素数域上抛物线的两点和及 Bertrand 定理。空集也在讨论范围内，
此时从非空的群到空集没有解码映射。
-/

namespace OMA.S_mo_9996_c2

variable {S : Type}

def Realizes (f : S → S → S) (G : Type) [AddCommGroup G] : Prop :=
  ∃ (g : S → G) (h : G → S), ∀ x y, f x y = h (g x + g y)

def AtOrder (f : S → S → S) (n : ℕ) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G), Fintype.card G = n ∧ Realizes f G

abbrev Separates {G : Type} [Add G] (f : S → S → S) (g : S → G) : Prop :=
  ∀ x y u v, g x + g y = g u + g v → f x y = f u v

variable [Fintype S] [DecidableEq S]

def testOrder (f : S → S → S) (n : ℕ) : Bool :=
  decide (0 < Fintype.card S ∧
    ∃ (k : Fin (Nat.log 2 n + 1)) (d : Fin k.val → Fin n),
      (∏ i, ((d i).val + 2)) = n ∧
      ∃ g : S → ((i : Fin k.val) → ZMod ((d i).val + 2)), Separates f g)

def searchBound (S : Type) [Fintype S] : ℕ :=
  (2 * max 2 (Fintype.card S)) ^ 2

def leastOrder (f : S → S → S) : Option ℕ :=
  if 0 < Fintype.card S ∧ ∀ x y, f x y = f y x then
    (List.range (searchBound S + 1)).find? (testOrder f)
  else none

/-- 搜索精确给出最小阶，并刻画每个阶数以及每个指定阿贝尔群的可行性。 -/
theorem main :
    ∀ (S : Type) [Fintype S] [DecidableEq S] (f : S → S → S),
      (∀ n : ℕ, leastOrder f = some n ↔
        AtOrder f n ∧ ∀ (G : Type) [AddCommGroup G], Realizes f G → (n : Cardinal) ≤ Cardinal.mk G) ∧
      (leastOrder f = none ↔ ¬ (Nonempty S ∧ ∀ x y, f x y = f y x)) ∧
      (∀ n : ℕ, testOrder f n = true ↔ AtOrder f n) ∧
      (∀ (G : Type) [AddCommGroup G], Realizes f G ↔
        Nonempty S ∧ ∃ g : S → G, Separates f g) := by sorry

end OMA.S_mo_9996_c2
