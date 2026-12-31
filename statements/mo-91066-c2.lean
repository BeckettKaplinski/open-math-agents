-- corrects: mo-91066
import Mathlib

/-!
# Certain type of regular languages

原题见 https://mathoverflow.net/questions/91066/certain-type-of-regular-languages 。

这里给出整个语言类的充要条件。除了正则性，只须检查语言自身的分块性质。
块长上界对整个语言统一，分块方式则可随单词而变。连续区间包括空区间，
所以任何非空的这类语言都含空词，也就排除了原帖末尾的例子 `ba⁺b`。
-/

namespace OMA.S_mo_91066_c2

/-- 原字母表。 -/
inductive AB
  | a
  | b
  deriving DecidableEq

/-- 保持原字母不变，并将第 i 个新字母替换成词 w i，允许替换成空词。 -/
def phi {n : ℕ} (w : Fin n → List AB) (u : List (AB ⊕ Fin n)) : List AB :=
  u.flatMap (Sum.elim (fun c => [c]) w)

/-- 原题的构造。扩充字母表后避开有限集 F 中的所有连续因子，再取同态像。 -/
def Generated (L : Language AB) : Prop :=
  ∃ (n : ℕ) (w : Fin n → List AB) (F : Finset (List (AB ⊕ Fin n))),
    L = phi w '' {u | ∀ f ∈ F, ¬ f <:+: u}

/-- 每个词都可分成长度有统一上界的非空块，任意连续若干块的拼接仍在语言内。 -/
def BoundedBlocks (L : Language AB) : Prop :=
  ∃ k : ℕ, ∀ x ∈ L, ∃ bs : List (List AB),
    bs.flatten = x ∧ (∀ b ∈ bs, b ≠ [] ∧ b.length ≤ k) ∧
    ∀ t : List (List AB), t <:+: bs → t.flatten ∈ L

/-- 原构造恰好给出具有上述分块性质的正则语言。 -/
theorem main : ∀ L : Language AB, Generated L ↔ L.IsRegular ∧ BoundedBlocks L := by
  sorry

end OMA.S_mo_91066_c2
