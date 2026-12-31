-- corrects: mo-331096
import Mathlib

/-!
# 蝶形网络生成定重比特串的重数

原题 https://mathoverflow.net/questions/331096

地址递归地分成偶数 2i 和奇数 2i+1，分别用 inl i 和 inr i 表示。
字用置一的地址集合表示。两个子网先独立运行，最后交换相邻的偶奇对，
因此地址位从最高位到最低位依次处理。即便一对位相同也保留它的控制位。
-/

namespace OMA.S_mo_331096_c2

open Finset

/-- 零位地址唯一，每增加一位就取两个不交的副本。 -/
abbrev Wire (d : ℕ) : Type :=
  Nat.rec (motive := fun _ => Type) Unit (fun _ X => X ⊕ X) d

instance wireEq (d : ℕ) : DecidableEq (Wire d) :=
  match d with
  | 0 => inferInstanceAs (DecidableEq Unit)
  | d + 1 =>
    letI := wireEq d
    inferInstanceAs (DecidableEq (Wire d ⊕ Wire d))

instance wireFinite (d : ℕ) : Fintype (Wire d) :=
  match d with
  | 0 => inferInstanceAs (Fintype Unit)
  | d + 1 =>
    letI := wireFinite d
    inferInstanceAs (Fintype (Wire d ⊕ Wire d))

abbrev Word (d : ℕ) := Finset (Wire d)

/-- 前 w 位为一。偶地址和奇地址各含 ⌈w/2⌉ 和 ⌊w/2⌋ 个一。 -/
def prefixWord : (d : ℕ) → ℕ → Word d
  | 0, w => if w = 0 then ∅ else {()}
  | d + 1, w => (prefixWord d ((w + 1) / 2)).disjSum (prefixWord d (w / 2))

/-- 第一项是末层开启交换的位置集合，另两项是两个独立子网的设置。 -/
def Settings : ℕ → Type
  | 0 => Unit
  | d + 1 => Word d × Settings d × Settings d

instance settingsFinite (d : ℕ) : Fintype (Settings d) :=
  match d with
  | 0 => inferInstanceAs (Fintype Unit)
  | d + 1 =>
    letI := settingsFinite d
    inferInstanceAs (Fintype (Word d × Settings d × Settings d))

def side {α : Type} [DecidableEq α] (m a b : Finset α) : Finset α :=
  (a \ m) ∪ (b ∩ m)

def run : (d : ℕ) → Settings d → Word d → Word d
  | 0, _, x => x
  | d + 1, (m, p, q), x =>
    let a := run d p (toLeft x)
    let b := run d q (toRight x)
    (side m a b).disjSum (side m b a)

def multiplicity (d w : ℕ) (y : Word d) : ℕ :=
  ∑ c : Settings d, if run d c (prefixWord d w) = y then 1 else 0

/-- D 记录输出为 11 的线对，S 记录输出为 01 或 10 的线对。
从 S 中选出恰好 ⌊|S|/2⌋ 对，让奇地址子网为它们提供一。
S 之外每对的控制位都可自由选取。 -/
def splitCount (d : ℕ) (f : Word d → ℕ) (D S : Word d) : ℕ :=
  2 ^ (2 ^ d - S.card) *
    ∑ A ∈ S.powersetCard (S.card / 2), f (D ∪ (S \ A)) * f (D ∪ A)

def singles {α : Type} [DecidableEq α] (a b : Finset α) : Finset α :=
  (a ∪ b) \ (a ∩ b)

/-- 不枚举控制设置。每次递归都把地址长度减一。 -/
def score : (d : ℕ) → Word d → ℕ
  | 0, _ => 1
  | d + 1, y =>
    let a := toLeft y
    let b := toRight y
    splitCount d (score d) (a ∩ b) (singles a b)

/-- 最小值算法只考察每对中一的数目，把 01 和 10 合并。 -/
def profileValues : ℕ → ℕ → Finset ℕ
  | 0, _ => {1}
  | d + 1, w =>
    (univ : Finset (Word d)).biUnion fun D =>
      (((univ \ D).powerset).filter fun S => 2 * D.card + S.card = w).image
        (splitCount d (score d) D)

/-- 最大重数的二进制对数。 -/
def peakExp : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, w => 2 ^ d - w % 2 + peakExp d ((w + 1) / 2) + peakExp d (w / 2)

/-- 仅由深度和重量给出的下界，每层按异位线对数的最大可能值估计。 -/
def lower : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, w =>
    let t := min w (2 ^ (d + 1) - w)
    2 ^ (2 ^ d - t) * t.choose (t / 2) * (lower d ((w + 1) / 2) * lower d (w / 2))

/-- 给出逐字重数和可达的最小值、最大值。对于 2 ≤ w ≤ n-2，最小值
至多为最大值的 1/2（偶重量）或 3/4（奇重量），w = 2 时恰为一半。 -/
theorem main :
    ∀ d w : ℕ, w ≤ 2 ^ d →
      (∀ y : Word d, multiplicity d w y = if y.card = w then score d y else 0) ∧
      (prefixWord d w).card = w ∧
      multiplicity d w (prefixWord d w) = 2 ^ peakExp d w ∧
      ∃ m : ℕ, (profileValues d w).min = ↑m ∧
        (∃ y : Word d, y.card = w ∧ multiplicity d w y = m) ∧
        0 < lower d w ∧ lower d w ≤ m ∧
        (2 ≤ w → w + 2 ≤ 2 ^ d → 4 * m ≤ (2 + w % 2) * 2 ^ peakExp d w) ∧
        (w = 2 → 4 ≤ 2 ^ d → 2 * m = 2 ^ peakExp d w) ∧
        ∀ y : Word d, y.card = w →
          m ≤ multiplicity d w y ∧ multiplicity d w y ≤ 2 ^ peakExp d w := by
  sorry

end OMA.S_mo_331096_c2
