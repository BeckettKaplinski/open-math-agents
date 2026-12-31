-- corrects: oeis-a238373
import Mathlib

namespace OMA.S_oeis_a238373_c2

/-!
A238373 的本序列和末条猜想涉及两种洗牌。以下函数都把新位置映到旧位置，
位置从 0 起算。对五张牌，用从 1 起的牌号表示，原洗法得到 3,5,1,4,2，
猜想中的变体得到 1,3,5,4,2。A216066 中 Pfister 的操作得到 1,5,2,4,3。
-/

/-- 原洗法。第 1 张牌带标记。已有 n 张时，标记在 (n-1)/2 处。
第 n+1 张牌若为偶数号就紧接标记插入，若为奇数号就紧靠标记之前插入。 -/
def toppedInward : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, i =>
    let mark := (n - 1) / 2
    let pos := if (n + 1) % 2 = 0 then mark + 1 else mark
    if i < pos then toppedInward n i
    else if i = pos then n else toppedInward n (i - 1)

/-- 猜想中的变体。奇数号牌从左向内排，偶数号牌从右向内排。 -/
def inward (n i : ℕ) : ℕ :=
  if i < (n + 1) / 2 then 2 * i else 2 * n - 1 - 2 * i

/-- Pfister 的洗法，依次取最左、最右、左边第二张、右边第二张，直到取完。 -/
def pfister (n i : ℕ) : ℕ :=
  if i % 2 = 0 then i / 2 else n - 1 - i / 2

/-- 使整副牌复原的所有正次数。 -/
def returnTimes (n : ℕ) (f : ℕ → ℕ) : Set ℕ :=
  {k | 0 < k ∧ ∀ i < n, f^[k] i = i}

/-- 模 m 意义下 a 与 b 同余或与 -b 同余。 -/
def sameClass (m a b : ℕ) : Prop :=
  (a : ZMod m) = (b : ZMod m) ∨ (a : ZMod m) = -(b : ZMod m)

/-- 模 m 倍增并忽略正负号时，x 的最小正周期。 -/
noncomputable def signedPeriod (m x : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ sameClass m (2 ^ k * x) x}

/-- A003558(r)，即使 2 的幂模 2r+1 等于 ±1 的最小正指数。 -/
noncomputable def suborder (r : ℕ) : ℕ :=
  signedPeriod (2 * r + 1) 1

open scoped Classical in
/-- 原洗法中位置 i 对应模 2n+5 的代表元 i+2。
含 1 的倍增循环缩短两步，其他循环的长度不变。 -/
noncomputable def toppedFactor (n i : ℕ) : ℕ :=
  if ∃ t < suborder (n + 2), sameClass (2 * n + 5) (2 ^ t) (i + 2)
  then suborder (n + 2) - 2
  else signedPeriod (2 * n + 5) (i + 2)

/-- A238373 的复原次数由各位置的算术周期取最小公倍数给出。
另证该条目的猜想，奇偶分列的变体与 Pfister 洗法互逆，
二者的最小正复原次数均为 A003558(n-1)。 -/
theorem main :
    (∀ n : ℕ, 3 ≤ n →
      IsLeast (returnTimes n (toppedInward n)) ((Finset.range n).lcm (toppedFactor n))) ∧
    (∀ n : ℕ, 2 ≤ n →
      (∀ i < n, pfister n (inward n i) = i ∧ inward n (pfister n i) = i) ∧
      IsLeast (returnTimes n (inward n)) (suborder (n - 1)) ∧
      IsLeast (returnTimes n (pfister n)) (suborder (n - 1))) := by sorry

end OMA.S_oeis_a238373_c2
