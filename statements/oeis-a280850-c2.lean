-- corrects: oeis-a280850
import Mathlib

namespace OMA.S_oeis_a280850_c2

/-!
A280850 与 A296508 的逐行猜想。列从 1 开始，true 表示奇数列。
A196020 的第 k 列从三角数开始每隔 k 行出现一个奇数 2t+1。
在该列范围内，奇列出现的条件为 k ∣ n，偶列为 k/2 ∣ n 且 k ∤ n。
none 表示零项，some t 保留从 0 起算的出现次数。
-/

abbrev Column := Bool × Option ℕ

def column (n k : ℕ) : Column :=
  let t := (n - k * (k + 1) / 2) / k
  if k % 2 = 1 then (true, if k ∣ n then some t else none)
  else (false, if k / 2 ∣ n ∧ ¬ k ∣ n then some t else none)

def columns (n m : ℕ) : List Column :=
  (List.range m).map fun i => column n (i+1)

def peaks (n : ℕ) := (Nat.sqrt (8*n+1) - 1) / 2

/-- 第一分量按栈中顺序返回待定项的最终值，第二分量按原列序返回带奇偶标记的行。 -/
def pairRow : List Column → List ℕ → List ℕ × List (Bool × ℕ)
  | [], s => (s, [])
  | (b, none) :: cs, s =>
    let q := pairRow cs s
    (q.1, (b, 0) :: q.2)
  | (true, some t) :: cs, s =>
    let q := pairRow cs ((2*t+1) :: s)
    (q.1.tail, (true, q.1.headD 0) :: q.2)
  | (false, some t) :: cs, [] =>
    let q := pairRow cs []
    (q.1, (false, 2*t+1) :: q.2)
  | (false, some t) :: cs, x :: s =>
    let q := pairRow cs s
    let z := (x - (2*t+1)) / 2
    (z :: q.1, (false, z) :: q.2)

def rearrange (xs : List (Bool × ℕ)) : List ℕ :=
  ((xs.filter Prod.fst).map Prod.snd) ++
    ((xs.filter fun e => !e.1).map Prod.snd).reverse

/-!
A296508 采用 A237593 的半路径坐标和 A249223、A262045 的宽度表示。
左半路径第 k 段起点到中心的步数为 ⌊(n-k(k+1)/2)/k⌋+1。
段宽是非零列的交错前缀和，右半段长和宽度均镜像排列。
每层的子块是宽度至少为该层号的一段极大连续区间。
左半奇数段和右半镜像偶数段分别从左右两端向中心枚举峰。
只有宽度增加时才有新子块，已开始的层不重复计入。
-/

def change : Column → ℤ
  | (_, none) => 0
  | (true, some _) => 1
  | (false, some _) => -1

def radius (c : Column) : ℕ := c.2.getD 0 + 1

/-- 沿半路径寻找首次宽度不足的段，返回其起点到中心的步数。 -/
def boundary (level : ℤ) : ℤ → List Column → Option ℕ
  | _, [] => none
  | w, c :: cs =>
    let v := w + change c
    if v < level then some (radius c) else boundary level v cs

/-- w 为当前宽度。start 记录每层最近一次进入时的坐标。
跨中心的子块按镜像长度计数，中心格只算一次。 -/
def charges : List Column → ℤ → (ℤ → ℕ) → List ℕ
  | [], _, _ => []
  | c :: cs, w, start =>
    let v := w + change c
    let r := radius c
    let next := if w < v then Function.update start v r else start
    let rest := charges cs v next
    if c.1 then
      let size := match boundary v v cs with
        | some d => r - d
        | none => 2*r - 1
      (if w < v then size else 0) :: rest
    else rest ++ [if v < w then start w - r else 0]

def a280850 (n : ℕ) := (pairRow (columns n (peaks n)) []).2

def a296508 (n : ℕ) := charges (columns n (peaks n)) 0 (fun _ => 0)

theorem main :
    (∀ n : ℕ, 1 ≤ n → rearrange (a280850 n) = a296508 n) ∧
    a296508 75 = [38, 21, 3, 0, 0, 0, 21, 0, 3, 0, 38] := by sorry

end OMA.S_oeis_a280850_c2
