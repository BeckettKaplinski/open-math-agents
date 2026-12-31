-- corrects: mo-304776
import Mathlib

/-!
# 有向图闭游走的紧凑表示与双向转换

原题 https://mathoverflow.net/questions/304776

分别给两个有限有向图的顶点编号，允许自环。闭游走带起点，顶点与边均可重复。
按起点、下一顶点等依次分块。每块的长度是从该顶点回到终点的延续数。
表按剩余长度逐层生成，每层有 m² 个数，每个数至多累加 m 项。
查询只需在每层扫描至多 m 个块并沿一个分支继续，无需列举游走。
同长度的两图闭游走数相等时，保留编号即可在两图间双向转换。
-/

namespace OMA.S_mo_304776_c2

abbrev Digraph (m : ℕ) := Fin m → Fin m → Bool
abbrev Word (m n : ℕ) := Fin (n + 1) → Fin m

variable {m l : ℕ}

/-- n 条有向边组成的游走，最后一个顶点是 z。 -/
def EndsAt (G : Digraph m) (z : Fin m) (n : ℕ) (p : Word m n) : Prop :=
  p (Fin.last n) = z ∧ ∀ i : Fin n, G (p i.castSucc) (p i.succ) = true

def Closed (G : Digraph m) (n : ℕ) := {p : Word m n // EndsAt G (p 0) n p}

/-- 按顶点顺序排列、大小为 w x 的连续编号块。 -/
def mass (w : Fin m → ℕ) : List (Fin m) → ℕ
  | [] => 0
  | x :: xs => w x + mass w xs

def offset (w : Fin m → ℕ) (x : Fin m) : List (Fin m) → ℕ
  | [] => 0
  | y :: ys => if x = y then 0 else w y + offset w x ys

/-- 给定编号，求所在的块及块内编号。超出范围时显式返回 none。 -/
def locate (w : Fin m → ℕ) : List (Fin m) → ℕ → Option (Fin m × ℕ)
  | [], _ => none
  | y :: ys, r => if r < w y then some (y, r) else locate w ys (r - w y)

abbrev Layer (m : ℕ) := Vector (Vector ℕ m) m
abbrev Table (m n : ℕ) := Vector (Layer m) (n + 1)

def entry (a : Layer m) (x z : Fin m) : ℕ := a[x.val][z.val]

def branch (G : Digraph m) (a : Layer m) (x z y : Fin m) : ℕ :=
  if G x y then entry a y z else 0

def step (G : Digraph m) (a : Layer m) : Layer m :=
  Vector.ofFn fun x => Vector.ofFn fun z => mass (branch G a x z) (List.finRange m)

/-- 第 k 层按起点和终点记录长度 k 的游走数。每一步复用已存好的上一层。 -/
def build (G : Digraph m) : (n : ℕ) → Table m n
  | 0 => Vector.ofFn fun _ => Vector.ofFn fun x => Vector.ofFn fun z => if x = z then 1 else 0
  | n + 1 =>
    let t := build G n
    t.push (step G t[n])

/-- 每个数的二进制位数加一位分隔符。 -/
def tableBits (G : Digraph m) (n : ℕ) : ℕ :=
  ∑ i : Fin (n + 1), ∑ x : Fin m, ∑ z : Fin m, ((entry (build G n)[i.val] x z).size + 1)

def starts (a : Layer m) (x : Fin m) : ℕ := entry a x x

def total (G : Digraph m) (n : ℕ) : ℕ :=
  mass (starts (build G n)[n]) (List.finRange m)

/-- 在已知起点和终点的块内计算编号。 -/
def rankTo (G : Digraph m) (z : Fin m) : (n : ℕ) → Table m n → Word m n → ℕ
  | 0, _, _ => 0
  | n + 1, t, p =>
    offset (branch G t[n] (p 0) z) (Fin.tail p 0) (List.finRange m) +
      rankTo G z n t.pop (Fin.tail p)

/-- 从块内编号逐步恢复后继，零长度时只剩起点。 -/
def readTo (G : Digraph m) (z : Fin m) :
    (n : ℕ) → Table m n → Fin m → ℕ → Option (Word m n)
  | 0, _, x, _ => some (fun _ => x)
  | n + 1, t, x, r =>
    (locate (branch G t[n] x z) (List.finRange m) r).bind fun yr =>
      (readTo G z n t.pop yr.1 yr.2).map fun q => Fin.cons (α := fun _ => Fin m) x q

def encode (G : Digraph m) (n : ℕ) (p : Word m n) : ℕ :=
  let t := build G n
  offset (starts t[n]) (p 0) (List.finRange m) + rankTo G (p 0) n t p

def decode (G : Digraph m) (n r : ℕ) : Option (Word m n) :=
  let t := build G n
  (locate (starts t[n]) (List.finRange m) r).bind fun xr => readTo G xr.1 n t xr.1 xr.2

def convertWalk (G : Digraph m) (H : Digraph l) (n : ℕ) (p : Word m n) :
    Option (Word l n) :=
  decode H n (encode G n p)

/-- 表的总位数与编号位数均有多项式上界，且编解码实现到连续整数区间的双射。 -/
def Compact (G : Digraph m) (n : ℕ) : Prop :=
  tableBits G n ≤ (n + 1) * (m * (m * (m * n + 2))) ∧
  (total G n).size ≤ m * (n + 1) + 1 ∧
  ∃ e : Closed G n ≃ Fin (total G n), ∀ p : Closed G n,
    (e p).val = encode G n p.val ∧ decode G n (e p).val = some p.val

/-- 两图的顶点数可以不同。逐长度给出表示，只要求该长度的闭游走数相等。 -/
theorem main : ∀ (m l : ℕ) (G : Digraph m) (H : Digraph l) (n : ℕ), n ≤ m →
    Compact G n ∧ Compact H n ∧
    (Nat.card (Closed G n) = Nat.card (Closed H n) →
      ∃ e : Closed G n ≃ Closed H n,
        (∀ p, convertWalk G H n p.val = some (e p).val) ∧
        (∀ q, convertWalk H G n q.val = some (e.symm q).val)) := by sorry

end OMA.S_mo_304776_c2
