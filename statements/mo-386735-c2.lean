-- corrects: mo-386735
import Mathlib

namespace OMA.S_mo_386735_c2

/-!
MathOverflow 386735. McKay 的 sr401224.g6 列出参数 (40,12,2,4) 的 28 个代表元。
这里固定一种可复现的命名约定，采用个体化与划分细化，再按 graph6 的上三角顺序编码。
名称是依次拼接各列得到的 780 个数据位。按每六位高位在前加 63，前置字节 103
即可与图表使用相同的文件格式。此约定不要求输入采用表中的顶点顺序。

便于与原表互查，按规范编码升序排列时，sr401224.g6 的行号从 1 起依次为
20, 22, 24, 21, 6, 16, 11, 10, 14, 19, 8, 7, 4, 2, 1, 23, 5, 3, 26, 9, 25, 18, 12, 15, 17, 13, 27, 28。
此行序是独立计算的示例，不作为定理的前提。定理直接针对任意输入图。
https://users.cecs.anu.edu.au/~bdm/data/sr401224.g6
https://users.cecs.anu.edu.au/~bdm/data/formats.txt

p 以逆序保存已经选定的顶点。每步按与这些顶点的邻接模式划分剩余顶点，
仅在最小的非空类中分支，同样大时优先选择最早出现邻接的模式。
在由强正则参数保证模式互异的尾段，跳过计数。对于有孪生顶点的情形，
若整类中任意两点可以互换，也只取一个。算法不需要预先假定图表完备。

对于表中参数，前三步恰好枚举有序三角形，共 40 × 12 × 2 = 960 种。
从第 24 步起各列模式互异，余下的 17 步无需分支。
-/

abbrev V := Fin 40
abbrev Graph := SimpleGraph V
abbrev Code := List (List Bool)

def unused (p : List V) : Finset V := Finset.univ \ p.toFinset

def cutoff (k l m : ℕ) : ℕ := min (2 * (k - l) - 1) (2 * (k - m) + 1)

variable (G : Graph) [DecidableRel G.Adj]

def column (p : List V) (v : V) : List Bool :=
  p.reverse.map fun w => decide (G.Adj v w)

def priority (d : ℕ) (p : List V) : V → ℕ ×ₗ List Bool :=
  let s := unused p
  let size : List Bool → ℕ :=
    if s.card ≤ d then fun _ => 1
    else
      let patterns := s.val.map (column G p)
      fun c => patterns.count c
  fun v =>
    let c := column G p v
    toLex (size c, c.map Bool.not)

def target (d : ℕ) (p : List V) : Finset V :=
  let s := unused p
  if h : s.Nonempty then
    let rank := priority G d p
    let b := (s.image rank).min' (h.image _)
    s.filter fun v => rank v = b
  else ∅

def choices (d : ℕ) (p : List V) : Finset V :=
  let t := target G d p
  if (unused p).card ≤ d ∨
      (∀ x ∈ t, ∀ y ∈ t, x ≠ y → ∀ a b : V,
        G.Adj (Equiv.swap x y a) (Equiv.swap x y b) ↔ G.Adj a b) then
    t.filter fun v => ∀ w ∈ t, v ≤ w
  else t

def search (d : ℕ) : ℕ → List V → Code
  | 0, _ => []
  | n + 1, p =>
    let t := choices G d p
    if h : t.Nonempty then
      (t.image (fun v => column G p v :: search d n (v :: p))).min' (h.image _)
    else []

def name (k l m : ℕ) : List Bool := (search G (cutoff k l m) 40 []).flatten

theorem main :
    (∀ (G : Graph) [DecidableRel G.Adj] (k l m : ℕ), (name G k l m).length = 780) ∧
    (∀ (G H : Graph) [DecidableRel G.Adj] [DecidableRel H.Adj]
        (k l m k' l' m' : ℕ),
      0 < k → k < 39 → G.IsSRGWith 40 k l m →
      0 < k' → k' < 39 → H.IsSRGWith 40 k' l' m' →
      (name G k l m = name H k' l' m' ↔ Nonempty (G ≃g H))) ∧
    (∀ (G : Graph) [DecidableRel G.Adj], G.IsSRGWith 40 12 2 4 →
      choices G 17 [] = Finset.univ ∧
      (∀ a : V, choices G 17 [a] = G.neighborFinset a) ∧
      (∀ a b : V, G.Adj a b →
        choices G 17 [b, a] = G.neighborFinset a ∩ G.neighborFinset b) ∧
      (∀ p : List V, (unused p).card ≤ 17 →
        Set.InjOn (column G p) ↑(unused p) ∧ (choices G 17 p).card ≤ 1)) := by sorry

end OMA.S_mo_386735_c2
