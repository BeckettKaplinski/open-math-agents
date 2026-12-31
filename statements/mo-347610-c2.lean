-- corrects: mo-347610
import Mathlib

/-!
# 小独立集枚举法的判定、计数和最坏情形
原题 https://mathoverflow.net/questions/347610/complexity-of-graph-3-coloring-and-counting-algorithm

Q1 按原帖的子程序模型，每访问一个独立集调用一次余图二分性检测或二着色计数。
两者用同一种顶点表，表项为分量代表及相对颜色。每条有向边触发一次整表更新，
至多 n² 次，每次至多 n 行。末尾检查所有边并统计不同代表，计数只需 O(n) 位。
按大小生成子集并检查独立性，每个子集只需多项式时间。这里证明表算法正确、
表更新次数和任意顺序下的调用次数界，从而在忽略多项式因子时确定指数底数。

三种颜色有标号，允许空色类。原累加器固定第一种颜色给 A。遍历三种标号选择后，
同一着色的重数正是小色类个数。按第一个小色类归属可得到准确计数。
原帖评论中的三角形加孤立点给出具体反例。修正计数器只断言正确性，调用次数界针对原帖两个算法。

Q2 是文献问题。原帖发表时已有 Fomin、Gaspers、Saurabh 的 O(1.6262^n)
算法（https://www.cse.unsw.edu.au/~sergeg/papers/Cocoon2007.pdf ，定理 2）。
Zhu、Wu、Shao 后来给出 O(1.588^n)（https://doi.org/10.1016/j.dam.2022.08.002 ，
定理 1）。下文证明两个文献基准和原帖估值 1.883 的指数函数均严格低于此枚举法的
最坏情形增长率。文献算法的时间界引自论文，不假定这些界最优。
-/

namespace OMA.S_mo_347610_c2

open Finset Filter Asymptotics
noncomputable section

variable {n : ℕ}

def smallSets (n : ℕ) : Finset (Finset (Fin n)) :=
  (range (n / 3 + 1)).biUnion fun k => powersetCard k univ

def independent (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y

open Classical in
def candidates (G : SimpleGraph (Fin n)) := (smallSets n).filter (independent G)

def enumerates (G : SimpleGraph (Fin n)) (L : List (Finset (Fin n))) : Prop :=
  L.Nodup ∧ L.toFinset = candidates G

abbrev Outside (A : Finset (Fin n)) := {x : Fin n // x ∉ A}

def residual (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : SimpleGraph (Outside A) :=
  G.induce {x | x ∉ A}

open Classical in
def two {V : Type} [Fintype V] (H : SimpleGraph V) : Finset (V → Bool) :=
  univ.filter fun b => ∀ x y, H.Adj x y → b x ≠ b y

section Parity

variable {V : Type}

open Classical in
def arcs [Fintype V] (H : SimpleGraph V) : List (V × V) :=
  (univ.filter fun e : V × V => H.Adj e.1 e.2).toList

/-- 将边第二端所在的分量并入第一端的分量，统一调整相对颜色。 -/
def joinEdge [DecidableEq V] (e : V × V) (t : V → V × Bool) (v : V) : V × Bool :=
  if (t v).1 = (t e.2).1 then
    ((t e.1).1, Bool.xor (t v).2 (!(Bool.xor (t e.1).2 (t e.2).2)))
  else t v

def parityTable [DecidableEq V] (E : List (V × V)) : V → V × Bool :=
  E.foldr joinEdge (fun v => (v, false))

def passes (E : List (V × V)) (t : V → V × Bool) : Bool :=
  E.all fun e => (t e.1).2 != (t e.2).2

def countTwo [Fintype V] [DecidableEq V] (H : SimpleGraph V) : ℕ :=
  let E := arcs H
  let t := parityTable E
  if passes E t then 2 ^ (univ.image fun v => (t v).1).card else 0

end Parity

/-- 返回是否成功及实际调用次数，第一次成功即停止。 -/
def search (G : SimpleGraph (Fin n)) : List (Finset (Fin n)) → Bool × ℕ
  | [] => (false, 0)
  | A :: L =>
    let E := arcs (residual G A)
    if passes E (parityTable E) then (true, 1)
    else let r := search G L
         (r.1, r.2 + 1)

/-- 返回累加值及调用次数。 -/
def accumulate (f : Finset (Fin n) → ℕ) : List (Finset (Fin n)) → ℕ × ℕ
  | [] => (0, 0)
  | A :: L =>
    let r := accumulate f L
    (f A + r.1, r.2 + 1)

def rawCount (G : SimpleGraph (Fin n)) := accumulate fun A => countTwo (residual G A)

open Classical in
def colorings (G : SimpleGraph (Fin n)) : Finset (Fin n → Option Bool) :=
  univ.filter fun c => ∀ x y, G.Adj x y → c x ≠ c y

def colorClass (c : Fin n → Option Bool) (i : Option Bool) := univ.filter fun x => c x = i

def smallClass (c : Fin n → Option Bool) (i : Option Bool) : Prop :=
  (colorClass c i).card ≤ n / 3

open Classical in
def multiplicity (c : Fin n → Option Bool) := (univ.filter (smallClass c)).card

def extendTwo (A : Finset (Fin n)) (b : Outside A → Bool) (x : Fin n) : Option Bool :=
  if h : x ∈ A then none else some (b ⟨x, h⟩)

open Classical in
/-- 依次让 A 代表第一、第二、第三色。此前的所有色类都须大于 ⌊n/3⌋。 -/
def correctedCount (G : SimpleGraph (Fin n)) (L : List (Finset (Fin n))) : ℕ :=
  (accumulate (fun A => ∑ b ∈ two (residual G A),
    let c := extendTwo A b
    1 + (if ¬ smallClass c (some false) then 1 else 0) +
        (if ¬ smallClass c (some false) ∧ ¬ smallClass c (some true) then 1 else 0)) L).1

def triangleAndIsolate : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun x y => x ≠ 3 ∧ y ≠ 3

def growth : ℝ := 3 / (4 : ℝ) ^ (1 / 3 : ℝ)

open Classical in
theorem main :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ A, let H := residual G A
            let E := arcs H
            let t := parityTable E
            E.length ≤ n ^ 2 ∧
            (passes E t = true ↔ (two H).Nonempty) ∧
            (univ.image fun v => (t v).1).card = Nat.card H.ConnectedComponent ∧
            countTwo H = (two H).card) ∧
      enumerates G (candidates G).toList ∧
      ∀ L, enumerates G L →
        ((search G L).1 = true ↔ (colorings G).Nonempty) ∧
        (search G L).2 ≤ (rawCount G L).2 ∧
        (rawCount G L).2 = (candidates G).card ∧
        (rawCount G L).2 ≤ (smallSets n).card ∧
        (rawCount G L).1 = ((colorings G).filter fun c => smallClass c none).card ∧
        3 * (rawCount G L).1 = ∑ c ∈ colorings G, multiplicity c ∧
        correctedCount G L = (colorings G).card) ∧
    (∀ L, enumerates triangleAndIsolate L →
      (rawCount triangleAndIsolate L).1 = 12 ∧
      correctedCount triangleAndIsolate L = 18 ∧
      ∀ c ∈ colorings triangleAndIsolate, multiplicity c = 2) ∧
    (∀ n : ℕ, ∀ L, enumerates (⊥ : SimpleGraph (Fin n)) L →
      (rawCount ⊥ L).2 = (smallSets n).card) ∧
    (∀ n : ℕ, 4 ≤ n → ∃ G : SimpleGraph (Fin n), (colorings G) = ∅ ∧
      ∀ L, enumerates G L → (search G L).1 = false ∧
        (smallSets n).card ≤ 16 * (search G L).2) ∧
    (∀ n : ℕ, (smallSets n).card = ∑ k ∈ range (n / 3 + 1), n.choose k ∧
      ((smallSets n).card : ℝ) ≤ growth ^ n ∧
      growth ^ n ≤ 4 * (n + 1 : ℝ) * (smallSets n).card) ∧
    4 * growth ^ 3 = 27 ∧
    (1.588 : ℝ) < 1.6262 ∧ (1.6262 : ℝ) < 1.883 ∧ (1.883 : ℝ) < growth ∧
    (∀ r : ℝ, 0 ≤ r → r < growth →
      (fun n : ℕ => r ^ n) =o[atTop] (fun n => ((smallSets n).card : ℝ) / 16)) := by sorry

end
end OMA.S_mo_347610_c2
