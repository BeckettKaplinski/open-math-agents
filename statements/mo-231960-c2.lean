-- corrects: mo-231960
import Mathlib

/-!
# 带严格距离上限的全点对最短路
https://mathoverflow.net/questions/231960

采用 Manfred Weis 所述的逐源截断 Dijkstra，在邻接矩阵上用线性扫描选最小值。
每个源只运行一次。每行只列出距离严格小于 T 的终点，缺项表示无符合条件的路径。
计入有序点对，正阈值时包括对角线。若共输出 K 个点对，工作量为 O(n² + nK)，
最坏为 O(n³)。允许零权边，此时即使阈值很小，K 也可能达到 n²。

采用单位代价模型，矩阵查询、权值加法和比较、顶点操作及共享链表的构造均为常数
时间。计数单位为一次扫描中的一个表项或结束标记，每次只做常数次上述操作。
两次扫描分别计数。路径以逆序共享前缀，松弛时只需一次 cons。
-/
namespace OMA.S_mo_231960_c2

variable {n : ℕ} {W : Type}

abbrev MatrixOf (n : ℕ) (W : Type) := Fin n → Fin n → Option W

/-- 从 s 到 v 的走法，v :: via 按终点到起点排列。比较对象允许重复顶点。 -/
inductive Walk [Zero W] [Add W] (e : MatrixOf n W) (s : Fin n) :
    Fin n → List (Fin n) → W → Prop
  | start : Walk e s s [] 0
  | step {x y p d w} : Walk e s x p d → e x y = some w → Walk e s y (x :: p) (d + w)

structure Label (n : ℕ) (W : Type) where
  v : Fin n
  via : List (Fin n)
  d : W

variable [AddCommMonoid W] [LinearOrder W]

/-- T 兼作尚未找到阈值内路径的标记。 -/
def initial (T : W) (s : Fin n) : List (Label n W) :=
  List.ofFn fun v : Fin n => ⟨v, [], if v = s then 0 else T⟩

/-- 在剩余表项中找出距离小于 T 的最小者。 -/
def pick (T : W) : List (Label n W) → Option (Label n W) × ℕ
  | [] => (none, 1)
  | b :: l =>
    let r := pick T l
    let bound := match r.1 with
      | none => T
      | some a => a.d
    (if b.d < bound then some b else r.1, r.2 + 1)

def relax (e : MatrixOf n W) (a b : Label n W) : Label n W :=
  match e a.v b.v with
  | none => b
  | some w => if a.d + w < b.d then ⟨b.v, a.v :: a.via, a.d + w⟩ else b

/-- 一趟扫描删去已确定的顶点，并更新其它顶点的标签。 -/
def advance (e : MatrixOf n W) (a : Label n W) :
    List (Label n W) → List (Label n W) × ℕ
  | [] => ([], 1)
  | b :: l =>
    let r := advance e a l
    (if b.v = a.v then r.1 else relax e a b :: r.1, r.2 + 1)

/-- 最多确定 n 个顶点。没有阈值内的候选时立即结束。 -/
def loop (e : MatrixOf n W) (T : W) : ℕ → List (Label n W) → List (Label n W) × ℕ
  | 0, _ => ([], 1)
  | k + 1, l =>
    let r := pick T l
    match r.1 with
    | none => ([], r.2)
    | some a =>
      let u := advance e a l
      let z := loop e T k u.1
      (a :: z.1, r.2 + u.2 + z.2)

/-- 每个起点的初始化计 n+1 步，另外对生成起点表和遍历起点表各计一步。 -/
def batch (e : MatrixOf n W) (T : W) :
    List (Fin n) → List (Fin n × List (Label n W)) × ℕ
  | [] => ([], 2)
  | s :: ss =>
    let row := loop e T n (initial T s)
    let rest := batch e T ss
    ((s, row.1) :: rest.1, (n + 1) + row.2 + 2 + rest.2)

def allPairs (e : MatrixOf n W) (T : W) := batch e T (List.finRange n)

def pairCount (rows : List (Fin n × List (Label n W))) : ℕ :=
  (rows.map fun r => r.2.length).sum

variable [IsOrderedAddMonoid W]

/-- 输出逐源恰好覆盖阈值内的点对，每对给出一条简单最短路及其距离。
总扫描步数同时受顶点数与实际输出点对数控制。 -/
theorem main : ∀ (e : MatrixOf n W) (T : W),
    (∀ x y, e x y = e y x) → (∀ x y w, e x y = some w → 0 ≤ w) →
    let ans := allPairs e T
    (ans.1.map Prod.fst = List.finRange n) ∧
    (∀ s row, (s, row) ∈ ans.1 →
      (row.map Label.v).Nodup ∧
      (∀ t, t ∈ row.map Label.v ↔ ∃ p d, Walk e s t p d ∧ d < T) ∧
      ∀ a ∈ row, Walk e s a.v a.via a.d ∧ (a.v :: a.via).Nodup ∧ a.d < T ∧
        ∀ p d, Walk e s a.v p d → a.d ≤ d) ∧
    pairCount ans.1 ≤ n ^ 2 ∧
    ans.2 ≤ 2 * (n + 1) * (n + pairCount ans.1 + 1) := by sorry

end OMA.S_mo_231960_c2
