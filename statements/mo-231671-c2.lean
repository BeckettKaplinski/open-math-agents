-- corrects: mo-231671
import Mathlib

/-!
# Generating uniquely k-optimal point sets
原题 https://mathoverflow.net/questions/231671

把任意一个顶点固定为起点，其余顶点全排列。无向边多重集同时消除反向与
循环移位的重复，并保留两点巡回的重边。交换数为从原巡回删除的边数。
坐标采用实数对，距离采用欧氏公式。

对每个 k ≥ 2 直接列出 2k+1 个点。每列两个点，一次递归产生一列，
另有左右端点与高处顶点，整数坐标大小为 O(k²)。严格内点用非退化
三角形内的正重心坐标见证。唯一性检验枚举无向巡回，用精确长度比较
作为输入操作，适用于任意非空有限点集，无需预先知道最短巡回。
只换一条无向边无法改变巡回，故唯一性不可能在 k = 1 首次出现。
-/

namespace OMA.S_mo_231671_c2

abbrev Point := ℝ × ℝ
abbrev Tour (V : Type) := Multiset (Sym2 V)

variable {V : Type}

def walk (a : V) : List V → V → Tour V
  | [], b => {s(a,b)}
  | x :: xs, b => s(a,x) ::ₘ walk x xs b

noncomputable def distance (x y : Point) : ℝ :=
  Real.sqrt ((x.1 - y.1)^2 + (x.2 - y.2)^2)

noncomputable def cost (p : V → Point) (t : Tour V) : ℝ :=
  (t.map (Sym2.lift ⟨fun x y => distance (p x) (p y), by
    intro x y
    unfold distance
    dsimp only
    congr 1
    ring⟩)).sum

variable [DecidableEq V]

def tours (a : V) (xs : List V) : Finset (Tour V) :=
  xs.permutations.toFinset.image (fun ys => walk a ys a)

def localOpt (p : V → Point) (a : V) (xs : List V) (k : ℕ) (t : Tour V) : Prop :=
  t ∈ tours a xs ∧ ∀ u ∈ tours a xs, (t - u).card ≤ k → cost p t ≤ cost p u

def verify (a : V) (xs : List V) (k : ℕ) (le : Tour V → Tour V → Bool) : Bool :=
  decide (((tours a xs).filter (fun t =>
    ∀ u ∈ tours a xs, (t - u).card ≤ k → le t u = true)).card = 1)

def hasInteriorCity (p : V → Point) (xs : List V) : Prop :=
  ∃ w ∈ xs, ∃ a ∈ xs, ∃ b ∈ xs, ∃ c ∈ xs,
    ((p b).1 - (p a).1) * ((p c).2 - (p a).2) ≠
      ((p b).2 - (p a).2) * ((p c).1 - (p a).1) ∧
    ∃ r s t : ℝ, 0 < r ∧ 0 < s ∧ 0 < t ∧ r + s + t = 1 ∧
      p w = r • p a + s • p b + t • p c

abbrev City := ℕ × Bool
def apex : City := (0, false)
def leftEnd : City := (0, true)
def rightEnd (k : ℕ) : City := (k, false)

def rows (i : ℕ) : ℕ → Bool → List City
  | 0, _ => []
  | n+1, b => (i+1,b) :: (i+1,!b) :: rows (i+1) n (!b)

def cities (k : ℕ) : List City :=
  leftEnd :: (rows 0 (k-1) true ++ [rightEnd k])

def height (k : ℕ) : ℕ := 100 * k^2 + 10

def grid (k : ℕ) (v : City) : ℤ × ℤ :=
  (10 * (v.1 : ℤ), if v = apex then (height k : ℤ)
    else if v.1 = k then 0 else if v.2 then 1 else -1)

noncomputable def position (k : ℕ) (v : City) : Point :=
  ((grid k v).1, (grid k v).2)

theorem main :
    (∀ k : ℕ, 2 ≤ k →
      let xs := apex :: cities k
      xs.length = 2*k+1 ∧ xs.Nodup ∧ Set.InjOn (position k) {v | v ∈ xs} ∧
      (∀ v ∈ xs, (grid k v).1.natAbs ≤ 10*k ∧ (grid k v).2.natAbs ≤ 100*k^2+10) ∧
      hasInteriorCity (position k) xs ∧
      (∃! t, localOpt (position k) apex (cities k) k t) ∧
      ∀ h < k, ¬ ∃! t, localOpt (position k) apex (cities k) h t) ∧
    (∀ (V : Type) [DecidableEq V] (p : V → Point) (a : V) (xs : List V) (t : Tour V),
      localOpt p a xs 1 t ↔ localOpt p a xs 0 t) ∧
    (∀ (V : Type) [DecidableEq V] (p : V → Point) (a : V) (xs : List V) (k : ℕ)
      (le : Tour V → Tour V → Bool),
      (∀ t ∈ tours a xs, ∀ u ∈ tours a xs, le t u = true ↔ cost p t ≤ cost p u) →
      (verify a xs k le = true ↔ ∃! t, localOpt p a xs k t)) ∧
    (∀ (V : Type) [DecidableEq V] (p : V → Point) (a : V) (xs : List V) (k : ℕ),
      (∃! t, localOpt p a xs k t) →
      ∀ t, localOpt p a xs k t → ∀ u ∈ tours a xs, cost p t ≤ cost p u) := by
  sorry

end OMA.S_mo_231671_c2
