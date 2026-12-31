-- corrects: mo-111865
import Mathlib

/-!
MathOverflow 111865, https://mathoverflow.net/questions/111865
原题的数值构造问题采用量化与网络流的路线，参见 B. Garel 与 J.-C. Massé,
Calculation of the Prokhorov distance by optimal quantization and maximum flow
(2009), https://doi.org/10.1007/s10182-008-0082-1 。

下面给出到整数容量二分图匹配的归约。输入只需有限个可测单元的质量下界、
总遗漏量界和单元间距离的有理近似。允许丢弃尾部，也允许两测度总质量不同。
原帖显示的单向公式与 Mathlib 的双向距离分别给出误差保证。
-/
namespace OMA.S_mo_111865_c2

open MeasureTheory Metric TopologicalSpace

noncomputable def directed {X : Type} [MetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∀ A : Set X, MeasurableSet A →
    μ.real A ≤ ν.real (thickening r A) + r}

/-- 每个顶点按整数容量拆成的单位顶点。-/
abbrev UnitsAt {n : ℕ} (w : Fin n → ℕ) := (i : Fin n) × Fin (w i)

/-- 增加 k 个与所有左顶点相邻的虚拟右顶点后，能否匹配所有左顶点。-/
def CanMatch {n : ℕ} (u v : Fin n → ℕ) (E : Fin n → Fin n → Bool) (k : ℕ) : Prop :=
  ∃ f : UnitsAt u → UnitsAt v ⊕ Fin k, Function.Injective f ∧
    ∀ x y, f x = Sum.inl y → E x.1 y.1 = true

abbrev Solver := (n : ℕ) → (Fin n → ℕ) → (Fin n → ℕ) → (Fin n → Fin n → Bool) → ℕ

/-- 标准子程序返回左侧总容量减去最大匹配量。-/
def IsSolver (m : Solver) : Prop :=
  ∀ n u v E, IsLeast {k | CanMatch u v E k} (m n u v E)

/- 以下是可执行的匹配子程序。g 记录右顶点的当前配偶，U 记录尚未访问的右顶点。
一次搜索返回更新后的匹配，或在搜索失败时返回仍未访问的顶点。-/
def augment {L R : Type} [DecidableEq R] (rs : List R) (E : L → R → Bool)
    (g : R → Option L) : ℕ → L → Finset R → (R → Option L) ⊕ Finset R
  | 0, _, U => .inr U
  | fuel + 1, x, U =>
    match rs.find? (fun r => decide (r ∈ U) && E x r) with
    | none => .inr U
    | some r =>
      match g r with
      | none => .inl (Function.update g r (some x))
      | some y =>
        match augment rs E g fuel y (U.erase r) with
        | .inl f => .inl (Function.update f r (some x))
        | .inr T => augment rs E g fuel x T

def saturate {L R : Type} [DecidableEq L] [DecidableEq R] [Fintype R]
    (rs : List R) (E : L → R → Bool) : List L → Option (R → Option L)
  | [] => some (fun _ => none)
  | x :: xs =>
    match saturate rs E xs with
    | none => none
    | some g =>
      if ∃ r ∈ Finset.univ, g r = some x then some g else
      match augment rs E g (Fintype.card R) x Finset.univ with
      | .inl f => some f
      | .inr _ => none

def vertices {n : ℕ} (w : Fin n → ℕ) : List (UnitsAt w) :=
  (List.finRange n).flatMap fun i => (List.finRange (w i)).map (Sigma.mk i)

def testMatching {n : ℕ} (u v : Fin n → ℕ) (E : Fin n → Fin n → Bool) (k : ℕ) : Bool :=
  let rs : List (UnitsAt v ⊕ Fin k) :=
    (vertices v).map Sum.inl ++ (List.finRange k).map Sum.inr
  (saturate rs (fun x : UnitsAt u => Sum.elim (fun y => E x.1 y.1) (fun _ => true))
    (vertices u)).isSome

/-- 缺额等于不足以完成匹配的虚拟顶点数 k 的个数。-/
def matching : Solver := fun _ u v E =>
  ((Finset.range (∑ i, u i)).filter fun k => testMatching u v E k = false).card

structure Grid where
  n : ℕ
  step : ℚ
  u : Fin n → ℕ
  v : Fin n → ℕ
  d : Fin n → Fin n → ℚ

def Grid.reverse (g : Grid) : Grid :=
  ⟨g.n, g.step, g.v, g.u, fun i j => g.d j i⟩

def Grid.radii (g : Grid) : Finset ℚ :=
  insert 0 (Finset.univ.image fun p : Fin g.n × Fin g.n => g.d p.1 p.2)

/-- 只在 0 和距离矩阵的各个不同值处调用匹配子程序。-/
def estimate (m : Solver) (g : Grid) : ℚ :=
  g.radii.inf' (Finset.insert_nonempty _ _) fun t =>
    max t (g.step * m g.n g.u g.v (fun i j => decide (g.d i j ≤ t)))

/-- 每个单元的下取整质量和所有舍入、截尾造成的总损失界。-/
def Fits {X : Type} [MeasurableSpace X] (μ : Measure X) {n : ℕ}
    (C : Fin n → Set X) (w : Fin n → ℕ) (h : ℚ) (ε : ℝ) : Prop :=
  (∀ i, (h : ℝ) * w i ≤ μ.real (C i)) ∧
    μ.real Set.univ ≤ (h : ℝ) * (∑ i, w i : ℕ) + ε

def Represents {X : Type} [MetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) (ε : ℝ) (g : Grid) : Prop :=
  0 < g.step ∧ (∀ i j, 0 ≤ g.d i j) ∧
  ∃ C : Fin g.n → Set X, (∀ i, MeasurableSet (C i)) ∧
    Pairwise (fun i j => Disjoint (C i) (C j)) ∧
    Fits μ C g.u g.step ε ∧ Fits ν C g.v g.step ε ∧
    ∀ i j, ∀ x ∈ C i, ∀ y ∈ C j, |dist x y - (g.d i j : ℝ)| ≤ ε

theorem main :
    IsSolver matching ∧
    ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    (SeparableSpace X → ∀ ε : ℝ, 0 < ε → ∃ g : Grid, Represents μ ν ε g) ∧
    ∀ (m : Solver), IsSolver m → ∀ (ε : ℝ), 0 ≤ ε → ∀ g : Grid, Represents μ ν ε g →
      |(estimate m g : ℝ) - directed μ ν| ≤ ε ∧
      |(max (estimate m g) (estimate m g.reverse) : ℚ) - levyProkhorovDist μ ν| ≤ ε := by sorry

end OMA.S_mo_111865_c2
