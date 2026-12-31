-- corrects: arxiv-2008.05784
import Mathlib

/-!
Biefel, Liers, Rolfes 和 Schmidt，arXiv:2008.05784v3，第 5 节 (12) 及第 6 节。
矩阵随盒内参数仿射变化，向量固定。原文提出研究方向，未猜想所有非半正定
实例都有唯一解。本题给出以下具体结果，各项都须证明。

* 对任意名义矩阵（包括奇异矩阵），用面上的驻点检验刻画全部可行策略。
  给定系数后，每行只需排除两个带有限析取的线性系统中的相应违例。
  这给出了存在性与唯一性的判据，且无需假定二次式在盒顶点取得极值。
* 只对名义矩阵要求 P 矩阵的符号条件，就足以保证至多一个策略。
  n ≥ 3 时，若固定 h 后对所有非零单参数扰动与所有 q 都有这一保证，
  则该条件也必要。
* 一般不存在精确的有限 MILP 投影。一个固定实例的策略集不能如此表示。
  另一个非半正定的 P 矩阵实例中，连所有可解右端向量组成的集合
  也不能如此表示。后一结论针对统一以 q 为输入的可行性模型。

这里的 MILP 允许任意实系数、连续辅助变量和无界整数变量。
这些结论不涉及对每个输入先做任意非线性预处理后只返回一个解的算法。
-/

namespace OMA.S_arxiv_2008_05784_c2

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Policy (n k : ℕ) := Vec n × (Fin n → Vec k)

def Box {k : ℕ} (x : Vec k) : Prop := ∀ l, |x l| ≤ 1

noncomputable def z {n k : ℕ} (p : Policy n k) (x : Vec k) (i : Fin n) : ℝ :=
  p.1 i + ∑ l, p.2 i l * x l

noncomputable def entry {n k : ℕ} (M : Mat n) (B : Fin k → Mat n) (x : Vec k)
    (i j : Fin n) : ℝ := M i j + ∑ l, x l * B l i j

noncomputable def w {n k : ℕ} (M : Mat n) (B : Fin k → Mat n) (q : Vec n)
    (p : Policy n k) (x : Vec k) (i : Fin n) : ℝ :=
  q i + ∑ j, entry M B x i j * z p x j

def policies {n k : ℕ} (M : Mat n) (B : Fin k → Mat n) (q : Vec n) (h : ℕ) :
    Set (Policy n k) := {p |
  (∀ i : Fin n, i.val < h → ∀ l, p.2 i l = 0) ∧
  ∀ x : Vec k, Box x → ∀ i, 0 ≤ z p x i ∧ 0 ≤ w M B q p x i ∧
    z p x i * w M B q p x i = 0}

/- g 为残差的梯度，c 是将 2w 写为 c + x·g 时的仿射项。 -/
noncomputable def g {n k : ℕ} (M : Mat n) (B : Fin k → Mat n) (p : Policy n k)
    (i : Fin n) (x : Vec k) (l : Fin k) : ℝ :=
  ∑ j, (B l i j * z p x j + entry M B x i j * p.2 j l)

noncomputable def c {n k : ℕ} (M : Mat n) (B : Fin k → Mat n) (q : Vec n)
    (p : Policy n k) (i : Fin n) (x : Vec k) : ℝ :=
  2 * q i + ∑ j, (M i j * z p x j + entry M B x i j * p.1 j)

/- 固定策略后，每个坐标有三个线性分支。自由坐标上的偏导数须为零。 -/
def badFace {n k : ℕ} (M : Mat n) (B : Fin k → Mat n) (q : Vec n)
    (p : Policy n k) (i : Fin n) (σ : ℝ) : Prop :=
  ∃ x s : Vec k, (∀ l,
    (x l = 1 ∧ s l = g M B p i x l) ∨
    (x l = -1 ∧ s l = -g M B p i x l) ∨
    (|x l| ≤ 1 ∧ g M B p i x l = 0 ∧ s l = 0)) ∧
    σ * (c M B q p i x + ∑ l, s l) < 0

def passes {n k : ℕ} (M : Mat n) (B : Fin k → Mat n) (q : Vec n) (h : ℕ)
    (p : Policy n k) : Prop :=
  (∀ i : Fin n, i.val < h → ∀ l, p.2 i l = 0) ∧
  ∀ i, (∑ l, |p.2 i l|) ≤ p.1 i ∧ ¬ badFace M B q p i 1 ∧
    (p.1 i = 0 ∨ ¬ badFace M B q p i (-1))

def PSign {n : ℕ} (M : Mat n) : Prop :=
  ∀ d : Vec n, (∀ i, d i * (∑ j, M i j * d j) ≤ 0) → d = 0

def NotPSD {n : ℕ} (M : Mat n) : Prop :=
  ∃ d : Vec n, (∑ i, d i * ∑ j, M i j * d j) < 0

def HasMILP {E : Type} [AddCommGroup E] [Module ℝ E] (S : Set E) : Prop :=
  ∃ (a b m : ℕ) (L : Fin m → E →ₗ[ℝ] ℝ) (A : Fin m → Vec a →ₗ[ℝ] ℝ)
    (T : Fin m → Vec b →ₗ[ℝ] ℝ) (u : Vec m), ∀ p, p ∈ S ↔
      ∃ (y : Vec a) (v : Fin b → ℤ), ∀ i,
        L i p + A i y + T i (fun j => (v j : ℝ)) ≤ u i

theorem main :
    (∀ (n k : ℕ) (M : Mat n) (B : Fin k → Mat n) (q : Vec n) (h : ℕ), h ≤ n →
      (∀ p, p ∈ policies M B q h ↔ passes M B q h p) ∧
      (PSign M → (policies M B q h).Subsingleton)) ∧
    (∀ (n : ℕ), 3 ≤ n → ∀ (M : Mat n) (h : ℕ), h ≤ n →
      (PSign M ↔ ∀ B : Fin 1 → Mat n, B 0 ≠ 0 → ∀ q, (policies M B q h).Subsingleton)) ∧
    (∃ (M : Mat 2) (B : Fin 1 → Mat 2) (q : Vec 2),
      NotPSD M ∧ B 0 ≠ 0 ∧ ¬ HasMILP (policies M B q 1)) ∧
    (∃ (M : Mat 3) (B : Fin 1 → Mat 3),
      NotPSD M ∧ PSign M ∧ B 0 ≠ 0 ∧
      ¬ HasMILP {q : Vec 3 | (policies M B q 1).Nonempty}) := by sorry

end OMA.S_arxiv_2008_05784_c2
