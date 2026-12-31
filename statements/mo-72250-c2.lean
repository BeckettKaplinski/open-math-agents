-- corrects: mo-72250
import Mathlib

namespace OMA.S_mo_72250_c2

/-!
原题 https://mathoverflow.net/questions/72250

在精确实数模型中返回因子化的紧 SVD。保留全部右奇异向量，零奇异值
对应的左列补零，删掉这些列和对应的右列即得通常的紧 SVD。列按配对
存放，无需排序。首尾换行使右 Gram 矩阵经历两次减项和两次加项。

唯一的求根原语是求一元 secular 方程的互异实根，每个有效极点取一个
根，允许任意排列。每次函数求值只需一个长度为 n 的内积。下文同时
证明逐根二分的误差界和任意合法求根结果的正确性，不调用通用 SVD 或特征分解。

按向量和矩阵逐列存储并复用中间结果。每次更新投影所需的矩阵向量乘法
按因子个数计数。每个新列只需一次至多 n 项的极点扫描、一次向量构造
和归一化，四轮共生成 4n 列。除标量求根外为二次工作量。右因子保留为
乘积，左因子共享换行后的输入和右因子。expand 和 leftFactor 给出数学
语义，更新时不展开稠密矩阵乘积。此界不涉及浮点误差或求根迭代次数。
-/

noncomputable section

open Matrix
open scoped Matrix

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

variable {m n : ℕ}

def IsSVD (A U : Mat m n) (σ : Vec n) (V : Mat n n) : Prop :=
  Vᵀ * V = 1 ∧ (∀ i, 0 ≤ σ i) ∧
  Uᵀ * U = diagonal (fun i => if σ i = 0 then (0 : ℝ) else 1) ∧
  A = U * diagonal σ * Vᵀ

def replaceEnds (A : Mat (m+2) n) (a c : Vec n) : Mat (m+2) n :=
  Matrix.of fun i j => if i = 0 then a j else if i = Fin.last (m+1) then c j else A i j

def coeff (b : Bool) : ℝ := if b then 1 else -1

/-- 每个有效极点只保留首个非零坐标。 -/
def heads (d z : Vec n) : Finset (Fin n) :=
  Finset.univ.filter fun i => z i ≠ 0 ∧ ∀ k, k < i → d k = d i → z k = 0

def fraction (d z : Vec n) (t : ℝ) : Vec n := fun k => z k / (t - d k)

def Secular (d z : Vec n) (b : Bool) (t : ℝ) : Prop :=
  (∀ k, z k ≠ 0 → t ≠ d k) ∧ z ⬝ᵥ fraction d z t = coeff b

def Roots (d z : Vec n) (b : Bool) :=
  {r : ↥(heads d z) → ℝ // Function.Injective r ∧ ∀ i, Secular d z b (r i)}

def Solver (n : ℕ) := ∀ (d z : Vec n) (b : Bool), Roots d z b

/-- 同一极点内用前缀向量构造剩余的正交方向。 -/
def prior (d z : Vec n) (i : Fin n) : Vec n :=
  fun k => if k < i ∧ d k = d i then z k else 0

def fixedCol (d z : Vec n) (i : Fin n) : Vec n :=
  if z i = 0 then Pi.single i 1
  else let p := prior d z i
       Pi.single i (p ⬝ᵥ z) - z i • p

variable {d z : Vec n} {b : Bool}

def values (r : Roots d z b) : Vec n :=
  fun i => if h : i ∈ heads d z then r.val ⟨i,h⟩ else d i

def rawCol (r : Roots d z b) (i : Fin n) : Vec n :=
  if h : i ∈ heads d z then fraction d z (r.val ⟨i,h⟩) else fixedCol d z i

def unitCol (x : Vec n) : Vec n := (Real.sqrt (x ⬝ᵥ x))⁻¹ • x

def rotation (r : Roots d z b) : Mat n n :=
  Matrix.of fun k i => unitCol (rawCol r i) k

/-- 最新的正交因子排在表头。 -/
def expand : List (Mat n n) → Mat n n
  | [] => 1
  | Q :: qs => expand qs * Q

def project : List (Mat n n) → Vec n → Vec n
  | [], x => x
  | Q :: qs, x => Qᵀ *ᵥ project qs x

structure Frame (n : ℕ) where
  diag : Vec n
  factors : List (Mat n n)
  matvecs : ℕ
  rootCount : ℕ

def step (solve : Solver n) (F : Frame n) (b : Bool) (x : Vec n) : Frame n :=
  let y := project F.factors x
  let r := solve F.diag y b
  ⟨values r, rotation r :: F.factors, F.matvecs + F.factors.length,
    F.rootCount + (heads F.diag y).card⟩

def update (solve : Solver n) (A : Mat (m+2) n) (σ : Vec n) (V : Mat n n)
    (a c : Vec n) : Frame n :=
  let F₀ : Frame n := ⟨fun i => σ i ^ 2, [V], 0, 0⟩
  let F₁ := step solve F₀ false (A 0)
  let F₂ := step solve F₁ false (A (Fin.last (m+1)))
  let F₃ := step solve F₂ true a
  step solve F₃ true c

def singular (F : Frame n) : Vec n := fun i => Real.sqrt (F.diag i)

def leftFactor (M : Mat m n) (F : Frame n) : Mat m n :=
  M * expand F.factors * diagonal (fun i => (singular F i)⁻¹)

/-- 把减项的对角元与根一起取负，即可统一在有效极点的右侧求根。
在下一个有效极点之前，左端函数值严格递减。越过该极点就向左缩区间。 -/
def lower (D z : Vec n) (p : ℝ) : ℕ → ℝ
  | 0 => p
  | k+1 =>
    let lo := lower D z p k
    let mid := lo + (z ⬝ᵥ z) / (2 : ℝ)^(k+1)
    if (∀ j, z j ≠ 0 → p < D j → mid < D j) ∧ 1 < z ⬝ᵥ fraction D z mid
    then mid else lo

/-- 按极点编号的二分算法，在每个精确的单步子问题上给出误差上界。 -/
def ByBisection (solve : Solver n) : Prop :=
  ∀ (d z : Vec n) (b : Bool) (i : ↥(heads d z)) (k : ℕ),
    let D := fun j => coeff b * d j
    let e := coeff b * (solve d z b).val i - lower D z (D i.val) k
    0 ≤ e ∧ e ≤ (z ⬝ᵥ z) / (2 : ℝ)^k

theorem main : ∀ n : ℕ, (∃ solve : Solver n, ByBisection solve) ∧
    ∀ (solve : Solver n) (m : ℕ) (A U : Mat (m+2) n) (σ : Vec n) (V : Mat n n)
      (a c : Vec n), IsSVD A U σ V →
      let F := update solve A σ V a c
      let M := replaceEnds A a c
      IsSVD M (leftFactor M F) (singular F) (expand F.factors) ∧
        F.factors.length = 5 ∧ F.matvecs = 10 ∧ F.rootCount ≤ 4 * n := by sorry

end

end OMA.S_mo_72250_c2
