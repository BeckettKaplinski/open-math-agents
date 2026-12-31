-- corrects: mo-469165
import Mathlib

/-!
MathOverflow 469165. 对每个 n，枚举带符号的矩形约束子族，
用正规方程求出候选矩阵，筛去不可行者，取正项和的最大值。
这个有限公式只涉及整数矩阵和有理数运算。另给出统一的平方根上界。
-/
namespace OMA.S_mo_469165_c2
open Finset Matrix
noncomputable section

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Row (n : ℕ) := Bool × Finset (Fin n) × Finset (Fin n)
variable {n : ℕ}

def rect (f : Cell n → ℝ) (S U : Finset (Fin n)) : ℝ :=
  ∑ p ∈ S ×ˢ U, f p

def admissible (f : Cell n → ℝ) : Prop :=
  rect f univ univ = 0 ∧ ∀ S U, |rect f S U| ≤ 1

def rhs (r : Row n) : ℝ :=
  if r.2.1 = univ ∧ r.2.2 = univ then 0 else 1

def rows (I : Finset (Row n)) : Matrix (Row n) (Cell n) ℝ :=
  Matrix.of fun r p =>
    if r ∈ I ∧ p ∈ r.2.1 ×ˢ r.2.2 then (if r.1 then 1 else -1) else 0

def candidate (I : Finset (Row n)) : Cell n → ℝ :=
  let A := rows I
  ((Aᴴ * A)⁻¹).mulVec (Aᴴ.mulVec rhs)

def positiveSum (f : Cell n → ℝ) : ℝ :=
  ∑ p with 0 < f p, f p

open scoped Classical in
def maximumValue (n : ℕ) : ℝ :=
  univ.sup' (show (univ : Finset (Finset (Row n))).Nonempty from ⟨∅, mem_univ _⟩)
    fun I => if admissible (candidate I) then positiveSum (candidate I) else 0

theorem main : ∀ n : ℕ,
    IsGreatest {x : ℝ | ∃ (f : Cell n → ℝ) (T : Finset (Cell n)),
      admissible f ∧ (∑ p ∈ T, f p) = x} (maximumValue n) ∧
    maximumValue n ≤ 8 * Real.sqrt n := by sorry

end
end OMA.S_mo_469165_c2
