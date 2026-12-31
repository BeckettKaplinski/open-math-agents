-- corrects: mo-109706
import Mathlib

namespace OMA.S_mo_109706_c2
open scoped NNReal

/-! MathOverflow 109706. 用 Horner 法在负角单位根上计算未归一化 DFT。
padded n 对前缀补零至 n 项。固定首块消除循环对称性。
搜索只需一个布尔比较接口，数学实例使用精确实数比较。 -/

noncomputable def phase (n k : ℕ) : ℂ :=
  Complex.exp (((- (k : ℝ) * (2 * Real.pi) / n : ℝ) : ℂ) * Complex.I)

noncomputable def evalAt (w : ℂ) : List ℂ → ℂ
  | [] => 0
  | a :: t => a + w * evalAt w t

noncomputable def padded (n : ℕ) (x : List ℂ) : ℝ≥0 :=
  (Finset.range n).sup fun k => ‖evalAt (phase n k) x‖₊

noncomputable def peak (x : List ℂ) := padded x.length x

def uniform (b : List ℂ) : Prop :=
  b ≠ [] ∧ ∃ r : ℝ, ∀ z ∈ b, ‖z‖ = r

noncomputable def mass (b : List ℂ) : ℝ≥0 :=
  b.length * ‖b.headD 0‖₊

variable {α : Type}

def picks : List α → List (α × List α)
  | [] => []
  | a :: t => (a,t) :: (picks t).map (fun q => (q.1, a :: q.2))

def search (cut : List α → List α → List α → Bool) :
    ℕ → List α → List α → List α → List α
  | 0, p, r, best => if cut p r best then best else p
  | d+1, p, r, best =>
    if cut p r best then best else
      (picks r).foldl (fun b q => search cut d (p ++ [q.1]) q.2 b) best

def solve (cut : List α → List α → List α → Bool) : List α → List α
  | [] => []
  | a :: t => search cut t.length [a] t (a :: t)

noncomputable def prune (f : α → List ℂ) (p r best : List α) : Bool :=
  decide (peak (best.flatMap f) + (r.map (mass ∘ f)).sum ≤
    padded (best.flatMap f).length (p.flatMap f))

theorem main :
    (∀ x : List ℂ, x ≠ [] →
      let z := solve (prune (fun a => [a])) x
      z.Perm x ∧ z.head? = x.head? ∧ ∀ y : List ℂ, y.Perm x → peak z ≤ peak y) ∧
    (∀ B : List (List ℂ), B ≠ [] → (∀ b ∈ B, uniform b) →
      let Z := solve (prune id) B
      Z.Perm B ∧ Z.head? = B.head? ∧
        ∀ C : List (List ℂ), C.Perm B → peak Z.flatten ≤ peak C.flatten) ∧
    (∀ P R T : List (List ℂ), (∀ b ∈ R, uniform b) → T.Perm R →
      padded (P ++ R).flatten.length P.flatten ≤
        peak (P ++ T).flatten + (R.map mass).sum) := by sorry

end OMA.S_mo_109706_c2
