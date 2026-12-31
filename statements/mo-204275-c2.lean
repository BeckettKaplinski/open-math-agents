-- corrects: mo-204275
import Mathlib

/-!
MathOverflow 204275，Real algebraic surface
https://mathoverflow.net/questions/204275/real-algebraic-surface

将光滑实曲面理解为嵌入 ℝ³ 的非空光滑二维子流形。
局部坐标的逆映射可在缩小邻域后光滑延拓到环境开集 W。
问题仅要求正向参数化的三个分量是有理系数多项式的商。
-/

namespace OMA.S_mo_204275_c2

open Set
open scoped ContDiff

abbrev Plane := Fin 2 → ℝ
abbrev Space := Fin 3 → ℝ

noncomputable def value {n : ℕ} (f : MvPolynomial (Fin n) ℚ) (p : Fin n → ℝ) : ℝ :=
  MvPolynomial.eval₂ (algebraMap ℚ ℝ) p f

def locus (f : MvPolynomial (Fin 3) ℚ) : Set Space := {p | value f p = 0}

def rationalPoints (X : Set Space) : Set Space :=
  {p | p ∈ X ∧ ∀ i, ∃ q : ℚ, (q : ℝ) = p i}

/-- g 是从开集 V 到相对开集 X ∩ W 的微分同胚。 -/
def chart (X : Set Space) (W : Set Space) (V : Set Plane) (g : Plane → Space) : Prop :=
  IsOpen W ∧ IsOpen V ∧ ContDiffOn ℝ ∞ g V ∧ MapsTo g V (X ∩ W) ∧
    ∃ h : Space → Plane, ContDiffOn ℝ ∞ h W ∧ MapsTo h (X ∩ W) V ∧
      LeftInvOn h g V ∧ RightInvOn h g (X ∩ W)

def smoothSurface (X : Set Space) : Prop :=
  X.Nonempty ∧ ∀ p ∈ X, ∃ W V g, p ∈ W ∧ chart X W V g

def rationalChart (X : Set Space) : Prop :=
  ∃ W V g, V.Nonempty ∧ chart X W V g ∧
    ∃ P Q : Fin 3 → MvPolynomial (Fin 2) ℚ, ∀ t ∈ V, ∀ i,
      value (Q i) t ≠ 0 ∧ g t i = value (P i) t / value (Q i) t

theorem main : ∀ f : MvPolynomial (Fin 3) ℚ,
    smoothSurface (locus f) →
    locus f ⊆ closure (rationalPoints (locus f)) →
    rationalChart (locus f) := by sorry

end OMA.S_mo_204275_c2
