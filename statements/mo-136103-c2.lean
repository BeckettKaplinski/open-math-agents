-- corrects: mo-136103
import Mathlib

/-!
MathOverflow 136103
https://mathoverflow.net/questions/136103

用齐次坐标环刻画同一射影空间中两个代数集的射影等价性。
这里采用原题的点集观点，允许代数集包含在超平面内。
在任意域上都只用消失的齐次式生成理想，以保留次数分解。
-/

namespace OMA.S_mo_136103_c2

open MvPolynomial

variable {K ι : Type} [Field K]

/-- 射影点集的全体非零代表元。 -/
def reps (Q : Set (Projectivization K (ι → K))) : Set (ι → K) :=
  {v | ∃ hv : v ≠ 0, Projectivization.mk K v hv ∈ Q}

/-- 射影代数集由一族齐次多项式的公共零点给出。 -/
def IsProjectiveAlgebraic (Q : Set (Projectivization K (ι → K))) : Prop :=
  ∃ S : Set (MvPolynomial ι K), (∀ p ∈ S, ∃ d, p.IsHomogeneous d) ∧
    ∀ v, v ∈ reps Q ↔ v ≠ 0 ∧ ∀ p ∈ S, aeval v p = 0

/-- 齐次消失理想。 -/
noncomputable def formsIdeal (Q : Set (Projectivization K (ι → K))) :
    Ideal (MvPolynomial ι K) :=
  Ideal.span {p | (∃ d, IsHomogeneous p d) ∧ p ∈ vanishingIdeal K (reps Q)}

/-- 给定嵌入的齐次坐标环。 -/
abbrev Coord (Q : Set (Projectivization K (ι → K))) :=
  MvPolynomial ι K ⧸ formsIdeal Q

/-- 坐标环的 d 次齐次分量。 -/
def piece (Q : Set (Projectivization K (ι → K))) (d : ℕ) : Set (Coord Q) :=
  {a | ∃ p : MvPolynomial ι K, p.IsHomogeneous d ∧ Ideal.Quotient.mk (formsIdeal Q) p = a}

theorem main : ∀ (K : Type) [Field K] (n : ℕ)
    (Q R : Set (Projectivization K (Fin (n + 1) → K))),
    IsProjectiveAlgebraic Q → IsProjectiveAlgebraic R →
    ((∃ e : (Fin (n + 1) → K) ≃ₗ[K] (Fin (n + 1) → K),
        Projectivization.map e.toLinearMap e.injective '' Q = R) ↔
      ∃ φ : Coord R ≃ₐ[K] Coord Q, ∀ (d : ℕ) (a : Coord R),
        a ∈ piece R d ↔ φ a ∈ piece Q d) := by sorry

end OMA.S_mo_136103_c2
