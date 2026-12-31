-- corrects: mo-207157
import Mathlib

/-!
MathOverflow 207157. A finite piecewise linear formula in the query point.
A row (a,c) means ∑ v, a v * w v + c ≤ 0 in the remaining weights w.
Fourier–Motzkin elimination only tests coefficients determined by the vertices.
The constants start affine in x and are combined by nonnegative linear combinations.
Taking a maximum with zero makes duplicate rows immaterial.
-/

namespace OMA.S_mo_207157_c2

noncomputable section

abbrev E (n : ℕ) := Fin n → ℝ
abbrev Row (n : ℕ) := (E n → ℝ) × ℝ

variable {n : ℕ}

open Classical in
def initial (s : Finset (E n)) (x : E n) : Finset (Row n) :=
  let eqs : Finset (Row n) :=
    insert ((fun _ => 1), -1)
      (Finset.univ.image fun j : Fin n => ((fun v : E n => v j), -x j))
  (s.image fun u => ((fun v => if v = u then (-1 : ℝ) else 0), (0 : ℝ))) ∪
    (eqs ∪ eqs.image Neg.neg)

open Classical in
def eliminate (u : E n) (R : Finset (Row n)) : Finset (Row n) :=
  (R.filter fun r => r.1 u = 0) ∪
    (((R.filter fun r => r.1 u < 0) ×ˢ (R.filter fun r => 0 < r.1 u)).image
      fun p => p.2.1 u • p.1 + (-p.1.1 u) • p.2)

open Classical in
def fromVertices (s : Finset (E n)) (x : E n) : ℝ :=
  let rows := s.toList.foldl (fun R u => eliminate u R) (initial s x)
  1 + (insert 0 (rows.image Prod.snd)).max' (Finset.insert_nonempty _ _)

def fromHalfspaces {m : ℕ} (a : Fin m → E n →ₗ[ℝ] ℝ) (b : Fin m → ℝ) (x : E n) : ℝ :=
  1 + ∑ i : Fin m, max 0 (a i x - b i)

theorem main :
    (∀ (n : ℕ) (s : Finset (E n)), s.Nonempty →
      ∀ x : E n, fromVertices s x ≤ 1 ↔ x ∈ convexHull ℝ (s : Set (E n))) ∧
    (∀ (n m : ℕ) (a : Fin m → E n →ₗ[ℝ] ℝ) (b : Fin m → ℝ),
      ∀ x : E n, fromHalfspaces a b x ≤ 1 ↔ ∀ i, a i x ≤ b i) := by sorry

end
end OMA.S_mo_207157_c2
