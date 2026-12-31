-- corrects: mo-64349
import Mathlib

/-!
https://mathoverflow.net/questions/64349

We choose Gaussian kernel density estimation to interpret finite weighted samples
on ℝ. The parameter a is the inverse of twice the kernel variance. The identity
is exact for the reconstructed densities. Samples alone do not specify a unique
underlying continuous density.
-/

namespace OMA.S_mo_64349_c2

noncomputable section
open Real MeasureTheory

abbrev Cloud (I : Type) := I → ℝ × ℝ

def probabilityWeights {I : Type} [Fintype I] (P : Cloud I) : Prop :=
  (∀ i, 0 ≤ (P i).2) ∧ ∑ i, (P i).2 = 1

def scale (a : ℝ) : ℝ := √(π / a)

def kernel (a u x : ℝ) : ℝ := exp (-a * (x - u)^2) / scale a

def kde {I : Type} [Fintype I] (a : ℝ) (P : Cloud I) (x : ℝ) : ℝ :=
  ∑ i, (P i).2 * kernel a (P i).1 x

def pdf (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x, f x) = 1

/-- Each pair contributes a Gaussian with parameter a + b. -/
def fuse {I J : Type} (a b : ℝ) (P : Cloud I) (Q : Cloud J) : Cloud (I × J) :=
  fun (i, j) =>
    ((a * (P i).1 + b * (Q j).1) / (a + b),
     (P i).2 * (Q j).2 * (scale (a + b) / (scale a * scale b) *
       exp (-(a * b / (a + b)) * ((P i).1 - (Q j).1)^2)))

def total {I : Type} [Fintype I] (R : Cloud I) : ℝ := ∑ k, (R k).2

def normalize {I : Type} [Fintype I] (R : Cloud I) : Cloud I :=
  fun k => ((R k).1, (R k).2 / total R)

/-- All pairs participate, even for disjoint particle locations. The raw weights
represent the pointwise product, and their sum is its positive integral. -/
theorem main : ∀ (I J : Type) [Fintype I] [Fintype J] (a b : ℝ)
    (P : Cloud I) (Q : Cloud J), 0 < a → 0 < b →
    probabilityWeights P → probabilityWeights Q →
    let R := fuse a b P Q
    pdf (kde a P) ∧ pdf (kde b Q) ∧
    (∀ x, kde (a + b) R x = kde a P x * kde b Q x) ∧
    0 < total R ∧ (∫ x, kde a P x * kde b Q x) = total R ∧
    probabilityWeights (normalize R) ∧ pdf (kde (a + b) (normalize R)) ∧
    ∀ x, kde (a + b) (normalize R) x = kde a P x * kde b Q x / total R := by sorry

end
end OMA.S_mo_64349_c2
