-- corrects: mo-230176
import Mathlib

namespace OMA.S_mo_230176_c2

/-!
A kernel U is defined on A, and D is the domain of the sought real function.
Only sums remaining in D are tested. We require two distinct attained values
to exclude constant solutions. Neither injectivity nor regularity is assumed.

The first test excludes small boxes around forbidden graph points. Each finite
test is a finite disjunction/conjunction of scalar inequalities. The second,
for closed graphs, only needs finite systems of binary kernel equations.
Integer bounds and the separation of two labels are fixed across all tests.
Only finitely many labels matter in a test, as unused labels can be zero.
These are infinitary criteria, not claims of algorithmic decidability.
For differentiable realizations with nonzero initial derivative we also give
a pointwise necessary test on U alone at attained pairs, with e = f(0).
Writing V(p) = ∂₂U(p,e), it reads V(U(p,q)) = ∂₂U(p,q) V(q).
-/

abbrev Triple := ℝ × ℝ × ℝ

def graph (A : Set (ℝ × ℝ)) (U : ℝ → ℝ → ℝ) : Set Triple :=
  {p | (p.1, p.2.1) ∈ A ∧ p.2.2 = U p.1 p.2.1}

def sums (D : Set ℝ) := {p : ℝ × ℝ // p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 + p.2 ∈ D}

def labels (f : ℝ → ℝ) {D : Set ℝ} (s : sums D) : Triple :=
  (f s.val.1, f s.val.2, f (s.val.1 + s.val.2))

def Realizes (D : Set ℝ) (A : Set (ℝ × ℝ)) (U : ℝ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  (∃ a ∈ D, ∃ b ∈ D, f a ≠ f b) ∧
  ∀ x ∈ D, ∀ y ∈ D, x + y ∈ D → (f x, f y) ∈ A ∧ f (x + y) = U (f x) (f y)

def FiniteTest (D : Set ℝ) {ι : Type} (P : ι → (ℝ → ℝ) → Prop) : Prop :=
  ∃ (B : ℝ → ℕ) (a b : ℝ) (δ : ℝ), a ∈ D ∧ b ∈ D ∧ 0 < δ ∧
    ∀ F : Finset ι, ∃ v : ℝ → ℝ, (∀ x, v x ∈ Set.Icc (-(B x : ℝ)) (B x : ℝ)) ∧
      δ ≤ dist (v a) (v b) ∧ ∀ i ∈ F, P i v

def BoxTest (D : Set ℝ) (G : Set Triple) : Prop :=
  ∃ r : sums D × (↥(Gᶜ)) → ℝ, (∀ i, 0 < r i) ∧
    FiniteTest D (fun i v => r i ≤ dist (labels v i.1) i.2.val)

theorem main :
    (∀ (D : Set ℝ) (A : Set (ℝ × ℝ)) (U : ℝ → ℝ → ℝ),
      (∀ x y, (x,y) ∈ A → (y,x) ∈ A ∧ U x y = U y x) →
      ((∃ f, Realizes D A U f) ↔ BoxTest D (graph A U)) ∧
      (IsClosed (graph A U) →
        ((∃ f, Realizes D A U f) ↔
          FiniteTest D (fun s : sums D => fun v => labels v s ∈ graph A U))) ∧
      (∀ f, Realizes D A U f → IsOpen D → 0 ∈ D →
        (∀ t ∈ D, DifferentiableAt ℝ f t) → deriv f 0 ≠ 0 →
        (∀ p q, (p,q) ∈ A → DifferentiableAt ℝ (U p) q) →
        ∀ x ∈ D, ∀ y ∈ D, x + y ∈ D →
          deriv (U (U (f x) (f y))) (f 0) =
            deriv (U (f x)) (f y) * deriv (U (f y)) (f 0))) ∧
    Realizes {x | Real.cos x ≠ 0} {p | 1 - p.1 * p.2 ≠ 0}
      (fun p q => (p + q) / (1 - p * q)) Real.tan ∧
    ¬ (∃ f, Realizes Set.univ Set.univ (fun p q => p * q * (p + q)) f) := by
  sorry

end OMA.S_mo_230176_c2
