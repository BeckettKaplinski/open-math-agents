-- corrects: mo-168714
import Mathlib

/-!
# Certified global search for diagonal scalings
https://mathoverflow.net/questions/168714

Use the permitted squared Frobenius loss. A pair represents the diagonals of
D₁ and D₂. At step k scan (k+2)^(2d) pairs on a rectangular grid, d = n+1.
This is exponential in dimension but uses just arithmetic and comparisons
on the entries (exact rational operations suffice for rational input).
The explicit additive error determines a stopping rule. The grid values also
characterize exact solutions, and some subsequence of the actual pairs
converges to one. No uniqueness or convergence of the entire sequence is assumed.
-/

open Filter Topology
namespace OMA.S_mo_168714_c2
noncomputable section

abbrev Scales (n : ℕ) := (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)
abbrev Grid (n k : ℕ) := (Fin (n+1) → Fin (k+2)) × (Fin (n+1) → Fin (k+2))

variable {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)

def loss (p : Scales n) : ℝ :=
  ∑ i, ∑ j, (p.1 i * A i j * p.2 j - 1)^2

def radius : ℝ :=
  ((n : ℝ) + 2) / (Finset.univ.inf' Finset.univ_nonempty
    (fun ij : Fin (n+1) × Fin (n+1) => A ij.1 ij.2))

def point (k : ℕ) (g : Grid n k) : Scales n :=
  (fun i => radius A * ((g.1 i).val / ((k : ℝ) + 1)),
   fun j => (g.2 j).val / ((k : ℝ) + 1))

def scan {α : Type} (f : α → ℝ) (a : α) : List α → α
  | [] => a
  | b :: bs => let c := scan f a bs
               if f b ≤ f c then b else c

def solve (k : ℕ) : Scales n :=
  point A k (scan (fun g => loss A (point A k g)) (0, 0) Finset.univ.toList)

def errorConstant : ℝ := ∑ i, ∑ j, 4 * radius A * A i j

theorem main : ∀ (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ),
    (∀ i j, 0 < A i j) →
    (∀ k (p : Scales n), loss A (solve A k) ≤ loss A p + errorConstant A / (k + 1 : ℝ)) ∧
    (∀ p : Scales n, (∀ q, loss A p ≤ loss A q) ↔
      ∀ k, loss A p ≤ loss A (solve A k)) ∧
    (∃ p : Scales n, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (solve A ∘ φ) atTop (𝓝 p) ∧ ∀ q, loss A p ≤ loss A q) := by sorry

end
end OMA.S_mo_168714_c2
