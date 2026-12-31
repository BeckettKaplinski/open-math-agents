-- corrects: mo-181135
import Mathlib

/-!
General dense three-term Sylvester solve in exact complex arithmetic.
Source https://mathoverflow.net/questions/181135

A register holds a matrix-valued function of the input. A derivation of
Program is one straight-line schedule for ALL inputs of the same size.
Registers may be reused freely. The two dense maps each use six ordinary
matrix products (at most 2 n³ operations each), two additions and at most
six transposes or adjoints. An update uses two Frobenius products (computed
entrywise, at most 3 n² each), one zero-safe division and a scaled addition
or subtraction. Division by zero returns zero (one test and at most one
division). No access to arbitrary computed functions is provided at entry.
-/
namespace OMA.S_mo_181135_c2
open Matrix
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

structure Data (n : ℕ) where
  A : Fin 3 → Mat n
  B : Fin 3 → Mat n
  F : Mat n

variable {n : ℕ}

def op (d : Data n) (x : Mat n) : Mat n :=
  ∑ j, d.A j * x * (d.B j)ᵀ

def dual (d : Data n) (x : Mat n) : Mat n :=
  ∑ j, (d.A j)ᴴ * x * ((d.B j)ᵀ)ᴴ

def dotF (x y : Mat n) : ℂ := (xᴴ * y).trace

abbrev Reg (n : ℕ) := Data n → Mat n

def denseCost (n : ℕ) := 12 * n^3 + 8 * n^2
def updateCost (n : ℕ) := 8 * n^2 + 2

inductive Program : Set (Reg n) → Reg n → ℕ → Prop
  | ret {S out} (h : out ∈ S) : Program S out 0
  | forward {S out c} {x : Reg n} (hx : x ∈ S)
      (next : Program (insert (fun d => op d (x d)) S) out c) :
      Program S out (denseCost n + c)
  | backward {S out c} {x : Reg n} (hx : x ∈ S)
      (next : Program (insert (fun d => dual d (x d)) S) out c) :
      Program S out (denseCost n + c)
  | plus {S out c} {x y z w : Reg n}
      (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
      (next : Program (insert (fun d =>
        x d + (dotF (y d) (z d) / dotF (y d) (y d)) • w d) S) out c) :
      Program S out (updateCost n + c)
  | minus {S out c} {x y z w : Reg n}
      (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
      (next : Program (insert (fun d =>
        x d - (dotF (y d) (z d) / dotF (y d) (y d)) • w d) S) out c) :
      Program S out (updateCost n + c)

theorem main : ∀ n : ℕ, ∃ (solve : Reg n) (cost : ℕ),
    Program {0, Data.F} solve cost ∧ cost ≤ 110 * n^5 ∧
    ∀ d : Data n, (∃! x, op d x = d.F) → op d (solve d) = d.F := by sorry

end
end OMA.S_mo_181135_c2
