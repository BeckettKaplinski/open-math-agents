-- corrects: mo-410566
import Mathlib

/-!
# Matrix-free linear solve for nullspace
https://mathoverflow.net/questions/410566

Work in exact field arithmetic with a zero test. The solver receives only a
vector-to-vector function. It maintains a family of search directions, initially
the coordinate vectors. For each output coordinate it uses products to select
a pivot direction and cancels that coordinate in every direction. No entries
of the operator, transpose products, rank or nonsingular blocks are inputs.
The zero output signals that no nonzero solution exists.
-/

namespace OMA.S_mo_410566_c2

abbrev Vec (K : Type) (n : ℕ) := Fin n → K

variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}

/-- Scan directions for a nonzero test value. -/
def pick (f : Vec K n → K) (v : Fin n → Vec K n) : List (Fin n) → Vec K n
  | [] => 0
  | j :: js => if f (v j) = 0 then pick f v js else v j

/-- Cancel coordinate i. With no pivot all tested values are already zero. -/
def eliminate (mv : Vec K n → Vec K n) (i : Fin n) (v : Fin n → Vec K n) :
    Fin n → Vec K n :=
  let p := pick (fun x => mv x i) v (List.finRange n)
  let q := (mv p i)⁻¹ • p
  fun j =>
    let x := v j
    x - mv x i • q

def sweep (mv : Vec K n → Vec K n) : List (Fin n) → Fin n → Vec K n
  | [] => fun j => Pi.single j 1
  | i :: is => eliminate mv i (sweep mv is)

/-- Return the first surviving nonzero direction, or zero if none survives. -/
def solve (mv : Vec K n → Vec K n) : Vec K n :=
  let v := sweep mv (List.finRange n)
  pick (fun x => if x = 0 then 0 else 1) v (List.finRange n)

theorem main :
    ∀ (K : Type) [Field K] [DecidableEq K] (n : ℕ) (A : Vec K n →ₗ[K] Vec K n),
      let x := solve (fun v => A v)
      A x = 0 ∧ (x ≠ 0 ↔ ∃ y, y ≠ 0 ∧ A y = 0) := by sorry

end OMA.S_mo_410566_c2
