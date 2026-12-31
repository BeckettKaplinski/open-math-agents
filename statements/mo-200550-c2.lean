-- corrects: mo-200550
import Mathlib

/-!
MathOverflow 200550, https://mathoverflow.net/questions/200550

A list presents the finite observations in any order, allowing repeats.
Each block is A^i B^j with both exponents at most k. Zero permits an
unpaired factor. The number of blocks and all integer entries are unbounded.
We seek a compatible triple, with one certificate per observation in order.
-/

namespace OMA.S_mo_200550_c2

abbrev Vec := Fin 3 → ℤ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ
abbrev Word := List (ℕ × ℕ)

def small (k : ℕ) (w : Word) : Prop :=
  ∀ p ∈ w, p.1 ≤ k ∧ p.2 ≤ k

def act (A B : Mat) (v : Vec) (w : Word) : Vec :=
  w.foldr (fun p x => (A ^ p.1).mulVec ((B ^ p.2).mulVec x)) v

def realizable (k : ℕ) (xs : List Vec) : Prop :=
  ∃ (A B : Mat) (v : Vec), ∀ x ∈ xs, ∃ w : Word, small k w ∧ act A B v w = x

/-- Matrices are encoded row by row, followed by the seed and certificates. -/
abbrev Report := (Fin 3 → Vec) × (Fin 3 → Vec) × Vec × List Word

def checkCode (k : ℕ) (xs : List Vec) (n : ℕ) : Option Report := do
  let r ← (Encodable.decode n : Option Report)
  let ws := r.2.2.2
  if (∀ w ∈ ws, ∀ p ∈ w, p.1 ≤ k ∧ p.2 ≤ k) ∧
      ws.map (act (Matrix.of r.1) (Matrix.of r.2.1) r.2.2.1) = xs then
    some r
  else
    none

/-- Unbounded least-success search. Only k and the observations are runtime inputs. -/
def recover (k : ℕ) (xs : List Vec) : Part Report :=
  Nat.rfindOpt (checkCode k xs)

theorem main :
    ∀ (k : ℕ) (xs : List Vec),
      ((recover k xs).Dom ↔ realizable k xs) ∧
      ∀ r ∈ recover k xs,
        List.Forall₂ (fun w x => small k w ∧
          act (Matrix.of r.1) (Matrix.of r.2.1) r.2.2.1 w = x) r.2.2.2 xs := by
  sorry

end OMA.S_mo_200550_c2
