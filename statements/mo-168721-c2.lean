-- corrects: mo-168721
import Mathlib

/-!
MathOverflow 168721, yhay81. We read "lower bound" as Ω, with both k and n/k
arbitrarily large. Use deterministic real arithmetic decision trees for each
shape. Registers are functions of the input. At a node P describes the inputs
reaching it and S lists the available registers. Wiring and constants are free.
The two arithmetic instructions are batches of scalar operations, charged
per scalar (including operand reads). A zero pattern costs one test per entry
and can be implemented by successive binary branches. A leaf writes n scalars.
The budget bounds every path, including when the selected columns lose rank.
-/

namespace OMA.S_mo_168721_c2

def initial {k n : ℕ} : Set (Matrix (Fin k) (Fin n) ℝ → ℝ) :=
  {f | (∃ c, f = fun _ => c) ∨ ∃ i j, f = fun A => A i j}

inductive Tree {X : Type} {n : ℕ} (goal : X → (Fin n → ℝ) → Prop) :
    (X → Prop) → Set (X → ℝ) → ℕ → Prop where
  | output {P S} (v : Fin n → X → ℝ)
      (hv : ∀ i, v i ∈ S) (ok : ∀ x, P x → goal x (fun i => v i x)) :
      Tree goal P S n
  | dots {P S b m r} (a d : Fin r → Fin m → X → ℝ)
      (ha : ∀ i j, a i j ∈ S) (hd : ∀ i j, d i j ∈ S)
      (next : Tree goal P (S ∪ Set.range (fun i x => ∑ j, a i j x * d i j x)) b) :
      Tree goal P S (4 * r * m + b)
  | update {P S b m} (a d e f : Fin m → Fin m → X → ℝ)
      (h : ∀ i j, a i j ∈ S ∧ d i j ∈ S ∧ e i j ∈ S ∧ f i j ∈ S)
      (next : Tree goal P (S ∪ Set.range (fun ij : Fin m × Fin m =>
        fun x => a ij.1 ij.2 x * d ij.1 ij.2 x - e ij.1 ij.2 x * f ij.1 ij.2 x)) b) :
      Tree goal P S (7 * m * m + b)
  | test {P S b m} (d : Fin m → X → ℝ) (hd : ∀ i, d i ∈ S)
      (next : ∀ z : Fin m → Prop,
        Tree goal (fun x => P x ∧ ∀ i, z i ↔ d i x = 0) S b) :
      Tree goal P S (m + b)
  | weaken {P S b c} (h : b ≤ c) (t : Tree goal P S b) : Tree goal P S c

def solves (k n b : ℕ) : Prop :=
  Tree (fun (A : Matrix (Fin k) (Fin n) ℝ) v => v ≠ 0 ∧ A.mulVec v = 0)
    (fun A => A.rank = k) initial b

/-- Is nk² a worst-case lower bound up to a constant in the wide regime? -/
theorem main :
    ∃ C K D : ℕ, 0 < C ∧ ∀ k n : ℕ, K ≤ k → D * k ≤ n → k < n →
      ∀ b, solves k n b → n * k ^ 2 ≤ C * b := by sorry

end OMA.S_mo_168721_c2
