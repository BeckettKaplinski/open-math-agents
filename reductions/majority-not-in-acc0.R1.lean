import OMAStatements.S_majority_not_in_acc0
import Mathlib

/-!
# Depth-0 lower bound and depth-`≥ 1` reduction for `majority-not-in-acc0`

Reduction `majority-not-in-acc0.R1` of `OMA.S_majority_not_in_acc0.main`.
- `H1`: exact characterization of depth-0 `ACC⁰[m]` circuits (`[]`, constants, or single
  inputs) and an unconditional proof of the `MAJORITY ∉ ACC⁰[m]` lower bound at depth `d = 0`.
- `H2`: the remaining open case `1 ≤ d` (depth at least 1).

Both `main : H1 → H2 → target` and `necessary : target → H2` are proved, so no strength is lost.
-/

namespace OMA.R_majority_not_in_acc0_R1

open OMA.S_majority_not_in_acc0

/-- Structural characterization of depth-0 circuits and unconditional `d = 0` lower bound. -/
def H1 : Prop :=
  (∀ (n : ℕ) (C : ACCCircuit n),
    circuitDepth C = 0 ↔
      C = [] ∨ ∃ (init : List (ACCGate n)) (g : ACCGate n),
        C = init ++ [g] ∧ ((∃ v : Bool, g = .const v) ∨ ∃ i : Fin n, g = .input i)) ∧
  ∀ m : ℕ, 2 ≤ m →
    ∀ (p : Polynomial ℕ) (N : ℕ),
      ∃ n : ℕ, N ≤ n ∧
        ∀ C : ACCCircuit n,
          circuitDepth C ≤ 0 →
          circuitSize C ≤ p.eval n →
          ∃ x : Fin n → Bool, evalCircuit m C x ≠ majority x

/-- Remaining open case: depth bound `d ≥ 1`. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    ∀ d : ℕ, 1 ≤ d →
      ∀ (p : Polynomial ℕ) (N : ℕ),
        ∃ n : ℕ, N ≤ n ∧
          ∀ C : ACCCircuit n,
            circuitDepth C ≤ d →
            circuitSize C ≤ p.eval n →
            ∃ x : Fin n → Bool, evalCircuit m C x ≠ majority x

theorem main : H1 → H2 → type_of% @OMA.S_majority_not_in_acc0.main := by
  intro h1 h2 m hm d p N
  by_cases hd : d = 0
  · subst hd
    exact h1.2 m hm p N
  · exact h2 m hm d (Nat.pos_of_ne_zero hd) p N

theorem necessary (h : type_of% @OMA.S_majority_not_in_acc0.main) : H2 := by
  intro m hm d _ p N
  exact h m hm d p N

end OMA.R_majority_not_in_acc0_R1
