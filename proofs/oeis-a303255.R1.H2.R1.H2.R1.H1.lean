-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/156346
import OMAReductions.R_oeis_a303255_R1_H2_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a303255

private def small (x : ℕ) : Prop := x = 1 ∨ x = 2 ∨ x = 4

private theorem stays (x : ℕ) (hx : small x) (j : ℕ) : small (collatz^[j] x) := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> simp [small, collatz]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ i : Fin 75,
    let z := collatz^[200] (303 + 4 * i.val)
    z = 1 ∨ z = 2 ∨ z = 4 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a303255_R1_H2_R1_H2_R1.H1 := by
  intro x p lo hi res hp loop
  have h : small (collatz^[200] x) := by
    have e : x = 303 + 4 * ((x - 303) / 4) := by omega
    exact e.symm ▸ checked ⟨(x - 303) / 4, by omega⟩
  have rep (k : ℕ) : collatz^[k * p] x = x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, loop, ih]
  have h' := stays _ h (200 * p - 200)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), rep] at h'
  unfold small at h'
  omega
