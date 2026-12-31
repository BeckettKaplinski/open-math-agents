import OMAReductions.R_oeis_a069218_R2_H2_R1

-- Reduction oeis-a069218.R2.H2.R1.H2.R1
-- Credit: @hb6026-blip
-- Source: https://oeis.org/A069218
-- The parent reduction of PythonProgrammer77 asks for an unbounded
-- surplus of non-third steps. Count adjacent pairs of steps, charging a
-- double division to one linear form mod 9 and a double nondivision to
-- a sufficient condition on the two current entries mod 6.

namespace OMA.R_oeis_a069218_R2_H2_R1_H2_R1
open OMA.S_oeis_a069218 Finset Filter

/-- A residue class modulo nine has eventual upper frequency at most 1/7. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, 7 * ((range n).filter (fun i =>
    9 ∣ a (i+1) + 4 * a (i+2))).card ≤ n

/-- The two entries coincide modulo six on at least one sixth of
    the pairs in arbitrarily long prefixes. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n ≤ 6 * ((range n).filter (fun i =>
    a (i+1) % 6 = a (i+2) % 6)).card

lemma step_eq (i : ℕ) : a (i+3) = step (a (i+1) + a (i+2)) := by
  rw [a, Nat.add_comm (a (i+2))]

lemma primitive (i : ℕ) : ¬ (3 ∣ a (i+1) ∧ 3 ∣ a (i+2)) := by
  induction i with
  | zero => decide
  | succ i ih =>
    change ¬ (3 ∣ a (i+2) ∧ 3 ∣ a (i+3))
    rw [step_eq]
    unfold step
    split_ifs <;> omega

/-- Consecutive divisions by three are detected before doing either update. -/
lemma repeat_iff (x y : ℕ) :
    9 ∣ x + 4*y ↔ 3 ∣ x+y ∧ 3 ∣ y + step (x+y) := by
  by_cases h : 3 ∣ x+y
  · rw [step, if_pos h]
    omega
  · simp only [h, false_and, iff_false]
    omega

/-- If x and y agree modulo six, the first update takes the mean,
    preserving their common nonzero residue modulo three. -/
lemma two_clear (x y : ℕ) (h : ¬ (3 ∣ x ∧ 3 ∣ y)) (he : x % 6 = y % 6) :
    ¬ 3 ∣ x+y ∧ ¬ 3 ∣ y + step (x+y) := by
  have hx : ¬ 3 ∣ x+y := by omega
  have hp : 2 ∣ x+y := by omega
  rw [step, if_neg hx, if_pos hp]
  omega

lemma charge (x y z : ℕ) (h : ¬ (3 ∣ x ∧ 3 ∣ y)) (hz : z = step (x+y)) :
    (if 3 ∣ x+y then 1 else 0) + (if 3 ∣ y+z then 1 else 0) +
      (if x % 6 = y % 6 then 1 else 0) ≤ 1 + if 9 ∣ x+4*y then 1 else 0 := by
  have hr : 9 ∣ x+4*y ↔ 3 ∣ x+y ∧ 3 ∣ y+z := by rw [hz, repeat_iff]
  have he : x % 6 = y % 6 → ¬ 3 ∣ x+y ∧ ¬ 3 ∣ y+z := by
    rw [hz]
    exact two_clear x y h
  simp only [hr]
  split_ifs <;> omega

/-- The first step can contribute only once to the overlapping pairs.
    Keep the last term on the left, so no natural subtraction is used. -/
lemma prefix_bound (n : ℕ) :
    2 * ((range n).filter (fun i => 3 ∣ a (i+1) + a (i+2))).card +
    ((range n).filter (fun i => a (i+1) % 6 = a (i+2) % 6)).card +
    (if 3 ∣ a (n+1) + a (n+2) then 1 else 0) ≤
    n + ((range n).filter (fun i => 9 ∣ a (i+1) + 4 * a (i+2))).card + 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hc := charge _ _ _ (primitive n) (step_eq n)
    change 2 * ((range (n+1)).filter (fun i => 3 ∣ a (i+1) + a (i+2))).card +
      ((range (n+1)).filter (fun i => a (i+1) % 6 = a (i+2) % 6)).card +
      (if 3 ∣ a (n+2) + a (n+3) then 1 else 0) ≤
      n + 1 + ((range (n+1)).filter (fun i => 9 ∣ a (i+1) + 4 * a (i+2))).card + 1
    rw [OMA.R_oeis_a069218_R2_H2_R1.incr, OMA.R_oeis_a069218_R2_H2_R1.incr,
      OMA.R_oeis_a069218_R2_H2_R1.incr]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a069218_R2_H2_R1.H2 := by
  intro hr he t
  obtain ⟨N, hN⟩ := eventually_atTop.1 hr
  obtain ⟨n, hn, hfreq⟩ := he (N + 42 * (t+1))
  have hrare := hN n (by omega)
  have hb := prefix_bound n
  exact ⟨n, by omega⟩

end OMA.R_oeis_a069218_R2_H2_R1_H2_R1
