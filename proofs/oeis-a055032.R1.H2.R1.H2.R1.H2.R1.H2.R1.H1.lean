import OMAReductions.R_oeis_a055032_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Each composite in the interval fails a local test at one of
-- its first three prime factors, counted with multiplicity.
namespace GiugaInterval

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6450617d1111a0125f31d656b14971b176788ab7/proofs/oeis-a233547.R1.H3.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @damred
-- A structurally recursive prefix of the usual least-factor computation.
private def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, d => Nat.minFacAux n d
  | t+1, d => if n < d*d then n else if d ∣ n then d else trial n t (d+2)

private theorem trial_eq (n t d : ℕ) : trial n t d = Nat.minFacAux n d := by
  induction t generalizing d with
  | zero => rfl
  | succ t ih =>
    rw [trial, Nat.minFacAux, ih]

private def least (n : ℕ) := if 2 ∣ n then 2 else trial n 20 3

private theorem least_eq (n : ℕ) : least n = n.minFac := by
  rw [least, Nat.minFac, trial_eq]

private def isP (x : ℕ) := decide (2 ≤ x) && least x == x

private theorem sound (x : ℕ) (h : isP x = true) : x.Prime := by
  simpa only [isP, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    least_eq, Nat.prime_def_minFac] using h

def test (n p : ℕ) : Bool :=
  isP p && decide (p ∣ n ∧ ¬ (p - 1 ∣ n - 1 ∧ p ∣ n / p - 1))

def witness (n : ℕ) : ℕ :=
  let p := least n
  let q := least (n / p)
  if test n p then p else if test n q then q else least (n / p / q)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma certificate : (List.range' 605 604).all
    (fun n => isP n || test n (witness n)) = true := by
  decide +kernel

end GiugaInterval

open GiugaInterval

theorem OMA.solution : OMA.R_oeis_a055032_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ h
  have mem : n ∈ List.range' 605 604 :=
    List.mem_range'.mpr ⟨n - 605, by omega, by omega⟩
  have e := List.all_eq_true.mp certificate n mem
  rcases Bool.or_eq_true_iff.mp e with hp | hw
  · exact sound n hp
  · unfold test at hw
    obtain ⟨ht, hd'⟩ := Bool.and_eq_true_iff.mp hw
    obtain ⟨hd, hf⟩ := of_decide_eq_true hd'
    have hp := sound _ ht
    exact (hf (h _ hp hd)).elim
