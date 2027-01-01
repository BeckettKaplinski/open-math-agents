import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Credit: @damred
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/JugglerConjecture.juggler_conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Integer form and the periodicity argument from the preceding band.
-- Instead of testing individual orbits all the way to 1, certify the
-- first strict descent for each start, then use strong induction.
namespace OMA.JugglerDescent

private def jump (n : ℕ) : ℕ :=
  if n % 2 = 0 then n.sqrt else (n ^ 3).sqrt

private theorem fixed_start (n k : ℕ) (hk : 0 < k) (h : jump^[k] n = n)
    (t : ℕ) (ht : jump^[t] n = 1) : n = 1 := by
  have stable : ∀ i, jump^[i] 1 = 1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      decide +kernel
  have rep : ∀ i, jump^[k*i] n = n := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]
  have ge : t ≤ k*t := Nat.le_mul_of_pos_left t hk
  have eq := rep t
  rw [← Nat.sub_add_cancel ge, Function.iterate_add_apply, ht, stable] at eq
  exact eq.symm

open JugglerConjecture

private theorem as_integer_step : jugglerStep = jump := by
  funext n
  unfold jugglerStep jump
  simp only [Nat.even_iff]
  split
  · rw [← Real.sqrt_eq_rpow, Real.nat_floor_real_sqrt_eq_nat_sqrt]
  · have e : (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) := by norm_num
    have hn : 0 ≤ (n : ℝ) := by positivity
    rw [e, Real.rpow_natCast_mul hn, ← Real.sqrt_eq_rpow,
      ← Nat.cast_pow, Real.nat_floor_real_sqrt_eq_nat_sqrt]

private def falls (b : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | t+1, x => if 0 < x ∧ x < b then true else falls b t (jump x)

private theorem descent (b t x : ℕ) (h : falls b t x = true) :
    ∃ j, 0 < jump^[j] x ∧ jump^[j] x < b := by
  induction t generalizing x with
  | zero => simp [falls] at h
  | succ t ih =>
    rw [falls] at h
    split at h
    · exact ⟨0, by assumption⟩
    · obtain ⟨j, hj⟩ := ih _ h
      exact ⟨j+1, by rw [Function.iterate_succ_apply]; exact hj⟩

private def test (b : ℕ) : Prop :=
  ∀ j : Fin 512, falls (b+j.val) 82 (b+j.val) = true

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem tested2 : test 2 := by unfold test; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem tested514 : test 514 := by unfold test; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem tested1026 : test 1026 := by unfold test; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem tested1538 : test 1538 := by unfold test; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem tested2050 : test 2050 := by unfold test; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem tested2562 : test 2562 := by unfold test; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem tested3074 : test 3074 := by unfold test; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem tested3586 : test 3586 := by unfold test; decide +kernel

private theorem checked (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 4097) :
    falls n 82 n = true := by
  have useTest (b : ℕ) (h : test b) (l : b ≤ n) (u : n < b + 512) :
      falls n 82 n = true := by
    have e := h ⟨n-b, by omega⟩
    change falls (b+(n-b)) 82 (b+(n-b)) = true at e
    rwa [Nat.add_sub_of_le l] at e
  by_cases h2 : n < 514
  · exact useTest 2 tested2 (by omega) h2
  by_cases h514 : n < 1026
  · exact useTest 514 tested514 (by omega) h514
  by_cases h1026 : n < 1538
  · exact useTest 1026 tested1026 (by omega) h1026
  by_cases h1538 : n < 2050
  · exact useTest 1538 tested1538 (by omega) h1538
  by_cases h2050 : n < 2562
  · exact useTest 2050 tested2050 (by omega) h2050
  by_cases h2562 : n < 3074
  · exact useTest 2562 tested2562 (by omega) h2562
  by_cases h3074 : n < 3586
  · exact useTest 3074 tested3074 (by omega) h3074
  exact useTest 3586 tested3586 (by omega) (by omega)

theorem reachesOne (n : ℕ) (lo : 0 < n) (hi : n ≤ 4097) :
    ∃ j, jump^[j] n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n = 1
    · exact ⟨0, e⟩
    obtain ⟨j, pos, lt⟩ := descent _ _ _ (checked n (by omega) hi)
    obtain ⟨k, hk⟩ := ih _ lt pos (le_trans lt.le hi)
    exact ⟨k+j, by rw [Function.iterate_add_apply, hk]⟩

theorem noReturn (n k : ℕ) (lo : 1 < n) (hi : n ≤ 4097) (hk : 0 < k) :
    jugglerStep^[k] n ≠ n := by
  rw [as_integer_step]
  obtain ⟨t, ht⟩ := reachesOne n (by omega) hi
  intro h
  exact (ne_of_gt lo) (fixed_start n k hk h t ht)

end OMA.JugglerDescent

theorem OMA.solution : OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k _ hi lo _ hk _
  exact OMA.JugglerDescent.noReturn n k lo (by omega) (by omega)
