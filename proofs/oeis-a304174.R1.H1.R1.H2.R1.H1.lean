-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/156514
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a304174.R1.lean
import OMAReductions.R_oeis_a304174_R1_H1_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a304174

private def test (row : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, x, k, h =>
    if x = 1 then decide (2^(h+1) * (3^32*993) ≤ 2^61 * (3^(k-h+1)*(12*row+3)))
    else test row fuel (T x) (k+1) (if x%2=0 then h+1 else h)

private lemma sound (row n t : ℕ) (ht : T^[t] n = 1)
    (first : ∀ j < t, T^[j] n ≠ 1) (fuel k : ℕ) (le : k ≤ t)
    (ok : test row fuel (T^[k] n) k (halvings n k) = true) :
    2^(halvings n t+1) * (3^32*993) ≤ 2^61 * (3^(t-halvings n t+1)*(12*row+3)) := by
  induction fuel generalizing k with
  | zero => simp [test] at ok
  | succ fuel ih =>
    rw [test] at ok
    by_cases hit : T^[k] n = 1
    · have E : k = t := le.eq_or_lt.resolve_right fun lt => first k lt hit
      subst k
      rw [if_pos hit] at ok
      exact of_decide_eq_true ok
    · rw [if_neg hit] at ok
      have lt : k < t := le.lt_of_ne fun e => hit (e.symm ▸ ht)
      apply ih (k+1) lt
      have he : halvings n (k+1) =
          if T^[k] n % 2 = 0 then halvings n k + 1 else halvings n k := by
        unfold halvings
        rw [Finset.range_add_one, Finset.filter_insert]
        split <;> simp
      rw [he, Function.iterate_succ_apply']
      exact ok

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem table : ∀ i : Fin 300,
    let r := i.val + 301
    test r 260 (18*r+5) 0 0 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a304174_R1_H1_R1_H2_R1.H1 := by
  intro row t lo hi ht first
  have ok : test row 260 (18*row+5) 0 0 = true := by
    have e : row - 301 + 301 = row := by omega
    simpa only [e] using table ⟨row - 301, by omega⟩
  have b := sound row _ t ht first 260 0 (Nat.zero_le _) (by simpa [halvings] using ok)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast b
