import OMAStatements.S_mo_490637_c2

-- Bruce Levin's inequality, https://mathoverflow.net/questions/490637
-- Corrected statement and earlier recurrence proof by @yhay81.
-- This proof by @scottypotty62-sketch with OpenAI Codex uses direct
-- adjacent pairing, giving a quantitative bound for every prefix.

namespace OMA.P_mo_490637_c2

open Finset
noncomputable section
abbrev C (n k : ℕ) : ℝ := n.choose k
abbrev W (k : ℕ) := C (2*k-1) k

lemma right (n k : ℕ) (h : k ≤ n) : C n (k+1) = C n k * (n-k) / (k+1) := by
  apply (eq_div_iff (by positivity)).mpr
  rw [← Nat.cast_sub h]
  exact_mod_cast Nat.choose_succ_right_eq n k

lemma up (n k : ℕ) (h : k ≤ n) : C (n+1) k = C n k * (n+1) / (n+1-k) := by
  have e : (k : ℝ) ≤ n := by exact_mod_cast h
  apply (eq_div_iff (by linarith)).mpr
  rw [← Nat.cast_add_one, ← Nat.cast_sub (by omega)]
  exact_mod_cast (Nat.choose_mul_succ_eq n k).symm

lemma diag (n k : ℕ) : C (n+1) (k+1) = C n k * (n+1) / (k+1) := by
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm (C n k)]
  exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm

lemma ratio (k : ℕ) (h : 0 < k) : W (k+1) = W k * (2*(2*k+1)) / (k+1) := by
  unfold W
  rw [show 2*(k+1)-1 = 2*k-1+1+1 by omega, diag, up _ _ (by omega)]
  have hk : (0:ℝ) < k := by exact_mod_cast h
  push_cast [show 1 ≤ 2*k by omega]
  field_simp (disch := (first | positivity | linarith))
  ring

/-- Apply Pascal twice and move the negative term one index to the left. -/
def D (n k : ℕ) := W k * C (n-2*k-2) k - W (k+1) * C (n-2*k-4) (k-1)

/-- Factoring D at index i leaves the sign of
    (d - 3) ((i + 1) d - 2), with d = n - 4i. Here i = k + 1. -/
lemma factor (n k t : ℕ) (h : n = 3*k+t+6) :
    D n (k+1) = W (k+1) * C (k+t) k * ((t-k-1)*((k+2)*(t-k+2)-2))
      / ((k+1)*(k+2)*(t+1)) := by
  unfold D
  rw [show n-2*(k+1)-2 = k+t+1+1 by omega, show n-2*(k+1)-4 = k+t by omega,
      Nat.add_sub_cancel, ratio (k+1) (by omega), diag (k+t+1) k, up _ _ (by omega)]
  have ht : (0:ℝ) ≤ t := Nat.cast_nonneg _
  push_cast
  field_simp (disch := (first | positivity | linarith))
  ring

/-- Only d = 1 and d = 2 can give a negative term. Pair it with its predecessor. -/
lemma pair (n k : ℕ) (h : n = 4*k+9 ∨ n = 4*k+10) :
    0 ≤ D n (k+1) + D n (k+2) := by
  obtain ⟨u, hu, e⟩ : ∃ u, (u = 0 ∨ u = 1) ∧ n = 4*k+9+u := ⟨n-(4*k+9), by omega⟩
  rw [factor n k (k+u+3) (by omega), factor n (k+1) (k+u) (by omega),
    show k+(k+u+3) = k+1+(k+u)+1+1 by omega, ratio (k+1) (by omega),
    right _ k (by omega), up _ _ (by omega), up _ _ (by omega)]
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
  rcases hu with rfl | rfl <;> push_cast <;>
    field_simp (disch := (first | positivity | linarith)) <;>
    ring_nf <;> unfold W C <;> positivity

lemma good (n k : ℕ) (hn : 7 ≤ n) (hk : 1 ≤ k) (h : ¬ (n = 4*k+1 ∨ n = 4*k+2)) :
    0 ≤ D n k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  by_cases hs : n < 3*k+6
  · unfold D W C
    rw [Nat.choose_eq_zero_of_lt (show n-2*(k+1)-4 < k+1-1 by omega)]
    simp
    positivity
  obtain ⟨t, e⟩ : ∃ t, n = 3*k+t+6 := ⟨n-(3*k+6), by omega⟩
  rw [factor n k t e]
  apply div_nonneg _ (by positivity)
  apply mul_nonneg (by unfold W C; positivity)
  rcases le_or_gt (k+1) t with h' | h'
  · have : (k:ℝ)+1 ≤ t := by exact_mod_cast h'
    exact mul_nonneg (by linarith) (by nlinarith)
  · have : (t:ℝ)+2 ≤ k := by exact_mod_cast (show t+2 ≤ k by omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by nlinarith)

/-- D at index 1 is n - 7. At n = 9 or 10, the first two terms sum to 1. -/
def margin (n : ℕ) := if n = 9 ∨ n = 10 then 1 else n-7

lemma cumulative (n m : ℕ) (hn : 7 ≤ n) (hm : 1 ≤ m) :
    (margin n : ℝ) ≤ ∑ k ∈ Icc 1 m, D n k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [sum_Icc_succ_top (by omega)]
    by_cases hk : k = 0
    · subst k
      have e : margin n ≤ n-7 := by unfold margin; split <;> omega
      refine (Nat.cast_le.mpr e).trans ?_
      simp [D, W, C, Nat.sub_sub]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      linarith
    by_cases e : n = 4*(k+1)+1 ∨ n = 4*(k+1)+2
    · obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
      rw [sum_Icc_succ_top (by omega), add_assoc]
      by_cases hj : j = 0
      · subst j
        rcases e with rfl | rfl <;> norm_num [margin, D, W, C, Nat.choose]
      exact le_add_of_le_of_nonneg (ih _ (by omega) (by omega)) (pair n j (by omega))
    exact le_add_of_le_of_nonneg (ih _ (by omega) (by omega)) (good n _ hn (by omega) e)

/-- At a truncation, the shift leaves a nonnegative boundary term. -/
def F (n k : ℕ) := if k = 0 then 0 else W (k+1) * C (n-2*k-4) (k-1)

lemma split (n m : ℕ) (h : 2*m+2 ≤ n) :
    ∑ k ∈ Icc 1 m, W k * (2*C (n-1-2*k) k - C (n-2*k) k) =
    (∑ k ∈ Icc 1 m, D n k) + F n m := by
  induction m with
  | zero => simp [F]
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ih (by omega)]
    unfold F D
    rw [if_neg (Nat.succ_ne_zero m),
      show n-1-2*(m+1) = (n-2*(m+1)-2)+1 by omega,
      show n-2*(m+1) = (n-2*(m+1)-2)+1+1 by omega]
    rw [show n-2*m-4 = n-2*(m+1)-2 by omega]
    cases m <;> simp [C, Nat.choose_succ_succ'] <;> ring

open OMA.S_mo_490637_c2

/-- Quantitative bound for all nonempty truncations with 2m + 2 ≤ n. -/
lemma sharpen (n m : ℕ) (hn : 7 ≤ n) (hm : 1 ≤ m) (ht : 2*m+2 ≤ n) :
    (margin n : ℝ) / ∑ k ∈ Icc 1 m, W k ≤
    2 * E m (fun k => C (n-1-2*k) k) - E m (fun k => C (n-2*k) k) := by
  unfold E P
  rw [mul_sum, ← sum_sub_distrib]
  simp_rw [show ∀ a b c d : ℝ, 2*(a/d*b)-a/d*c = a*(2*b-c)/d from
    fun _ _ _ _ => by ring]
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  rw [OMA.P_mo_490637_c2.split n m ht]
  exact le_add_of_le_of_nonneg (cumulative _ _ hn hm) (by unfold F W C; split <;> positivity)

end
end OMA.P_mo_490637_c2

open Finset OMA.P_mo_490637_c2 OMA.S_mo_490637_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_490637_c2.main := by
  intro n hn
  apply sub_nonneg.mp
  exact (div_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)).trans
    (sharpen n (n/3) hn (by omega) (by omega))
