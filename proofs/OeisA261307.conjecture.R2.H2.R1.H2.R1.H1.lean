import OMAReductions.R_OeisA261307_conjecture_R2_H2_R1_H2_R1

/-!
Both sizes of jump are subject to the same terminal bound. Starting at
index 113 the first nonunit decrement occurs at 118. The potential
becomes 6299, which is prime, so the countdown now runs to index 899.
To apply this to the abstract hypotheses, lift each compressed jump to
an interval of the original recurrence, using the run lemmas of R2.
-/

namespace A261307Large

open OeisA261307 OMA.R_OeisA261307_conjecture_R2

lemma late_sum (i : ℕ) (hi : 113 < i) : 899 ≤ i + a i := by
  have h114 : a 114 = 797 := restart_value 113 (by decide) early_zeros.1
  have front (k : ℕ) (hk : k ≤ 4) : a (114+k) = 797-k := by
    rw [← h114]
    apply unit_run 114 k (by decide) (by omega)
    rw [h114]
    intro x hlo hhi
    have h : 794 ≤ x := by omega
    interval_cases x <;> rfl
  by_cases hi' : i ≤ 118
  · have h := front (i-114) (by omega)
    rw [show 114+(i-114) = i by omega] at h
    omega
  have h118 : a 118 = 793 := front 4 (by decide)
  have h119 : a 119 = 780 := by
    rw [positive_step 118 (by decide) (by omega), h118]
    rfl
  by_cases hi'' : i ≤ 899
  · have hp : Nat.Prime (7 * (119 + a 119) + 6) := by
      rw [h119]
      norm_num
    have h := prime_run 119 (i-119) (by decide) (by omega) hp
    rw [show 119+(i-119) = i by omega] at h
    omega
  · omega

lemma realize {m q : ℕ} (hm : 0 < m) (hz : a m = 0) (hq : q = 7*m+6)
    (u b d : ℕ → ℕ) (hu : u 0 = q) (hb : b 0 = 8*q+7) (k : ℕ)
    (hs : ∀ j < k, 1 < d j ∧ u (j+1) + d j ≤ u j ∧
      b (j+1) + 7*(d j-1) = b j ∧ d j = Nat.gcd (u (j+1) + d j) (b j) ∧
      ∀ z, u (j+1) + d j < z → z ≤ u j → Nat.gcd z (b j) = 1) :
    ∃ i > m, a i = u k ∧ b k = 7*(i + a i) + 6 := by
  induction k with
  | zero =>
    have h := restart_value m hm hz
    exact ⟨m+1, by omega, by omega, by omega⟩
  | succ j ih =>
    obtain ⟨i,hi,ha,hpot⟩ := ih (fun r hr => hs r (by omega))
    obtain ⟨hd,hle,hdrop,hg,hfree⟩ := hs j (by omega)
    let t := u j - (u (j+1) + d j)
    have ht : a i - t = u (j+1) + d j := by dsimp [t]; omega
    have hstep := unit_run i t (by omega) (by dsimp [t]; omega) (by
      rw [← hpot, ht, ha]
      exact hfree)
    rw [ht] at hstep
    have hsum : i+t + a (i+t) = i + a i := by omega
    have hdiv : Nat.gcd (a (i+t)) (7*(i+t)+6) = d j := by
      rw [← gcd_potential, hsum, ← hpot, hstep]
      exact hg.symm
    have hn := positive_step (i+t) (by omega) (by omega)
    rw [hdiv] at hn
    exact ⟨i+t+1, by omega, by omega, by omega⟩

end A261307Large

open A261307Large

theorem OMA.solution : OMA.R_OeisA261307_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro m q S k hlo hm hz hq _ _ u b d hu hb hs _ hbar _ _ _ _
  obtain ⟨i, hi, _, hpot⟩ := realize (by omega) hz hq u b d hu hb k hs
  have h := late_sum i (by omega)
  have hm' : m = 113 := by
    by_contra he
    have h' := late_sum m (by omega)
    omega
  omega
