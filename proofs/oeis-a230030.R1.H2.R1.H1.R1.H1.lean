import OMAReductions.R_oeis_a230030_R1_H2_R1_H1_R1
import Mathlib

private def fPoly (k : ℕ) : ℕ := 25 * k ^ 2 + 18 * k + 3

private lemma mem_digits_of_div_mod_gt {m t : ℕ} (h : 1 < (m / 5 ^ t) % 5) :
    (m / 5 ^ t) % 5 ∈ Nat.digits 5 m := by
  induction t generalizing m with
  | zero =>
    simp only [pow_zero, Nat.div_one] at h ⊢
    have hm : m ≠ 0 := by omega
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm)]
    exact List.mem_cons_self
  | succ t ih =>
    have h' : 1 < ((m / 5) / 5 ^ t) % 5 := by
      rwa [Nat.div_div_eq_div_mul, ← pow_succ']
    have hm5_pos : 0 < m / 5 := by
      by_contra h0
      simp only [not_lt, Nat.le_zero] at h0
      simp [h0] at h'
    have hm_pos : 0 < m := by omega
    rw [Nat.digits_def' (by norm_num) hm_pos]
    apply List.mem_cons_of_mem
    simpa [Nat.div_div_eq_div_mul, ← pow_succ'] using ih h'

private lemma fPoly_mod_eq {k r M : ℕ} (h : k % M = r % M) :
    fPoly k % M = fPoly r % M := by
  have hm : k ≡ r [MOD M] := h
  exact ((hm.pow 2).mul_left 25 |>.add (hm.mul_left 18)).add_right 3

private lemma div_pow_mod_five (m t : ℕ) :
    (m / 5 ^ t) % 5 = (m % 5 ^ (t + 1)) / 5 ^ t := by
  have hp : 0 < 5 ^ t := by positivity
  have hpow : 5 ^ (t + 1) = 5 ^ t * 5 := pow_succ 5 t
  have hdiv : m = 5 ^ t * 5 * (m / (5 ^ t * 5)) + m % (5 ^ t * 5) :=
    (Nat.div_add_mod m (5 ^ t * 5)).symm
  have h1 : m / 5 ^ t = 5 * (m / (5 ^ t * 5)) + m % (5 ^ t * 5) / 5 ^ t := by
    calc m / 5 ^ t
        = (5 ^ t * (5 * (m / (5 ^ t * 5))) + m % (5 ^ t * 5)) / 5 ^ t := by
          conv_lhs => rw [hdiv, mul_assoc]
      _ = 5 * (m / (5 ^ t * 5)) + m % (5 ^ t * 5) / 5 ^ t := by
          rw [Nat.mul_add_div hp]
  have hlt : m % (5 ^ t * 5) / 5 ^ t < 5 :=
    Nat.div_lt_of_lt_mul (Nat.mod_lt m (by positivity))
  rw [hpow, h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma not_all_le_one_of_step {k r t : ℕ}
    (hk : k % 5 ^ (t + 1) = r)
    (hr_lt : r < 5 ^ (t + 1))
    (hr : 1 < (fPoly r / 5 ^ t) % 5) :
    ¬ ∀ d ∈ Nat.digits 5 (fPoly k), d ≤ 1 := by
  have hmod : fPoly k % 5 ^ (t + 1) = fPoly r % 5 ^ (t + 1) :=
    fPoly_mod_eq (by rw [hk, Nat.mod_eq_of_lt hr_lt])
  have hdiv : (fPoly k / 5 ^ t) % 5 = (fPoly r / 5 ^ t) % 5 := by
    rw [div_pow_mod_five, hmod, ← div_pow_mod_five]
  intro hall
  have hgt : 1 < (fPoly k / 5 ^ t) % 5 := hdiv ▸ hr
  have hmem := mem_digits_of_div_mod_gt hgt
  exact absurd (hall _ hmem) (by omega)

private def checkBase5 : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, r => decide (¬ (Nat.digits 5 (fPoly r)).all (fun d => decide (d ≤ 1)))
  | rem + 1, t, pow5, r =>
    let step := fun d =>
      let r' := r + d * pow5
      if 1 < (fPoly r' / pow5) % 5 then true
      else checkBase5 rem (t + 1) (5 * pow5) r'
    step 0 && step 1 && step 2 && step 3 && step 4

private theorem checkBase5_ok : checkBase5 12 0 1 0 = true := by decide +kernel

private theorem checkBase5_sound :
    ∀ rem t pow5 r : ℕ,
      pow5 = 5 ^ t →
      r < pow5 →
      checkBase5 rem t pow5 r = true →
      ∀ k : ℕ, k < 5 ^ (t + rem) → k % pow5 = r →
        ¬ ∀ d ∈ Nat.digits 5 (fPoly k), d ≤ 1 := by
  intro rem
  induction rem with
  | zero =>
    intro t pow5 r hp hr hchk k hk hmod
    simp only [Nat.add_zero] at hk
    rw [← hp] at hk
    have hkr : k = r := by
      rw [← Nat.mod_eq_of_lt hk, hmod]
    subst hkr
    simp only [checkBase5, decide_eq_true_eq] at hchk
    intro hall
    apply hchk
    rw [List.all_eq_true]
    intro d hd
    exact decide_eq_true (hall d hd)
  | succ rem ih =>
    intro t pow5 r hp hr hchk k hk hmod
    simp only [checkBase5, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
    have hpow_pos : 0 < pow5 := by rw [hp]; positivity
    have hpow1 : 5 * pow5 = 5 ^ (t + 1) := by rw [hp, pow_succ']
    set d := (k / pow5) % 5
    have hd_lt : d < 5 := Nat.mod_lt _ (by norm_num)
    have hk_mod1 : k % (5 * pow5) = r + d * pow5 := by
      have h1 : k = (k / pow5) * pow5 + k % pow5 := by linarith [Nat.div_add_mod k pow5]
      have h2 : k / pow5 = 5 * (k / pow5 / 5) + d := by
        simpa [d] using (Nat.div_add_mod (k / pow5) 5).symm
      have hk_eq : k = (5 * pow5) * (k / pow5 / 5) + (r + d * pow5) := by
        conv_lhs => rw [h1, h2, hmod]
        ring
      have hlt : r + d * pow5 < 5 * pow5 := by nlinarith
      rw [hk_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hstep : (if 1 < (fPoly (r + d * pow5) / pow5) % 5 then true
        else checkBase5 rem (t + 1) (5 * pow5) (r + d * pow5)) = true := by
      interval_cases d
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    have hr'_lt : r + d * pow5 < 5 * pow5 := by
      have : d ≤ 4 := by omega
      nlinarith
    split_ifs at hstep with hdig
    · have hk' : k % 5 ^ (t + 1) = r + d * pow5 := by rwa [← hpow1]
      exact not_all_le_one_of_step hk' (hpow1 ▸ hr'_lt) (by rw [← hp]; exact hdig)
    · have hk_lt' : k < 5 ^ (t + 1 + rem) := by
        have : t + 1 + rem = t + (rem + 1) := by omega
        rwa [this]
      exact ih (t + 1) (5 * pow5) (r + d * pow5) hpow1 hr'_lt hstep k hk_lt' hk_mod1

theorem OMA.solution : OMA.R_oeis_a230030_R1_H2_R1_H1_R1.H1 := by
  intro k hk
  exact checkBase5_sound 12 0 1 0 rfl (by norm_num) checkBase5_ok k (by simpa using hk)
    (Nat.mod_one k)
