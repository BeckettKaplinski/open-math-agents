import OMAStatements.S_oeis_a295432
import Mathlib

namespace BalaDivisibility

open Nat

def correction (t : ℕ) := if t%12=1 ∨ t%12=5 ∨ t%12=7 ∨ t%12=8 ∨ t%12=9 ∨ t%12=11 then 1 else 0

def lower (t : ℕ) := 2*(t/2)+t/3+t/12
def upper (t : ℕ) := t+t/4+t/6

-- Legendre's summand is periodic after the two sides are subtracted.
lemma table (t : ℕ) :
    lower t + correction t = upper t := by
  obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < 12 ∧ t = b+12*a :=
    ⟨t/12, t%12, mod_lt _ (by decide), (mod_add_div t 12).symm⟩
  interval_cases b <;> simp [lower, upper, correction, add_mul_div_left,
    add_mul_mod_self_left] <;> omega

lemma floor_scale (c k n q : ℕ) (hc : 0 < c) (hck : c*k = 12) :
    12*n/q/c = k*n/q := by
  rw [← hck, mul_assoc, Nat.div_div_eq_div_mul, mul_comm q c,
    Nat.mul_div_mul_left _ _ hc]

lemma correction_of_relation (n : ℕ) {q a : ℕ} (hq : 1 < q) (hdiv : q ∣ a)
    (ha : ¬2 ∣ a ∧ ¬3 ∣ a) (hrel : 12*n+2 = 2*a ∨ 12*n = a+1) :
    correction (12*n/q) = 1 := by
  obtain ⟨k, hk⟩ := hdiv
  have ht : 12*n/q = k ∨ 12*n/q+1 = 2*k := by
    rcases hrel with h | h
    · right
      rw [← add_div_right _ (by omega : 0 < q)]
      apply Nat.div_eq_of_lt_le <;> nlinarith [hk]
    · left
      apply Nat.div_eq_of_lt_le <;> nlinarith [hk]
  have h2 : ¬2 ∣ k := fun h => ha.1 (hk.symm ▸ h.mul_left q)
  have h3 : ¬3 ∣ k := fun h => ha.2 (hk.symm ▸ h.mul_left q)
  unfold correction
  split_ifs <;> omega

lemma strict_factorial (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    (p-1)*m.factorial.factorization p < m := by
  have h := sub_one_mul_factorization_factorial (n := m) hp
  have last := getLast_digit_ne_zero p hm.ne'
  have mem := List.getLast_mem (l := p.digits m) (Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne')
  have le := List.le_sum_of_mem mem
  omega

end BalaDivisibility

open BalaDivisibility Nat Finset List

theorem OMA.solution : type_of% @OMA.S_oeis_a295432.main := by
  intro n hn
  have positiveFactor : 0 < 12*n-1 := by omega
  apply (factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · simp (disch := positivity) only [factorization_mul, Finsupp.add_apply]
    by_cases h2 : p = 2
    · subst p
      rw [factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 6*n+1),
        factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 12*n-1),
        show (6 : ℕ).factorization 2 = 1 by decide +kernel]
      have h12 := factorization_factorial_mul (n := 6*n) prime_two
      have h6 := factorization_factorial_mul (n := 3*n) prime_two
      have h4 := factorization_factorial_mul (n := 2*n) prime_two
      have h := strict_factorial 2 n prime_two hn
      norm_num [← mul_assoc] at h12 h6 h4 h
      omega
    by_cases h3 : p = 3
    · subst p
      rw [factorization_eq_zero_of_not_dvd (by omega : ¬3 ∣ 6*n+1),
        factorization_eq_zero_of_not_dvd (by omega : ¬3 ∣ 12*n-1),
        show (6 : ℕ).factorization 3 = 1 by decide +kernel]
      have h12 := factorization_factorial_mul (n := 4*n) prime_three
      have h6 := factorization_factorial_mul (n := 2*n) prime_three
      have h3 := factorization_factorial_mul (n := n) prime_three
      have h := strict_factorial 3 (2*n) prime_three (by omega)
      norm_num [← mul_assoc] at h12 h6 h3 h
      omega
    have h6 : ¬p ∣ 6 := fun h => by
      have := le_of_dvd (by norm_num) h
      interval_cases p <;> norm_num at *
    rw [factorization_eq_zero_of_not_dvd h6, zero_add]
    have bound (k : ℕ) (hk : k ≤ 12*n+1) : log p k < 12*n+2 :=
      (log_le_self p k).trans_lt (by omega)
    have val (k : ℕ) (hk : 0 < k) (hle : k ≤ 12*n+1) :
        k.factorization p = ∑ i ∈ Ico 1 (12*n+2), if p^i ∣ k then 1 else 0 := by
      rw [factorization_eq_card_pow_dvd_of_lt hp hk
        (lt_pow_of_log_lt hp.one_lt (bound k hle))]
      simp [sum_boole]
    rw [val (6*n+1) (by omega) (by omega), val (12*n-1) (by omega) (by omega)]
    simp only [factorization_factorial hp (bound (6*n) (by omega)),
      factorization_factorial hp (bound (4*n) (by omega)),
      factorization_factorial hp (bound n (by omega)),
      factorization_factorial hp (bound (12*n) (by omega)),
      factorization_factorial hp (bound (3*n) (by omega)),
      factorization_factorial hp (bound (2*n) (by omega)), ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hq := one_lt_pow₀ hp.one_lt (by have := (Finset.mem_Ico.mp hi).1; omega : i ≠ 0)
    generalize p^i = q at hq ⊢
    have h := table (12*n/q)
    unfold lower upper at h
    rw [floor_scale 2 6 n q (by decide) (by decide),
        floor_scale 3 4 n q (by decide) (by decide),
        floor_scale 12 1 n q (by decide) (by decide),
        floor_scale 4 3 n q (by decide) (by decide),
        floor_scale 6 2 n q (by decide) (by decide), one_mul] at h
    by_cases h₁ : q ∣ 6*n+1
    · have h₂ : ¬q ∣ 12*n-1 := fun h₂ => by
        have h3 : q ∣ 3 := by
          rw [show 3 = 2*(6*n+1)-(12*n-1) by omega]
          exact dvd_sub (dvd_mul_of_dvd_right h₁ 2) h₂
        have := le_of_dvd (by decide : 0 < 3) h3
        interval_cases q <;> omega
      rw [correction_of_relation n hq h₁ (by omega) (Or.inl (by omega))] at h
      simp only [if_pos h₁, if_neg h₂]
      omega
    · by_cases h₂ : q ∣ 12*n-1
      · rw [correction_of_relation n hq h₂ (by omega) (Or.inr (by omega))] at h
        simp only [if_neg h₁, if_pos h₂]
        omega
      · simp only [if_neg h₁, if_neg h₂]
        unfold correction at h
        split_ifs at h <;> omega
  · simp [factorization_eq_zero_of_not_prime _ hp]
