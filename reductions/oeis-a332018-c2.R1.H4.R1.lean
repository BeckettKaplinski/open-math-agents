import OMAReductions.R_oeis_a332018_c2_R1
import Mathlib

-- Credit: @ckpxgfnksd-max
-- Parent: @derek1403, #401043. Corrected statement by @stoyanov-x.
-- Source: https://oeis.org/A332018

namespace OMA.R_oeis_a332018_c2_R1_H4_R1

open OMA.S_oeis_a332018_c2 Function

lemma strip_exact (x : ℕ) : ∃ d : ℕ, 0 < d ∧ d * removeTwoThree x = x := by
  refine ⟨2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x, by positivity, ?_⟩
  apply Nat.mul_div_cancel'
  have cop : Nat.Coprime (2 ^ padicValNat 2 x) (3 ^ padicValNat 3 x) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  exact cop.mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd pow_padicValNat_dvd

/-- D is the accumulated divisor. Even if a later step only strips
factors, the first step already made the additive term positive. -/
lemma affine_trace {n : ℕ} (h2 : n % 2 ≠ 0) (h3 : n % 3 ≠ 0) (m : ℕ) :
    ∃ D A B : ℕ, 0 < D ∧ D * a^[m] n = A * n + B ∧ A ≤ 5^m ∧
      4 * B ≤ (5^m - 1) * D ∧ (0 < m → 0 < B) := by
  induction m with
  | zero => exact ⟨1, 1, 0, by simp⟩
  | succ m ih =>
    obtain ⟨D,A,B,hD,eq,hA,hB,pos⟩ := ih
    have grow : 5^(m+1) - 1 = 5 * (5^m - 1) + 4 := by
      have : 0 < (5:ℕ)^m := by positivity
      rw [pow_succ]
      omega
    rw [iterate_succ_apply']
    by_cases h : a^[m] n % 2 = 0 ∨ a^[m] n % 3 = 0
    · obtain ⟨d,hd,strip⟩ := strip_exact (a^[m] n)
      have hm : 0 < m := by
        by_contra! hle
        have : m = 0 := by omega
        subst m
        exact h.elim h2 h3
      have step : a (a^[m] n) = removeTwoThree (a^[m] n) := if_pos h
      refine ⟨D*d, A, B, Nat.mul_pos hD hd, ?_, ?_, ?_, fun _ => pos hm⟩
      · rw [step, mul_assoc, strip, eq]
      · rw [pow_succ]
        omega
      · rw [grow]
        exact hB.trans (Nat.mul_le_mul (by omega) (by simpa using Nat.mul_le_mul_left D hd))
    · obtain ⟨d,hd,strip⟩ := strip_exact (5 * a^[m] n + 1)
      have step : a (a^[m] n) = removeTwoThree (5 * a^[m] n + 1) := if_neg h
      refine ⟨D*d, 5*A, 5*B+D, Nat.mul_pos hD hd, ?_, ?_, ?_, fun _ => by omega⟩
      · rw [step, mul_assoc, strip, mul_add, mul_one, mul_left_comm D 5, eq]
        ring
      · rw [pow_succ]
        omega
      · rw [grow]
        calc
          4 * (5*B+D) ≤ (5 * (5^m - 1) + 4) * D := by nlinarith only [hB]
          _ ≤ _ := Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_left D hd)

/-- A positive return gives a finite search interval, without a
lower bound on the other members of the cycle. -/
lemma return_bound {n m : ℕ} (h2 : n % 2 ≠ 0) (h3 : n % 3 ≠ 0)
    (hm : 0 < m) (ret : a^[m] n = n) : 4 * n < 25^m := by
  obtain ⟨D,A,B,_,eq,hA,hB,pos⟩ := affine_trace h2 h3 m
  rw [ret] at eq
  have hlt : A < D := by
    by_contra! bad
    have := Nat.mul_le_mul_right n bad
    have := pos hm
    omega
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hlt.le
  have zp : 0 < z := by omega
  have rem : B = z*n := by rw [hz, add_mul] at eq; omega
  have top : D ≤ (5^m+1)*z := by
    rw [hz, add_mul, one_mul]
    have hmul : 5^m ≤ 5^m*z := by simpa using Nat.mul_le_mul_left (5^m) zp
    omega
  have power : (5^m - 1) * (5^m + 1) + 1 = (25:ℕ)^m := by
    have hp : 0 < (5:ℕ)^m := by positivity
    rw [show (25:ℕ)^m = (5^m)^2 by rw [← pow_mul, mul_comm m, pow_mul]; norm_num]
    nlinarith [Nat.sub_add_cancel hp]
  suffices 4*n*z < 25^m*z from Nat.lt_of_mul_lt_mul_right this
  calc
    4*n*z = 4*B := by rw [rem]; ring
    _ ≤ (5^m - 1) * ((5^m + 1)*z) := hB.trans (Nat.mul_le_mul_left _ top)
    _ < 25^m * z := by rw [← mul_assoc, ← power, add_mul, one_mul]; omega

/-- A uniform bound for the odd least periods. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, 0 < n → n % 2 ≠ 0 → n % 3 ≠ 0 →
    n ∈ periodicPts a → Odd (minimalPeriod a n) → minimalPeriod a n ≤ K

/-- A uniform bound for the even least periods. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, 0 < n → n % 2 ≠ 0 → n % 3 ≠ 0 →
    n ∈ periodicPts a → Even (minimalPeriod a n) → minimalPeriod a n ≤ K

theorem main : H1 → H2 → OMA.R_oeis_a332018_c2_R1.H4 := by
  rintro ⟨i,hi⟩ ⟨j,hj⟩
  refine (Set.finite_Iic ((25 : ℕ) ^ (max i j))).subset ?_
  rintro n ⟨hn,h2,h3,hp⟩
  have bound : minimalPeriod a n ≤ max i j := by
    rcases Nat.even_or_odd (minimalPeriod a n) with he | ho
    · exact (hj n hn h2 h3 hp he).trans (le_max_right _ _)
    · exact (hi n hn h2 h3 hp ho).trans (le_max_left _ _)
  have size := return_bound h2 h3 (minimalPeriod_pos_of_mem_periodicPts hp)
    (isPeriodicPt_minimalPeriod a n)
  exact le_trans (by omega : n ≤ 25 ^ minimalPeriod a n)
    (Nat.pow_le_pow_right (by decide : 0 < (25 : ℕ)) bound)

end OMA.R_oeis_a332018_c2_R1_H4_R1
