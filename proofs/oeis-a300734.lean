import OMAStatements.S_oeis_a300734
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
open OMA.S_oeis_a300734 PowerSeries Finset

-- The power rule supplies the factor e even when e and m share divisors.
lemma weighted (B : PowerSeries ℤ) (e m : ℕ) :
    (e:ℤ) ∣ (m:ℤ) * coeff m (B ^ e) := by
  cases m with
  | zero => simp
  | succ m =>
    have h := congrArg (coeff m) (derivative_pow B e)
    rw [coeff_derivative,show (e:PowerSeries ℤ) = C (e:ℤ) by simp,mul_assoc,coeff_C_mul] at h
    rw [Nat.cast_succ,mul_comm,h]
    exact dvd_mul_right _ _

theorem OMA.solution : type_of% @OMA.S_oeis_a300734.main := by
  intro A z _ h n
  let B := Ring.inverse A
  have b : constantCoeff B = 1 := by
    have q := congrArg constantCoeff (Ring.mul_inverse_cancel A (isUnit_iff_constantCoeff.mpr
      (by rw [z]; exact isUnit_one)))
    rwa [map_mul,z,one_mul,map_one] at q
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l
    by_cases t : n = 1
    · simp [t]
    let g := X * B ^ (2*n^2)
    have u : HasSubst g := .of_constantCoeff_zero' (by unfold g; rw [map_mul,constantCoeff_X,zero_mul])
    have e := h n (by omega)
    rw [coeff_subst' u,finsum_eq_sum_of_support_subset _ (s:=range (n+1))] at e
    · rw [sum_range_succ] at e
      simp only [smul_eq_mul] at e
      have v : coeff n (g^n) = 1 := by simp [g,mul_pow,coeff_X_pow_mul',b]
      rw [v,mul_one,add_comm] at e
      rw [eq_neg_of_add_eq_zero_left e,dvd_neg]
      refine dvd_sum fun k hk => ?_
      rw [mem_range] at hk
      by_cases p : k = 0
      · simp [p,coeff_one,show n≠0 by omega]
      rw [show g^k = X^k * B^(2*n^2*k) by unfold g; rw [mul_pow,← pow_mul],coeff_X_pow_mul',if_pos hk.le]
      obtain ⟨a,ha⟩ := ih k hk (by omega)
      have d : ((n^2:ℕ):ℤ) ∣ ((n-k:ℕ):ℤ) * coeff (n-k) (B^(2*n^2*k)) :=
        dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
          (weighted B _ _)
      obtain ⟨c,hc⟩ := d
      -- k² = n² - (n+k)(n-k) cancels the remaining factor.
      rw [Nat.cast_sub hk.le] at hc
      rw [ha]
      push_cast at hc ⊢
      refine ⟨a * (coeff (n-k) (B^(2*n^2*k)) - ((n:ℤ)+k)*c),?_⟩
      linear_combination -a * ((n:ℤ)+k) * hc
    intro k hk
    simp only [Function.mem_support,ne_eq,mem_coe,mem_range] at hk ⊢
    by_contra hn
    exact hk (by simp [g,mul_pow,coeff_X_pow_mul',show ¬k≤n by omega])
