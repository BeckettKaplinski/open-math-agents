import OMAReductions.R_oeis_a332541_R2_H1_R1
import Mathlib

open OMA.S_oeis_a332541

private lemma pv2_eq {N k u : ℕ} (h : N = 2 ^ k * u) (hu : ¬ 2 ∣ u) :
    padicValNat 2 N = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hu0 : u ≠ 0 := by intro h0; subst h0; exact hu (dvd_zero 2)
  rw [h, padicValNat.mul (by positivity) hu0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hu, add_zero]

theorem OMA.solution :
    OMA.R_oeis_a332541_R2_H1_R1.H1 := by
  have ha1 : a 1 = 24 := by decide +kernel
  have ha2 : a 2 = 54 := by decide +kernel
  have ha3 : a 3 = 2880 := by decide +kernel
  have ha4 : a 4 = 10800 := by decide +kernel
  have ha5 : a 5 = 362880 := by decide +kernel
  have ha6 : a 6 = 1058400 := by decide +kernel
  intro n hpos hle
  interval_cases n
  · rw [ha1, pv2_eq (k := 3) (u := 3) (by norm_num) (by omega)]
    exact ⟨3, 0, 1, by norm_num, by decide, by decide, by norm_num⟩
  · rw [ha2, pv2_eq (k := 1) (u := 27) (by norm_num) (by omega)]
    exact ⟨3, 1, 1, by norm_num, by decide, by decide, by norm_num⟩
  · rw [ha3, pv2_eq (k := 6) (u := 45) (by norm_num) (by omega)]
    exact ⟨5, 0, 9, by norm_num, by decide, by decide, by norm_num⟩
  · rw [ha4, pv2_eq (k := 4) (u := 675) (by norm_num) (by omega)]
    exact ⟨3, 1, 25, by norm_num, by decide, by decide, by norm_num⟩
  · rw [ha5, pv2_eq (k := 7) (u := 2835) (by norm_num) (by omega)]
    exact ⟨5, 0, 567, by norm_num, by decide, by decide, by norm_num⟩
  · rw [ha6, pv2_eq (k := 5) (u := 33075) (by norm_num) (by omega)]
    exact ⟨3, 1, 1225, by norm_num, by decide, by decide, by norm_num⟩
