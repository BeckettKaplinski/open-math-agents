import OMAReductions.R_oeis_a175424_R1_H2_R1_H1_R1
import Mathlib

namespace Five175C

private def f (t : ℕ) := if t = 0 then 0 else (Nat.digits 10 (5^t / 10)).prod

private lemma stable (b d m r : ℕ) (base : 5^b % m = r)
    (step : (r * (5^d % m)) % m = r) (j : ℕ) :
    5^(b+d*j) % m = r := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, pow_add, Nat.mul_mod, ih]
    exact step

private lemma evenImage {e : ℕ} (h : 2 ≤ e) : 2 ∣ f e := by
  have hr := stable 2 1 100 25 (by decide) (by decide) (e-2)
  rw [show 2 + 1*(e-2) = e by omega] at hr
  have hl : 25 ≤ 5^e := Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) h
  rw [f, if_neg (by omega : e ≠ 0),
    Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < 5^e / 10),
    List.prod_cons, show 5^e / 10 % 10 = 2 by omega]
  exact dvd_mul_right _ _

-- Even exponents from four on end in 625, so the two retained digits give 12.
private lemma twelve {e : ℕ} (h : 4 ≤ e) (he : 2 ∣ e) : 12 ∣ f e := by
  have hr := stable 4 2 1000 625 (by decide) (by decide) ((e-4)/2)
  rw [show 4 + 2*((e-4)/2) = e by omega] at hr
  have hl : 625 ≤ 5^e := Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) h
  rw [f, if_neg (by omega : e ≠ 0),
    Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < 5^e / 10),
    Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < 5^e / 10 / 10),
    List.prod_cons, List.prod_cons, show 5^e / 10 % 10 = 2 by omega,
    show 5^e / 10 / 10 % 10 = 6 by omega, ← Nat.mul_assoc]
  exact dvd_mul_right _ _

private lemma vanish {e : ℕ} (he : 12 ∣ e) : f e = 0 := by
  by_cases h : e = 0
  · simp [f,h]
  have hr := stable 4 4 10000 625 (by decide) (by decide) ((e-4)/4)
  rw [show 4 + 4*((e-4)/4) = e by omega] at hr
  have hl : 5^8 ≤ 5^e := Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) (by omega)
  rw [f, if_neg h,
    Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < 5^e / 10),
    Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < 5^e / 10 / 10),
    Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < 5^e / 10 / 10 / 10),
    show 5^e / 10 / 10 / 10 % 10 = 0 by omega]
  simp

private lemma bound (e : ℕ) (ht : ∃ k : ℕ, f^[k] e ≤ 1) :
    ∃ k ≤ 3, f^[k] e ≤ 1 := by
  by_cases h : e ≤ 1
  · exact ⟨0, by decide, h⟩
  have hd := evenImage (e := e) (by omega)
  by_cases hz : f e = 0
  · exact ⟨1, by decide, show f e ≤ 1 by omega⟩
  by_cases ht2 : f e = 2
  · have fixed (j : ℕ) : f^[j] 2 = 2 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih]
        decide
    obtain ⟨_ | j, hj⟩ := ht
    · exact (h hj).elim
    rw [Function.iterate_succ_apply, ht2, fixed] at hj
    omega
  exact ⟨3, by decide, (vanish (twelve (by omega) hd)).le.trans (Nat.zero_le _)⟩

end Five175C

theorem OMA.solution : OMA.R_oeis_a175424_R1_H2_R1_H1_R1.H1 := by
  intro e _ _ _
  exact Five175C.bound e
