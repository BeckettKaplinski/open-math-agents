import OMAStatements.S_oeis_a380710
import Mathlib

open OMA.S_oeis_a380710
open PowerSeries

namespace P380710


-- Reducing modulo two turns squaring into expansion by two.
lemma sq (A : ℤ⟦X⟧) (n : ℕ) :
    ((coeff n (A^2) : ℤ) : ZMod 2) = if Even n then ((coeff (n/2) A : ℤ) : ZMod 2) else 0 := by
  let B := map (Int.castRingHom (ZMod 2)) A
  have h : map (frobenius (ZMod 2) 2) (expand 2 (by decide) B) = B^2 :=
    MvPowerSeries.map_frobenius_expand 2 (by decide)
  have p : ∀ x : ZMod 2, frobenius (ZMod 2) 2 x = x := by decide
  have e := congrArg (coeff n) h
  rw [coeff_map,p,coeff_expand] at e
  simpa only [even_iff_two_dvd,B,← map_pow,coeff_map,Int.coe_castRingHom] using e.symm

abbrev φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)

lemma map_abs (F : ℤ⟦X⟧) : map φ (absPS F) = map φ F := by
  ext n
  simp only [coeff_map, absPS, coeff_mk]
  rcases abs_choice (coeff n F) with h | h <;> rw [h]
  simp [ZMod.neg_eq_self_mod_two]

lemma sq_rel (A : ℤ⟦X⟧) (h : IsGF A) :
    (map φ A) ^ 2 = map φ A + X := by
  obtain ⟨B, hB, hA⟩ := h
  have h1 : (map φ A) ^ 2 * map φ B = 1 := by rw [← map_pow, ← map_mul, hB, map_one]
  have h2 : map φ A = 1 + X * map φ A * map φ B := by
    conv_lhs => rw [hA]
    rw [map_add, map_mul, map_mul, map_abs, map_one, map_X]
  linear_combination map φ A * h2 + X * h1

lemma rel (A : ℤ⟦X⟧) (h : IsGF A) (n : ℕ) :
    ((coeff n A : ℤ) : ZMod 2) =
      (if Even n then ((coeff (n / 2) A : ℤ) : ZMod 2) else 0) + (if n = 1 then 1 else 0) := by
  have e := congrArg (coeff n) (sq_rel A h)
  rw [←map_pow,map_add,coeff_map,coeff_map,coeff_X] at e
  simp only [φ,Int.coe_castRingHom,sq] at e
  rw [←sub_eq_iff_eq_add.mpr e,sub_eq_add_neg,ZMod.neg_eq_self_mod_two]

lemma parity (A : ℤ⟦X⟧) (h : IsGF A) :
    ∀ n, 0 < n → (Odd (coeff n A) ↔ ∃ k : ℕ, n = 2 ^ k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [← ZMod.intCast_eq_one_iff_odd, rel A h n]
    obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
    · have hm : 0 < m := by omega
      rw [if_pos (even_two_mul m), if_neg (by omega), add_zero,
        Nat.mul_div_cancel_left _ (by norm_num), ZMod.intCast_eq_one_iff_odd, ih m (by omega) hm]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [pow_succ]; omega⟩
      · rintro ⟨k, hk⟩
        rcases k with _ | k
        · simp at hk
        · exact ⟨k, by rw [pow_succ] at hk; omega⟩
    · rw [if_neg (by rw [Nat.even_iff];omega), zero_add]
      rcases m with _ | m
      · simp
        exact ⟨0, rfl⟩
      · rw [if_neg (by omega)]
        simp only [zero_ne_one, false_iff]
        rintro ⟨k, hk⟩
        rcases k with _ | k
        · simp at hk
        · rw [pow_succ] at hk; omega

def c : ℕ → ℤ
  | 0 => 1
  | n + 1 => -|∑ i : Fin (n + 1), c i * c (n - i)|
decreasing_by all_goals (have := i.isLt; omega)

lemma D_eq : mk c = 1 - X * absPS ((mk c) ^ 2) := by
  ext n
  rcases n with _ | n
  · simp [c]
  · rw [map_sub, coeff_succ_X_mul, absPS, coeff_mk, coeff_mk, pow_two, coeff_mul, c,
      Fin.sum_univ_eq_sum_range (fun i => c i * c (n - i)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp

lemma exists_gf : ∃ A, IsGF A := by
  have hc : constantCoeff (mk c) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp [c]
  set A := invOfUnit (mk c) 1 with hAdef
  have hAD : A * mk c = 1 := by
    rw [mul_comm]; exact mul_invOfUnit (mk c) 1 (by rw [hc]; rfl)
  refine ⟨A, (mk c) ^ 2, ?_, ?_⟩
  · rw [← mul_pow, hAD, one_pow]
  · have := congrArg (A * ·) D_eq
    rw [hAD, mul_sub, mul_one] at this
    linear_combination -this

end P380710

theorem OMA.solution : type_of% @OMA.S_oeis_a380710.main :=
  ⟨P380710.exists_gf, P380710.parity⟩
