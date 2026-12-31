import OMAStatements.S_oeis_a144637_c2

open PowerSeries

namespace Bala144637

private abbrev ZQ := (Int.castRingHom ℚ).range

private lemma product (U V : ℚ⟦X⟧) (u : constantCoeff U = 0) (v : constantCoeff V = 0)
    (n : ℕ) (hu : ∀ i < n, coeff i U ∈ ZQ) (hv : ∀ i < n, coeff i V ∈ ZQ) :
    coeff n (U * V) ∈ ZQ := by
  rw [coeff_mul]
  apply ZQ.sum_mem
  rintro ⟨i,j⟩ hij
  have h : i + j = n := by simpa using hij
  change coeff i U * coeff j V ∈ ZQ
  by_cases hi : i = 0
  · rw [hi, coeff_zero_eq_constantCoeff, u, zero_mul]
    exact ZQ.zero_mem
  by_cases hj : j = 0
  · rw [hj, coeff_zero_eq_constantCoeff, v, mul_zero]
    exact ZQ.zero_mem
  exact ZQ.mul_mem (hu i (by omega)) (hv j (by omega))

private lemma integral (D : ℚ⟦X⟧) (d : constantCoeff D = 0)
    (e : D + 3 * D ^ 2 + 6 * D ^ 3 = X) :
    ∃ G : ℤ⟦X⟧, PowerSeries.map (Int.castRingHom ℚ) G = D := by
  have eq : D = X - C (3 : ℚ) * (D * D) - C (6 : ℚ) * (D * D * D) := by
    rw [map_ofNat, map_ofNat, ← e]
    ring
  have h : ∀ n, coeff n D ∈ ZQ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have sq : ∀ i ≤ n, coeff i (D * D) ∈ ZQ := fun i hi =>
        product D D d d i (fun j hj => ih j (by omega)) (fun j hj => ih j (by omega))
      have cube := product (D * D) D (by simp [d]) d n
        (fun i hi => sq i hi.le) ih
      rw [eq, map_sub, map_sub, coeff_C_mul, coeff_C_mul, coeff_X]
      refine ZQ.sub_mem (ZQ.sub_mem ?_ (ZQ.mul_mem (by norm_num) (sq n le_rfl)))
        (ZQ.mul_mem (by norm_num) cube)
      split <;> simp
  choose g hg using (show ∀ n, ∃ z : ℤ, Int.castRingHom ℚ z = coeff n D from h)
  refine ⟨mk g, ?_⟩
  ext n
  rw [coeff_map, coeff_mk, hg]

private lemma square (F : (ZMod 2)⟦X⟧) (n : ℕ) :
    coeff n (F ^ 2) ≠ 0 ↔ 2 ∣ n ∧ coeff (n / 2) F ≠ 0 := by
  have h : PowerSeries.map (frobenius (ZMod 2) 2) (expand 2 (by decide) F) = F ^ 2 :=
    MvPowerSeries.map_frobenius_expand 2 (by decide) (σ := Unit) (R := ZMod 2) (f := F)
  rw [← h, coeff_map, coeff_expand, frobenius_def]
  by_cases hn : 2 ∣ n <;> simp [hn]

private lemma parity (F : (ZMod 2)⟦X⟧) (f : coeff 0 F = 0)
    (e : F + F ^ 2 = X) (n : ℕ) :
    coeff n (F ^ 2) ≠ 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k := by
  have aux : ∀ m, coeff m F ≠ 0 ↔ ∃ k : ℕ, m = 2 ^ k := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m = 0
      · simp [hm, f, Ne.symm (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]
      have a := congrArg (coeff m) e
      rw [map_add, coeff_X] at a
      by_cases ho : m = 1
      · subst m
        have t : coeff 1 (F ^ 2) = 0 := by
          by_contra h
          have := (square F 1).mp h
          omega
        simp [t] at a
        exact iff_of_true (by rw [a]; exact one_ne_zero) ⟨0, by simp⟩
      rw [if_neg ho] at a
      rw [eq_neg_of_add_eq_zero_left a, neg_ne_zero, square, ih (m / 2) (by omega)]
      constructor
      · rintro ⟨hd, k, hk⟩
        exact ⟨k+1, by rw [pow_succ, ← hk]; omega⟩
      · rintro ⟨_|k, hk⟩
        · simp [ho] at hk
        rw [pow_succ] at hk
        exact ⟨by omega, k, by omega⟩
  rw [square, aux]
  constructor
  · rintro ⟨hd, k, hk⟩
    exact ⟨k+1, by omega, by rw [pow_succ, ← hk]; omega⟩
  · rintro ⟨_|k, hk, hn⟩
    · omega
    rw [pow_succ] at hn
    exact ⟨by omega, k, by omega⟩

private lemma reduction (G : ℤ⟦X⟧) (g : coeff 0 G = 0)
    (e : G + 3 * G ^ 2 + 6 * G ^ 3 = X) (n : ℕ) :
    Odd (coeff n (G ^ 2)) ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k := by
  let r := Int.castRingHom (ZMod 2)
  let F := PowerSeries.map r G
  have f : coeff 0 F = 0 := by unfold F; rw [coeff_map, g, map_zero]
  have a := congrArg (PowerSeries.map r) e
  have h3 : (3 : (ZMod 2)⟦X⟧) = 1 := by
    simpa only [map_ofNat, map_one] using congrArg (C (R := ZMod 2))
      (by decide : (3 : ZMod 2) = 1)
  have h6 : (6 : (ZMod 2)⟦X⟧) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C (R := ZMod 2))
      (by decide : (6 : ZMod 2) = 0)
  simp only [map_add, map_mul, map_pow, map_ofNat, map_X, h3, h6, one_mul,
    zero_mul, add_zero] at a
  rw [← parity F f a n]
  unfold F
  rw [← map_pow, coeff_map, Int.not_even_iff_odd.symm, even_iff_two_dvd]
  exact not_congr (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).symm

end Bala144637

open Bala144637

theorem OMA.solution : type_of% @OMA.S_oeis_a144637_c2.main := by
  intro B A b eb ea n
  -- Normalizing the inverse series makes its linear coefficient a unit.
  let D := C (1 / 6 : ℚ) * rescale (6 : ℚ) B
  have hd : 6 * D = rescale (6 : ℚ) B := by
    unfold D
    rw [← mul_assoc, ← map_ofNat (C (R := ℚ)) 6, ← map_mul]
    norm_num
  have d : constantCoeff D = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    unfold D
    rw [coeff_C_mul, coeff_rescale, coeff_zero_eq_constantCoeff, b]
    ring
  have e : D + 3 * D ^ 2 + 6 * D ^ 3 = X := by
    have h := congrArg (rescale (6 : ℚ)) eb
    simp only [map_add, map_mul, map_pow, map_ofNat, rescale_X, ← hd] at h
    apply mul_left_cancel₀ (show (36 : ℚ⟦X⟧) ≠ 0 by
      intro hz
      have hh := congrArg constantCoeff hz
      rw [map_ofNat, map_zero] at hh
      norm_num at hh)
    linear_combination h
  obtain ⟨G, hg⟩ := integral D d e
  have g : coeff 0 G = 0 := by
    have h := congrArg (coeff 0) hg
    rw [coeff_map, coeff_zero_eq_constantCoeff (R := ℚ), d] at h
    exact_mod_cast (show ((coeff 0 G : ℤ) : ℚ) = 0 from h)
  have eg : G + 3 * G ^ 2 + 6 * G ^ 3 = X := by
    apply PowerSeries.map_injective (Int.castRingHom ℚ) (Int.cast_injective)
    simp only [map_add, map_mul, map_pow, map_ofNat, map_X, hg, e]
  refine ⟨coeff n (G ^ 2), ?_, reduction G g eg n⟩
  have ha : rescale (6 : ℚ) A = C (18 : ℚ) * D ^ 2 := by
    have h := congrArg (rescale (6 : ℚ)) ea
    rw [map_mul, map_ofNat, map_pow, ← hd] at h
    rw [map_ofNat]
    apply mul_left_cancel₀ (show (2 : ℚ⟦X⟧) ≠ 0 by
      intro hz
      have hh := congrArg constantCoeff hz
      rw [map_ofNat, map_zero] at hh
      norm_num at hh)
    linear_combination h
  change Int.castRingHom ℚ (coeff n (G ^ 2)) = _
  rw [← coeff_map, map_pow, hg, ← coeff_rescale, ha, coeff_C_mul]
  ring
