import OMAStatements.S_mo_204356
open OMA.S_mo_204356 Finset

-- first part: p = A d, q = (A + 1) d with d = A (A + 1); second part: frequency u / q from a Bezout identity
theorem OMA.solution : type_of% @OMA.S_mo_204356.main := by
  refine ⟨fun C _ => ?_, fun p q hp hq hc L R => ?_⟩
  · have ⟨A, hA⟩ := exists_nat_gt (max 3 (9 * C))
    rw [max_lt_iff] at hA
    have h3 : 3 < A := by exact_mod_cast hA.1
    have hd : 0 < (A * (A + 1) : ℤ) := by positivity
    obtain ⟨d, e⟩ : ∃ d : ℤ, d = A * (A + 1) := ⟨_, rfl⟩
    rw [← e] at hd
    have c : (progression (A * d) ((A + 1) * d)).card = 9 := by
      rw [progression, card_image_of_injOn]
      · rfl
      rintro ⟨i, j⟩ h ⟨k, l⟩ h' H
      simp at h h' H
      have : i * A + j * (A + 1) = k * A + l * (A + 1) := mul_right_cancel₀ hd.ne' (by linarith)
      obtain ⟨⟨_, _⟩, _, _⟩ := h
      obtain ⟨⟨_, _⟩, _, _⟩ := h'
      interval_cases i <;> interval_cases j <;> interval_cases k <;> interval_cases l <;> grind only
    refine ⟨_, _, c, fun α ε N hε h => ?_⟩
    have h1 := h (mem_image.2 ⟨(1, 0), by decide, rfl⟩)
    have h2 := h (mem_image.2 ⟨(-1, 1), by decide, rfl⟩)
    simp [truncatedBohr] at h1 h2
    obtain ⟨⟨_, hN⟩, w, hw⟩ := h1
    obtain ⟨-, z, hz⟩ := h2
    obtain ⟨k, z, hk, hkd, h⟩ : ∃ k z : ℤ, 0 < k ∧ k ≤ d ∧ A * |k * α - z| ≤ ε := by
      by_cases hs : (A + 1) * ε < 1
      · refine ⟨d, z, hd, le_rfl, ?_⟩
        rw [show (-(A * d) + (A + 1) * d) * α - z = d * α - z by ring] at hz
        have : |A * z - w| < 1 := by
          have : |(A * z - w : ℝ)| < 1 := by
            have := mul_le_mul_of_nonneg_left hz A.cast_nonneg
            rw [← Nat.abs_cast A, ← abs_mul, Nat.abs_cast, abs_le] at this
            rw [abs_le] at hw
            rw [abs_lt]
            constructor <;> linarith
          exact_mod_cast this
        have : (A * z : ℝ) = w := by exact_mod_cast sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)
        rwa [← this, mul_assoc, ← mul_sub, abs_mul, Nat.abs_cast] at hw
      · obtain ⟨w, k, hk, hkM, h⟩ := Real.exists_int_int_abs_mul_sub_le α (n := A * (A + 1)) (by positivity)
        refine ⟨k, w, hk, by simpa [e] using hkM, ?_⟩
        rw [le_div_iff₀ (by positivity)] at h
        push_cast at h
        refine le_of_mul_le_mul_left (?_ : (A + 1 : ℝ) * _ ≤ (A + 1) * _) (by positivity)
        linarith [abs_nonneg (k * α - w)]
    have := card_le_card (s := (Icc 0 (A : ℤ)).image (· * k)) (t := truncatedBohr α ε N) fun n hn => ?_
    · rw [card_image_of_injective _ (mul_left_injective₀ hk.ne')] at this
      simp at this
      have : (A + 1 : ℝ) ≤ (truncatedBohr α ε N).card := by exact_mod_cast this
      rw [c]
      push_cast
      linarith
    simp [truncatedBohr] at hn ⊢
    obtain ⟨i, ⟨h0, hi⟩, rfl⟩ := hn
    have := mul_le_mul hi hkd hk.le (by simp)
    have := mul_nonneg h0 hk.le
    refine ⟨by constructor <;> linarith, i * z, ?_⟩
    have : (i : ℝ) ≤ A := by exact_mod_cast hi
    have : (0 : ℝ) ≤ i := by exact_mod_cast h0
    push_cast
    rw [mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg this]
    exact (mul_le_mul_of_nonneg_right ‹_› (abs_nonneg _)).trans h
  · wlog h : L * p ≤ R * q generalizing p q L R
    · obtain ⟨α, ε, N, h⟩ := this q p hq hp hc.symm R L (le_of_not_ge h)
      rw [show boundedProgression q p R L = boundedProgression p q L R by
        ext
        simp [boundedProgression]
        constructor <;> exact fun ⟨i, j, h, e⟩ => ⟨j, i, h.symm, by linarith⟩] at h
      exact ⟨α, ε, N, h⟩
    have ⟨u, v, e⟩ := hc
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have k (n z : ℤ) : |(n * (u / q) - z : ℝ)| ≤ (L + 1 / 2) / q ↔ |n * u - z * q| ≤ L := by
      rw [show (n * (u / q) - z : ℝ) = (n * u - z * q : ℤ) / q by push_cast; field_simp, abs_div, abs_of_pos hq', div_le_div_iff_of_pos_right hq', ← Int.cast_abs]
      refine ⟨fun h => Int.le_of_lt_add_one ?_, fun h => ?_⟩
      · exact_mod_cast h.trans_lt (by norm_num : (L + 1 / 2 : ℝ) < L + 1)
      · have : ((|n * u - z * q| : ℤ) : ℝ) ≤ L := by exact_mod_cast h
        linarith
    refine ⟨u / q, (L + 1 / 2) / q, L * p + R * q, by positivity, fun n hn => ?_, (card_le_card (t := (Icc (-1 : ℤ) 1 ×ˢ boundedProgression p q L R).image fun x => x.2 + x.1 * (2 * R * q)) fun n hn => ?_).trans (card_image_le.trans (by simp))⟩ <;>
    simp only [truncatedBohr, boundedProgression, mem_filter, mem_image, product_eq_sprod, mem_product, mem_Icc, k, Prod.exists, abs_le] at hn ⊢
    · obtain ⟨i, j, h, rfl⟩ := hn
      exact ⟨by constructor <;> nlinarith, j * u - i * v, by
        rw [show (i * p + j * q) * u - (j * u - i * v) * q = i by linear_combination i * e]
        exact h.1⟩
    · obtain ⟨⟨h1, h2⟩, z, h3, h4⟩ := hn
      have e : n = (n * u - z * q) * p + (n * v + z * p) * q := by grind
      generalize n * u - z * q = i at *
      generalize n * v + z * p = j at *
      have : -(3 * R) ≤ j := by nlinarith
      have : j ≤ 3 * R := by nlinarith
      obtain ⟨s, hs⟩ : ∃ s : ℤ, (-1 ≤ s ∧ s ≤ 1) ∧ -R ≤ j - 2 * R * s ∧ j - 2 * R * s ≤ R :=
        if h : j < -R then ⟨-1, by omega⟩ else if h : R < j then ⟨1, by omega⟩ else ⟨0, by omega⟩
      exact ⟨s, _, ⟨hs.1, i, _, ⟨⟨h3, h4⟩, hs.2⟩, rfl⟩, by grind⟩
