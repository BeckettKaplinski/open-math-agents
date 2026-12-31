import OMAStatements.S_oeis_a246919_c2

open OMA.S_oeis_a246919_c2 PowerSeries

private theorem factor_bound (u v : ℤ) (hs : 0 ≤ u + v) (hp : 0 < u * v) :
    u + v ≤ u * v + 1 := by
  have hu : 0 < u := by
    by_contra! hn
    have hv : 0 ≤ v := by omega
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn hv)) hp
  have hv : 0 < v := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hu.le hn)) hp
  have h := mul_nonneg (show 0 ≤ u - 1 by omega) (show 0 ≤ v - 1 by omega)
  linarith only [show (u - 1) * (v - 1) = u * v - u - v + 1 by ring, h]

private theorem odd_value (m : ℕ) (hm : 0 < m) :
    a (2 * m + 1) = 3 * m ^ 2 + 3 * m + 1 := by
  let b : ℕ := 3 * m ^ 2 + 3 * m + 1
  have hn : (0 : ℤ) < 2 * (m : ℤ) + 1 := by omega
  have hub : ∀ y ∈ cevians (2 * m + 1), y ≤ b := by
    rintro y ⟨_, x, hx⟩
    push_cast at hx
    have hh : (2 * (y : ℤ) - 2 * x + (2 * m + 1)) *
        (2 * (y : ℤ) + 2 * x - (2 * m + 1)) = 3 * (2 * (m : ℤ) + 1)^2 := by
      linear_combination -4 * hx
    have hb := factor_bound _ _ (by omega : 0 ≤ (2 * (y : ℤ) - 2 * x + (2 * m + 1)) +
        (2 * (y : ℤ) + 2 * x - (2 * m + 1))) (hh.symm ▸ (by positivity : 0 < 3 * (2 * (m : ℤ) + 1)^2))
    rw [hh] at hb
    unfold b
    zify
    push_cast
    nlinarith only [hb]
  have hmem : b ∈ cevians (2 * m + 1) := by
    refine ⟨?_, (b : ℤ) + m, ?_⟩
    · unfold b
      nlinarith
    · unfold b
      push_cast
      ring
  exact le_antisymm (csSup_le ⟨b, hmem⟩ hub) (le_csSup ⟨b, hub⟩ hmem)

private theorem twice_value (m : ℕ) (hm : 0 < m) :
    a (4 * m + 2) = 6 * m ^ 2 + 6 * m + 2 := by
  let b : ℕ := 6 * m ^ 2 + 6 * m + 2
  have hub : ∀ y ∈ cevians (4 * m + 2), y ≤ b := by
    rintro y ⟨_, x, hx⟩
    push_cast at hx
    have hh : ((y : ℤ) - x + (2 * m + 1)) *
        ((y : ℤ) + x - (2 * m + 1)) = 3 * (2 * (m : ℤ) + 1)^2 := by
      linear_combination -hx
    have hb := factor_bound _ _ (by omega : 0 ≤ ((y : ℤ) - x + (2 * m + 1)) +
        ((y : ℤ) + x - (2 * m + 1))) (hh.symm ▸ (by positivity : 0 < 3 * (2 * (m : ℤ) + 1)^2))
    rw [hh] at hb
    unfold b
    zify
    push_cast
    nlinarith only [hb]
  have hmem : b ∈ cevians (4 * m + 2) := by
    refine ⟨?_, (b : ℤ) + 2 * m, ?_⟩
    · unfold b
      nlinarith
    · unfold b
      push_cast
      ring
  exact le_antisymm (csSup_le ⟨b, hmem⟩ hub) (le_csSup ⟨b, hub⟩ hmem)

private theorem four_value (m : ℕ) (hm : 1 < m) :
    a (4 * m) = 3 * m ^ 2 + 1 := by
  let b : ℕ := 3 * m ^ 2 + 1
  have hub : ∀ y ∈ cevians (4 * m), y ≤ b := by
    rintro y ⟨_, x, hx⟩
    push_cast at hx
    let u : ℤ := (y : ℤ) - x + 2 * m
    let v : ℤ := (y : ℤ) + x - 2 * m
    have hp : u * v = 4 * (3 * (m : ℤ)^2) := by
      dsimp [u, v]
      linear_combination -hx
    have hs : u + v = 2 * (y : ℤ) := by dsimp [u, v]; ring
    have h₂ := Int.mul_emod u v 2
    rw [hp] at h₂
    have hzero : (4 * (3 * (m : ℤ)^2)) % 2 = 0 := by omega
    rw [hzero] at h₂
    have he : u % 2 = 0 ∧ v % 2 = 0 := by
      have hr : u % 2 = v % 2 := by omega
      rw [← hr] at h₂
      have hc : u % 2 = 0 ∨ u % 2 = 1 := by omega
      rcases hc with h | h
      · omega
      · have h' : v % 2 = 1 := by omega
        rw [h] at h₂
        norm_num at h₂
    have hu : u = 2 * (u / 2) := by omega
    have hv : v = 2 * (v / 2) := by omega
    have hprod : u / 2 * (v / 2) = 3 * (m : ℤ)^2 := by
      conv at hp => lhs; rw [hu, hv]
      nlinarith only [hp]
    have hm' : (0 : ℤ) < m := by exact_mod_cast (show 0 < m by omega)
    have hb := factor_bound (u / 2) (v / 2) (by omega)
      (hprod.symm ▸ (by positivity : 0 < 3 * (m : ℤ)^2))
    rw [hprod] at hb
    unfold b
    zify
    push_cast
    omega
  have hmem : b ∈ cevians (4 * m) := by
    refine ⟨?_, (b : ℤ) + 2 * m - 2, ?_⟩
    · unfold b
      have h := Nat.mul_le_mul_left m (show 2 ≤ m by omega)
      nlinarith
    · unfold b
      push_cast
      ring
  exact le_antisymm (csSup_le ⟨b, hmem⟩ hub) (le_csSup ⟨b, hub⟩ hmem)

private theorem small_value (n : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 4) : a n = 0 := by
  have he : cevians n = ∅ := by
    ext y
    simp only [cevians, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hne, x, hx⟩
    have hy : y ≤ 6 := by
      rcases hn with rfl | rfl | rfl <;> norm_num at hx
      · have h : (2 * (y : ℤ) - 2*x + 1) * (2 * (y : ℤ) + 2*x - 1) = 3 := by
          linear_combination -4 * hx
        have hb := factor_bound _ _ (by omega : 0 ≤ 2 * (y : ℤ) - 2*x + 1 +
          (2 * (y : ℤ) + 2*x - 1)) (by omega : 0 < (2 * (y : ℤ) - 2*x + 1) * (2 * (y : ℤ) + 2*x - 1))
        omega
      · have h : ((y : ℤ) - x + 1) * ((y : ℤ) + x - 1) = 3 := by linear_combination -hx
        have hb := factor_bound _ _ (by omega : 0 ≤ (y : ℤ) - x + 1 + ((y : ℤ) + x - 1))
          (by omega : 0 < ((y : ℤ) - x + 1) * ((y : ℤ) + x - 1))
        omega
      · have h : ((y : ℤ) - x + 2) * ((y : ℤ) + x - 2) = 12 := by linear_combination -hx
        have hb := factor_bound _ _ (by omega : 0 ≤ (y : ℤ) - x + 2 + ((y : ℤ) + x - 2))
          (by omega : 0 < ((y : ℤ) - x + 2) * ((y : ℤ) + x - 2))
        omega
    have hy' : (y : ℤ)^2 ≤ 36 := by interval_cases y <;> norm_num
    have hxlo : -6 ≤ x := by
      by_contra! hh
      have hp := mul_nonneg (show 0 ≤ -x - 7 by omega) (show 0 ≤ -x by omega)
      rcases hn with rfl | rfl | rfl <;> norm_num at hx <;> nlinarith only [hx, hy', hp, hh]
    have hxhi : x ≤ 9 := by
      by_contra! hh
      have hp := mul_nonneg (show 0 ≤ x - 10 by omega) (show 0 ≤ x by omega)
      rcases hn with rfl | rfl | rfl <;> norm_num at hx <;> nlinarith only [hx, hy', hp, hh]
    rcases hn with rfl | rfl | rfl <;> interval_cases y <;> interval_cases x <;> norm_num at hx <;> norm_num at hne
  simp [a, he]

private def poly (r : ℕ) (m : ℤ) : ℤ :=
  if r = 0 then 3 * m ^ 2 + 1 else
  if r = 1 then 3 * (2*m)^2 + 3 * (2*m) + 1 else
  if r = 2 then 6 * m^2 + 6*m + 2 else
  3 * (2*m+1)^2 + 3 * (2*m+1) + 1

private theorem closed (n : ℕ) (hn : 5 ≤ n) : (a n : ℤ) = poly (n % 4) (n / 4 : ℕ) := by
  have hr : n % 4 < 4 := by omega
  interval_cases h : n % 4
  · have h' : n = 4 * (n / 4) := by omega
    conv_lhs => rw [h']
    rw [four_value _ (by omega)]
    simp [poly, h]
  · have h' : n = 2 * (2 * (n / 4)) + 1 := by omega
    conv_lhs => rw [h']
    rw [odd_value _ (by omega)]
    simp [poly, h]
  · have h' : n = 4 * (n / 4) + 2 := by omega
    conv_lhs => rw [h']
    rw [twice_value _ (by omega)]
    simp [poly, h]
  · have h' : n = 2 * (2 * (n / 4) + 1) + 1 := by omega
    conv_lhs => rw [h']
    rw [odd_value _ (by omega)]
    simp [poly, h]

private theorem recurrence (n : ℕ) (hn : 16 < n) :
    (a n : ℤ) = 3 * a (n - 4) - 3 * a (n - 8) + a (n - 12) := by
  rw [closed n (by omega), closed (n-4) (by omega), closed (n-8) (by omega),
    closed (n-12) (by omega)]
  rw [show (n-4)%4 = n%4 by omega, show (n-8)%4 = n%4 by omega, show (n-12)%4 = n%4 by omega]
  rw [show ((n-4)/4 : ℕ) = n/4 - 1 by omega, show ((n-8)/4 : ℕ) = n/4 - 2 by omega,
    show ((n-12)/4 : ℕ) = n/4 - 3 by omega]
  simp only [Nat.cast_sub (show 1 ≤ n/4 by omega), Nat.cast_sub (show 2 ≤ n/4 by omega),
    Nat.cast_sub (show 3 ≤ n/4 by omega), Nat.cast_ofNat, Nat.cast_one]
  have hr : n % 4 < 4 := by omega
  interval_cases n % 4 <;> simp [poly] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a246919_c2.main := by
  refine ⟨recurrence, ?_⟩
  let A := mk (fun n => if n = 0 then 0 else (a n : ℤ))
  change A * ((1-X)^3 * (1+X)^3 * (1+X^2)^3) = _
  rw [show A * ((1-X)^3 * (1+X)^3 * (1+X^2)^3) =
    A - A * X^4 * C 3 + A * X^8 * C 3 - A * X^12 by
      norm_num [map_ofNat]; ring]
  rw [show (X^3 * (7 + 19 * X^2 + 14 * X^3 + 16 * X^4 + 13 * X^5 + 4 * X^6 -
    4 * X^7 + X^8 - 11 * X^9 + X^10 + 2 * X^11 + 4 * X^13) : PowerSeries ℤ) =
    C 7 * X^3 + C 19 * X^5 + C 14 * X^6 + C 16 * X^7 + C 13 * X^8 +
    C 4 * X^9 - C 4 * X^10 + X^11 - C 11 * X^12 + X^13 + C 2 * X^14 + C 4 * X^16 by
      norm_num [map_ofNat]; ring]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, coeff_C_mul_X_pow, coeff_mul_C]
  simp only [coeff_mul_X_pow', coeff_X_pow, A, coeff_mk]
  by_cases h : 16 < n
  · have hle (k : ℕ) (hk : k ≤ 16) : k ≤ n := by omega
    have hne (k : ℕ) (hk : k ≤ 16) : n ≠ k := by omega
    have hsub (k : ℕ) (hk : k ≤ 16) : n - k ≠ 0 := by omega
    simp (disch := decide) only [if_pos (hle _ _), if_neg (hne _ _), if_neg (hsub _ _),
      add_zero, sub_zero]
    linarith only [recurrence n h]
  · have h1 := small_value 1 (by decide)
    have h2 := small_value 2 (by decide)
    have h3 : a 3 = 7 := by simpa using odd_value 1 (by decide)
    have h4 := small_value 4 (by decide)
    interval_cases n <;> norm_num [h1, h2, h3, h4, closed, poly]
