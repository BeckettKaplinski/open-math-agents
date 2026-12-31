import OMAStatements.S_oeis_a256370_c2

open Polynomial OMA.S_oeis_a256370_c2

private noncomputable def F : ℤ[X] := C 5 * X ^ 4 + C 60 * X ^ 2 + C 34

private theorem deg : F.natDegree = 4 := by
  unfold F
  compute_degree!

private theorem lc : F.leadingCoeff = 5 := by
  rw [leadingCoeff, deg]
  simp [F, coeff_add, coeff_X_pow]

private theorem irr : Irreducible F := by
  have hd : F.degree = 4 := by
    rw [degree_eq_natDegree (by intro h; have hh := deg; simp [h] at hh), deg]
    rfl
  apply irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime (show (2 : ℤ) ≠ 0 by decide)).mpr Int.prime_two)
  · rw [lc, Ideal.mem_span_singleton]
    decide
  · intro n hn
    rw [hd] at hn
    have hn' : n < 4 := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [F, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  · rw [hd]
    decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [F, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  · rw [isPrimitive_iff_content_eq_one, ← normalize_content, normalize_eq_one]
    have h₄ : F.content ∣ 5 := lc ▸ (show F.content ∣ F.leadingCoeff from content_dvd_coeff _)
    have h₀ : F.content ∣ 34 := by
      simpa [F, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C] using (content_dvd_coeff (p := F) 0)
    exact isUnit_of_dvd_one (by convert dvd_sub (dvd_mul_of_dvd_left h₄ 7) h₀ using 1; norm_num)

private theorem noFixed (p : ℕ) (hp : Nat.Prime p) :
    ∃ n : ℕ, ¬ (p : ℤ) ∣ F.eval (n : ℤ) := by
  by_contra! h
  have h₀ := h 0
  have h₁ := h 1
  norm_num [F] at h₀ h₁
  have ha : p ∣ 34 := by exact_mod_cast h₀
  have hb : p ∣ 99 := by exact_mod_cast h₁
  exact hp.not_dvd_one (show p ∣ Nat.gcd 34 99 from Nat.dvd_gcd ha hb)

private theorem residue (n : ℕ) (hn : n ∈ S) : n % 6 = 1 := by
  have hp : Nat.Prime (f n) := hn.2
  have hl : 3 < f n := by
    have h : 4 ^ 4 ≤ (n + 4) ^ 4 := Nat.pow_le_pow_left (by omega) _
    unfold f
    omega
  have h₂ : ¬ 2 ∣ f n := by
    intro h
    have := hp.eq_one_or_self_of_dvd 2 h
    omega
  have h₃ : ¬ 3 ∣ f n := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 h
    omega
  rw [Nat.dvd_iff_mod_eq_zero] at h₂ h₃
  have he : f n % 6 = f (n % 6) % 6 := by
    have h : n ≡ n % 6 [MOD 6] := by simp [Nat.ModEq]
    change f n ≡ f (n % 6) [MOD 6]
    unfold f
    gcongr
  have hr := Nat.mod_lt n (by decide : 0 < 6)
  generalize n % 6 = r at he hr ⊢
  interval_cases r <;> norm_num [f] at he <;> unfold f at h₂ h₃ <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a256370_c2.main := by
  refine ⟨residue, fun hb => Set.infinite_of_forall_exists_gt fun N => ?_⟩
  obtain ⟨m, hm, q, hq, he⟩ := hb F (by rw [deg]; decide) (by rw [lc]; decide)
    irr noFixed (N + 2)
  refine ⟨m - 2, ⟨by omega, ?_⟩, by omega⟩
  have hid : (f (m - 2) : ℤ) = (q : ℤ) := by
    rw [← he]
    simp [F, f, Nat.cast_sub (show 2 ≤ m by omega)]
    ring
  rw [show f (m - 2) = q by exact_mod_cast hid]
  exact hq
