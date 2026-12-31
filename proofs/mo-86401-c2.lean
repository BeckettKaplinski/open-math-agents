import OMAStatements.S_mo_86401_c2

/-! # Proof of `mo-86401-c2` -/

open Polynomial Complex Real
open scoped BigOperators

namespace OMA.P_mo_86401_c2

/-! ### Section 1: `NiceTrigField` and `ℚ[cos(2π/N)]` -/

private lemma cos_nat_mul_mem_adjoin (θ : ℝ) : ∀ m : ℕ,
    Real.cos ((m : ℝ) * θ) ∈ Algebra.adjoin ℚ {Real.cos θ}
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have h1 := cos_nat_mul_mem_adjoin θ (m + 1)
    have h0 := cos_nat_mul_mem_adjoin θ m
    have hcos : Real.cos θ ∈ Algebra.adjoin ℚ {Real.cos θ} := Algebra.subset_adjoin rfl
    have heq : Real.cos (((m + 2 : ℕ) : ℝ) * θ) =
        2 * Real.cos θ * Real.cos (((m + 1 : ℕ) : ℝ) * θ) - Real.cos ((m : ℝ) * θ) := by
      have ha : ((m + 2 : ℕ) : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have hb : ((m : ℕ) : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [ha, hb, Real.cos_add, Real.cos_sub]
      ring
    rw [heq]
    exact Subalgebra.sub_mem _
      (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ 2) hcos) h1) h0

private lemma cos_int_mul_mem_adjoin (θ : ℝ) (k : ℤ) :
    Real.cos ((k : ℝ) * θ) ∈ Algebra.adjoin ℚ {Real.cos θ} := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    simpa using cos_nat_mul_mem_adjoin θ k
  · push Not at hk
    have h : ((k : ℝ) * θ) = -(((-k).toNat : ℝ) * θ) := by
      have : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have hr : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by exact_mod_cast this
      rw [hr]; ring
    rw [h, Real.cos_neg]
    exact cos_nat_mul_mem_adjoin θ (-k).toNat

private lemma cos_two_pi_div_mono {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hd : M ∣ N) :
    Algebra.adjoin ℚ {Real.cos (2 * Real.pi / (M : ℝ))} ≤
      Algebra.adjoin ℚ {Real.cos (2 * Real.pi / (N : ℝ))} := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 1 ≤ k := by
    by_contra h
    push Not at h
    interval_cases k
    simp at hN
  refine Algebra.adjoin_le ?_
  intro x hx
  simp only [Set.mem_singleton_iff] at hx
  subst hx
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : 2 * Real.pi / (M : ℝ) = (k : ℝ) * (2 * Real.pi / ((M * k : ℕ) : ℝ)) := by
    push_cast; field_simp
  rw [heq]
  exact cos_nat_mul_mem_adjoin _ k

private lemma exp_two_pi_div_mono {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hd : M ∣ N) :
    Algebra.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))} ≤
      Algebra.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))} := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 1 ≤ k := by
    by_contra h; push Not at h; interval_cases k; simp at hN
  set ζN : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((M * k : ℕ) : ℂ))
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (k : ℂ) * (2 * Real.pi * Complex.I / ((M * k : ℕ) : ℂ)) =
      2 * Real.pi * Complex.I / (M : ℂ) := by
    rw [Nat.cast_mul]; field_simp
  have heq : Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) = ζN ^ k := by
    rw [← harg, Complex.exp_nat_mul]
  rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff, heq]
  exact Subalgebra.pow_mem (Algebra.adjoin ℚ {ζN}) (Algebra.subset_adjoin rfl) k

private lemma adjoin_cos_is_field (N : ℕ) (hN : 1 ≤ N) :
    ∀ x ∈ Algebra.adjoin ℚ {Real.cos (2 * Real.pi / (N : ℝ))},
      x ≠ 0 → x⁻¹ ∈ Algebra.adjoin ℚ {Real.cos (2 * Real.pi / (N : ℝ))} := by
  set c : ℝ := Real.cos (2 * Real.pi / (N : ℝ))
  have halg : IsIntegral ℚ c := by
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
    have hζpow : ζ ^ N = 1 := (Complex.isPrimitiveRoot_exp N (by omega)).pow_eq_one
    have hζint : IsIntegral ℚ ζ :=
      ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by simp [hζpow]⟩
    have hζinv_int : IsIntegral ℚ ζ⁻¹ := by
      have heq : ζ⁻¹ = ζ ^ (N - 1) := by
        symm; apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ, Nat.sub_one_add_one (by omega), hζpow]
      rw [heq]; exact hζint.pow (N - 1)
    have hsum : IsIntegral ℚ ((ζ + ζ⁻¹) / 2) := by
      have : ((ζ + ζ⁻¹) / 2 : ℂ) = algebraMap ℚ ℂ (1 / 2) * (ζ + ζ⁻¹) := by
        rw [show algebraMap ℚ ℂ (1 / 2) = (2 : ℂ)⁻¹ by simp]; ring
      rw [this]; exact isIntegral_algebraMap.mul (hζint.add hζinv_int)
    have hce : (c : ℂ) = (ζ + ζ⁻¹) / 2 := by
      have h1 : ζ = Complex.exp ((2 * Real.pi / (N : ℝ) : ℝ) * Complex.I) := by
        dsimp [ζ]; congr 1; push_cast; ring
      have h2 : ζ⁻¹ = Complex.exp (-((2 * Real.pi / (N : ℝ) : ℝ) * Complex.I)) := by
        rw [h1, ← Complex.exp_neg]
      change ((Real.cos (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) = (ζ + ζ⁻¹) / 2
      rw [Complex.ofReal_cos, Complex.cos, show ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) = 2 * Real.pi / (N : ℂ) by push_cast; rfl]
      have h1' : ζ = Complex.exp (2 * Real.pi / (N : ℂ) * Complex.I) := by dsimp [ζ]; congr 1; ring
      have h2' : ζ⁻¹ = Complex.exp (-(2 * Real.pi / (N : ℂ)) * Complex.I) := by
        rw [h1', ← Complex.exp_neg]; congr 1; ring
      rw [← h2', ← h1']
    rw [← hce] at hsum
    obtain ⟨p, hpm, hpe⟩ := hsum
    refine ⟨p, hpm, ?_⟩
    apply Complex.ofReal_injective
    have : ((Polynomial.eval₂ (algebraMap ℚ ℝ) c p : ℝ) : ℂ) =
        Polynomial.eval₂ (algebraMap ℚ ℂ) (c : ℂ) p := by
      simp [Polynomial.eval₂_eq_sum_range]
    rw [this, Complex.ofReal_zero]
    exact hpe
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {c}
  have heq : Algebra.adjoin ℚ {c} = K.toSubalgebra := by
    ext x
    constructor
    · intro hx
      exact Algebra.adjoin_le (fun y hy => by
        simp only [Set.mem_singleton_iff] at hy; subst hy
        exact IntermediateField.mem_adjoin_simple_self ℚ c) hx
    · intro hx
      exact (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg.isAlgebraic ▸ hx : x ∈ Algebra.adjoin ℚ {c})
  intro x hx _
  rw [heq] at hx ⊢
  exact K.inv_mem hx

private lemma niceTrigField_iff (r : ℝ) :
    r ∈ OMA.S_mo_86401_c2.NiceTrigField ↔
      ∃ N : ℕ, 1 ≤ N ∧ r ∈ Algebra.adjoin ℚ {Real.cos (2 * Real.pi / (N : ℝ))} := by
  let U : Subfield ℝ :=
    { carrier := {x : ℝ | ∃ N : ℕ, 1 ≤ N ∧ x ∈ Algebra.adjoin ℚ {Real.cos (2 * Real.pi / (N : ℝ))}}
      mul_mem' := by
        rintro a b ⟨M, hM, ha⟩ ⟨N, hN, hb⟩
        exact ⟨Nat.lcm M N, Nat.one_le_iff_ne_zero.mpr (Nat.lcm_ne_zero (by omega) (by omega)),
          Subalgebra.mul_mem _
            (cos_two_pi_div_mono hM (Nat.one_le_iff_ne_zero.mpr (Nat.lcm_ne_zero (by omega) (by omega))) (Nat.dvd_lcm_left M N) ha)
            (cos_two_pi_div_mono hN (Nat.one_le_iff_ne_zero.mpr (Nat.lcm_ne_zero (by omega) (by omega))) (Nat.dvd_lcm_right M N) hb)⟩
      one_mem' := ⟨1, Nat.le_refl 1, Subalgebra.one_mem _⟩
      add_mem' := by
        rintro a b ⟨M, hM, ha⟩ ⟨N, hN, hb⟩
        exact ⟨Nat.lcm M N, Nat.one_le_iff_ne_zero.mpr (Nat.lcm_ne_zero (by omega) (by omega)),
          Subalgebra.add_mem _
            (cos_two_pi_div_mono hM (Nat.one_le_iff_ne_zero.mpr (Nat.lcm_ne_zero (by omega) (by omega))) (Nat.dvd_lcm_left M N) ha)
            (cos_two_pi_div_mono hN (Nat.one_le_iff_ne_zero.mpr (Nat.lcm_ne_zero (by omega) (by omega))) (Nat.dvd_lcm_right M N) hb)⟩
      zero_mem' := ⟨1, Nat.le_refl 1, Subalgebra.zero_mem _⟩
      neg_mem' := by rintro a ⟨M, hM, ha⟩; exact ⟨M, hM, Subalgebra.neg_mem _ ha⟩
      inv_mem' := by
        rintro a ⟨M, hM, ha⟩
        by_cases h0 : a = 0
        · subst h0; simp only [inv_zero]; exact ⟨1, Nat.le_refl 1, Subalgebra.zero_mem _⟩
        · exact ⟨M, hM, adjoin_cos_is_field M hM a ha h0⟩ }
  constructor
  · intro hr
    have hle : OMA.S_mo_86401_c2.NiceTrigField ≤ U := by
      refine Subfield.closure_le.mpr ?_
      rintro x (⟨k, n, hn, rfl⟩ | ⟨k, n, hn, rfl⟩)
      · refine ⟨4 * n, by omega, ?_⟩
        have heq : (k : ℝ) * Real.pi / (n : ℝ) =
            ((2 * k : ℤ) : ℝ) * (2 * Real.pi / ((4 * n : ℕ) : ℝ)) := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp; ring
        rw [heq]; exact cos_int_mul_mem_adjoin _ (2 * k)
      · refine ⟨4 * n, by omega, ?_⟩
        have heq : (k : ℝ) * Real.pi / (n : ℝ) =
            Real.pi / 2 - (((n : ℤ) - 2 * k : ℤ) : ℝ) * (2 * Real.pi / ((4 * n : ℕ) : ℝ)) := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp; ring
        rw [heq, Real.sin_pi_div_two_sub]
        exact cos_int_mul_mem_adjoin _ ((n : ℤ) - 2 * k)
    exact hle hr
  · rintro ⟨N, hN, hr⟩
    have hcos : Real.cos (2 * Real.pi / (N : ℝ)) ∈ OMA.S_mo_86401_c2.NiceTrigField :=
      Subfield.subset_closure (Or.inl ⟨2, N, by omega, by push_cast; ring⟩)
    let NT : Subalgebra ℚ ℝ :=
      { OMA.S_mo_86401_c2.NiceTrigField with
        algebraMap_mem' := fun q => by
          have hq : algebraMap ℚ ℝ q = (q : ℝ) := rfl
          rw [hq]; exact SubfieldClass.ratCast_mem OMA.S_mo_86401_c2.NiceTrigField q }
    have hsub : Algebra.adjoin ℚ {Real.cos (2 * Real.pi / (N : ℝ))} ≤ NT :=
      Algebra.adjoin_le (fun x hx => by
        simp only [Set.mem_singleton_iff] at hx; subst hx; exact hcos)
    exact hsub hr

private lemma cos_two_pi_div_in_cyclo (N : ℕ) (hN : 1 ≤ N) :
    ((Real.cos (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) ∈
      Algebra.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))} := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hζpow : ζ ^ N = 1 := (Complex.isPrimitiveRoot_exp N (by omega)).pow_eq_one
  have hζinv : ζ⁻¹ = ζ ^ (N - 1) := by
    symm; apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_one_add_one (by omega), hζpow]
  have hζmem : ζ ∈ Algebra.adjoin ℚ {ζ} := Algebra.subset_adjoin rfl
  have hce : ((Real.cos (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) =
      algebraMap ℚ ℂ (1 / 2) * (ζ + ζ ^ (N - 1)) := by
    rw [← hζinv]
    have h1 : ζ = Complex.exp ((2 * Real.pi / (N : ℝ) : ℝ) * Complex.I) := by
      dsimp [ζ]; congr 1; push_cast; ring
    have h2 : ζ⁻¹ = Complex.exp (-((2 * Real.pi / (N : ℝ) : ℝ) * Complex.I)) := by
      rw [h1, ← Complex.exp_neg]
    rw [Complex.ofReal_cos, Complex.cos,
      show -((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I = -(((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) by ring,
      ← h2, ← h1, show algebraMap ℚ ℂ (1 / 2) = (2 : ℂ)⁻¹ by simp]; ring
  rw [hce]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.add_mem _ hζmem (Subalgebra.pow_mem _ hζmem _))

private lemma adjoin_cos_le_cyclo (N : ℕ) (hN : 1 ≤ N) {r : ℝ}
    (hr : r ∈ Algebra.adjoin ℚ {Real.cos (2 * Real.pi / (N : ℝ))}) :
    (r : ℂ) ∈ Algebra.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))} := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hr
  · intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx
    exact cos_two_pi_div_in_cyclo N hN
  · intro q
    rw [show ((algebraMap ℚ ℝ q : ℝ) : ℂ) = algebraMap ℚ ℂ q by simp [eq_ratCast]]
    exact Subalgebra.algebraMap_mem _ q
  · intro x y _ _ hx hy; push_cast; exact Subalgebra.add_mem _ hx hy
  · intro x y _ _ hx hy; push_cast; exact Subalgebra.mul_mem _ hx hy

private lemma re_mem_adjoin_cos_of_mem_cyclo (N : ℕ) {z : ℂ}
    (hz : z ∈ Algebra.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))}) :
    z.re ∈ Algebra.adjoin ℚ {Real.cos (2 * Real.pi / (N : ℝ))} := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hre_pow : ∀ m : ℕ, (ζ ^ m).re = Real.cos ((m : ℝ) * (2 * Real.pi / (N : ℝ))) := fun m => by
    have he : ζ ^ m = Complex.exp ((((m : ℝ) * (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [he, Complex.exp_ofReal_mul_I_re]
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨p, hp⟩ := hz
  have hp' : Polynomial.aeval ζ p = z := hp
  rw [← hp', Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Complex.re_sum]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  have hre : (algebraMap ℚ ℂ (p.coeff i) * ζ ^ i).re = (p.coeff i : ℝ) * (ζ ^ i).re := by
    simp [Complex.mul_re]
  rw [hre, hre_pow]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (p.coeff i))
    (cos_nat_mul_mem_adjoin _ i)

private lemma conj_exp_two_pi_div (N : ℕ) (hN : 1 ≤ N) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (N - 1) := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hpow : ζ ^ N = 1 := (Complex.isPrimitiveRoot_exp N (by omega)).pow_eq_one
  have hinv : ζ ^ (N - 1) = ζ⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_one_add_one (by omega), hpow])
  rw [hinv]
  dsimp [ζ]
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring

private lemma conj_mem_cyclo (N : ℕ) (hN : 1 ≤ N) {z : ℂ}
    (hz : z ∈ Algebra.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))}) :
    starRingEnd ℂ z ∈ Algebra.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))} := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨p, hp⟩ := hz
  have hp' : Polynomial.aeval ζ p = z := hp
  rw [← hp', Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Subalgebra.sum_mem (Algebra.adjoin ℚ {ζ}) fun i _ => ?_
  rw [map_mul, map_pow, conj_exp_two_pi_div N hN,
    show starRingEnd ℂ (algebraMap ℚ ℂ (p.coeff i)) = algebraMap ℚ ℂ (p.coeff i) from
      map_ratCast _ _]
  exact Subalgebra.mul_mem (Algebra.adjoin ℚ {ζ})
    (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem (Algebra.adjoin ℚ {ζ})
      (Subalgebra.pow_mem (Algebra.adjoin ℚ {ζ}) (Algebra.subset_adjoin rfl) _) _)

/-! ### Section 2: Discriminant identity, integer squares, reducible case -/

private lemma disc_identity (a b r₁ r₂ r₃ : ℂ)
    (h : Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X + Polynomial.C b =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃)) :
    4 * a ^ 3 - 27 * b ^ 2 = ((r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) ^ 2 := by
  have hexp : (X - C r₁) * (X - C r₂) * (X - C r₃) =
      X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 + C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * X - C (r₁ * r₂ * r₃) := by
    simp only [map_add, map_mul]; ring
  rw [hexp] at h
  have hc2 : (0 : ℂ) = -(r₁ + r₂ + r₃) := by
    have := congrArg (fun p => p.coeff 2) h
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
    norm_num at this; linear_combination this
  have hc1 : -a = r₁ * r₂ + r₂ * r₃ + r₃ * r₁ := by
    have := congrArg (fun p => p.coeff 1) h
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
    norm_num at this; linear_combination this
  have hc0 : b = -(r₁ * r₂ * r₃) := by
    have := congrArg (fun p => p.coeff 0) h
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
    norm_num at this; linear_combination this
  have ha : a = -(r₁ * r₂ + r₂ * r₃ + r₃ * r₁) := by linear_combination -hc1
  rw [ha, hc0]
  have hs : r₃ = -(r₁ + r₂) := by linear_combination hc2
  rw [hs]; ring

private lemma isSquare_rat_iff_int (n : ℤ) : IsSquare (n : ℚ) ↔ IsSquare n := by
  constructor
  · rintro ⟨q, hq⟩
    have hq2 : q ^ 2 = (n : ℚ) := by rw [sq, ← hq]
    have hden : q.den = 1 := by
      have hnum : (q.num : ℚ) ^ 2 = (n : ℚ) * (q.den : ℚ) ^ 2 := by
        have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
        have := congrArg (fun x => x * (q.den : ℚ) ^ 2) hq2
        rw [← Rat.num_div_den q] at this
        field_simp at this
        linarith
      have hz : q.num ^ 2 = n * (q.den : ℤ) ^ 2 := by exact_mod_cast hnum
      have hdvd : (q.den : ℤ) ∣ q.num ^ 2 := ⟨n * q.den, by linarith⟩
      have hcop : IsCoprime (q.den : ℤ) q.num :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact q.reduced)
      have hu : IsUnit (q.den : ℤ) := (hcop.pow_right (n := 2)).isUnit_of_dvd' (dvd_refl _) hdvd
      have hd1 : (q.den : ℤ) = 1 := by
        rcases Int.isUnit_iff.mp hu with h1 | h1
        · exact h1
        · omega
      exact_mod_cast hd1
    refine ⟨q.num, ?_⟩
    have hqr : q = (q.num : ℚ) := by rw [← Rat.num_div_den q, hden]; simp
    rw [hqr] at hq
    exact_mod_cast hq
  · rintro ⟨k, hk⟩; exact ⟨(k : ℚ), by exact_mod_cast hk⟩

private lemma depressedCubic_natDegree (a b : ℚ) :
    (OMA.S_mo_86401_c2.depressedCubic a b).natDegree = 3 := by
  change (X ^ 3 - C a * X + C b).natDegree = 3
  compute_degree!

private lemma depressedCubic_monic (a b : ℚ) :
    (OMA.S_mo_86401_c2.depressedCubic a b).Monic := by
  change (X ^ 3 - C a * X + C b).Monic
  monicity!

private lemma depressedCubic_reducible_roots (a b : ℚ)
    (hred : ¬ Irreducible (OMA.S_mo_86401_c2.depressedCubic a b))
    (hsq : IsSquare (4 * a ^ 3 - 27 * b ^ 2)) :
    ∀ r : ℂ, r ^ 3 - (a : ℂ) * r + (b : ℂ) = 0 → ∃ q : ℚ, r = (q : ℂ) := by
  set p := OMA.S_mo_86401_c2.depressedCubic a b
  have hdeg : p.natDegree = 3 := depressedCubic_natDegree a b
  have hmon : p.Monic := depressedCubic_monic a b
  have hroot : ∃ r₁ : ℚ, p.eval r₁ = 0 := by
    have hnu : ¬ IsUnit p := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    have h0 : p ≠ 0 := hmon.ne_zero
    rw [irreducible_iff] at hred
    push Not at hred
    obtain ⟨f, g, hfg, hfu, hgu⟩ := hred hnu
    have hf0 : f ≠ 0 := fun hf => h0 (by rw [hfg, hf, zero_mul])
    have hg0 : g ≠ 0 := fun hg => h0 (by rw [hfg, hg, mul_zero])
    have hdsum : f.natDegree + g.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdeg]
    have hfd : 1 ≤ f.natDegree := by
      by_contra h; push Not at h
      exact hfu (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hf0, show f.natDegree = 0 by omega]; rfl))
    have hgd : 1 ≤ g.natDegree := by
      by_contra h; push Not at h
      exact hgu (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hg0, show g.natDegree = 0 by omega]; rfl))
    have hex1 : ∃ h : Polynomial ℚ, h.natDegree = 1 ∧ h ∣ p := by
      by_cases hf1 : f.natDegree = 1
      · exact ⟨f, hf1, g, hfg⟩
      · exact ⟨g, by omega, f, by rw [hfg, mul_comm]⟩
    obtain ⟨h, hh1, q, hq⟩ := hex1
    have hc1 : h.coeff 1 ≠ 0 := by
      have hh0 : h ≠ 0 := by intro he; rw [he] at hh1; simp at hh1
      have := Polynomial.leadingCoeff_ne_zero.mpr hh0
      rwa [Polynomial.leadingCoeff, hh1] at this
    have hh_eq : h = C (h.coeff 1) * X + C (h.coeff 0) := by
      apply Polynomial.ext; intro n
      rcases n with _ | _ | n
      · simp
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < n + 2)]
    refine ⟨-h.coeff 0 / h.coeff 1, ?_⟩
    have hev : h.eval (-h.coeff 0 / h.coeff 1) = 0 := by
      have hev1 : (C (h.coeff 1) * X + C (h.coeff 0)).eval (-h.coeff 0 / h.coeff 1) = 0 := by
        simp only [eval_add, eval_mul, eval_C, eval_X]; field_simp; ring
      rwa [← hh_eq] at hev1
    rw [hq, Polynomial.eval_mul, hev, zero_mul]
  obtain ⟨r₁, hr₁⟩ := hroot
  have hr₁_eq : r₁ ^ 3 - a * r₁ + b = 0 := by
    simpa [p, OMA.S_mo_86401_c2.depressedCubic] using hr₁
  have hfac : ∀ r : ℂ, r ^ 3 - (a : ℂ) * r + (b : ℂ) =
      (r - (r₁ : ℂ)) * (r ^ 2 + (r₁ : ℂ) * r + ((r₁ ^ 2 - a : ℚ) : ℂ)) := fun r => by
    have hb : b = a * r₁ - r₁ ^ 3 := by linarith
    rw [hb]; push_cast; ring
  intro r hr
  rw [hfac, mul_eq_zero] at hr
  rcases hr with h1 | h2
  · exact ⟨r₁, sub_eq_zero.mp h1⟩
  · obtain ⟨d, hd⟩ := hsq
    have hdisc : (3 * r₁ ^ 2 - a) ^ 2 * (4 * a - 3 * r₁ ^ 2) = d ^ 2 := by
      have hb : b = a * r₁ - r₁ ^ 3 := by linarith
      rw [sq, show d ^ 2 = d * d from sq d, ← hd, hb]; ring
    by_cases h3 : 3 * r₁ ^ 2 - a = 0
    · have ha : a = 3 * r₁ ^ 2 := by linarith
      have hfac0 : (r - (r₁ : ℂ)) * (r + 2 * (r₁ : ℂ)) = 0 := by
        rw [ha] at h2; push_cast at h2; linear_combination h2
      rcases mul_eq_zero.mp hfac0 with hr' | hr'
      · exact ⟨r₁, sub_eq_zero.mp hr'⟩
      · exact ⟨-2 * r₁, by push_cast; linear_combination hr'⟩
    · have hD : 4 * a - 3 * r₁ ^ 2 = (d / (3 * r₁ ^ 2 - a)) ^ 2 := by
        field_simp; linear_combination hdisc
      set s : ℚ := d / (3 * r₁ ^ 2 - a)
      have hfac2 : (r - ((-r₁ + s) / 2 : ℚ)) * (r - ((-r₁ - s) / 2 : ℚ)) = 0 := by
        have hcomp : (2 * r + (r₁ : ℂ)) ^ 2 = (s : ℂ) ^ 2 := by
          have hs2 : ((4 * a - 3 * r₁ ^ 2 : ℚ) : ℂ) = (s : ℂ) ^ 2 := by exact_mod_cast hD
          push_cast at hs2 h2
          linear_combination 4 * h2 + hs2
        have : (2 * r + (r₁ : ℂ) - (s : ℂ)) * (2 * r + (r₁ : ℂ) + (s : ℂ)) = 0 := by
          linear_combination hcomp
        push_cast; linear_combination (1 / 4 : ℂ) * this
      rcases mul_eq_zero.mp hfac2 with h3' | h3'
      · exact ⟨(-r₁ + s) / 2, sub_eq_zero.mp h3'⟩
      · exact ⟨(-r₁ - s) / 2, sub_eq_zero.mp h3'⟩

/-! ### Section 3: Eisenstein integers `ℤ[ω]` and cube decomposition -/

private structure EInt where
  re : ℤ
  im : ℤ
deriving DecidableEq

namespace EInt

private lemma ext {x y : EInt} (hr : x.re = y.re) (hi : x.im = y.im) : x = y := by
  cases x; cases y; cases hr; cases hi; rfl

private def omega : EInt := ⟨0, 1⟩
private def normZ (x : EInt) : ℤ := x.re ^ 2 - x.re * x.im + x.im ^ 2
private def normN (x : EInt) : ℕ := (normZ x).toNat
private def conj (x : EInt) : EInt := ⟨x.re - x.im, -x.im⟩

private instance : Zero EInt := ⟨⟨0, 0⟩⟩
private instance : One EInt := ⟨⟨1, 0⟩⟩
private instance : Add EInt := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg EInt := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Sub EInt := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul EInt :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩
private instance : SMul ℕ EInt := ⟨fun n x => ⟨(n : ℤ) * x.re, (n : ℤ) * x.im⟩⟩
private instance : SMul ℤ EInt := ⟨fun n x => ⟨n * x.re, n * x.im⟩⟩
private instance : NatCast EInt := ⟨fun n => ⟨(n : ℤ), 0⟩⟩
private instance : IntCast EInt := ⟨fun n => ⟨n, 0⟩⟩

private lemma zero_re : (0 : EInt).re = 0 := rfl
private lemma zero_im : (0 : EInt).im = 0 := rfl
private lemma one_re : (1 : EInt).re = 1 := rfl
private lemma one_im : (1 : EInt).im = 0 := rfl
private lemma add_re (a b : EInt) : (a + b).re = a.re + b.re := rfl
private lemma add_im (a b : EInt) : (a + b).im = a.im + b.im := rfl
private lemma neg_re (a : EInt) : (-a).re = -a.re := rfl
private lemma neg_im (a : EInt) : (-a).im = -a.im := rfl
private lemma sub_re (a b : EInt) : (a - b).re = a.re - b.re := rfl
private lemma sub_im (a b : EInt) : (a - b).im = a.im - b.im := rfl
private lemma mul_re (a b : EInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
private lemma mul_im (a b : EInt) : (a * b).im = a.re * b.im + a.im * b.re - a.im * b.im := rfl

private instance : CommRing EInt where
  add_assoc a b c := by apply ext <;> simp only [add_re, add_im] <;> ring
  zero_add a := by apply ext <;> simp only [add_re, add_im, zero_re, zero_im] <;> ring
  add_zero a := by apply ext <;> simp only [add_re, add_im, zero_re, zero_im] <;> ring
  add_comm a b := by apply ext <;> simp only [add_re, add_im] <;> ring
  neg_add_cancel a := by apply ext <;> simp only [add_re, add_im, neg_re, neg_im, zero_re, zero_im] <;> ring
  mul_assoc a b c := by apply ext <;> simp only [mul_re, mul_im] <;> ring
  one_mul a := by apply ext <;> simp only [mul_re, mul_im, one_re, one_im] <;> ring
  mul_one a := by apply ext <;> simp only [mul_re, mul_im, one_re, one_im] <;> ring
  left_distrib a b c := by apply ext <;> simp only [add_re, add_im, mul_re, mul_im] <;> ring
  right_distrib a b c := by apply ext <;> simp only [add_re, add_im, mul_re, mul_im] <;> ring
  zero_mul a := by apply ext <;> simp only [mul_re, mul_im, zero_re, zero_im] <;> ring
  mul_zero a := by apply ext <;> simp only [mul_re, mul_im, zero_re, zero_im] <;> ring
  mul_comm a b := by apply ext <;> simp only [mul_re, mul_im] <;> ring
  nsmul := (· • ·)
  zsmul := (· • ·)
  nsmul_zero a := by apply ext <;> change ((0 : ℕ) : ℤ) * _ = 0 <;> simp
  nsmul_succ n a := by apply ext <;> change ((n + 1 : ℕ) : ℤ) * _ = ((n : ℕ) : ℤ) * _ + _ <;> push_cast <;> ring
  zsmul_zero' a := by apply ext <;> change (0 : ℤ) * _ = 0 <;> simp
  zsmul_succ' n a := by apply ext <;> change (Int.ofNat (n + 1)) * _ = (Int.ofNat n) * _ + _ <;> simp [Int.ofNat_eq_coe] <;> ring
  zsmul_neg' n a := by apply ext <;> change (Int.negSucc n) * _ = -(((n + 1 : ℕ) : ℤ) * _) <;> simp [Int.negSucc_eq] <;> ring
  natCast_zero := rfl
  natCast_succ n := by apply ext; · change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; push_cast; rfl
                       · change (0 : ℤ) = 0 + 0; ring
  intCast_ofNat n := rfl
  intCast_negSucc n := by apply ext; · change Int.negSucc n = -((n + 1 : ℕ) : ℤ); rfl
                          · change (0 : ℤ) = -(0 : ℤ); ring

private lemma normZ_nonneg (x : EInt) : 0 ≤ normZ x := by
  dsimp [normZ]; nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]

private lemma normZ_eq_zero_iff (x : EInt) : normZ x = 0 ↔ x = 0 := by
  constructor
  · intro h; dsimp [normZ] at h
    have hi : x.im = 0 := by nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]
    have hr : x.re = 0 := by nlinarith
    exact ext hr hi
  · rintro rfl; rfl

private lemma normZ_mul (x y : EInt) : normZ (x * y) = normZ x * normZ y := by
  show (x.re * y.re - x.im * y.im) ^ 2 -
      (x.re * y.re - x.im * y.im) * (x.re * y.im + x.im * y.re - x.im * y.im) +
      (x.re * y.im + x.im * y.re - x.im * y.im) ^ 2 =
    (x.re ^ 2 - x.re * x.im + x.im ^ 2) * (y.re ^ 2 - y.re * y.im + y.im ^ 2)
  ring

private lemma normN_eq_zero_iff (x : EInt) : normN x = 0 ↔ x = 0 := by
  rw [normN, ← normZ_eq_zero_iff]; have := normZ_nonneg x; omega

private lemma normN_mul (x y : EInt) : normN (x * y) = normN x * normN y := by
  rw [normN, normN, normN, normZ_mul, Int.toNat_mul (normZ_nonneg x) (normZ_nonneg y)]

private lemma normZ_coe_nat (n : ℕ) : normZ (n : EInt) = (n : ℤ) ^ 2 := by
  show (n : ℤ) ^ 2 - (n : ℤ) * 0 + 0 ^ 2 = (n : ℤ) ^ 2; ring

private lemma normN_coe_nat (n : ℕ) : normN (n : EInt) = n ^ 2 := by
  rw [normN, normZ_coe_nat, show (n : ℤ) ^ 2 = ((n ^ 2 : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast]

private lemma mul_conj (x : EInt) : x * conj x = (normZ x : EInt) := by
  apply ext
  · show x.re * (x.re - x.im) - x.im * (-x.im) = x.re ^ 2 - x.re * x.im + x.im ^ 2; ring
  · show x.re * (-x.im) + x.im * (x.re - x.im) - x.im * (-x.im) = 0; ring

private def conjHom : EInt →+* EInt where
  toFun := conj
  map_one' := by apply ext <;> decide
  map_mul' x y := by
    apply ext
    · show (x.re * y.re - x.im * y.im) - (x.re * y.im + x.im * y.re - x.im * y.im) =
        (x.re - x.im) * (y.re - y.im) - (-x.im) * (-y.im); ring
    · show -(x.re * y.im + x.im * y.re - x.im * y.im) =
        (x.re - x.im) * (-y.im) + (-x.im) * (y.re - y.im) - (-x.im) * (-y.im); ring
  map_zero' := by apply ext <;> decide
  map_add' x y := ext
    (by show (x.re + y.re) - (x.im + y.im) = (x.re - x.im) + (y.re - y.im); ring)
    (by show -(x.im + y.im) = -x.im + -y.im; ring)

private lemma conj_mul (x y : EInt) : conj (x * y) = conj x * conj y := map_mul conjHom x y
private lemma conj_pow (x : EInt) (k : ℕ) : conj (x ^ k) = conj x ^ k := map_pow conjHom x k
private lemma conj_conj (x : EInt) : conj (conj x) = x := by apply ext <;> dsimp [conj] <;> ring
private lemma normZ_conj (x : EInt) : normZ (conj x) = normZ x := by dsimp [normZ, conj]; ring
private lemma normN_conj (x : EInt) : normN (conj x) = normN x := by rw [normN, normN, normZ_conj]
private lemma conj_intCast (n : ℤ) : conj (n : EInt) = (n : EInt) := by
  apply ext
  · show n - 0 = n; ring
  · show -(0 : ℤ) = 0; ring
private lemma conj_natCast (n : ℕ) : conj (n : EInt) = (n : EInt) := by
  simpa using conj_intCast (n : ℤ)

private instance : IsDomain EInt := by
  haveI : Nontrivial EInt := ⟨⟨0, 1, by decide⟩⟩
  haveI : NoZeroDivisors EInt :=
    ⟨fun {a b} h => by
      have hn : normN a * normN b = 0 := by rw [← normN_mul, h]; rfl
      rcases mul_eq_zero.mp hn with ha | hb
      · exact Or.inl ((normN_eq_zero_iff a).mp ha)
      · exact Or.inr ((normN_eq_zero_iff b).mp hb)⟩
  exact NoZeroDivisors.to_isDomain EInt

private lemma isUnit_iff_normN_eq_one (x : EInt) : IsUnit x ↔ normN x = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h := congrArg normN u.mul_inv
    rw [normN_mul, show normN (1 : EInt) = 1 from rfl] at h
    exact Nat.eq_one_of_mul_eq_one_right h
  · intro hn
    have hz : normZ x = 1 := by have := normZ_nonneg x; dsimp [normN] at hn; omega
    refine ⟨⟨x, conj x, by rw [mul_conj, hz]; rfl, by rw [mul_comm, mul_conj, hz]; rfl⟩, rfl⟩

private lemma unit_eq_pm_omega_pow (u : EIntˣ) :
    ∃ k : Fin 3, (u : EInt) = omega ^ (k : ℕ) ∨ (u : EInt) = -(omega ^ (k : ℕ)) := by
  have hn : normZ (u : EInt) = 1 := by
    have h1 := (isUnit_iff_normN_eq_one (u : EInt)).mp u.isUnit
    have := normZ_nonneg (u : EInt); dsimp [normN] at h1; omega
  set a := (u : EInt).re
  set b := (u : EInt).im
  have hsq : (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 := by dsimp [normZ] at hn; nlinarith
  have hb_sq : b ^ 2 ≤ 1 := by nlinarith
  have hb_bd : b = -1 ∨ b = 0 ∨ b = 1 := by
    have h1 : -1 ≤ b := by nlinarith
    have h2 : b ≤ 1 := by nlinarith
    omega
  have hcases : (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨
      (a = 0 ∧ b = -1) ∨ (a = -1 ∧ b = -1) ∨ (a = 1 ∧ b = 1) := by
    rcases hb_bd with hb | hb | hb <;> rw [hb] at hsq
    · have : (2 * a) * (2 * a + 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0 <;> omega
    · have : (a - 1) * (a + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0 <;> omega
    · have : (2 * a - 2) * (2 * a) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0 <;> omega
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨0, Or.inl (ext ha hb)⟩
  · exact ⟨0, Or.inr (ext ha hb)⟩
  · exact ⟨1, Or.inl (ext ha hb)⟩
  · exact ⟨1, Or.inr (ext ha hb)⟩
  · exact ⟨2, Or.inl (ext (by change a = -1; exact ha) (by change b = -1; exact hb))⟩
  · exact ⟨2, Or.inr (ext (by change a = 1; exact ha) (by change b = 1; exact hb))⟩

private def divPair (a b : EInt) : EInt :=
  let D := normZ b
  let P := a.re * (b.re - b.im) + a.im * b.im
  let Q := a.im * b.re - a.re * b.im
  ⟨(2 * P + D) / (2 * D), (2 * Q + D) / (2 * D)⟩

private lemma normZ_sub_divPair_mul_lt (a b : EInt) (hb : b ≠ 0) :
    normZ (a - divPair a b * b) < normZ b := by
  set D := normZ b
  have hD : 0 < D := lt_of_le_of_ne (normZ_nonneg b) (Ne.symm (mt (normZ_eq_zero_iff b).mp hb))
  set P := a.re * (b.re - b.im) + a.im * b.im
  set Q := a.im * b.re - a.re * b.im
  set m := (2 * P + D) / (2 * D)
  set n := (2 * Q + D) / (2 * D)
  have hm_lo : 2 * D * m ≤ 2 * P + D := by
    have hrem := Int.emod_nonneg (2 * P + D) (by omega : 2 * D ≠ 0)
    have hdiv := Int.emod_add_mul_ediv (2 * P + D) (2 * D)
    nlinarith
  have hm_hi : 2 * P + D < 2 * D * (m + 1) := by
    have := Int.emod_lt_of_pos (2 * P + D) (by omega : 0 < 2 * D)
    have hdiv := Int.emod_add_mul_ediv (2 * P + D) (2 * D)
    nlinarith
  have hn_lo : 2 * D * n ≤ 2 * Q + D := by
    have hrem := Int.emod_nonneg (2 * Q + D) (by omega : 2 * D ≠ 0)
    have hdiv := Int.emod_add_mul_ediv (2 * Q + D) (2 * D)
    nlinarith
  have hn_hi : 2 * Q + D < 2 * D * (n + 1) := by
    have := Int.emod_lt_of_pos (2 * Q + D) (by omega : 0 < 2 * D)
    have hdiv := Int.emod_add_mul_ediv (2 * Q + D) (2 * D)
    nlinarith
  set u := 2 * (P - D * m)
  set v := 2 * (Q - D * n)
  have hu_sq : u ^ 2 ≤ D ^ 2 := by nlinarith
  have hv_sq : v ^ 2 ≤ D ^ 2 := by nlinarith
  have huv : -u * v ≤ D ^ 2 := by nlinarith [sq_nonneg (u + v), sq_nonneg (u - v)]
  have hmul : (a - divPair a b * b) * conj b = ⟨P - D * m, Q - D * n⟩ := by
    have h1 : a * conj b = ⟨P, Q⟩ := by
      apply ext
      · show a.re * (b.re - b.im) - a.im * (-b.im) = P; dsimp [P]; ring
      · show a.re * (-b.im) + a.im * (b.re - b.im) - a.im * (-b.im) = Q; dsimp [Q]; ring
    rw [sub_mul, h1, mul_assoc, mul_conj]
    apply ext
    · show P - (m * D - n * 0) = P - D * m; ring
    · show Q - (m * 0 + n * D - n * 0) = Q - D * n; ring
  have hnorm_prod : 4 * normZ ((a - divPair a b * b) * conj b) = u ^ 2 - u * v + v ^ 2 := by
    rw [hmul]
    show 4 * ((P - D * m) ^ 2 - (P - D * m) * (Q - D * n) + (Q - D * n) ^ 2) =
      u ^ 2 - u * v + v ^ 2
    dsimp [u, v]; ring
  rw [normZ_mul, normZ_conj] at hnorm_prod
  nlinarith

private noncomputable instance : EuclideanDomain EInt where
  quotient a b := if b = 0 then 0 else divPair a b
  quotient_zero a := by simp
  remainder a b := a - (if b = 0 then 0 else divPair a b) * b
  quotient_mul_add_remainder_eq a b := by ring
  r a b := normN a < normN b
  r_wellFounded := InvImage.wf normN Nat.lt_wfRel.wf
  remainder_lt a b hb := by
    change normN (a - (if b = 0 then 0 else divPair a b) * b) < normN b
    simp only [hb, ↓reduceIte]
    have h := normZ_sub_divPair_mul_lt a b hb
    have h1 := normZ_nonneg (a - divPair a b * b)
    have h2 := normZ_nonneg b
    dsimp [normN]; omega
  mul_left_not_lt a b hb := by
    change ¬ normN (a * b) < normN a
    rw [normN_mul]
    have hb1 : 1 ≤ normN b := Nat.one_le_iff_ne_zero.mpr (mt (normN_eq_zero_iff b).mp hb)
    exact not_lt_of_ge (Nat.le_mul_of_pos_right (normN a) hb1)

private noncomputable def toComplex (w : ℂ) (hw : w ^ 2 + w + 1 = 0) : EInt →+* ℂ where
  toFun x := (x.re : ℂ) + (x.im : ℂ) * w
  map_one' := by show ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * w = 1; simp
  map_mul' x y := by
    show ((x.re * y.re - x.im * y.im : ℤ) : ℂ) +
        ((x.re * y.im + x.im * y.re - x.im * y.im : ℤ) : ℂ) * w =
      ((x.re : ℂ) + (x.im : ℂ) * w) * ((y.re : ℂ) + (y.im : ℂ) * w)
    push_cast
    linear_combination -(x.im : ℂ) * (y.im : ℂ) * hw
  map_zero' := by show ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * w = 0; simp
  map_add' x y := by
    show ((x.re + y.re : ℤ) : ℂ) + ((x.im + y.im : ℤ) : ℂ) * w =
      ((x.re : ℂ) + (x.im : ℂ) * w) + ((y.re : ℂ) + (y.im : ℂ) * w)
    push_cast; ring

private lemma toComplex_injective {w : ℂ} (hw : w ^ 2 + w + 1 = 0) (hwim : w.im ≠ 0) :
    Function.Injective (toComplex w hw) := by
  intro x y h
  have hsub : ((x.re - y.re : ℤ) : ℂ) + ((x.im - y.im : ℤ) : ℂ) * w = 0 := by
    have h0 : toComplex w hw x - toComplex w hw y = 0 := sub_eq_zero.mpr h
    push_cast; dsimp [toComplex] at h0; linear_combination h0
  have him : ((x.im - y.im : ℤ) : ℝ) * w.im = 0 := by
    have h0 := congrArg Complex.im hsub
    simpa [Complex.add_im, Complex.mul_im] using h0
  have hy : x.im = y.im := by
    have h1 : ((x.im - y.im : ℤ) : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hwim
    have h2 : x.im - y.im = 0 := by exact_mod_cast h1
    omega
  have hx : x.re = y.re := by
    have h0 := congrArg Complex.re hsub
    have h1 : ((x.re - y.re : ℤ) : ℝ) = 0 := by
      rw [hy] at h0; simpa [Complex.add_re, Complex.mul_re] using h0
    have h2 : x.re - y.re = 0 := by exact_mod_cast h1
    omega
  exact ext hx hy

private lemma toComplex_conj {w : ℂ} (hw : w ^ 2 + w + 1 = 0) (hconj : starRingEnd ℂ w = w ^ 2)
    (x : EInt) : starRingEnd ℂ (toComplex w hw x) = toComplex w hw (conj x) := by
  dsimp [toComplex, conj]
  simp only [map_add, map_intCast, map_mul, hconj]
  push_cast; linear_combination (x.im : ℂ) * hw

private lemma isPrime_of_normN_prime {pr : EInt} (hp : Nat.Prime (normN pr)) : Prime pr := by
  have hirr : Irreducible pr :=
    ⟨by rw [isUnit_iff_normN_eq_one]; exact hp.ne_one, fun a b hab => by
      have hn : normN a * normN b = normN pr := by rw [← normN_mul, ← hab]
      rcases hp.eq_one_or_self_of_dvd (normN a) ⟨normN b, hn.symm⟩ with h1 | h2
      · exact Or.inl ((isUnit_iff_normN_eq_one a).mpr h1)
      · exact Or.inr ((isUnit_iff_normN_eq_one b).mpr (by nlinarith [hp.pos]))⟩
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

private lemma prime_split_info {pr : EInt} (hpr : Prime pr) (hnot : ¬ pr ∣ conj pr) :
    ∃ p : ℕ, Nat.Prime p ∧ p % 3 = 1 ∧ normN pr = p ∧ (p : EInt) = pr * conj pr := by
  have hpr0 : pr ≠ 0 := hpr.ne_zero
  have hNpos : 1 < normN pr := by
    have h0 : normN pr ≠ 0 := mt (normN_eq_zero_iff pr).mp hpr0
    have h1 : normN pr ≠ 1 := mt (isUnit_iff_normN_eq_one pr).mpr hpr.not_isUnit
    omega
  have hdvdN : pr ∣ (normN pr : EInt) := by
    have h1 : (normZ pr : EInt) = (normN pr : EInt) := by
      congr 1; exact (Int.toNat_of_nonneg (normZ_nonneg pr)).symm
    exact ⟨conj pr, by rw [← h1, mul_conj]⟩
  have hrec : ∀ m : ℕ, m ≠ 0 → pr ∣ (m : EInt) → ∃ p : ℕ, Nat.Prime p ∧ pr ∣ (p : EInt) := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro hm hdm
      by_cases hm1 : m = 1
      · subst hm1; exact absurd (isUnit_of_dvd_one hdm) hpr.not_isUnit
      · obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
        obtain ⟨t, ht⟩ := hqm
        have hmul : (m : EInt) = (q : EInt) * (t : EInt) := by rw [ht, Nat.cast_mul]
        rw [hmul] at hdm
        rcases hpr.dvd_or_dvd hdm with h1 | h2
        · exact ⟨q, hq, h1⟩
        · have ht0 : t ≠ 0 := by rintro rfl; simp at ht; exact hm ht
          have hlt : t < m := by rw [ht]; have : 1 ≤ t := Nat.pos_of_ne_zero ht0; nlinarith [hq.two_le]
          exact ih t hlt ht0 h2
  obtain ⟨p, hp, hprp⟩ := hrec (normN pr) (by omega) hdvdN
  have hcprp : conj pr ∣ (p : EInt) := by
    obtain ⟨c, hc⟩ := hprp
    exact ⟨conj c, by rw [show (p : EInt) = conj (p : EInt) from (conj_natCast p).symm, hc, conj_mul]⟩
  have hcop : IsCoprime pr (conj pr) := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    set g := EuclideanDomain.gcd pr (conj pr)
    obtain ⟨k, hk⟩ := EuclideanDomain.gcd_dvd_left pr (conj pr)
    rcases hpr.irreducible.isUnit_or_isUnit hk with hgu | hku
    · exact hgu
    · exfalso; apply hnot
      have hpg : pr ∣ g := ⟨(hku.unit⁻¹ : EIntˣ), by
        rw [hk, mul_assoc, show k * ↑(hku.unit⁻¹) = 1 from hku.unit.mul_inv, mul_one]⟩
      exact hpg.trans (EuclideanDomain.gcd_dvd_right pr (conj pr))
  have hpp : pr * conj pr ∣ (p : EInt) := hcop.mul_dvd hprp hcprp
  have hnp : normN pr ∣ p := by
    obtain ⟨k, hk⟩ := hpp
    have hnorm := congrArg normN hk
    rw [normN_coe_nat, normN_mul, normN_mul, normN_conj] at hnorm
    exact (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp ⟨normN k, by nlinarith⟩
  have hnp_eq : normN pr = p :=
    (hp.eq_one_or_self_of_dvd (normN pr) hnp).resolve_left (by omega)
  have hp_eq : (p : EInt) = pr * conj pr := by
    rw [← hnp_eq]
    have h1 : (normZ pr : EInt) = (normN pr : EInt) := by
      congr 1; exact (Int.toNat_of_nonneg (normZ_nonneg pr)).symm
    rw [← h1, mul_conj]
  have hp_ne3 : p ≠ 3 := by
    rintro rfl
    have hsum : pr.re ^ 2 - pr.re * pr.im + pr.im ^ 2 = 3 := by
      have h1 : (normN pr : ℤ) = normZ pr := Int.toNat_of_nonneg (normZ_nonneg pr)
      dsimp [normZ] at h1; omega
    have hsq : (2 * pr.re - pr.im) ^ 2 + 3 * pr.im ^ 2 = 12 := by nlinarith
    have hbi : pr.im = -2 ∨ pr.im = -1 ∨ pr.im = 0 ∨ pr.im = 1 ∨ pr.im = 2 := by
      have h1 : -2 ≤ pr.im := by nlinarith
      have h2 : pr.im ≤ 2 := by nlinarith
      omega
    have hcases : (pr.re = 1 ∧ pr.im = -1) ∨ (pr.re = -1 ∧ pr.im = 1) ∨
        (pr.re = 2 ∧ pr.im = 1) ∨ (pr.re = -2 ∧ pr.im = -1) ∨
        (pr.re = 1 ∧ pr.im = 2) ∨ (pr.re = -1 ∧ pr.im = -2) := by
      rcases hbi with hi | hi | hi | hi | hi <;> rw [hi] at hsq
      · have : (2 * pr.re + 2) ^ 2 = 0 := by linarith
        have : 2 * pr.re + 2 = 0 := by nlinarith
        omega
      · have : (2 * pr.re - 2) * (2 * pr.re + 4) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0 <;> omega
      · have h3eq : pr.re ^ 2 = 3 := by linarith
        have h1 : -1 ≤ pr.re := by nlinarith
        have h2 : pr.re ≤ 1 := by nlinarith
        have hrc : pr.re = -1 ∨ pr.re = 0 ∨ pr.re = 1 := by omega
        rcases hrc with hr | hr | hr <;> rw [hr] at h3eq <;> norm_num at h3eq
      · have : (2 * pr.re - 4) * (2 * pr.re + 2) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0 <;> omega
      · have : (2 * pr.re - 2) ^ 2 = 0 := by linarith
        have : 2 * pr.re - 2 = 0 := by nlinarith
        omega
    apply hnot
    rcases hcases with ⟨r, i⟩ | ⟨r, i⟩ | ⟨r, i⟩ | ⟨r, i⟩ | ⟨r, i⟩ | ⟨r, i⟩
    · exact ⟨⟨1, 1⟩, ext (by simp [mul_re, conj, r, i]) (by simp [mul_im, conj, r, i])⟩
    · exact ⟨⟨1, 1⟩, ext (by simp [mul_re, conj, r, i]) (by simp [mul_im, conj, r, i])⟩
    · exact ⟨⟨0, -1⟩, ext (by simp [mul_re, conj, r, i]) (by simp [mul_im, conj, r, i])⟩
    · exact ⟨⟨0, -1⟩, ext (by simp [mul_re, conj, r, i]) (by simp [mul_im, conj, r, i])⟩
    · exact ⟨⟨-1, 0⟩, ext (by simp [mul_re, conj, r, i]) (by simp [mul_im, conj, r, i])⟩
    · exact ⟨⟨-1, 0⟩, ext (by simp [mul_re, conj, r, i]) (by simp [mul_im, conj, r, i])⟩
  have hp_mod : p % 3 = 1 := by
    haveI : Fact p.Prime := ⟨hp⟩
    have hnorm : (pr.re : ℤ) ^ 2 - pr.re * pr.im + pr.im ^ 2 = (p : ℤ) := by
      have h1 : (normN pr : ℤ) = normZ pr := Int.toNat_of_nonneg (normZ_nonneg pr)
      dsimp [normZ] at h1; omega
    have hndvd : ¬ (p : ℤ) ∣ pr.im := by
      intro ⟨t, ht⟩
      have hpr : (p : ℤ) ∣ pr.re ^ 2 := ⟨1 + pr.re * t - p * t ^ 2, by rw [ht] at hnorm; nlinarith⟩
      obtain ⟨s, hs⟩ := Int.prime_iff_natAbs_prime.mpr (by simpa using hp) |>.dvd_of_dvd_pow hpr
      have hp2 : p ^ 2 ∣ p := by
        have : (p : ℤ) ^ 2 ∣ (p : ℤ) := ⟨s ^ 2 - s * t + t ^ 2, by rw [hs, ht] at hnorm; nlinarith⟩
        exact_mod_cast this
      have := Nat.le_of_dvd hp.pos hp2; nlinarith [hp.two_le]
    have hv0 : (pr.im : ZMod p) ≠ 0 := fun h0 =>
      hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd pr.im p).mp h0)
    set x : ZMod p := -(pr.re : ZMod p) * (pr.im : ZMod p)⁻¹
    have hquad : x ^ 2 + x + 1 = 0 := by
      have h0 : ((pr.re ^ 2 - pr.re * pr.im + pr.im ^ 2 : ℤ) : ZMod p) = 0 := by
        rw [hnorm, ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast at h0; dsimp [x]; field_simp; linear_combination h0
    have hcube : x ^ 3 = 1 := by linear_combination (x - 1) * hquad
    have hx_ne1 : x ≠ 1 := by
      intro h1; rw [h1] at hquad
      have h3 : (3 : ZMod p) = 0 := by linear_combination hquad
      have h3d : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
      exact hp_ne3 ((Nat.prime_three.eq_one_or_self_of_dvd p h3d).resolve_left hp.ne_one)
    have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hquad; norm_num at hquad
    have hord : orderOf (Units.mk0 x hx0) = 3 :=
      orderOf_eq_prime (by ext; exact hcube) (fun h1 => hx_ne1 (congrArg Units.val h1))
    have hdvd : 3 ∣ p - 1 := by
      have := orderOf_dvd_card (x := Units.mk0 x hx0)
      rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hp] at this
      exact this
    have := hp.two_le; omega
  exact ⟨p, hp, hp_mod, hnp_eq, hp_eq⟩

/-! ### Cubic Gauss sum for a prime `p ≡ 1 (mod 3)` -/

private noncomputable def ωC : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
private lemma ωC_prim : IsPrimitiveRoot ωC 3 := Complex.isPrimitiveRoot_exp 3 (by omega)
private lemma ωC_cube : ωC ^ 3 = 1 := ωC_prim.pow_eq_one
private lemma ωC_ne_one : ωC ≠ 1 := ωC_prim.ne_one (by omega)
private lemma ωC_sq_add : ωC ^ 2 + ωC + 1 = 0 :=
  (mul_eq_zero.mp (by linear_combination ωC_cube : (ωC - 1) * (ωC ^ 2 + ωC + 1) = 0)).resolve_left
    (sub_ne_zero.mpr ωC_ne_one)

private lemma ωC_im_ne_zero : ωC.im ≠ 0 := by
  have h : ωC = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    dsimp [ωC]; congr 1; push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_im]
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'

private lemma ωC_conj : starRingEnd ℂ ωC = ωC ^ 2 := by
  have h : ωC = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    dsimp [ωC]; congr 1; push_cast; ring
  rw [h, ← Complex.exp_conj, ← Complex.exp_nat_mul]
  rw [show (starRingEnd ℂ) (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      (2 : ℂ) * (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) + -(2 * Real.pi * Complex.I) by
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring,
    show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num,
    Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]

private lemma toComplex_ωC_injective : Function.Injective (toComplex ωC ωC_sq_add) :=
  toComplex_injective ωC_sq_add ωC_im_ne_zero

private lemma mem_eint_of_mem_adjoin_ωC {z : ℂ} (hz : z ∈ Algebra.adjoin ℤ {ωC}) :
    ∃ x : EInt, toComplex ωC ωC_sq_add x = z := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · intro y hy; simp only [Set.mem_singleton_iff] at hy; subst hy
    exact ⟨omega, by simp [toComplex, omega]⟩
  · intro n; exact ⟨(n : EInt), by simp [toComplex]⟩
  · rintro a b _ _ ⟨xa, rfl⟩ ⟨xb, rfl⟩; exact ⟨xa + xb, map_add _ xa xb⟩
  · rintro a b _ _ ⟨xa, rfl⟩ ⟨xb, rfl⟩; exact ⟨xa * xb, map_mul _ xa xb⟩

private lemma exists_cubic_gaussSum (p : ℕ) (hp : Nat.Prime p) (hmod : p % 3 = 1) :
    ∃ (J : EInt) (g : ℂ),
      J * conj J = (p : EInt) ∧
      g ^ 3 = (p : ℂ) * toComplex ωC ωC_sq_add J ∧
      g ∈ Algebra.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / ((3 * p : ℕ) : ℂ))} ∧
      g ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_u : orderOf u = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have h3dvd : 3 ∣ p - 1 := by omega
  have hex_nat : ∀ v : (ZMod p)ˣ, ∃ n : ℕ, u ^ n = v := fun v => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hu v)
    have hm := Int.emod_nonneg k (by have := hp.two_le; omega : (p - 1 : ℤ) ≠ 0)
    refine ⟨(k % (p - 1 : ℤ)).toNat, ?_⟩
    rw [← hk, ← zpow_natCast, Int.toNat_of_nonneg hm, zpow_eq_zpow_iff_modEq, hord_u]
    have hc : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by have := hp.two_le; omega
    rw [hc]; exact Int.mod_modEq k ((p : ℤ) - 1)
  have hwell : ∀ m n : ℕ, u ^ m = u ^ n → ωC ^ m = ωC ^ n := fun m n hmn => by
    rw [pow_eq_pow_iff_modEq, hord_u] at hmn
    rw [show ωC ^ m = ωC ^ (m % 3) by
        conv_lhs => rw [← Nat.div_add_mod m 3, pow_add, pow_mul, ωC_cube, one_pow, one_mul],
      show ωC ^ n = ωC ^ (n % 3) by
        conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, ωC_cube, one_pow, one_mul]]
    exact congrArg (ωC ^ ·) (Nat.ModEq.of_dvd h3dvd hmn)
  let eHom : (ZMod p)ˣ →* ℂˣ :=
    { toFun := fun v => Units.mk0 (ωC ^ (hex_nat v).choose) (pow_ne_zero _ (ωC_prim.ne_zero (by omega)))
      map_one' := by
        ext; dsimp
        exact hwell (hex_nat 1).choose 0 (by simpa using (hex_nat 1).choose_spec)
      map_mul' := fun a b => by
        ext; dsimp
        rw [← pow_add]
        exact hwell (hex_nat (a * b)).choose ((hex_nat a).choose + (hex_nat b).choose)
          (by rw [pow_add, (hex_nat a).choose_spec, (hex_nat b).choose_spec,
            (hex_nat (a * b)).choose_spec]) }
  let χ : MulChar (ZMod p) ℂ := MulChar.ofUnitHom eHom
  have hχ_u : χ u = ωC := by
    rw [show χ u = (eHom u : ℂ) from MulChar.ofUnitHom_coe eHom u]
    dsimp [eHom]
    simpa using hwell (hex_nat u).choose 1 (by simpa using (hex_nat u).choose_spec)
  have hχ_ord : orderOf χ = 3 := by
    refine orderOf_eq_prime ?_ ?_
    · ext x
      rw [MulChar.pow_apply_coe, MulChar.ofUnitHom_coe, MulChar.one_apply_coe]
      dsimp [eHom]; rw [← pow_mul, mul_comm, pow_mul, ωC_cube, one_pow]
    · intro h1; exact ωC_ne_one (hχ_u ▸ by rw [h1]; simp)
  have hχ_ne1 : χ ≠ 1 := fun h => by rw [h, orderOf_one] at hχ_ord; omega
  have hχ_sq_ne1 : χ * χ ≠ 1 := fun h => by
    have hd : orderOf χ ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; exact h)
    rw [hχ_ord] at hd; omega
  have hχ_neg1 : χ (-1) = 1 := by
    have h2 : χ (-1) ^ 2 = 1 := by rw [← map_pow, show (-1 : ZMod p) ^ 2 = 1 by ring, map_one]
    have h3 : χ (-1) ^ 3 = 1 := by
      have hpow : χ ^ 3 = 1 := by rw [← hχ_ord]; exact pow_orderOf_eq_one χ
      have h := congrArg (fun f : MulChar (ZMod p) ℂ => f ((-1 : (ZMod p)ˣ) : ZMod p)) hpow
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe] at h; simpa using h
    have hne : χ (-1) ≠ 0 := fun h0 => by rw [h0] at h2; norm_num at h2
    calc χ (-1) = χ (-1) ^ 3 / χ (-1) ^ 2 := by field_simp
      _ = 1 := by rw [h3, h2]; norm_num
  set ζp : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hζp : IsPrimitiveRoot ζp p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  let ψ : AddChar (ZMod p) ℂ :=
    { toFun := fun x => ζp ^ x.val
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by
        rw [← pow_add, ZMod.val_add]
        conv_rhs => rw [← Nat.div_add_mod (x.val + y.val) p, pow_add, pow_mul,
          hζp.pow_eq_one, one_pow, one_mul] }
  have hψ_prim : ψ.IsPrimitive := by
    intro a ha h1
    have hv : ψ (a * 1) = 1 := by
      have : ψ.mulShift a 1 = 1 := by rw [h1]; rfl
      simpa [AddChar.mulShift_apply] using this
    simp only [mul_one, ψ, AddChar.coe_mk, OneHom.coe_mk] at hv
    have hd : p ∣ a.val := (hζp.pow_eq_one_iff_dvd a.val).mp hv
    exact ha ((ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt hd a.val_lt))
  set g : ℂ := gaussSum χ ψ
  have hgp : g ^ 3 = (p : ℂ) * jacobiSum χ χ := by
    have h := gaussSum_pow_eq_prod_jacobiSum (χ := χ) (ψ := ψ) (by rw [hχ_ord]; omega) hψ_prim
    rw [hχ_ord, hχ_neg1, one_mul, ZMod.card] at h
    simpa [Finset.prod_Ico_succ_top] using h
  have hJ_mem : jacobiSum χ χ ∈ Algebra.adjoin ℤ {ωC} :=
    jacobiSum_mem_algebraAdjoin_of_pow_eq_one
      (by rw [← hχ_ord]; exact pow_orderOf_eq_one χ)
      (by rw [← hχ_ord]; exact pow_orderOf_eq_one χ) ωC_prim
  obtain ⟨J, hJ⟩ := mem_eint_of_mem_adjoin_ωC hJ_mem
  have hJnorm_C : toComplex ωC ωC_sq_add (J * conj J) = ((p : ℕ) : ℂ) := by
    rw [map_mul, ← toComplex_conj ωC_sq_add ωC_conj, hJ]
    have hconjJ : starRingEnd ℂ (jacobiSum χ χ) = jacobiSum χ⁻¹ χ⁻¹ := by
      simp only [jacobiSum, map_sum, map_mul]
      refine Finset.sum_congr rfl fun x _ => by rw [show (starRingEnd ℂ) (χ x) = star (χ x) from rfl, show (starRingEnd ℂ) (χ (1 - x)) = star (χ (1 - x)) from rfl, MulChar.star_apply', MulChar.star_apply']
    rw [hconjJ]
    have := jacobiSum_mul_jacobiSum_inv (F := ZMod p) (F' := ℂ)
      (by rw [ringChar.eq_zero, ZMod.ringChar_zmod_n p]; exact Ne.symm hp.ne_zero)
      hχ_ne1 hχ_ne1 hχ_sq_ne1
    simpa [ZMod.card] using this
  have hJnorm : J * conj J = (p : EInt) :=
    toComplex_ωC_injective (by simpa [toComplex] using hJnorm_C)
  have hg_mem : g ∈ Algebra.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / ((3 * p : ℕ) : ℂ))} := by
    set ζ3p : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((3 * p : ℕ) : ℂ))
    let A3p : Subalgebra ℚ ℂ := Algebra.adjoin ℚ {ζ3p}
    have hζ3p_mem : ζ3p ∈ A3p := Algebra.subset_adjoin rfl
    have hω_mem : ωC ∈ A3p := by
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have harg : (p : ℂ) * (2 * Real.pi * Complex.I / ((3 * p : ℕ) : ℂ)) =
          2 * Real.pi * Complex.I / 3 := by rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp
      rw [show ωC = ζ3p ^ p by dsimp [ωC, ζ3p]; rw [← harg, Complex.exp_nat_mul]]
      exact A3p.pow_mem hζ3p_mem p
    have hζp_mem : ζp ∈ A3p := by
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have harg : (3 : ℂ) * (2 * Real.pi * Complex.I / ((3 * p : ℕ) : ℂ)) =
          2 * Real.pi * Complex.I / (p : ℂ) := by rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp
      rw [show ζp = ζ3p ^ 3 by dsimp [ζp, ζ3p]; rw [← Complex.exp_nat_mul]; congr 1; exact harg.symm]
      exact A3p.pow_mem hζ3p_mem 3
    refine A3p.sum_mem fun x _ => A3p.mul_mem ?_ (A3p.pow_mem hζp_mem x.val)
    by_cases hx : x = 0
    · rw [hx, MulChar.map_zero]; exact A3p.zero_mem
    · lift x to (ZMod p)ˣ using isUnit_iff_ne_zero.mpr hx
      have h3 : χ (x : ZMod p) ^ 3 = 1 := by
        have hpow : χ ^ 3 = 1 := by rw [← hχ_ord]; exact pow_orderOf_eq_one χ
        have h := congrArg (fun f : MulChar (ZMod p) ℂ => f (x : ZMod p)) hpow
        rw [MulChar.pow_apply_coe, MulChar.one_apply_coe] at h; simpa using h
      obtain ⟨k, _, hk⟩ := ωC_prim.eq_pow_of_pow_eq_one h3
      rw [← hk]; exact A3p.pow_mem hω_mem k
  have hg_ne0 : g ≠ 0 := by
    intro hg0; rw [hg0, zero_pow (by omega : 3 ≠ 0)] at hgp
    have hJ0 : jacobiSum χ χ = 0 :=
      (mul_eq_zero.mp hgp.symm).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [hJ0] at hJ
    have : J = 0 := toComplex_ωC_injective (by simp [hJ])
    rw [this, zero_mul] at hJnorm
    exact hp.ne_zero (by have hre : (0 : ℤ) = (p : ℤ) := congrArg EInt.re hJnorm; omega)
  exact ⟨J, g, hJnorm, by rw [hgp, hJ], hg_mem, hg_ne0⟩

private lemma eisenstein_cube_decomp :
    ∀ (α : EInt), α ≠ 0 → (∃ c : EInt, α * conj α = c ^ 3) →
    ∃ (u : EIntˣ) (β : EInt) (L : List (ℕ × ℂ)),
      (∀ pg ∈ L, Nat.Prime pg.1 ∧ pg.1 % 3 = 1 ∧
        pg.2 ∈ Algebra.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / ((3 * pg.1 : ℕ) : ℂ))} ∧
        pg.2 ≠ 0) ∧
      toComplex ωC ωC_sq_add α =
        toComplex ωC ωC_sq_add ((u : EInt) * β ^ 3) * (L.map (fun pg => pg.2 ^ 3)).prod := by
  intro α
  induction hn : normN α using Nat.strongRecOn generalizing α with
  | _ n ih =>
    intro hα ⟨c, hc⟩
    by_cases h1 : normN α = 1
    · exact ⟨((isUnit_iff_normN_eq_one α).mpr h1).unit, 1, [], by simp, by simp⟩
    · have hgt : 1 < normN α := by
        have h0 : normN α ≠ 0 := mt (normN_eq_zero_iff α).mp hα; omega
      have hnu : ¬ IsUnit α := by rw [isUnit_iff_normN_eq_one]; omega
      obtain ⟨pr, hprirr, hprα⟩ := WfDvdMonoid.exists_irreducible_factor hnu hα
      have hpr : Prime pr := UniqueFactorizationMonoid.irreducible_iff_prime.mp hprirr
      have hpr0 : pr ≠ 0 := hpr.ne_zero
      have hprN : 1 < normN pr := by
        have h0 : normN pr ≠ 0 := mt (normN_eq_zero_iff pr).mp hpr0
        have h1' : normN pr ≠ 1 := mt (isUnit_iff_normN_eq_one pr).mpr hpr.not_isUnit
        omega
      by_cases hassoc : pr ∣ conj pr
      · obtain ⟨v, hv⟩ := hassoc
        have hvu : IsUnit v := by
          have := congrArg normN hv
          rw [normN_conj, normN_mul] at this
          exact (isUnit_iff_normN_eq_one v).mpr (by nlinarith)
        obtain ⟨α₁, hα₁⟩ := hprα
        have hα₁0 : α₁ ≠ 0 := fun h => hα (by rw [hα₁, h, mul_zero])
        have hprc : pr ∣ c := hpr.dvd_of_dvd_pow (n := 3) (by
          rw [← hc, hα₁, conj_mul]; exact ⟨α₁ * (conj pr * conj α₁), by ring⟩)
        obtain ⟨c₁, hc₁⟩ := hprc
        have h1' : v * (α₁ * conj α₁) = pr * c₁ ^ 3 := by
          have heq := hc
          rw [hα₁, conj_mul, hv, hc₁, mul_pow] at heq
          exact mul_left_cancel₀ (pow_ne_zero 2 hpr0) (by linear_combination heq)
        have hpr_α₁ : pr ∣ α₁ := by
          rcases hpr.dvd_or_dvd ⟨c₁ ^ 3, h1'⟩ with hdv | hda
          · exact absurd (isUnit_of_dvd_unit hdv hvu) hpr.not_isUnit
          · rcases hpr.dvd_or_dvd hda with h1' | h2'
            · exact h1'
            · have hcd : conj pr ∣ conj (conj α₁) := map_dvd conjHom h2'
              rw [conj_conj] at hcd
              exact (show pr ∣ conj pr from ⟨v, hv⟩).trans hcd
        obtain ⟨α₂, hα₂⟩ := hpr_α₁
        have h2' : pr * (v ^ 2 * (α₂ * conj α₂)) = c₁ ^ 3 := by
          rw [hα₂, conj_mul, hv] at h1'
          exact mul_left_cancel₀ hpr0 (by linear_combination h1')
        have hprc₁ : pr ∣ c₁ := by
          have h4 : pr ^ 4 ∣ c ^ 3 := by
            rw [← hc, hα₁, hα₂, conj_mul, conj_mul, hv]
            exact ⟨v ^ 2 * (α₂ * conj α₂), by ring⟩
          rw [hc₁, mul_pow] at h4
          have h4' : pr ^ 3 * pr ∣ pr ^ 3 * c₁ ^ 3 := by rwa [show pr ^ 3 * pr = pr ^ 4 by ring]
          exact hpr.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero 3 hpr0)).mp h4')
        obtain ⟨c₂, hc₂⟩ := hprc₁
        have hpr_α₂ : pr ∣ α₂ := by
          rw [hc₂, mul_pow] at h2'
          have h2'' : v ^ 2 * (α₂ * conj α₂) = pr ^ 2 * c₂ ^ 3 := mul_left_cancel₀ hpr0 (by linear_combination h2')
          rcases hpr.dvd_or_dvd ⟨pr * c₂ ^ 3, by rw [h2'']; ring⟩ with hdv | hda
          · exact absurd (isUnit_of_dvd_unit hdv (hvu.pow 2)) hpr.not_isUnit
          · rcases hpr.dvd_or_dvd hda with h1'' | h2''
            · exact h1''
            · have hcd : conj pr ∣ conj (conj α₂) := map_dvd conjHom h2''
              rw [conj_conj] at hcd
              exact (show pr ∣ conj pr from ⟨v, hv⟩).trans hcd
        obtain ⟨α₃, hα₃⟩ := hpr_α₂
        have hα_eq : α = pr ^ 3 * α₃ := by rw [hα₁, hα₂, hα₃]; ring
        have hα₃0 : α₃ ≠ 0 := fun h => hα (by rw [hα_eq, h, mul_zero])
        have hv_norm : v * conj v = 1 := by
          have hv1 := (isUnit_iff_normN_eq_one v).mp hvu
          have := normZ_nonneg v
          have hvz : normZ v = 1 := by dsimp [normN] at hv1; omega
          rw [mul_conj, hvz]; rfl
        have hα₃_cube : ∃ d : EInt, α₃ * conj α₃ = d ^ 3 := by
          have heq : pr ^ 3 * (conj pr) ^ 3 * (α₃ * conj α₃) = c ^ 3 := by
            rw [← hc, hα_eq, conj_mul, conj_pow]; ring
          rw [hv, hc₁, hc₂, mul_pow, mul_pow] at heq
          have hmul : v ^ 3 * (α₃ * conj α₃) = c₂ ^ 3 :=
            mul_left_cancel₀ (pow_ne_zero 6 hpr0) (by linear_combination heq)
          exact ⟨conj v * c₂, by
            rw [mul_pow]
            calc α₃ * conj α₃ = (v * conj v) ^ 3 * (α₃ * conj α₃) := by rw [hv_norm, one_pow, one_mul]
              _ = conj v ^ 3 * (v ^ 3 * (α₃ * conj α₃)) := by ring
              _ = conj v ^ 3 * c₂ ^ 3 := by rw [hmul]⟩
        have hlt : normN α₃ < n := by
          rw [← hn, hα_eq, normN_mul]
          have hpos : 0 < normN α₃ := Nat.pos_of_ne_zero (mt (normN_eq_zero_iff α₃).mp hα₃0)
          have hp3 : 1 < normN (pr ^ 3) := by
            have : normN (pr ^ 3) = normN pr ^ 3 := by
              rw [show pr ^ 3 = pr * (pr * pr) by ring, normN_mul, normN_mul]; ring
            have hcube_gt : 1 < normN pr ^ 3 := by nlinarith [sq_nonneg (normN pr)]
            rw [this]; nlinarith
          nlinarith
        obtain ⟨u, β, L, hL, hrepr⟩ := ih (normN α₃) hlt α₃ rfl hα₃0 hα₃_cube
        refine ⟨u, pr * β, L, hL, ?_⟩
        rw [hα_eq, map_mul, hrepr]; simp only [map_mul, map_pow]; ring
      · obtain ⟨p, hp, hmod, hnp, hp_eq⟩ := prime_split_info hpr hassoc
        obtain ⟨J, g, hJnorm, hg_cube, hg_mem, hg_ne⟩ := exists_cubic_gaussSum p hp hmod
        have hsg_cube : (starRingEnd ℂ g) ^ 3 = (p : ℂ) * toComplex ωC ωC_sq_add (conj J) := by
          rw [← map_pow, hg_cube, map_mul, map_natCast, toComplex_conj ωC_sq_add ωC_conj]
        have hsg_mem : starRingEnd ℂ g ∈
            Algebra.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / ((3 * p : ℕ) : ℂ))} :=
          conj_mem_cyclo (3 * p) (by have := hp.two_le; omega) hg_mem
        have hsg_ne : starRingEnd ℂ g ≠ 0 := by simpa using hg_ne
        have hstep : ∀ (J' : EInt) (g' : ℂ),
            J' * conj J' = (p : EInt) →
            g' ^ 3 = (p : ℂ) * toComplex ωC ωC_sq_add J' →
            g' ∈ Algebra.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / ((3 * p : ℕ) : ℂ))} →
            g' ≠ 0 →
            (starRingEnd ℂ g') ^ 3 = (p : ℂ) * toComplex ωC ωC_sq_add (conj J') →
            starRingEnd ℂ g' ∈
              Algebra.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / ((3 * p : ℕ) : ℂ))} →
            starRingEnd ℂ g' ≠ 0 →
            pr ∣ J' →
            ∃ (u : EIntˣ) (β : EInt) (L : List (ℕ × ℂ)),
              (∀ pg ∈ L, Nat.Prime pg.1 ∧ pg.1 % 3 = 1 ∧
                pg.2 ∈ Algebra.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / ((3 * pg.1 : ℕ) : ℂ))} ∧
                pg.2 ≠ 0) ∧
              toComplex ωC ωC_sq_add α =
                toComplex ωC ωC_sq_add ((u : EInt) * β ^ 3) * (L.map (fun pg => pg.2 ^ 3)).prod := by
          intro J' g' hJ'norm hg'_cube hg'_mem hg'_ne hsg'_cube hsg'_mem hsg'_ne hprJ'
          obtain ⟨w, hw⟩ := hprJ'
          have hnJ' : normN J' = p := by
            have h := congrArg normN hJ'norm
            rw [normN_mul, normN_conj, normN_coe_nat] at h; nlinarith
          have hwu : IsUnit w := by
            have := congrArg normN hw; rw [normN_mul, hnJ', hnp] at this
            exact (isUnit_iff_normN_eq_one w).mpr (by nlinarith [hp.pos])
          have hJ'_prime : Prime J' := isPrime_of_normN_prime (hnJ' ▸ hp)
          have hcJ'_prime : Prime (conj J') := isPrime_of_normN_prime (by rw [normN_conj, hnJ']; exact hp)
          have hJ'_not_assoc : ¬ J' ∣ conj J' := by
            intro h; apply hassoc
            have hcw : IsUnit (conj w) :=
              (isUnit_iff_normN_eq_one (conj w)).mpr
                (by rw [normN_conj]; exact (isUnit_iff_normN_eq_one w).mp hwu)
            have h2 : conj J' ∣ conj pr := by
              rw [hw, conj_mul]
              exact ⟨(hcw.unit⁻¹ : EIntˣ), by rw [mul_assoc, show conj w * ↑(hcw.unit⁻¹) = 1 from hcw.unit.mul_inv, mul_one]⟩
            have h1 : pr ∣ J' := ⟨w, hw⟩
            exact h1.trans (h.trans h2)
          have hcop_J : IsCoprime J' (conj J') := by
            rw [← EuclideanDomain.gcd_isUnit_iff]
            set g := EuclideanDomain.gcd J' (conj J')
            obtain ⟨k, hk⟩ := EuclideanDomain.gcd_dvd_left J' (conj J')
            rcases hJ'_prime.irreducible.isUnit_or_isUnit hk with hgu | hku
            · exact hgu
            · exfalso; apply hJ'_not_assoc
              have hJd : J' ∣ g := ⟨(hku.unit⁻¹ : EIntˣ), by
                rw [hk, mul_assoc, show k * ↑(hku.unit⁻¹) = 1 from hku.unit.mul_inv, mul_one]⟩
              exact hJd.trans (EuclideanDomain.gcd_dvd_right J' (conj J'))
          have hJ'_α : J' ∣ α := by
            obtain ⟨t, ht⟩ := hprα
            exact ⟨(hwu.unit⁻¹ : EIntˣ) * t, by
              rw [hw, ht]
              rw [mul_assoc pr w _, ← mul_assoc w _ t,
                show w * ↑(hwu.unit⁻¹) = 1 from hwu.unit.mul_inv, one_mul]⟩
          by_cases hcJ'_α : conj J' ∣ α
          · have hp_α : (p : EInt) ∣ α := by rw [← hJ'norm]; exact hcop_J.mul_dvd hJ'_α hcJ'_α
            obtain ⟨α₁, hα₁⟩ := hp_α
            have hα₁0 : α₁ ≠ 0 := fun h => hα (by rw [hα₁, h, mul_zero])
            have hpc : (p : EInt) ∣ c := by
              have h1 : J' ∣ c ^ 3 := by
                rw [← hc, hα₁, conj_mul, conj_natCast]
                exact ⟨conj J' * ((p : EInt) * (α₁ * conj α₁)), by rw [← hJ'norm]; ring⟩
              have h2 : conj J' ∣ c ^ 3 := by
                rw [← hc, hα₁, conj_mul, conj_natCast]
                exact ⟨J' * ((p : EInt) * (α₁ * conj α₁)), by rw [← hJ'norm]; ring⟩
              rw [← hJ'norm]
              exact hcop_J.mul_dvd (hJ'_prime.dvd_of_dvd_pow h1) (hcJ'_prime.dvd_of_dvd_pow h2)
            obtain ⟨c₁, hc₁⟩ := hpc
            have hα₁_norm : α₁ * conj α₁ = (p : EInt) * c₁ ^ 3 := by
              have h := hc
              rw [hα₁, conj_mul, conj_natCast, hc₁, mul_pow] at h
              have hp0E : (p : EInt) ≠ 0 := fun h0 => hp.ne_zero (by have hre : (p : ℤ) = 0 := congrArg EInt.re h0; omega)
              exact mul_left_cancel₀ (pow_ne_zero 2 hp0E) (by linear_combination h)
            have hfinish : ∀ (K : EInt) (hG : ℂ),
                K ∣ α₁ → K * conj K = (p : EInt) →
                hG ^ 3 = (p : ℂ) * toComplex ωC ωC_sq_add K →
                hG ∈ Algebra.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / ((3 * p : ℕ) : ℂ))} →
                hG ≠ 0 →
                ∃ (u : EIntˣ) (β : EInt) (L : List (ℕ × ℂ)),
                  (∀ pg ∈ L, Nat.Prime pg.1 ∧ pg.1 % 3 = 1 ∧
                    pg.2 ∈ Algebra.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / ((3 * pg.1 : ℕ) : ℂ))} ∧
                    pg.2 ≠ 0) ∧
                  toComplex ωC ωC_sq_add α =
                    toComplex ωC ωC_sq_add ((u : EInt) * β ^ 3) * (L.map (fun pg => pg.2 ^ 3)).prod := by
              intro K hG hKα₁ hKnorm hhG_cube hhG_mem hhG_ne
              obtain ⟨α₂, hα₂⟩ := hKα₁
              have hα_eq : α = ((p : EInt) * K) * α₂ := by rw [hα₁, hα₂]; ring
              have hα₂0 : α₂ ≠ 0 := fun h => hα₁0 (by rw [hα₂, h, mul_zero])
              have hα₂_cube : ∃ d : EInt, α₂ * conj α₂ = d ^ 3 := by
                have heq : (p : EInt) * (α₂ * conj α₂) = (p : EInt) * c₁ ^ 3 := by
                  rw [← hα₁_norm, hα₂, conj_mul, ← hKnorm]; ring
                have hp0E : (p : EInt) ≠ 0 := fun h0 => hp.ne_zero (by have hre : (p : ℤ) = 0 := congrArg EInt.re h0; omega)
                exact ⟨c₁, mul_left_cancel₀ hp0E heq⟩
              have hlt : normN α₂ < n := by
                rw [← hn, hα_eq, normN_mul]
                have hpos : 0 < normN α₂ := Nat.pos_of_ne_zero (mt (normN_eq_zero_iff α₂).mp hα₂0)
                have hKpos : 1 ≤ normN K := by
                  have h := congrArg normN hKnorm
                  rw [normN_mul, normN_conj, normN_coe_nat] at h; nlinarith [hp.pos]
                have hgt1 : 1 < normN ((p : EInt) * K) := by
                  rw [normN_mul, normN_coe_nat]; nlinarith [hp.two_le]
                nlinarith
              obtain ⟨u, β, L, hL, hrepr⟩ := ih (normN α₂) hlt α₂ rfl hα₂0 hα₂_cube
              refine ⟨u, β, (p, hG) :: L, fun pg hpg => by
                rcases List.mem_cons.mp hpg with rfl | hm
                · exact ⟨hp, hmod, hhG_mem, hhG_ne⟩
                · exact hL pg hm, ?_⟩
              rw [hα_eq, map_mul, hrepr, show toComplex ωC ωC_sq_add ((p : EInt) * K) = hG ^ 3 by
                simpa [map_mul, map_natCast] using hhG_cube.symm]
              simp only [List.map_cons, List.prod_cons]; ring
            have hdiv : J' ∣ α₁ ∨ conj J' ∣ α₁ := by
              have hd : J' ∣ α₁ * conj α₁ := ⟨conj J' * c₁ ^ 3, by rw [hα₁_norm, ← hJ'norm]; ring⟩
              rcases hJ'_prime.dvd_or_dvd hd with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (by have h2c : conj J' ∣ conj (conj α₁) := map_dvd conjHom h2; rwa [conj_conj] at h2c)
            rcases hdiv with h1 | h2
            · exact hfinish J' g' h1 hJ'norm hg'_cube hg'_mem hg'_ne
            · exact hfinish (conj J') (starRingEnd ℂ g') h2
                (by rw [conj_conj, mul_comm, hJ'norm]) hsg'_cube hsg'_mem hsg'_ne
          · obtain ⟨α₁, hα₁⟩ := hJ'_α
            have hJ'c : J' ∣ c := hJ'_prime.dvd_of_dvd_pow (n := 3) (by
              rw [← hc, hα₁, conj_mul]; exact ⟨α₁ * (conj J' * conj α₁), by ring⟩)
            obtain ⟨c₁, hc₁⟩ := hJ'c
            have hα₁_J' : J' ∣ α₁ := by
              have heq := hc; rw [hα₁, conj_mul, hc₁, mul_pow] at heq
              have h1 : conj J' * (α₁ * conj α₁) = J' ^ 2 * c₁ ^ 3 :=
                mul_left_cancel₀ hJ'_prime.ne_zero (by linear_combination heq)
              rcases hJ'_prime.dvd_or_dvd ⟨J' * c₁ ^ 3, by rw [h1]; ring⟩ with hbad | hda
              · exfalso; apply hJ'_not_assoc
                have hbc : conj J' ∣ conj (conj J') := map_dvd conjHom hbad; rwa [conj_conj] at hbc
              · rcases hJ'_prime.dvd_or_dvd hda with h1' | h2'
                · exact h1'
                · exfalso; apply hcJ'_α
                  have h : conj J' ∣ conj (conj α₁) := map_dvd conjHom h2'; rw [conj_conj] at h
                  rw [hα₁]; exact dvd_mul_of_dvd_right h J'
            obtain ⟨α₂, hα₂⟩ := hα₁_J'
            have hα₂_J' : J' ∣ α₂ := by
              have heq := hc; rw [hα₁, hα₂, conj_mul, conj_mul, hc₁, mul_pow] at heq
              have h1 : conj J' ^ 2 * (α₂ * conj α₂) = J' * c₁ ^ 3 :=
                mul_left_cancel₀ (pow_ne_zero 2 hJ'_prime.ne_zero) (by linear_combination heq)
              rcases hJ'_prime.dvd_or_dvd ⟨c₁ ^ 3, h1⟩ with hbad | hda
              · exfalso; exact hJ'_not_assoc (hJ'_prime.dvd_of_dvd_pow (n := 2) hbad)
              · rcases hJ'_prime.dvd_or_dvd hda with h1' | h2'
                · exact h1'
                · exfalso; apply hcJ'_α
                  have h : conj J' ∣ conj (conj α₂) := map_dvd conjHom h2'; rw [conj_conj] at h
                  rw [hα₁, hα₂]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h J') J'
            obtain ⟨α₃, hα₃⟩ := hα₂_J'
            have hα_eq : α = J' ^ 3 * α₃ := by rw [hα₁, hα₂, hα₃]; ring
            have hα₃0 : α₃ ≠ 0 := fun h => hα (by rw [hα_eq, h, mul_zero])
            have hα₃_cube : ∃ d : EInt, α₃ * conj α₃ = d ^ 3 := by
              have heq := hc; rw [hα_eq, conj_mul, conj_pow, hc₁, mul_pow] at heq
              have h1 : conj J' ^ 3 * (α₃ * conj α₃) = c₁ ^ 3 :=
                mul_left_cancel₀ (pow_ne_zero 3 hJ'_prime.ne_zero) (by linear_combination heq)
              obtain ⟨c₂, hc₂⟩ := hcJ'_prime.dvd_of_dvd_pow
                ⟨conj J' ^ 2 * (α₃ * conj α₃), by rw [← h1]; ring⟩
              rw [hc₂, mul_pow] at h1
              exact ⟨c₂, mul_left_cancel₀ (pow_ne_zero 3 hcJ'_prime.ne_zero) h1⟩
            have hlt : normN α₃ < n := by
              rw [← hn, hα_eq, normN_mul]
              have hpos : 0 < normN α₃ := Nat.pos_of_ne_zero (mt (normN_eq_zero_iff α₃).mp hα₃0)
              have hp3 : 1 < normN (J' ^ 3) := by
                have : normN (J' ^ 3) = normN J' ^ 3 := by
                  rw [show J' ^ 3 = J' * (J' * J') by ring, normN_mul, normN_mul]; ring
                have hcube_gt : 1 < p ^ 3 := by
                  have h2 : 2 ≤ p := hp.two_le; have h4 : 4 ≤ p * p := Nat.mul_le_mul h2 h2
                  have h8 : 8 ≤ p * p * p := Nat.mul_le_mul h4 h2
                  rw [show p ^ 3 = p * p * p by ring]; omega
                rw [this, hnJ']; nlinarith
              nlinarith
            obtain ⟨u, β, L, hL, hrepr⟩ := ih (normN α₃) hlt α₃ rfl hα₃0 hα₃_cube
            refine ⟨u, J' * β, L, hL, ?_⟩
            rw [hα_eq, map_mul, hrepr]; simp only [map_mul, map_pow]; ring
        have hpr_dvd_J_or : pr ∣ J ∨ pr ∣ conj J :=
          hpr.dvd_or_dvd (by rw [hJnorm, hp_eq]; exact dvd_mul_right pr _)
        rcases hpr_dvd_J_or with h1 | h2
        · exact hstep J g hJnorm hg_cube hg_mem hg_ne hsg_cube hsg_mem hsg_ne h1
        · exact hstep (conj J) (starRingEnd ℂ g)
            (by rw [conj_conj, mul_comm, hJnorm]) hsg_cube hsg_mem hsg_ne
            (by rw [show starRingEnd ℂ (starRingEnd ℂ g) = g from star_star g, conj_conj]; exact hg_cube)
            (by rw [show starRingEnd ℂ (starRingEnd ℂ g) = g from star_star g]; exact hg_mem)
            (by rw [show starRingEnd ℂ (starRingEnd ℂ g) = g from star_star g]; exact hg_ne) h2

end EInt

open EInt (ωC ωC_prim ωC_cube ωC_sq_add ωC_conj toComplex_ωC_injective)

/-! ### Section 4: Forward cyclic-cubic Kronecker-Weber via Lagrange resolvent -/

private lemma forward_cyclic_cubic (a b : ℚ)
    (hirr : Irreducible (OMA.S_mo_86401_c2.depressedCubic a b))
    (hsq : IsSquare (4 * a ^ 3 - 27 * b ^ 2)) :
    ∀ r : ℂ, r ^ 3 - (a : ℂ) * r + (b : ℂ) = 0 →
      r.im = 0 ∧ r.re ∈ OMA.S_mo_86401_c2.NiceTrigField := by
  set pC : Polynomial ℂ := X ^ 3 - C (a : ℂ) * X + C (b : ℂ)
  have hdegC : pC.natDegree = 3 := by dsimp [pC]; compute_degree!
  have hmonC : pC.Monic := by dsimp [pC]; monicity!
  have hsplits := IsAlgClosed.splits pC
  have hroots_card : pC.roots.card = 3 := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits, hdegC]
  obtain ⟨r₁, r₂, r₃, hroots⟩ := Multiset.card_eq_three.mp hroots_card
  have hfac : pC = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
    have := Polynomial.Splits.eq_prod_roots hsplits
    rw [hmonC.leadingCoeff, map_one, one_mul, hroots] at this
    simpa [mul_assoc] using this
  have hdisc_eq : 4 * (a : ℂ) ^ 3 - 27 * (b : ℂ) ^ 2 =
      ((r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) ^ 2 := disc_identity (a : ℂ) (b : ℂ) r₁ r₂ r₃ hfac
  obtain ⟨d₀, hd₀⟩ := hsq
  have hd₀_sq : d₀ ^ 2 = 4 * a ^ 3 - 27 * b ^ 2 := by rw [sq, ← hd₀]
  have hroots_eq : ∀ z : ℂ, z ^ 3 - (a : ℂ) * z + (b : ℂ) = 0 ↔
      z = r₁ ∨ z = r₂ ∨ z = r₃ := fun z => by
    have hev : pC.eval z = z ^ 3 - (a : ℂ) * z + (b : ℂ) := by simp [pC]
    rw [← hev, hfac]; simp [mul_eq_zero, sub_eq_zero, or_assoc]
  have hexp_fac : (X - C r₁) * (X - C r₂) * (X - C r₃) =
      X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 + C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * X - C (r₁ * r₂ * r₃) := by
    simp only [map_add, map_mul]; ring
  have hfac' := hfac.trans hexp_fac
  have hs1 : r₁ + r₂ + r₃ = 0 := by
    have h := congrArg (fun p => p.coeff 2) hfac'
    simp only [pC, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h; linear_combination h
  have hs2 : r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = -(a : ℂ) := by
    have h := congrArg (fun p => p.coeff 1) hfac'
    simp only [pC, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h; linear_combination -h
  have hs3 : r₁ * r₂ * r₃ = -(b : ℂ) := by
    have h := congrArg (fun p => p.coeff 0) hfac'
    simp only [pC, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h; linear_combination h
  have hd₀_ne : d₀ ≠ 0 := by
    intro hd0
    have hΔ0 : 4 * a ^ 3 - 27 * b ^ 2 = 0 := by rw [← hd₀_sq, hd0]; ring
    have hprod0 : (r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁) = 0 := by
      have : ((r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) ^ 2 = 0 := by
        rw [← hdisc_eq]; exact_mod_cast hΔ0
      exact eq_zero_of_pow_eq_zero this
    have hrat : ∃ q : ℚ, q ^ 3 - a * q + b = 0 := by
      by_cases ha0 : a = 0
      · subst ha0
        have hb0 : b = 0 := by nlinarith
        exact ⟨0, by simp [hb0]⟩
      · refine ⟨3 * b / (2 * a), ?_⟩
        field_simp; linear_combination -b * hΔ0
    obtain ⟨q, hq⟩ := hrat
    have hdvd : (X - C q) ∣ OMA.S_mo_86401_c2.depressedCubic a b :=
      Polynomial.dvd_iff_isRoot.mpr (by simpa [OMA.S_mo_86401_c2.depressedCubic] using hq)
    obtain ⟨g, hg⟩ := hdvd
    rcases hirr.isUnit_or_isUnit hg with hu | hv
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu; simp at this
    · have := Polynomial.natDegree_eq_zero_of_isUnit hv
      have hdeg := depressedCubic_natDegree a b
      have hg0 : g ≠ 0 := fun h0 => hirr.ne_zero (by rw [hg, h0, mul_zero])
      rw [hg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero q) hg0] at hdeg
      simp at hdeg; omega
  have ha_ne : a ≠ 0 := by
    intro ha0; subst ha0
    have h0 : 0 ≤ -27 * b ^ 2 := by
      have hd1 : d₀ ^ 2 = -27 * b ^ 2 := by linear_combination hd₀_sq
      rw [← hd1]; exact sq_nonneg d₀
    have hb0 : b = 0 := by nlinarith [sq_nonneg b]
    exact hd₀_ne (eq_zero_of_pow_eq_zero (n := 2) (by rw [hb0] at hd₀_sq; linear_combination hd₀_sq))
  have hd_or : (r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁) = (d₀ : ℂ) ∨
      (r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁) = ((-d₀ : ℚ) : ℂ) := by
    have hsqC : ((r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) ^ 2 = (d₀ : ℂ) ^ 2 := by
      rw [← hdisc_eq]; exact_mod_cast hd₀_sq.symm
    simpa using sq_eq_sq_iff_eq_or_eq_neg.mp hsqC
  have hex_d : ∃ d : ℚ, d ≠ 0 ∧ (r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁) = (d : ℂ) := by
    rcases hd_or with h | h
    · exact ⟨d₀, hd₀_ne, h⟩
    · exact ⟨-d₀, neg_ne_zero.mpr hd₀_ne, h⟩
  obtain ⟨d, hd_ne, hδ⟩ := hex_d
  have h12 : r₁ ≠ r₂ := fun h => hd_ne (by exact_mod_cast (by rw [h] at hδ; simpa using hδ.symm : (d : ℂ) = 0))
  have h23 : r₂ ≠ r₃ := fun h => hd_ne (by exact_mod_cast (by rw [h] at hδ; simpa using hδ.symm : (d : ℂ) = 0))
  have h31 : r₃ ≠ r₁ := fun h => hd_ne (by exact_mod_cast (by rw [h] at hδ; simpa using hδ.symm : (d : ℂ) = 0))
  -- All three roots are real (otherwise conjugation is a transposition negating δ = d ∈ ℚˣ)
  have hconj_root : ∀ z : ℂ, (z = r₁ ∨ z = r₂ ∨ z = r₃) →
      starRingEnd ℂ z = r₁ ∨ starRingEnd ℂ z = r₂ ∨ starRingEnd ℂ z = r₃ := fun z hz => by
    rw [← hroots_eq] at hz ⊢
    have := congrArg (starRingEnd ℂ) hz
    simpa [map_add, map_sub, map_mul, map_pow] using this
  have hreal_all : r₁.im = 0 ∧ r₂.im = 0 ∧ r₃.im = 0 := by
    have hinv : ∀ x y : ℂ, starRingEnd ℂ x = y → starRingEnd ℂ y = x := fun x y hxy => by
      rw [← hxy]; exact star_star x
    have hceq : ∀ x y : ℂ, starRingEnd ℂ x = starRingEnd ℂ y → x = y := fun x y e => by
      have t := congrArg (starRingEnd ℂ) e
      rwa [show starRingEnd ℂ (starRingEnd ℂ x) = x from star_star x,
        show starRingEnd ℂ (starRingEnd ℂ y) = y from star_star y] at t
    have hno_swap : ∀ x y z : ℂ,
        starRingEnd ℂ x = y → starRingEnd ℂ y = x → starRingEnd ℂ z = z →
        (x - y) * (y - z) * (z - x) = (d : ℂ) ∨ (x - y) * (y - z) * (z - x) = -(d : ℂ) →
        False := fun x y z hx hy hz hpm => by
      have hc : starRingEnd ℂ ((x - y) * (y - z) * (z - x)) = -((x - y) * (y - z) * (z - x)) := by
        simp [map_mul, map_sub, hx, hy, hz]; ring
      rcases hpm with h | h
      · rw [h, show (starRingEnd ℂ) (d : ℂ) = (d : ℂ) from map_ratCast _ d] at hc
        have h2dq : 2 * d = 0 := by exact_mod_cast (by linear_combination hc : (2 * d : ℂ) = 0)
        exact hd_ne (by linarith)
      · rw [h, map_neg, show (starRingEnd ℂ) (d : ℂ) = (d : ℂ) from map_ratCast _ d] at hc
        have h2dq : 2 * d = 0 := by exact_mod_cast (by linear_combination -hc : (2 * d : ℂ) = 0)
        exact hd_ne (by linarith)
    have hfix_of_im : ∀ z : ℂ, starRingEnd ℂ z = z → z.im = 0 := fun z hz => by
      have := congrArg Complex.im hz; simp at this; linarith
    have hc1 := hconj_root r₁ (Or.inl rfl)
    have hc2 := hconj_root r₂ (Or.inr (Or.inl rfl))
    have hc3 := hconj_root r₃ (Or.inr (Or.inr rfl))
    have hswap12 : starRingEnd ℂ r₁ = r₂ → False := fun h1 => by
      have h2 := hinv r₁ r₂ h1
      have h3 : starRingEnd ℂ r₃ = r₃ := by
        rcases hc3 with h | h | h
        · exact absurd (hceq r₂ r₃ (h2.trans h.symm)) h23
        · exact absurd (hceq r₁ r₃ (h1.trans h.symm)) h31.symm
        · exact h
      exact hno_swap r₁ r₂ r₃ h1 h2 h3 (Or.inl hδ)
    have hswap13 : starRingEnd ℂ r₁ = r₃ → False := fun h1 => by
      have h3 := hinv r₁ r₃ h1
      have h2 : starRingEnd ℂ r₂ = r₂ := by
        rcases hc2 with h | h | h
        · exact absurd (hceq r₃ r₂ (h3.trans h.symm)) h23.symm
        · exact h
        · exact absurd (hceq r₁ r₂ (h1.trans h.symm)) h12
      exact hno_swap r₁ r₃ r₂ h1 h3 h2 (Or.inr (by linear_combination -hδ))
    have hswap23 : starRingEnd ℂ r₂ = r₃ → False := fun h2 => by
      have h3 := hinv r₂ r₃ h2
      have h1 : starRingEnd ℂ r₁ = r₁ := by
        rcases hc1 with h | h | h
        · exact h
        · exact absurd (hceq r₃ r₁ (h3.trans h.symm)) h31
        · exact absurd (hceq r₂ r₁ (h2.trans h.symm)) h12.symm
      exact hno_swap r₂ r₃ r₁ h2 h3 h1 (Or.inl (by linear_combination hδ))
    refine ⟨?_, ?_, ?_⟩
    · rcases hc1 with h | h | h
      · exact hfix_of_im r₁ h
      · exact (hswap12 h).elim
      · exact (hswap13 h).elim
    · rcases hc2 with h | h | h
      · exact (hswap12 (hinv r₂ r₁ h)).elim
      · exact hfix_of_im r₂ h
      · exact (hswap23 h).elim
    · rcases hc3 with h | h | h
      · exact (hswap13 (hinv r₃ r₁ h)).elim
      · exact (hswap23 (hinv r₃ r₂ h)).elim
      · exact hfix_of_im r₃ h

  -- Lagrange resolvent θ₁, θ₂
  set θ₁ : ℂ := r₁ + ωC * r₂ + ωC ^ 2 * r₃
  set θ₂ : ℂ := r₁ + ωC ^ 2 * r₂ + ωC * r₃
  have hθ_conj : starRingEnd ℂ θ₁ = θ₂ := by
    have hc1 : starRingEnd ℂ r₁ = r₁ := Complex.conj_eq_iff_im.mpr hreal_all.1
    have hc2 : starRingEnd ℂ r₂ = r₂ := Complex.conj_eq_iff_im.mpr hreal_all.2.1
    have hc3 : starRingEnd ℂ r₃ = r₃ := Complex.conj_eq_iff_im.mpr hreal_all.2.2
    have hω2c : starRingEnd ℂ (ωC ^ 2) = ωC := by
      rw [map_pow, ωC_conj, ← pow_mul, show 2 * 2 = 3 + 1 by omega, pow_add, ωC_cube, one_mul, pow_one]
    dsimp [θ₁, θ₂]
    simp only [map_add, map_mul, hc1, hc2, hc3, ωC_conj, hω2c]
  -- Compute θ₁ * θ₂ = 3*a and θ₁^3 = (-27*b + 3*d*(2*ωC+1))/2 via exact polynomial identities
  have hθ_prod' : θ₁ * θ₂ = (3 * a : ℂ) := by
    have hr3 : r₃ = -(r₁ + r₂) := by linear_combination hs1
    have ha_eq : (a : ℂ) = r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 := by rw [hr3] at hs2; linear_combination hs2
    have hpoly : ∀ x y w : ℂ, w ^ 2 + w + 1 = 0 →
        (x + w * y + w ^ 2 * (-(x + y))) * (x + w ^ 2 * y + w * (-(x + y))) =
          3 * (x ^ 2 + x * y + y ^ 2) := fun x y w hw => by
      have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
      have hw4 : w ^ 4 = w := by rw [show 4 = 3 + 1 by omega, pow_add, hw3, one_mul, pow_one]
      ring_nf; rw [hw3, hw4]; linear_combination (-x ^ 2 - x * y - y ^ 2) * hw * 2 +
        (x ^ 2 + x * y + y ^ 2) * hw
    dsimp [θ₁, θ₂]; rw [hr3, ha_eq]; exact hpoly r₁ r₂ ωC ωC_sq_add
  have hθ_cube : θ₁ ^ 3 = (-27 * (b : ℂ) - 3 * (d : ℂ) * (2 * ωC + 1)) / 2 := by
    have hr3 : r₃ = -(r₁ + r₂) := by linear_combination hs1
    have hb_eq : (b : ℂ) = r₁ * r₂ * (r₁ + r₂) := by rw [hr3] at hs3; linear_combination hs3
    have hd_eq : (d : ℂ) = -((r₁ - r₂) * (r₁ + 2 * r₂) * (2 * r₁ + r₂)) := by
      rw [hr3] at hδ; linear_combination -hδ
    have hpoly : ∀ x y w : ℂ, w ^ 2 + w + 1 = 0 →
        (x + w * y + w ^ 2 * (-(x + y))) ^ 3 =
          (-27 * (x * y * (x + y)) - 3 * (-((x - y) * (x + 2 * y) * (2 * x + y))) * (2 * w + 1)) / 2 := by
      intro x y w hw
      have hw2 : w ^ 2 = -w - 1 := by linear_combination hw
      rw [hw2]
      have h1 : (x + w * y + (-w - 1) * (-(x + y))) = (2 * x + y) + w * (x + 2 * y) := by ring
      rw [h1]
      set u := 2 * x + y
      set v := x + 2 * y
      have h3 : (u + w * v) ^ 3 = u ^ 3 + 3 * u ^ 2 * v * w + 3 * u * v ^ 2 * w ^ 2 + v ^ 3 * w ^ 3 := by ring
      rw [h3, hw2, show w ^ 3 = 1 by linear_combination (w - 1) * hw]
      have h4 : u ^ 3 + 3 * u ^ 2 * v * w + 3 * u * v ^ 2 * (-w - 1) + v ^ 3 * 1 =
          (u ^ 3 + v ^ 3 - 3 * u * v ^ 2) + 3 * u * v * (u - v) * w := by ring
      rw [h4]
      dsimp [u, v]; ring
    dsimp [θ₁]; rw [hr3, hb_eq, hd_eq]; exact hpoly r₁ r₂ ωC ωC_sq_add
  -- Clear denominators with M = 2 * a.den * b.den * d.den
  set M : ℕ := 2 * a.den * b.den * d.den
  have hMpos : 1 ≤ M := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) a.den_pos) b.den_pos) d.den_pos
  have hM_mul_a : ∃ aZ : ℤ, (M : ℚ) ^ 2 * (3 * a) = (aZ : ℚ) := by
    refine ⟨(2 * (b.den : ℤ) * (d.den : ℤ)) ^ 2 * (3 * a.num * (a.den : ℤ)), ?_⟩
    have ha := Rat.mul_den_eq_num a
    have hM_eq : (M : ℚ) = 2 * (a.den : ℚ) * (b.den : ℚ) * (d.den : ℚ) := by dsimp [M]; push_cast; rfl
    rw [hM_eq]
    push_cast
    linear_combination (12 * (a.den : ℚ) * (b.den : ℚ) ^ 2 * (d.den : ℚ) ^ 2) * ha
  have hM_mul_b : ∃ bZ : ℤ, (M : ℚ) ^ 3 * (-27 * b / 2) = (bZ : ℚ) := by
    refine ⟨((a.den : ℤ) * (d.den : ℤ)) ^ 3 * (4 * (b.den : ℤ) ^ 2) * (-27 * b.num), ?_⟩
    have hb := Rat.mul_den_eq_num b
    have hM_eq : (M : ℚ) = 2 * (a.den : ℚ) * (b.den : ℚ) * (d.den : ℚ) := by dsimp [M]; push_cast; rfl
    rw [hM_eq]
    push_cast
    linear_combination (-108 * (a.den : ℚ) ^ 3 * (b.den : ℚ) ^ 2 * (d.den : ℚ) ^ 3) * hb
  have hM_mul_d : ∃ dZ : ℤ, (M : ℚ) ^ 3 * (3 * d / 2) = (dZ : ℚ) := by
    refine ⟨((a.den : ℤ) * (b.den : ℤ)) ^ 3 * (4 * (d.den : ℤ) ^ 2) * (3 * d.num), ?_⟩
    have hd := Rat.mul_den_eq_num d
    have hM_eq : (M : ℚ) = 2 * (a.den : ℚ) * (b.den : ℚ) * (d.den : ℚ) := by dsimp [M]; push_cast; rfl
    rw [hM_eq]
    push_cast
    linear_combination (12 * (a.den : ℚ) ^ 3 * (b.den : ℚ) ^ 3 * (d.den : ℚ) ^ 2) * hd
  obtain ⟨aZ, haZ⟩ := hM_mul_a
  obtain ⟨bZ, hbZ⟩ := hM_mul_b
  obtain ⟨dZ, hdZ⟩ := hM_mul_d
  set α : EInt := ⟨bZ - dZ, -2 * dZ⟩
  have hα_val : EInt.toComplex ωC ωC_sq_add α = ((M : ℂ) * θ₁) ^ 3 := by
    rw [mul_pow, hθ_cube]
    have hsplit : (-27 * (b : ℂ) - 3 * (d : ℂ) * (2 * ωC + 1)) / 2 =
        ((-27 * b / 2 : ℚ) : ℂ) - ((3 * d / 2 : ℚ) : ℂ) * (2 * ωC + 1) := by push_cast; ring
    rw [hsplit, mul_sub, ← mul_assoc]
    have hbC : (M : ℂ) ^ 3 * ((-27 * b / 2 : ℚ) : ℂ) = (bZ : ℂ) := by exact_mod_cast hbZ
    have hdC : (M : ℂ) ^ 3 * ((3 * d / 2 : ℚ) : ℂ) = (dZ : ℂ) := by exact_mod_cast hdZ
    rw [hbC, hdC]
    show ((bZ - dZ : ℤ) : ℂ) + ((-2 * dZ : ℤ) : ℂ) * ωC = (bZ : ℂ) - (dZ : ℂ) * (2 * ωC + 1)
    push_cast; ring
  have hθ₁_ne : θ₁ ≠ 0 := fun h0 => by
    have : (3 * a : ℂ) = 0 := by rw [← hθ_prod', h0, zero_mul]
    have : a = 0 := by exact_mod_cast (by linear_combination this / 3 : (a : ℂ) = 0)
    exact ha_ne this
  have hα_ne : α ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hα_val
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hθ₁_ne (eq_zero_of_pow_eq_zero hα_val.symm)
  have hα_cube : ∃ c : EInt, α * EInt.conj α = c ^ 3 := by
    refine ⟨(aZ : EInt), ?_⟩
    apply toComplex_ωC_injective
    rw [map_mul, ← EInt.toComplex_conj ωC_sq_add ωC_conj, hα_val, map_pow, map_mul,
      show starRingEnd ℂ (M : ℂ) = (M : ℂ) from map_natCast _ M, hθ_conj]
    have hprod_eq : ((M : ℂ) * θ₁) ^ 3 * ((M : ℂ) * θ₂) ^ 3 = ((M : ℂ) ^ 2 * (3 * (a : ℂ))) ^ 3 := by
      rw [← mul_pow, show ((M : ℂ) * θ₁) * ((M : ℂ) * θ₂) = (M : ℂ) ^ 2 * (θ₁ * θ₂) by ring, hθ_prod']
    rw [hprod_eq]
    have haC : (M : ℂ) ^ 2 * (3 * (a : ℂ)) = (aZ : ℂ) := by exact_mod_cast haZ
    rw [haC, map_pow]; congr 1
    show (aZ : ℂ) = (aZ : ℂ) + ((0 : ℤ) : ℂ) * ωC; simp
  obtain ⟨u, β, L, hL, hrepr⟩ := EInt.eisenstein_cube_decomp α hα_ne hα_cube
  set N : ℕ := 9 * (L.map Prod.fst).prod
  have hprod_pos : 1 ≤ (L.map Prod.fst).prod := by
    refine List.one_le_prod_of_one_le ?_
    intro x hx
    obtain ⟨pg, hpg, rfl⟩ := List.mem_map.mp hx
    exact (hL pg hpg).1.pos
  have hNpos : 1 ≤ N := by dsimp [N]; omega
  set ζN : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hζN_prim : IsPrimitiveRoot ζN N := Complex.isPrimitiveRoot_exp N (by omega)
  have hω_mem : ωC ∈ Algebra.adjoin ℚ {ζN} := by
    have h3N : 3 ∣ N := ⟨3 * (L.map Prod.fst).prod, by dsimp [N]; ring⟩
    exact exp_two_pi_div_mono (by omega : 1 ≤ 3) hNpos h3N (Algebra.subset_adjoin rfl)
  set ζ9 : ℂ := Complex.exp (2 * Real.pi * Complex.I / (9 : ℂ))
  have hζ9_mem : ζ9 ∈ Algebra.adjoin ℚ {ζN} := by
    have h9N : 9 ∣ N := ⟨(L.map Prod.fst).prod, rfl⟩
    exact exp_two_pi_div_mono (by omega : 1 ≤ 9) hNpos h9N (Algebra.subset_adjoin rfl)
  have hζ9_cube : ζ9 ^ 3 = ωC := by
    dsimp [ζ9, ωC]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hLprod_mem : (L.map Prod.snd).prod ∈ Algebra.adjoin ℚ {ζN} := by
    refine Subalgebra.list_prod_mem _ ?_
    intro g hg
    obtain ⟨pg, hpg, rfl⟩ := List.mem_map.mp hg
    have hp := (hL pg hpg).1
    have hdvd : 3 * pg.1 ∣ N := by
      have hp_dvd : pg.1 ∣ (L.map Prod.fst).prod :=
        List.dvd_prod (List.mem_map.mpr ⟨pg, hpg, rfl⟩)
      obtain ⟨t, ht⟩ := hp_dvd
      exact ⟨3 * t, by dsimp [N]; rw [ht]; ring⟩
    exact exp_two_pi_div_mono (by have := hp.two_le; omega) hNpos hdvd (hL pg hpg).2.2.1
  have hLprod_ne : (L.map Prod.snd).prod ≠ 0 :=
    List.prod_ne_zero (fun h0 => by
      obtain ⟨pg, hpg, hg0⟩ := List.mem_map.mp h0
      exact (hL pg hpg).2.2.2 hg0)
  have hLcube : ((L.map Prod.snd).prod) ^ 3 = (L.map (fun pg => pg.2 ^ 3)).prod := by
    have aux : ∀ M' : List (ℕ × ℂ), (M'.map Prod.snd).prod ^ 3 = (M'.map (fun pg => pg.2 ^ 3)).prod := by
      intro M'; induction M' with
      | nil => simp
      | cons pg t ih => simp only [List.map_cons, List.prod_cons, mul_pow, ih]
    exact aux L
  have hβ_mem : EInt.toComplex ωC ωC_sq_add β ∈ Algebra.adjoin ℚ {ζN} :=
    Subalgebra.add_mem _ (Subalgebra.intCast_mem _ β.re)
      (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ β.im) hω_mem)
  obtain ⟨k, hk⟩ := EInt.unit_eq_pm_omega_pow u
  have hchoose_s : ∃ s : ℂ, s ∈ Algebra.adjoin ℚ {ζN} ∧ s ^ 3 = (if (u : EInt) = EInt.omega ^ (k : ℕ) then 1 else -1) ∧
      EInt.toComplex ωC ωC_sq_add (u : EInt) = s ^ 3 * ωC ^ (k : ℕ) := by
    rcases hk with hpos | hneg
    · refine ⟨1, Subalgebra.one_mem _, by simp [hpos], ?_⟩
      rw [hpos, map_pow, show EInt.toComplex ωC ωC_sq_add EInt.omega = ωC by
        simp [EInt.toComplex, EInt.omega]]
      simp [hpos]
    · have hne : (u : EInt) ≠ EInt.omega ^ (k : ℕ) := by
        intro heq; rw [heq] at hneg
        have : (2 : ℂ) * ωC ^ (k : ℕ) = 0 := by
          have := congrArg (EInt.toComplex ωC ωC_sq_add) hneg
          rw [map_neg, map_pow, show EInt.toComplex ωC ωC_sq_add EInt.omega = ωC by
            simp [EInt.toComplex, EInt.omega]] at this; linear_combination this
        exact pow_ne_zero _ (ωC_prim.ne_zero (by omega)) (by linear_combination this / 2)
      refine ⟨-1, Subalgebra.neg_mem (Algebra.adjoin ℚ {ζN}) (Subalgebra.one_mem _), by rw [if_neg hne]; norm_num, ?_⟩
      rw [hneg, map_neg, map_pow, show EInt.toComplex ωC ωC_sq_add EInt.omega = ωC by
        simp [EInt.toComplex, EInt.omega]]
      ring
  obtain ⟨s, hs_mem, _, hu_val⟩ := hchoose_s
  set W : ℂ := s * EInt.toComplex ωC ωC_sq_add β * (L.map Prod.snd).prod * ζ9 ^ (k : ℕ)
  have hW_mem : W ∈ Algebra.adjoin ℚ {ζN} :=
    Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hs_mem hβ_mem) hLprod_mem)
      (Subalgebra.pow_mem _ hζ9_mem _)
  have hW_cube : W ^ 3 = ((M : ℂ) * θ₁) ^ 3 := by
    rw [← hα_val, hrepr, map_mul, map_pow, hu_val, ← hLcube]
    dsimp [W]; rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm (k : ℕ) 3, pow_mul, hζ9_cube]
    ring
  have hW_ne : W ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by omega : 3 ≠ 0)] at hW_cube
    exact hα_ne (by rw [← hα_val] at hW_cube; exact toComplex_ωC_injective (by simpa using hW_cube.symm))
  have hratio_cube : ((M : ℂ) * θ₁ / W) ^ 3 = 1 := by
    rw [div_pow, ← hW_cube, div_self (pow_ne_zero 3 hW_ne)]
  obtain ⟨j, _, hj⟩ := ωC_prim.eq_pow_of_pow_eq_one hratio_cube
  have hθ₁_mem : θ₁ ∈ Algebra.adjoin ℚ {ζN} := by
    have heq : θ₁ = algebraMap ℚ ℂ (1 / (M : ℚ)) * (ωC ^ j * W) := by
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have : (M : ℂ) * θ₁ = ωC ^ j * W := (div_eq_iff hW_ne).mp hj.symm
      push_cast; field_simp; linear_combination this
    rw [heq]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hω_mem j) hW_mem)
  have hθ₂_mem : θ₂ ∈ Algebra.adjoin ℚ {ζN} := by
    rw [← hθ_conj]; exact conj_mem_cyclo N hNpos hθ₁_mem
  have hr₁_eq : r₁ = algebraMap ℚ ℂ (1 / 3) * (θ₁ + θ₂) := by
    rw [show algebraMap ℚ ℂ (1 / 3) = (3 : ℂ)⁻¹ by simp]; dsimp [θ₁, θ₂]
    linear_combination (1 / 3 : ℂ) * (hs1 - (r₂ + r₃) * ωC_sq_add)
  have hr₂_eq : r₂ = algebraMap ℚ ℂ (1 / 3) * (ωC ^ 2 * θ₁ + ωC * θ₂) := by
    rw [show algebraMap ℚ ℂ (1 / 3) = (3 : ℂ)⁻¹ by simp]; dsimp [θ₁, θ₂]
    have hω4 : ωC ^ 4 = ωC := by rw [show 4 = 3 + 1 by omega, pow_add, ωC_cube, one_mul, pow_one]
    ring_nf; rw [ωC_cube, hω4]
    linear_combination (1 / 3 : ℂ) * (hs1 - (r₁ + r₃) * ωC_sq_add)
  have hr₃_eq : r₃ = algebraMap ℚ ℂ (1 / 3) * (ωC * θ₁ + ωC ^ 2 * θ₂) := by
    rw [show algebraMap ℚ ℂ (1 / 3) = (3 : ℂ)⁻¹ by simp]; dsimp [θ₁, θ₂]
    have hω4 : ωC ^ 4 = ωC := by rw [show 4 = 3 + 1 by omega, pow_add, ωC_cube, one_mul, pow_one]
    ring_nf; rw [ωC_cube, hω4]
    linear_combination (1 / 3 : ℂ) * (hs1 - (r₁ + r₂) * ωC_sq_add)
  have hmem : ∀ z : ℂ, z.im = 0 → z ∈ Algebra.adjoin ℚ {ζN} →
      z.im = 0 ∧ z.re ∈ OMA.S_mo_86401_c2.NiceTrigField := fun z him hz =>
    ⟨him, (niceTrigField_iff z.re).mpr ⟨N, hNpos, re_mem_adjoin_cos_of_mem_cyclo N hz⟩⟩
  intro r hr
  rcases (hroots_eq r).mp hr with rfl | rfl | rfl
  · exact hmem r hreal_all.1 (by
      rw [hr₁_eq]; exact Subalgebra.mul_mem (Algebra.adjoin ℚ {ζN}) (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.add_mem (Algebra.adjoin ℚ {ζN}) hθ₁_mem hθ₂_mem))
  · exact hmem r hreal_all.2.1 (by
      rw [hr₂_eq]; exact Subalgebra.mul_mem (Algebra.adjoin ℚ {ζN}) (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.add_mem (Algebra.adjoin ℚ {ζN})
          (Subalgebra.mul_mem (Algebra.adjoin ℚ {ζN}) (Subalgebra.pow_mem (Algebra.adjoin ℚ {ζN}) hω_mem 2) hθ₁_mem)
          (Subalgebra.mul_mem (Algebra.adjoin ℚ {ζN}) hω_mem hθ₂_mem)))
  · exact hmem r hreal_all.2.2 (by
      rw [hr₃_eq]; exact Subalgebra.mul_mem (Algebra.adjoin ℚ {ζN}) (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.add_mem (Algebra.adjoin ℚ {ζN})
          (Subalgebra.mul_mem (Algebra.adjoin ℚ {ζN}) hω_mem hθ₁_mem)
          (Subalgebra.mul_mem (Algebra.adjoin ℚ {ζN}) (Subalgebra.pow_mem (Algebra.adjoin ℚ {ζN}) hω_mem 2) hθ₂_mem)))

/-! ### Section 5: Converse via abelian Galois group of `ℚ(ζ_N)` -/

private lemma converse_cyclic_cubic (a b : ℚ)
    (hirr : Irreducible (OMA.S_mo_86401_c2.depressedCubic a b))
    (N : ℕ) (hN : 1 ≤ N) (r : ℂ)
    (hr_mem : r ∈ Algebra.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))})
    (hr_root : r ^ 3 - (a : ℂ) * r + (b : ℂ) = 0) :
    IsSquare (4 * a ^ 3 - 27 * b ^ 2) := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hζprim : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N (by omega)
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}
  have hrE : r ∈ E := Algebra.adjoin_le (fun x hx => by
    simp only [Set.mem_singleton_iff] at hx; subst hx
    exact IntermediateField.mem_adjoin_simple_self ℚ ζ) hr_mem
  have hζE : ζ ∈ E := IntermediateField.mem_adjoin_simple_self ℚ ζ
  let ζE : E := ⟨ζ, hζE⟩
  have hζE_prim : IsPrimitiveRoot ζE N := by
    refine ⟨by ext; exact hζprim.pow_eq_one, fun l hl => ?_⟩
    exact hζprim.dvd_of_pow_eq_one l (by simpa using congrArg Subtype.val hl)
  have hsplit_XN : ((X ^ N - (1 : Polynomial ℚ)).map (algebraMap ℚ E)).Splits := by
    have hfac : (X ^ N - (1 : Polynomial ℚ)).map (algebraMap ℚ E) =
        ∏ ζ ∈ nthRootsFinset N (1 : E), (X - C ζ) := by
      have h1 := Polynomial.X_pow_sub_one_eq_prod (by omega : 0 < N) hζE_prim
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      exact h1
    rw [hfac]
    exact Polynomial.Splits.prod fun ζ _ => Polynomial.Splits.X_sub_C ζ
  have hζint : IsIntegral ℚ ζ :=
    ⟨X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by simp [hζprim.pow_eq_one]⟩
  have hmem_adj : ∀ x : E, (x : ℂ) ∈ Algebra.adjoin ℚ {ζ} := fun x => by
    have hx : (x : ℂ) ∈ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra := x.2
    have heq := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζint.isAlgebraic
    rwa [heq] at hx
  haveI : Polynomial.IsSplittingField ℚ E (X ^ N - 1) := by
    refine ⟨hsplit_XN, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hζ_root : ζE ∈ (X ^ N - (1 : Polynomial ℚ)).rootSet E :=
      Polynomial.mem_rootSet.mpr ⟨(Polynomial.monic_X_pow_sub_C (1 : ℚ) (by omega)).ne_zero, by
        rw [Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_one, hζE_prim.pow_eq_one, sub_self]⟩
    have hsub : Algebra.adjoin ℚ {ζE} ≤ Algebra.adjoin ℚ ((X ^ N - (1 : Polynomial ℚ)).rootSet E) :=
      Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hζ_root)
    have hxC : (x : ℂ) ∈ Algebra.adjoin ℚ {ζ} := hmem_adj x
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hxC
    obtain ⟨q, hq⟩ := hxC
    have hqE : Polynomial.aeval ζE q = x := Subtype.ext (by
      have := hq; simpa [ζE, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using this)
    have hx_ad : x ∈ Algebra.adjoin ℚ {ζE} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨q, hqE⟩
    exact hsub hx_ad
  haveI : FiniteDimensional ℚ E := Polynomial.IsSplittingField.finiteDimensional E (X ^ N - 1)
  haveI : Normal ℚ E := Normal.of_isSplittingField (X ^ N - 1)
  haveI : IsGalois ℚ E := by
    have hsep : (X ^ N - (1 : Polynomial ℚ)).Separable := by
      rw [← map_one C]
      exact Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)) one_ne_zero
    exact IsGalois.of_separable_splitting_field hsep
  have hcomm : ∀ σ τ : E ≃ₐ[ℚ] E, σ * τ = τ * σ := fun σ τ => by
    haveI : NeZero N := ⟨Nat.ne_of_gt hN⟩
    have hpow_of : ∀ ρ : E ≃ₐ[ℚ] E, ∃ k : ℕ, ρ ζE = ζE ^ k := fun ρ => by
      have h1 : (ρ ζE) ^ N = 1 := by rw [← map_pow, hζE_prim.pow_eq_one, map_one]
      obtain ⟨k, _, hk⟩ := hζE_prim.eq_pow_of_pow_eq_one h1
      exact ⟨k, hk.symm⟩
    obtain ⟨k, hk⟩ := hpow_of σ
    obtain ⟨m, hm⟩ := hpow_of τ
    apply AlgEquiv.ext; intro x
    have hxC : (x : ℂ) ∈ Algebra.adjoin ℚ {ζ} := hmem_adj x
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hxC
    obtain ⟨q, hq⟩ := hxC
    have hqE : Polynomial.aeval ζE q = x := Subtype.ext (by
      simpa [ζE, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using hq)
    have hstep : ∀ (ρ : E ≃ₐ[ℚ] E) (z : E), ρ (Polynomial.aeval z q) = Polynomial.aeval (ρ z) q :=
      fun ρ z => (Polynomial.aeval_algHom_apply ρ.toAlgHom z q).symm
    change σ (τ x) = τ (σ x)
    calc σ (τ x) = σ (τ (Polynomial.aeval ζE q)) := by rw [hqE]
      _ = Polynomial.aeval (σ (τ ζE)) q := by rw [hstep τ ζE, hstep σ (τ ζE)]
      _ = Polynomial.aeval (ζE ^ (k * m)) q := by rw [hm, map_pow, hk, ← pow_mul]
      _ = Polynomial.aeval (ζE ^ (m * k)) q := by rw [mul_comm]
      _ = Polynomial.aeval (τ (σ ζE)) q := by rw [pow_mul, ← hm, ← map_pow, ← hk]
      _ = τ (σ (Polynomial.aeval ζE q)) := by rw [← hstep τ (σ ζE), ← hstep σ ζE]
      _ = τ (σ x) := by rw [hqE]
  set p := OMA.S_mo_86401_c2.depressedCubic a b
  let rE : E := ⟨r, hrE⟩
  have hmin_eq : ∀ y : E, Polynomial.aeval y p = 0 → minpoly ℚ y = p := fun y hy =>
    (minpoly.eq_of_irreducible_of_monic hirr hy (depressedCubic_monic a b)).symm
  have hrE_root : Polynomial.aeval rE p = 0 := Subtype.ext (by
    simpa [p, rE, OMA.S_mo_86401_c2.depressedCubic] using hr_root)
  have hsplits_p : (p.map (algebraMap ℚ E)).Splits := by
    have h := Normal.splits ‹Normal ℚ E› rE
    rwa [hmin_eq rE hrE_root] at h
  have hroots_card : (p.map (algebraMap ℚ E)).roots.card = 3 := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits_p,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ E).injective,
      depressedCubic_natDegree a b]
  obtain ⟨r₁, r₂, r₃, hroots⟩ := Multiset.card_eq_three.mp hroots_card
  have hfac : p.map (algebraMap ℚ E) = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
    have := Polynomial.Splits.eq_prod_roots hsplits_p
    have hmonE : (p.map (algebraMap ℚ E)).Monic := (depressedCubic_monic a b).map (algebraMap ℚ E)
    rw [hmonE.leadingCoeff, map_one, one_mul, hroots] at this
    simpa [mul_assoc] using this
  have hfacC : X ^ 3 - C (a : ℂ) * X + C (b : ℂ) =
      (X - C (r₁ : ℂ)) * (X - C (r₂ : ℂ)) * (X - C (r₃ : ℂ)) := by
    have := congrArg (Polynomial.map E.val.toRingHom) hfac
    simpa [p, OMA.S_mo_86401_c2.depressedCubic, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_add, Polynomial.map_pow] using this
  let δ : E := (r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)
  have hδ_sq : δ ^ 2 = algebraMap ℚ E (4 * a ^ 3 - 27 * b ^ 2) := by
    apply Subtype.ext
    have hC := (disc_identity (a : ℂ) (b : ℂ) r₁ r₂ r₃ hfacC).symm
    show (((r₁ : ℂ) - r₂) * ((r₂ : ℂ) - r₃) * ((r₃ : ℂ) - r₁)) ^ 2 =
      ((4 * a ^ 3 - 27 * b ^ 2 : ℚ) : ℂ)
    push_cast; exact hC
  have hroot_mem : ∀ y : E, Polynomial.aeval y p = 0 ↔ y = r₁ ∨ y = r₂ ∨ y = r₃ := fun y => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hfac]
    simp [mul_eq_zero, sub_eq_zero, or_assoc]
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have hΔ0 : 4 * a ^ 3 - 27 * b ^ 2 = 0 := by
      have : algebraMap ℚ E (4 * a ^ 3 - 27 * b ^ 2) = 0 := by rw [← hδ_sq, h0, zero_pow (by omega)]
      exact (algebraMap ℚ E).injective (by simpa using this)
    have hrat : ∃ q : ℚ, q ^ 3 - a * q + b = 0 := by
      by_cases ha0 : a = 0
      · subst ha0; exact ⟨0, by simp [show b = 0 by nlinarith]⟩
      · exact ⟨3 * b / (2 * a), by field_simp; linear_combination -b * hΔ0⟩
    obtain ⟨q, hq⟩ := hrat
    have hrt : p.IsRoot q := by
      show p.eval q = 0
      simpa [p, OMA.S_mo_86401_c2.depressedCubic] using hq
    obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hrt
    rcases hirr.isUnit_or_isUnit hg with hu | hv
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [Polynomial.natDegree_X_sub_C] at this; omega
    · have hg0 : g ≠ 0 := fun h => hirr.ne_zero (by rw [hg, h, mul_zero])
      have := Polynomial.natDegree_eq_zero_of_isUnit hv
      have hdeg := depressedCubic_natDegree a b
      have hdeg' : ((X - C q) * g).natDegree = 3 := by rw [← hg]; exact hdeg
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero q) hg0, Polynomial.natDegree_X_sub_C] at hdeg'
      omega
  have h12 : r₁ ≠ r₂ := fun h => hδ_ne (by simp [δ, h])
  have h23 : r₂ ≠ r₃ := fun h => hδ_ne (by simp [δ, h])
  have h31 : r₃ ≠ r₁ := fun h => hδ_ne (by simp [δ, h])
  have htrans : ∀ x y : E, Polynomial.aeval x p = 0 → Polynomial.aeval y p = 0 →
      ∃ τ : E ≃ₐ[ℚ] E, τ x = y := fun x y hx hy =>
    minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic y) (by rwa [hmin_eq y hy])
  have hfix : ∀ σ : E ≃ₐ[ℚ] E, σ δ = δ := fun σ => by
    have hpm : σ δ = δ ∨ σ δ = -δ :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hδ_sq, AlgEquiv.commutes])
    rcases hpm with h | h
    · exact h
    · exfalso
      have hperm : ∀ x : E, (x = r₁ ∨ x = r₂ ∨ x = r₃) →
          σ x = r₁ ∨ σ x = r₂ ∨ σ x = r₃ := fun x hx => by
        rw [← hroot_mem] at hx ⊢
        rw [Polynomial.aeval_algHom_apply, hx, map_zero]
      have hno_fix : ∀ x y z : E, y ≠ z →
          Polynomial.aeval x p = 0 → Polynomial.aeval y p = 0 →
          σ x = x → σ y = z → False := fun x y z hne hx hy hfx hsy => by
        obtain ⟨τ, hτ⟩ := htrans x y hx hy
        have heq : σ (τ x) = τ (σ x) := congrArg (fun f : E ≃ₐ[ℚ] E => f x) (hcomm σ τ)
        rw [hτ, hsy, hfx, hτ] at heq
        exact hne heq.symm
      have hp1 : Polynomial.aeval r₁ p = 0 := (hroot_mem r₁).mpr (Or.inl rfl)
      have hp2 : Polynomial.aeval r₂ p = 0 := (hroot_mem r₂).mpr (Or.inr (Or.inl rfl))
      have hp3 : Polynomial.aeval r₃ p = 0 := (hroot_mem r₃).mpr (Or.inr (Or.inr rfl))
      have hs1 := hperm r₁ (Or.inl rfl)
      have hs2 := hperm r₂ (Or.inr (Or.inl rfl))
      have hs3 := hperm r₃ (Or.inr (Or.inr rfl))
      -- Direct clean case split on σ r₁
      by_cases hf1 : σ r₁ = r₁
      · rcases hs2 with h2 | h2 | h2
        · exact h12 (σ.injective (hf1.trans h2.symm))
        · rcases hs3 with h3 | h3 | h3
          · exact h31 (σ.injective (h3.trans hf1.symm))
          · exact h23 (σ.injective (h2.trans h3.symm))
          · have hδeq : σ δ = δ := by simp [δ, hf1, h2, h3]
            exact hδ_ne (by linear_combination (hδeq.symm.trans h) / 2)
        · exact hno_fix r₁ r₂ r₃ h23 hp1 hp2 hf1 h2
      · rcases hs1 with h1 | h1 | h1
        · exact hf1 h1
        · rcases hs2 with h2 | h2 | h2
          · rcases hs3 with h3 | h3 | h3
            · exact h23 (σ.injective (h2.trans h3.symm))
            · exact h31.symm (σ.injective (h1.trans h3.symm))
            · exact hno_fix r₃ r₁ r₂ h12 hp3 hp1 h3 h1
          · exact h12 (σ.injective (h1.trans h2.symm))
          · rcases hs3 with h3 | h3 | h3
            · have hδeq : σ δ = δ := by simp [δ, h1, h2, h3]; ring
              exact hδ_ne (by linear_combination (hδeq.symm.trans h) / 2)
            · exact h31 (σ.injective (h3.trans h1.symm))
            · exact h23 (σ.injective (h2.trans h3.symm))
        · rcases hs2 with h2 | h2 | h2
          · rcases hs3 with h3 | h3 | h3
            · exact h23 (σ.injective (h2.trans h3.symm))
            · have hδeq : σ δ = δ := by simp [δ, h1, h2, h3]; ring
              exact hδ_ne (by linear_combination (hδeq.symm.trans h) / 2)
            · exact h31.symm (σ.injective (h1.trans h3.symm))
          · exact hno_fix r₂ r₁ r₃ h31.symm hp2 hp1 h2 h1
          · exact h12 (σ.injective (h1.trans h2.symm))
  have hmem_bot : δ ∈ (⊥ : IntermediateField ℚ E) := by
    rw [← IsGalois.fixedField_top (F := ℚ) (E := E), IntermediateField.mem_fixedField_iff]
    intro σ _; exact hfix σ
  rw [IntermediateField.mem_bot] at hmem_bot
  obtain ⟨d, hd⟩ := hmem_bot
  refine ⟨d, ?_⟩
  apply (algebraMap ℚ E).injective
  rw [map_mul, ← sq, hd, hδ_sq]

/-! ### Section 6: Examples 1 (`x^3-3x+1`), 2 (`x^3-21x+7`), 3 (`x^3-19x+19`) -/

private lemma cubic_three_roots_complete {a b r₁ r₂ r₃ : ℝ}
    (h1 : r₁ ^ 3 - a * r₁ + b = 0)
    (h2 : r₂ ^ 3 - a * r₂ + b = 0)
    (h3 : r₃ ^ 3 - a * r₃ + b = 0)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) :
    ∀ r : ℝ, r ^ 3 - a * r + b = 0 → r = r₁ ∨ r = r₂ ∨ r = r₃ := by
  set p : Polynomial ℝ := X ^ 3 - C a * X + C b
  have hdeg : p.natDegree = 3 := by dsimp [p]; compute_degree!
  have hp0 : p ≠ 0 := fun h => by rw [h] at hdeg; simp at hdeg
  have hfac : (X - C r₁) * (X - C r₂) * (X - C r₃) = p := by
    have hs1 : r₁ + r₂ + r₃ = 0 := by
      have : (r₁ - r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 - a) = 0 := by linear_combination h1 - h2
      have eq12 : r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 - a = 0 :=
        (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h12)
      have : (r₁ - r₃) * (r₁ ^ 2 + r₁ * r₃ + r₃ ^ 2 - a) = 0 := by linear_combination h1 - h3
      have eq13 : r₁ ^ 2 + r₁ * r₃ + r₃ ^ 2 - a = 0 :=
        (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h13)
      have : (r₂ - r₃) * (r₁ + r₂ + r₃) = 0 := by linear_combination eq12 - eq13
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h23)
    have ha : a = -(r₁ * r₂ + r₂ * r₃ + r₃ * r₁) := by
      have : (r₁ - r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 - a) = 0 := by linear_combination h1 - h2
      have eq12 : r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 - a = 0 :=
        (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h12)
      have hr3 : r₃ = -(r₁ + r₂) := by linear_combination hs1
      rw [hr3]; linear_combination -eq12
    have hb : b = -(r₁ * r₂ * r₃) := by
      have hr3 : r₃ = -(r₁ + r₂) := by linear_combination hs1
      rw [hr3] at ha ⊢; linear_combination h1 + r₁ * ha
    dsimp [p]; rw [ha, hb]
    have hr3 : r₃ = -(r₁ + r₂) := by linear_combination hs1
    rw [hr3]; simp only [map_neg, map_add, map_mul]; ring
  intro r hr
  have : ((X - C r₁) * (X - C r₂) * (X - C r₃)).eval r = 0 := by rw [hfac]; simpa [p] using hr
  simpa [mul_eq_zero, sub_eq_zero, or_assoc] using this

private lemma ex1_part :
    (∀ k : ℕ, (k = 2 ∨ k = 4 ∨ k = 8) →
      (2 * Real.cos (k * Real.pi / 9)) ^ 3 - 3 * (2 * Real.cos (k * Real.pi / 9)) + 1 = 0) ∧
    (2 * Real.cos (2 * Real.pi / 9) ≠ 2 * Real.cos (4 * Real.pi / 9) ∧
     2 * Real.cos (2 * Real.pi / 9) ≠ 2 * Real.cos (8 * Real.pi / 9) ∧
     2 * Real.cos (4 * Real.pi / 9) ≠ 2 * Real.cos (8 * Real.pi / 9)) ∧
    (∀ r : ℝ, r ^ 3 - 3 * r + 1 = 0 →
      r = 2 * Real.cos (2 * Real.pi / 9) ∨
      r = 2 * Real.cos (4 * Real.pi / 9) ∨
      r = 2 * Real.cos (8 * Real.pi / 9)) ∧
    (4 * (3 : ℤ) ^ 3 - 27 * (1 : ℤ) ^ 2 = 9 ^ 2 ∧
     (3 : ℤ) ^ 2 ∣ 4 * (3 : ℤ) ^ 3 - 27 * (1 : ℤ) ^ 2 ∧
     ¬ (3 : ℤ) ∣ 1) := by
  have hroot : ∀ k : ℕ, (k = 2 ∨ k = 4 ∨ k = 8) →
      (2 * Real.cos (k * Real.pi / 9)) ^ 3 - 3 * (2 * Real.cos (k * Real.pi / 9)) + 1 = 0 := by
    intro k hk
    have hcos3 : Real.cos (3 * ((k : ℝ) * Real.pi / 9)) = -1 / 2 := by
      rcases hk with rfl | rfl | rfl
      · rw [show 3 * (((2 : ℕ) : ℝ) * Real.pi / 9) = Real.pi - Real.pi / 3 by push_cast; ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
      · rw [show 3 * (((4 : ℕ) : ℝ) * Real.pi / 9) = Real.pi / 3 + Real.pi by push_cast; ring,
          Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
      · rw [show 3 * (((8 : ℕ) : ℝ) * Real.pi / 9) = (Real.pi - Real.pi / 3) + 2 * Real.pi by push_cast; ring,
          Real.cos_add_two_pi, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
    rw [Real.cos_three_mul] at hcos3
    linear_combination 2 * hcos3
  have hpi := Real.pi_pos
  have h24 : 2 * Real.cos (2 * Real.pi / 9) ≠ 2 * Real.cos (4 * Real.pi / 9) :=
    ne_of_gt (mul_lt_mul_of_pos_left
      (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)) (by norm_num))
  have h28 : 2 * Real.cos (2 * Real.pi / 9) ≠ 2 * Real.cos (8 * Real.pi / 9) :=
    ne_of_gt (mul_lt_mul_of_pos_left
      (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)) (by norm_num))
  have h48 : 2 * Real.cos (4 * Real.pi / 9) ≠ 2 * Real.cos (8 * Real.pi / 9) :=
    ne_of_gt (mul_lt_mul_of_pos_left
      (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)) (by norm_num))
  refine ⟨hroot, ⟨h24, h28, h48⟩, ?_, by decide⟩
  exact cubic_three_roots_complete
    (by simpa using hroot 2 (Or.inl rfl))
    (by simpa using hroot 4 (Or.inr (Or.inl rfl)))
    (by simpa using hroot 8 (Or.inr (Or.inr rfl))) h24 h28 h48

private lemma ex2_part :
    (∀ k : ℕ, (k = 2 ∨ k = 4 ∨ k = 8) →
      2 * Real.cos (k * Real.pi / 7) ≠ 0 ∧
      (3 / (2 * Real.cos (k * Real.pi / 7)) + 2) ^ 3
        - 21 * (3 / (2 * Real.cos (k * Real.pi / 7)) + 2) + 7 = 0) ∧
    (3 / (2 * Real.cos (2 * Real.pi / 7)) + 2 ≠ 3 / (2 * Real.cos (4 * Real.pi / 7)) + 2 ∧
     3 / (2 * Real.cos (2 * Real.pi / 7)) + 2 ≠ 3 / (2 * Real.cos (8 * Real.pi / 7)) + 2 ∧
     3 / (2 * Real.cos (4 * Real.pi / 7)) + 2 ≠ 3 / (2 * Real.cos (8 * Real.pi / 7)) + 2) ∧
    (∀ r : ℝ, r ^ 3 - 21 * r + 7 = 0 →
      r = 3 / (2 * Real.cos (2 * Real.pi / 7)) + 2 ∨
      r = 3 / (2 * Real.cos (4 * Real.pi / 7)) + 2 ∨
      r = 3 / (2 * Real.cos (8 * Real.pi / 7)) + 2) ∧
    (4 * (21 : ℤ) ^ 3 - 27 * (7 : ℤ) ^ 2 = 189 ^ 2) := by
  have hpi := Real.pi_pos
  have hroot : ∀ k : ℕ, (k = 2 ∨ k = 4 ∨ k = 8) →
      2 * Real.cos (k * Real.pi / 7) ≠ 0 ∧
      (3 / (2 * Real.cos (k * Real.pi / 7)) + 2) ^ 3
        - 21 * (3 / (2 * Real.cos (k * Real.pi / 7)) + 2) + 7 = 0 := by
    intro k hk
    have hcubic : ∀ m : ℕ, m ≠ 0 → m < 7 →
        (2 * Real.cos (2 * m * Real.pi / 7)) ^ 3 + (2 * Real.cos (2 * m * Real.pi / 7)) ^ 2 -
          2 * (2 * Real.cos (2 * m * Real.pi / 7)) - 1 = 0 := fun m hm1 hm2 => by
      set θ := 2 * (m : ℝ) * Real.pi / 7
      have hne : Real.cos θ ≠ 1 := by
        intro h1; rw [Real.cos_eq_one_iff] at h1; rcases h1 with ⟨n, hn⟩
        have h : ((7 * n : ℤ) : ℝ) = (m : ℤ) := by
          have hpi0 : Real.pi ≠ 0 := hpi.ne'
          have hn' : (n : ℝ) * (2 * Real.pi) = 2 * (m : ℝ) * Real.pi / 7 := hn
          have h7 : 7 * (n : ℝ) = (m : ℝ) := by
            have : (7 * (n : ℝ) - (m : ℝ)) * (2 * Real.pi) = 0 := by linarith
            have := (mul_eq_zero.mp this).resolve_right (by linarith : 2 * Real.pi ≠ 0)
            linarith
          push_cast; linarith
        have h' : 7 * n = (m : ℤ) := by exact_mod_cast h
        omega
      have h4 : Real.cos (2 * (2 * θ)) = Real.cos (3 * θ) := by
        have : 2 * (2 * θ) = (m : ℝ) * (2 * Real.pi) - 3 * θ := by dsimp [θ]; ring
        rw [this, Real.cos_nat_mul_two_pi_sub]
      rw [Real.cos_two_mul, Real.cos_two_mul, Real.cos_three_mul] at h4
      have hfac : (Real.cos θ - 1) * (8 * Real.cos θ ^ 3 + 4 * Real.cos θ ^ 2 - 4 * Real.cos θ - 1) = 0 := by
        linear_combination h4
      have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
      linear_combination h0
    have hc : (2 * Real.cos (k * Real.pi / 7)) ^ 3 + (2 * Real.cos (k * Real.pi / 7)) ^ 2 -
        2 * (2 * Real.cos (k * Real.pi / 7)) - 1 = 0 := by
      rcases hk with rfl | rfl | rfl
      · simpa [show ((2 : ℕ) : ℝ) * Real.pi / 7 = 2 * ((1 : ℕ) : ℝ) * Real.pi / 7 by push_cast; ring]
          using hcubic 1 (by omega) (by omega)
      · have h := hcubic 2 (by omega) (by omega)
        rwa [show 2 * ((2 : ℕ) : ℝ) * Real.pi / 7 = ((4 : ℕ) : ℝ) * Real.pi / 7 by push_cast; ring] at h
      · have h := hcubic 4 (by omega) (by omega)
        rwa [show 2 * ((4 : ℕ) : ℝ) * Real.pi / 7 = ((8 : ℕ) : ℝ) * Real.pi / 7 by push_cast; ring] at h
    have hne0 : 2 * Real.cos (k * Real.pi / 7) ≠ 0 := fun h0 => by
      rw [h0] at hc; norm_num at hc
    refine ⟨hne0, ?_⟩
    set c := 2 * Real.cos (k * Real.pi / 7)
    have he : (3 / c + 2) ^ 3 - 21 * (3 / c + 2) + 7 = -27 * (c ^ 3 + c ^ 2 - 2 * c - 1) / c ^ 3 := by
      field_simp; ring
    rw [he, hc]; simp
  have hcos_eq : Real.cos (8 * Real.pi / 7) = Real.cos (6 * Real.pi / 7) := by
    rw [show 8 * Real.pi / 7 = 2 * Real.pi - 6 * Real.pi / 7 by ring, Real.cos_two_pi_sub]
  have hc24 : 2 * Real.cos (2 * Real.pi / 7) ≠ 2 * Real.cos (4 * Real.pi / 7) :=
    ne_of_gt (mul_lt_mul_of_pos_left
      (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)) (by norm_num))
  have hc28 : 2 * Real.cos (2 * Real.pi / 7) ≠ 2 * Real.cos (8 * Real.pi / 7) := by
    rw [hcos_eq]
    exact ne_of_gt (mul_lt_mul_of_pos_left
      (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)) (by norm_num))
  have hc48 : 2 * Real.cos (4 * Real.pi / 7) ≠ 2 * Real.cos (8 * Real.pi / 7) := by
    rw [hcos_eq]
    exact ne_of_gt (mul_lt_mul_of_pos_left
      (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)) (by norm_num))
  have hinv_ne : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 → x ≠ y → 3 / x + 2 ≠ 3 / y + 2 := fun {x y} hx hy hxy heq =>
    hxy (by
      have h3 : 3 / x = 3 / y := by linarith
      have hmul : 3 * y = 3 * x := (div_eq_div_iff hx hy).mp h3
      linarith)
  have h24 := hinv_ne (by simpa using (hroot 2 (Or.inl rfl)).1) (by simpa using (hroot 4 (Or.inr (Or.inl rfl))).1) hc24
  have h28 := hinv_ne (by simpa using (hroot 2 (Or.inl rfl)).1) (by simpa using (hroot 8 (Or.inr (Or.inr rfl))).1) hc28
  have h48 := hinv_ne (by simpa using (hroot 4 (Or.inr (Or.inl rfl))).1) (by simpa using (hroot 8 (Or.inr (Or.inr rfl))).1) hc48
  refine ⟨hroot, ⟨h24, h28, h48⟩, ?_, by decide⟩
  exact cubic_three_roots_complete
    (by simpa using (hroot 2 (Or.inl rfl)).2)
    (by simpa using (hroot 4 (Or.inr (Or.inl rfl))).2)
    (by simpa using (hroot 8 (Or.inr (Or.inr rfl))).2) h24 h28 h48

/-! ### Example 3: `x^3 - 19x + 19` via exact `ℤ[X] / (Φ₁₉(X))` arithmetic -/

private abbrev Z19 := Fin 19 → ℤ

private def z19Zero : Z19 := fun _ => 0
private def z19Const (c : ℤ) : Z19 := fun i => if i = 0 then c else 0
private def z19Add (a b : Z19) : Z19 := fun i => a i + b i
private def z19Sub (a b : Z19) : Z19 := fun i => a i - b i
private def z19Scale (s : ℤ) (a : Z19) : Z19 := fun i => s * a i
private def z19Mul (a b : Z19) : Z19 :=
  fun k => ∑ i : Fin 19, a i * b (k - i)
private def z19IsZero (a : Z19) : Bool :=
  (List.finRange 19).all (fun i => a i == a 0)

private def z19Mon (m : ℕ) (s : ℤ) : Z19 :=
  fun i => if i.val = m % 19 then s else 0

private def z19Cos2 (m : ℕ) : Z19 :=
  let s : ℤ := if m % 2 = 1 then -1 else 1
  z19Add (z19Mon m s) (z19Mon (19 - m % 19) s)

private def z19Sin2i (m : ℕ) : Z19 :=
  let s : ℤ := if m % 2 = 1 then -1 else 1
  z19Sub (z19Mon m s) (z19Mon (19 - m % 19) s)

private def z19C (k : ℕ) : Z19 :=
  z19Add (z19Add (z19Cos2 k) (z19Cos2 (7 * k))) (z19Cos2 (49 * k))

private def z19Si (k : ℕ) : Z19 :=
  z19Add (z19Add (z19Sin2i k) (z19Sin2i (7 * k))) (z19Sin2i (49 * k))

private def z19Leg (x : ℕ) : ℤ :=
  let r := x % 19
  if r = 0 then 0 else if (r ^ 9) % 19 = 1 then 1 else -1

private def z19G : Z19 := fun i => z19Leg i.val

private lemma z19_cubic_check : ∀ k ∈ ([1, 3, 9] : List ℕ),
    z19IsZero (z19Add (z19Sub (z19Sub (z19Mul (z19Mul (z19C k) (z19C k)) (z19C k))
      (z19Mul (z19C k) (z19C k))) (z19Scale 6 (z19C k))) (z19Const 7)) = true := by
  decide

private lemma z19_g_sq_check : z19IsZero (z19Add (z19Mul z19G z19G) (z19Const 19)) = true := by
  decide

private lemma z19_sin_cos_1 :
    z19IsZero (z19Sub (z19Mul (z19Scale (-1) z19G) (z19C 1))
      (z19Mul (z19Si 1) (z19Sub (z19Const 7) (z19Scale 2 (z19C 1))))) = true := by
  decide

private lemma z19_sin_cos_9 :
    z19IsZero (z19Sub (z19Mul (z19Scale (-1) z19G) (z19C 9))
      (z19Mul (z19Si 9) (z19Sub (z19Const 7) (z19Scale 2 (z19C 9))))) = true := by
  decide

private lemma z19_sin_cos_3 :
    z19IsZero (z19Add (z19Mul (z19Scale (-1) z19G) (z19C 3))
      (z19Mul (z19Si 3) (z19Sub (z19Const 7) (z19Scale 2 (z19C 3))))) = true := by
  decide

private lemma z19_csc_check : ∀ k ∈ ([1, 3, 9] : List ℕ),
    let t1 := z19Sin2i k
    let t2 := z19Sin2i (7 * k)
    let t3 := z19Sin2i (49 * k)
    z19IsZero (z19Add (z19Add (z19Add (z19Mul t2 t3) (z19Mul t1 t3)) (z19Mul t1 t2))
      (z19Mul (z19Mul (z19Mul t1 t2) t3) (z19Add (z19Add t1 t2) t3))) = true := by
  decide

private lemma z19_g_skew : ∀ i : Fin 19, z19G (-i) = -z19G i := by decide

private noncomputable def η19 : ℂ := -Complex.exp (Real.pi * Complex.I / 19)

private lemma η19_pow19 : η19 ^ 19 = 1 := by
  dsimp [η19]
  rw [neg_pow, show (-1 : ℂ) ^ 19 = -1 by norm_num, ← Complex.exp_nat_mul]
  rw [show ((19 : ℕ) : ℂ) * (Real.pi * Complex.I / 19) = Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  norm_num

private lemma η19_ne_one : η19 ≠ 1 := by
  intro h
  have := congrArg Complex.im h
  have he : η19 = -Complex.exp (((Real.pi / 19 : ℝ) : ℂ) * Complex.I) := by
    dsimp [η19]; congr 2; push_cast; ring
  rw [he, Complex.neg_im, Complex.exp_ofReal_mul_I_im, Complex.one_im] at this
  have hpos : 0 < Real.sin (Real.pi / 19) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

private lemma η19_sum_zero : ∑ i : Fin 19, η19 ^ i.val = 0 := by
  have h1 : (∑ i : Fin 19, η19 ^ i.val) * (η19 - 1) = η19 ^ 19 - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => η19 ^ i)]
    exact geom_sum_mul η19 19
  rw [mul_comm] at h1
  rw [η19_pow19, sub_self] at h1
  exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr η19_ne_one)

private lemma η19_pow_mod (m : ℕ) : η19 ^ m = η19 ^ (m % 19) := by
  have h := Nat.div_add_mod m 19
  conv_lhs => rw [← h, pow_add, pow_mul, η19_pow19, one_pow, one_mul]

private noncomputable def evalZ19 (a : Z19) : ℂ := ∑ i : Fin 19, (a i : ℂ) * η19 ^ i.val

private lemma evalZ19_eq_zero_of_isZero {a : Z19} (ha : z19IsZero a = true) : evalZ19 a = 0 := by
  have hall : ∀ i : Fin 19, a i = a 0 := fun i => by
    have := List.all_eq_true.mp ha i (List.mem_finRange i)
    exact eq_of_beq this
  dsimp [evalZ19]
  simp_rw [hall, ← Finset.mul_sum, η19_sum_zero, mul_zero]

private lemma evalZ19_const (c : ℤ) : evalZ19 (z19Const c) = (c : ℂ) := by
  dsimp [evalZ19, z19Const]
  rw [Finset.sum_eq_single (0 : Fin 19) (fun i _ hi => by simp [hi]) (by simp)]
  simp

private lemma evalZ19_add (a b : Z19) : evalZ19 (z19Add a b) = evalZ19 a + evalZ19 b := by
  dsimp [evalZ19, z19Add]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring

private lemma evalZ19_sub (a b : Z19) : evalZ19 (z19Sub a b) = evalZ19 a - evalZ19 b := by
  dsimp [evalZ19, z19Sub]; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring

private lemma evalZ19_scale (s : ℤ) (a : Z19) : evalZ19 (z19Scale s a) = (s : ℂ) * evalZ19 a := by
  dsimp [evalZ19, z19Scale]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring

private lemma evalZ19_mul (a b : Z19) : evalZ19 (z19Mul a b) = evalZ19 a * evalZ19 b := by
  dsimp [evalZ19, z19Mul]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  trans ∑ k : Fin 19, ∑ i : Fin 19, (a i : ℂ) * (b (k - i) : ℂ) * η19 ^ k.val
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by push_cast; ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_bij (fun k _ => k - i) (fun _ _ => Finset.mem_univ _)
      (fun k₁ _ k₂ _ h => by exact sub_left_injective h)
      (fun j _ => ⟨j + i, Finset.mem_univ _, by simp⟩) (fun k _ => ?_)
    have hpow : η19 ^ k.val = η19 ^ i.val * η19 ^ (k - i).val := by
      rw [← pow_add, η19_pow_mod k.val, η19_pow_mod (i.val + (k - i).val)]
      congr 1
      have : (i + (k - i) : Fin 19).val = k.val := by simp
      rw [Fin.val_add] at this; rw [Nat.mod_eq_of_lt k.isLt]; exact this.symm
    rw [hpow]; ring

private lemma evalZ19_mon (m : ℕ) (s : ℤ) : evalZ19 (z19Mon m s) = (s : ℂ) * η19 ^ m := by
  dsimp [evalZ19, z19Mon]
  let idx : Fin 19 := ⟨m % 19, Nat.mod_lt m (by omega)⟩
  rw [Finset.sum_eq_single idx (fun i _ hi => by
    have : i.val ≠ m % 19 := fun h => hi (Fin.ext h)
    simp [this]) (by simp)]
  simp [idx, ← η19_pow_mod m]

private lemma η19_conj_eq (m : ℕ) : η19 ^ (19 - m % 19) = Complex.exp (-(m : ℂ) * (Real.pi * Complex.I / 19)) * (-1 : ℂ) ^ m := by
  have hbase : (-η19) = Complex.exp (((Real.pi / 19 : ℝ) : ℂ) * Complex.I) := by
    dsimp [η19]; rw [neg_neg]; congr 1; push_cast; ring
  have hm : η19 ^ (19 - m % 19) * η19 ^ m = 1 := by
    rw [← pow_add, η19_pow_mod (19 - m % 19 + m), show (19 - m % 19 + m) % 19 = 0 by omega, pow_zero]
  have hinv : η19 ^ m * (Complex.exp (-(m : ℂ) * (Real.pi * Complex.I / 19)) * (-1 : ℂ) ^ m) = 1 := by
    have hηm : η19 ^ m = (-1 : ℂ) ^ m * Complex.exp ((m : ℂ) * (Real.pi * Complex.I / 19)) := by
      dsimp [η19]; rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
    rw [hηm]
    calc (-1 : ℂ) ^ m * Complex.exp ((m : ℂ) * (Real.pi * Complex.I / 19)) *
          (Complex.exp (-(m : ℂ) * (Real.pi * Complex.I / 19)) * (-1 : ℂ) ^ m)
        = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) *
          (Complex.exp ((m : ℂ) * (Real.pi * Complex.I / 19)) *
           Complex.exp (-(m : ℂ) * (Real.pi * Complex.I / 19))) := by ring
      _ = ((-1 : ℂ) * (-1 : ℂ)) ^ m * Complex.exp 0 := by rw [← mul_pow, ← Complex.exp_add]; congr 2; ring
      _ = 1 := by norm_num
  exact mul_right_cancel₀ (pow_ne_zero m (by dsimp [η19]; exact neg_ne_zero.mpr (Complex.exp_ne_zero _)))
    (hm.trans (by rw [mul_comm]; exact hinv.symm))

private lemma evalZ19_cos2 (m : ℕ) :
    evalZ19 (z19Cos2 m) = ((2 * Real.cos ((m : ℝ) * (Real.pi / 19)) : ℝ) : ℂ) := by
  dsimp [z19Cos2]
  rw [evalZ19_add, evalZ19_mon, evalZ19_mon]
  have hs : ((if m % 2 = 1 then (-1 : ℤ) else 1 : ℤ) : ℂ) = (-1 : ℂ) ^ m := by
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [if_neg (by omega), (Nat.even_iff.mpr h).neg_one_pow]; norm_num
    · rw [if_pos h, (Nat.odd_iff.mpr h).neg_one_pow]; norm_num
  rw [hs, η19_conj_eq m]
  have hηm : η19 ^ m = (-1 : ℂ) ^ m * Complex.exp ((m : ℂ) * (Real.pi * Complex.I / 19)) := by
    dsimp [η19]; rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
  have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; norm_num
  rw [hηm]
  have hcos : ((2 * Real.cos ((m : ℝ) * (Real.pi / 19)) : ℝ) : ℂ) =
      Complex.exp ((m : ℂ) * (Real.pi * Complex.I / 19)) +
      Complex.exp (-(m : ℂ) * (Real.pi * Complex.I / 19)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    rw [show (((m : ℝ) * (Real.pi / 19) : ℝ) : ℂ) * Complex.I = (m : ℂ) * (Real.pi * Complex.I / 19) by push_cast; ring,
      show -(((m : ℝ) * (Real.pi / 19) : ℝ) : ℂ) * Complex.I = -(m : ℂ) * (Real.pi * Complex.I / 19) by push_cast; ring]
    ring
  rw [hcos]
  linear_combination (Complex.exp ((m : ℂ) * (Real.pi * Complex.I / 19)) +
    Complex.exp (-(m : ℂ) * (Real.pi * Complex.I / 19))) * hsq

private lemma evalZ19_sin2i (m : ℕ) :
    evalZ19 (z19Sin2i m) = Complex.I * ((2 * Real.sin ((m : ℝ) * (Real.pi / 19)) : ℝ) : ℂ) := by
  dsimp [z19Sin2i]
  rw [evalZ19_sub, evalZ19_mon, evalZ19_mon]
  have hs : ((if m % 2 = 1 then (-1 : ℤ) else 1 : ℤ) : ℂ) = (-1 : ℂ) ^ m := by
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [if_neg (by omega), (Nat.even_iff.mpr h).neg_one_pow]; norm_num
    · rw [if_pos h, (Nat.odd_iff.mpr h).neg_one_pow]; norm_num
  rw [hs, η19_conj_eq m]
  have hηm : η19 ^ m = (-1 : ℂ) ^ m * Complex.exp ((m : ℂ) * (Real.pi * Complex.I / 19)) := by
    dsimp [η19]; rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
  have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; norm_num
  rw [hηm]
  have hsin : Complex.I * ((2 * Real.sin ((m : ℝ) * (Real.pi / 19)) : ℝ) : ℂ) =
      Complex.exp ((m : ℂ) * (Real.pi * Complex.I / 19)) -
      Complex.exp (-(m : ℂ) * (Real.pi * Complex.I / 19)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin]
    have h1 : ((m : ℝ) * (Real.pi / 19) : ℝ) * Complex.I = (m : ℂ) * (Real.pi * Complex.I / 19) := by
      push_cast; ring
    have h2 : -(((m : ℝ) * (Real.pi / 19) : ℝ) : ℂ) * Complex.I = -(m : ℂ) * (Real.pi * Complex.I / 19) := by
      push_cast; ring
    rw [h1, h2]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    have hexp_eq : Complex.exp (-(Complex.I * (m : ℂ) * Real.pi / 19)) =
        Complex.exp (-(m : ℂ) * (Real.pi * Complex.I / 19)) := by congr 1; ring
    have hexp_eq2 : Complex.exp (Complex.I * (m : ℂ) * Real.pi / 19) =
        Complex.exp ((m : ℂ) * (Real.pi * Complex.I / 19)) := by congr 1; ring
    field_simp; rw [hexp_eq, hexp_eq2, hI]; ring
  rw [hsin]
  linear_combination (Complex.exp ((m : ℂ) * (Real.pi * Complex.I / 19)) -
    Complex.exp (-(m : ℂ) * (Real.pi * Complex.I / 19))) * hsq

private lemma evalZ19_C (k : ℕ) :
    evalZ19 (z19C k) =
      ((2 * (Real.cos ((k : ℝ) * (Real.pi / 19)) + Real.cos (7 * (k : ℝ) * (Real.pi / 19)) +
        Real.cos (49 * (k : ℝ) * (Real.pi / 19))) : ℝ) : ℂ) := by
  dsimp [z19C]; rw [evalZ19_add, evalZ19_add, evalZ19_cos2, evalZ19_cos2, evalZ19_cos2]
  push_cast; ring

private lemma evalZ19_Si (k : ℕ) :
    evalZ19 (z19Si k) =
      Complex.I * ((2 * (Real.sin ((k : ℝ) * (Real.pi / 19)) + Real.sin (7 * (k : ℝ) * (Real.pi / 19)) +
        Real.sin (49 * (k : ℝ) * (Real.pi / 19))) : ℝ) : ℂ) := by
  dsimp [z19Si]; rw [evalZ19_add, evalZ19_add, evalZ19_sin2i, evalZ19_sin2i, evalZ19_sin2i]
  push_cast; ring

private lemma ex3_rel_sub {x y z : ℝ}
    (h : (Complex.I * (x : ℂ)) * (y : ℂ) - (Complex.I * (z : ℂ)) * (7 - 2 * (y : ℂ)) = 0) :
    x * y = z * (7 - 2 * y) := by
  have h' : Complex.I * ((x * y - z * (7 - 2 * y) : ℝ) : ℂ) = 0 := by
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]; linear_combination h
  have him := congrArg Complex.im h'
  simp [Complex.mul_im] at him; linarith

private lemma ex3_rel_add {x y z : ℝ}
    (h : (Complex.I * (x : ℂ)) * (y : ℂ) + (Complex.I * (z : ℂ)) * (7 - 2 * (y : ℂ)) = 0) :
    x * y = -(z * (7 - 2 * y)) := by
  have h' : Complex.I * ((x * y + z * (7 - 2 * y) : ℝ) : ℂ) = 0 := by
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]; linear_combination h
  have him := congrArg Complex.im h'
  simp [Complex.mul_im] at him; linarith

private lemma ex3_csc2_eq_neg_csc3 :
    OMA.S_mo_86401_c2.root19Csc 2 = -OMA.S_mo_86401_c2.root19Csc 3 := by
  have e1 : Real.sin ((2 : ℝ) * (Real.pi / 19)) = -Real.sin (7 * (3 : ℝ) * (Real.pi / 19)) := by
    rw [show 7 * (3 : ℝ) * (Real.pi / 19) = 2 * (Real.pi / 19) + Real.pi by ring, Real.sin_add_pi]; ring
  have e2 : Real.sin (7 * (2 : ℝ) * (Real.pi / 19)) = -Real.sin (49 * (3 : ℝ) * (Real.pi / 19)) := by
    rw [show 49 * (3 : ℝ) * (Real.pi / 19) = ((4 : ℕ) : ℝ) * (2 * Real.pi) - 5 * Real.pi / 19 by push_cast; ring,
      Real.sin_nat_mul_two_pi_sub,
      show 7 * (2 : ℝ) * (Real.pi / 19) = Real.pi - 5 * Real.pi / 19 by ring,
      Real.sin_pi_sub]; ring
  have e3 : Real.sin (49 * (2 : ℝ) * (Real.pi / 19)) = -Real.sin ((3 : ℝ) * (Real.pi / 19)) := by
    rw [show 49 * (2 : ℝ) * (Real.pi / 19) = (3 * (Real.pi / 19) + Real.pi) + ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
  dsimp [OMA.S_mo_86401_c2.root19Csc]
  rw [e1, e2, e3, inv_neg, inv_neg, inv_neg]
  rw [show -(Real.sin (7 * 3 * (Real.pi / 19)))⁻¹ + -(Real.sin (49 * 3 * (Real.pi / 19)))⁻¹ +
        -(Real.sin (3 * (Real.pi / 19)))⁻¹ =
      -((Real.sin (3 * (Real.pi / 19)))⁻¹ + (Real.sin (7 * 3 * (Real.pi / 19)))⁻¹ +
        (Real.sin (49 * 3 * (Real.pi / 19)))⁻¹) by ring, div_neg]

private lemma ex3_csc_aux {a1 a2 a3 : ℝ} (hs1 : a1 ≠ 0) (hs2 : a2 ≠ 0) (hs3 : a3 ≠ 0)
    (hR : 4 * a1 * a2 * a3 * (a1 + a2 + a3) = a2 * a3 + a1 * a3 + a1 * a2) :
    Real.sqrt 19 / (2 * (a1 + a2 + a3)) = 2 * Real.sqrt 19 / (a1⁻¹ + a2⁻¹ + a3⁻¹) := by
  have hmul : (a1⁻¹ + a2⁻¹ + a3⁻¹) * (a1 * a2 * a3) = a2 * a3 + a1 * a3 + a1 * a2 := by
    field_simp
  have hsum : a1⁻¹ + a2⁻¹ + a3⁻¹ = 4 * (a1 + a2 + a3) :=
    mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hs1 hs2) hs3) (by rw [hmul, ← hR]; ring)
  rw [hsum, show 4 * (a1 + a2 + a3) = 2 * (2 * (a1 + a2 + a3)) by ring,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma cos_ge_one_sub_sq_div_two (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h : 0 ≤ Real.cos x - (1 - x ^ 2 / 2) := by
    let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
    have hderiv : ∀ t, HasDerivAt f (t - Real.sin t) t := fun t => by
      have := (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2))
      have hd : HasDerivAt f (-Real.sin t - (0 - (2 : ℝ) * t ^ 1 / 2)) t := this
      have heq : t - Real.sin t = -Real.sin t - (0 - (2 : ℝ) * t ^ 1 / 2) := by ring
      rw [heq]; exact hd
    by_cases hx : 0 ≤ x
    · have hmono : MonotoneOn f (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
          (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hderiv t).deriv]; rw [interior_Ici] at ht
            have := Real.sin_le (le_of_lt ht); linarith)
      have h0 := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hx) hx
      have hf0 : f 0 = 0 := by simp [f]
      rw [hf0] at h0; exact h0
    · push Not at hx
      have hanti : AntitoneOn f (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
          (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hderiv t).deriv]; rw [interior_Iic] at ht
            have ht0 : 0 ≤ -t := by linarith [Set.mem_Iio.mp ht]
            have := Real.sin_le ht0
            rw [Real.sin_neg] at this; linarith)
      have h0 := hanti (Set.mem_Iic.mpr (le_of_lt hx)) (Set.mem_Iic.mpr (le_refl (0 : ℝ))) (le_of_lt hx)
      have hf0 : f 0 = 0 := by simp [f]
      rw [hf0] at h0; exact h0
  linarith

private noncomputable def cR19 (k : ℕ) : ℝ :=
  2 * (Real.cos ((k : ℝ) * (Real.pi / 19)) + Real.cos (7 * (k : ℝ) * (Real.pi / 19)) +
    Real.cos (49 * (k : ℝ) * (Real.pi / 19)))

private noncomputable def sR19 (k : ℕ) : ℝ :=
  2 * (Real.sin ((k : ℝ) * (Real.pi / 19)) + Real.sin (7 * (k : ℝ) * (Real.pi / 19)) +
    Real.sin (49 * (k : ℝ) * (Real.pi / 19)))

private lemma ex3_cos_part :
    (∀ k : ℕ, (k = 1 ∨ k = 3 ∨ k = 9) → cR19 k ≠ 0) ∧
    (2 < cR19 1 ∧ cR19 1 < 3) ∧
    (∀ k : ℕ, (k = 1 ∨ k = 3 ∨ k = 9) →
      Real.cos (k * (Real.pi / 19)) + Real.cos (7 * k * (Real.pi / 19)) +
        Real.cos (49 * k * (Real.pi / 19)) ≠ 0 ∧
      (OMA.S_mo_86401_c2.root19Cos k) ^ 3 - 19 * OMA.S_mo_86401_c2.root19Cos k + 19 = 0) ∧
    (OMA.S_mo_86401_c2.root19Cos 1 ≠ OMA.S_mo_86401_c2.root19Cos 3 ∧
     OMA.S_mo_86401_c2.root19Cos 1 ≠ OMA.S_mo_86401_c2.root19Cos 9 ∧
     OMA.S_mo_86401_c2.root19Cos 3 ≠ OMA.S_mo_86401_c2.root19Cos 9) := by
  let cR := cR19
  have hpi := Real.pi_pos
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hc_cubic : ∀ k : ℕ, (k = 1 ∨ k = 3 ∨ k = 9) →
      cR k ^ 3 - cR k ^ 2 - 6 * cR k + 7 = 0 := fun k hk => by
    have hz : z19IsZero _ = true := z19_cubic_check k (by rcases hk with rfl | rfl | rfl <;> decide)
    have hC := evalZ19_eq_zero_of_isZero hz
    simp only [evalZ19_add, evalZ19_sub, evalZ19_mul, evalZ19_scale, evalZ19_const, evalZ19_C] at hC
    have hR : ((cR k ^ 3 - cR k ^ 2 - 6 * cR k + 7 : ℝ) : ℂ) = 0 := by
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_ofNat]
      have hC' : ((cR k : ℂ) * cR k) * cR k - cR k * cR k - 6 * cR k + 7 = 0 := by
        simpa [cR, cR19] using hC
      linear_combination hC'
    exact_mod_cast hR
  have hc_ne0 : ∀ k : ℕ, (k = 1 ∨ k = 3 ∨ k = 9) → cR k ≠ 0 := fun k hk h0 => by
    have := hc_cubic k hk; rw [h0] at this; norm_num at this
  have hcos_root : ∀ k : ℕ, (k = 1 ∨ k = 3 ∨ k = 9) →
      Real.cos (k * (Real.pi / 19)) + Real.cos (7 * k * (Real.pi / 19)) +
        Real.cos (49 * k * (Real.pi / 19)) ≠ 0 ∧
      (OMA.S_mo_86401_c2.root19Cos k) ^ 3 - 19 * OMA.S_mo_86401_c2.root19Cos k + 19 = 0 := fun k hk => by
    have hne : cR k ≠ 0 := hc_ne0 k hk
    refine ⟨fun h0 => hne (by dsimp [cR, cR19]; linarith), ?_⟩
    have he : OMA.S_mo_86401_c2.root19Cos k = 7 / cR k - 2 := rfl
    rw [he]
    have hpoly : (7 / cR k - 2) ^ 3 - 19 * (7 / cR k - 2) + 19 =
        49 * (cR k ^ 3 - cR k ^ 2 - 6 * cR k + 7) / cR k ^ 3 := by
      field_simp; ring
    rw [hpoly, hc_cubic k hk]; simp
  have hc1_gt : 2 < cR 1 := by
    have h11 : Real.cos (49 * ((1 : ℕ) : ℝ) * (Real.pi / 19)) = Real.cos (11 * Real.pi / 19) := by
      rw [show 49 * ((1 : ℕ) : ℝ) * (Real.pi / 19) = 11 * Real.pi / 19 + 2 * Real.pi by push_cast; ring,
        Real.cos_add_two_pi]
    have b1 : 1 - (Real.pi / 19) ^ 2 / 2 ≤ Real.cos ((1 : ℝ) * (Real.pi / 19)) := by
      simpa using cos_ge_one_sub_sq_div_two (Real.pi / 19)
    have b2 : 1 - (7 * Real.pi / 19) ^ 2 / 2 ≤ Real.cos (7 * (1 : ℝ) * (Real.pi / 19)) := by
      simpa [mul_div_assoc] using cos_ge_one_sub_sq_div_two (7 * Real.pi / 19)
    have b3 : -(3 * Real.pi / 38) ≤ Real.cos (11 * Real.pi / 19) := by
      rw [show 11 * Real.pi / 19 = 3 * Real.pi / 38 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
      linarith [Real.sin_le (by positivity : 0 ≤ 3 * Real.pi / 38)]
    dsimp [cR, cR19]; rw [h11]; nlinarith
  have hc1_lt : cR 1 < 3 := by
    have h11 : Real.cos (49 * ((1 : ℕ) : ℝ) * (Real.pi / 19)) = Real.cos (11 * Real.pi / 19) := by
      rw [show 49 * ((1 : ℕ) : ℝ) * (Real.pi / 19) = 11 * Real.pi / 19 + 2 * Real.pi by push_cast; ring,
        Real.cos_add_two_pi]
    have b1 : Real.cos ((1 : ℝ) * (Real.pi / 19)) ≤ 1 := Real.cos_le_one _
    have b2 : Real.cos (7 * (1 : ℝ) * (Real.pi / 19)) < 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
    have b3 : Real.cos (11 * Real.pi / 19) < 0 := by
      rw [← Real.cos_pi_div_two]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
    dsimp [cR, cR19]; rw [h11]; linarith
  have hc3_gt : 0 < cR 3 := by
    have h21 : Real.cos (7 * (3 : ℝ) * (Real.pi / 19)) = -Real.cos (2 * Real.pi / 19) := by
      rw [show 7 * (3 : ℝ) * (Real.pi / 19) = 2 * Real.pi / 19 + Real.pi by ring, Real.cos_add_pi]
    have h147 : Real.cos (49 * (3 : ℝ) * (Real.pi / 19)) = Real.cos (5 * Real.pi / 19) := by
      rw [show 49 * (3 : ℝ) * (Real.pi / 19) = 8 * Real.pi - 5 * Real.pi / 19 by ring,
        show (8 : ℝ) * Real.pi = ((4 : ℕ) : ℝ) * (2 * Real.pi) by norm_num; ring,
        Real.cos_nat_mul_two_pi_sub]
    have b1 : 1 - (3 * Real.pi / 19) ^ 2 / 2 ≤ Real.cos ((3 : ℝ) * (Real.pi / 19)) := by
      simpa [mul_div_assoc] using cos_ge_one_sub_sq_div_two (3 * Real.pi / 19)
    have b2 : Real.cos (2 * Real.pi / 19) ≤ 1 := Real.cos_le_one _
    have b3 : 1 - (5 * Real.pi / 19) ^ 2 / 2 ≤ Real.cos (5 * Real.pi / 19) := by
      simpa [mul_div_assoc] using cos_ge_one_sub_sq_div_two (5 * Real.pi / 19)
    dsimp [cR, cR19]; rw [h21, h147]; nlinarith
  have hc3_lt : cR 3 < 2 := by
    have h21 : Real.cos (7 * (3 : ℝ) * (Real.pi / 19)) = -Real.cos (2 * Real.pi / 19) := by
      rw [show 7 * (3 : ℝ) * (Real.pi / 19) = 2 * Real.pi / 19 + Real.pi by ring, Real.cos_add_pi]
    have h147 : Real.cos (49 * (3 : ℝ) * (Real.pi / 19)) = Real.cos (5 * Real.pi / 19) := by
      rw [show 49 * (3 : ℝ) * (Real.pi / 19) = 8 * Real.pi - 5 * Real.pi / 19 by ring,
        show (8 : ℝ) * Real.pi = ((4 : ℕ) : ℝ) * (2 * Real.pi) by norm_num; ring,
        Real.cos_nat_mul_two_pi_sub]
    have b1 : Real.cos ((3 : ℝ) * (Real.pi / 19)) < Real.cos (2 * Real.pi / 19) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
    have b3 : Real.cos (5 * Real.pi / 19) ≤ 1 := Real.cos_le_one _
    dsimp [cR, cR19]; rw [h21, h147]; linarith
  have hc9_lt : cR 9 < 0 := by
    have h63 : Real.cos (7 * (9 : ℝ) * (Real.pi / 19)) = Real.cos (13 * Real.pi / 19) := by
      rw [show 7 * (9 : ℝ) * (Real.pi / 19) = 4 * Real.pi - 13 * Real.pi / 19 by ring,
        show (4 : ℝ) * Real.pi = ((2 : ℕ) : ℝ) * (2 * Real.pi) by norm_num; ring,
        Real.cos_nat_mul_two_pi_sub]
    have h441 : Real.cos (49 * (9 : ℝ) * (Real.pi / 19)) = Real.cos (15 * Real.pi / 19) := by
      rw [show 49 * (9 : ℝ) * (Real.pi / 19) = 24 * Real.pi - 15 * Real.pi / 19 by ring,
        show (24 : ℝ) * Real.pi = ((12 : ℕ) : ℝ) * (2 * Real.pi) by norm_num; ring,
        Real.cos_nat_mul_two_pi_sub]
    have b1 : Real.cos ((9 : ℝ) * (Real.pi / 19)) < 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
    have b2 : Real.cos (13 * Real.pi / 19) < -1 / 2 := by
      rw [show (-1 / 2 : ℝ) = Real.cos (2 * Real.pi / 3) by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]; norm_num]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
    have b3 : Real.cos (15 * Real.pi / 19) < -1 / 2 := by
      rw [show (-1 / 2 : ℝ) = Real.cos (2 * Real.pi / 3) by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]; norm_num]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
    dsimp [cR, cR19]; rw [h63, h441]; linarith
  have hne_cos : ∀ {j k : ℕ}, cR j ≠ 0 → cR k ≠ 0 → cR j ≠ cR k →
      OMA.S_mo_86401_c2.root19Cos j ≠ OMA.S_mo_86401_c2.root19Cos k := fun {j k} hj hk hjk heq =>
    hjk (by
      have h7 : 7 / cR j = 7 / cR k := by
        change 7 / cR j - 2 = 7 / cR k - 2 at heq; linarith
      have hm : 7 * cR k = 7 * cR j := (div_eq_div_iff hj hk).mp h7
      linarith)
  exact ⟨hc_ne0, ⟨hc1_gt, hc1_lt⟩, hcos_root,
    hne_cos (hc_ne0 1 (Or.inl rfl)) (hc_ne0 3 (Or.inr (Or.inl rfl))) (by linarith),
    hne_cos (hc_ne0 1 (Or.inl rfl)) (hc_ne0 9 (Or.inr (Or.inr rfl))) (by linarith),
    hne_cos (hc_ne0 3 (Or.inr (Or.inl rfl))) (hc_ne0 9 (Or.inr (Or.inr rfl))) (by linarith)⟩

private lemma ex3_gauss_part (hc1_gt : 2 < cR19 1) (hc1_lt : cR19 1 < 3) :
    0 < sR19 1 ∧ evalZ19 (z19Scale (-1) z19G) = Complex.I * (Real.sqrt 19 : ℂ) := by
  let cR := cR19
  let sR := sR19
  have hpi := Real.pi_pos
  have hg_re : (evalZ19 z19G).re = 0 := by
    have hconj : starRingEnd ℂ (evalZ19 z19G) = -evalZ19 z19G := by
      dsimp [evalZ19]
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun i _ => -i) (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => neg_injective h)
        (fun j _ => ⟨-j, Finset.mem_univ _, neg_neg j⟩) (fun i _ => ?_)
      rw [map_mul, (map_intCast (starRingEnd ℂ) _), map_pow, z19_g_skew i, Int.cast_neg]
      have hcη : starRingEnd ℂ η19 = η19 ^ 18 := by
        have h1 : η19 = -Complex.exp (((Real.pi / 19 : ℝ) : ℂ) * Complex.I) := by
          dsimp [η19]; congr 2; push_cast; ring
        have hη18 := η19_conj_eq 1
        simp only [Nat.cast_one, pow_one, Nat.mod_eq_of_lt (by omega : 1 < 19),
          show (19 - 1 : ℕ) = 18 by omega] at hη18
        rw [hη18, h1, map_neg, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        rw [show ((Real.pi / 19 : ℝ) : ℂ) * -Complex.I = -(1 : ℂ) * (Real.pi * Complex.I / 19) by
          push_cast; ring]
        ring
      rw [hcη, ← pow_mul, η19_pow_mod (18 * i.val), η19_pow_mod (-i).val]
      have hmod_eq : (18 * i.val) % 19 = (-i).val := by
        by_cases hi : i.val = 0
        · have : i = 0 := Fin.ext hi; simp [this]
        · rw [Fin.val_neg' i]
          have : i.val < 19 := i.isLt
          have h1 : 18 * i.val = 19 * (i.val - 1) + (19 - i.val) := by omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hmod_eq, Nat.mod_eq_of_lt (-i).isLt]; ring
    have := congrArg Complex.re hconj; simp at this; linarith
  have hg_sq : evalZ19 z19G ^ 2 = -19 := by
    have hC := evalZ19_eq_zero_of_isZero z19_g_sq_check
    rw [evalZ19_add, evalZ19_mul, evalZ19_const] at hC
    linear_combination hC
  have hg_im_sq : (evalZ19 z19G).im ^ 2 = 19 := by
    have hre_eq : evalZ19 z19G = (evalZ19 z19G).im * Complex.I := by
      apply Complex.ext <;> simp [hg_re]
    rw [hre_eq, mul_pow, Complex.I_sq] at hg_sq
    have h1 : ((evalZ19 z19G).im : ℂ) ^ 2 = 19 := by linear_combination -hg_sq
    exact_mod_cast h1
  have hs1_pos : 0 < sR 1 := by
    have h11 : Real.sin (49 * ((1 : ℕ) : ℝ) * (Real.pi / 19)) = Real.sin (11 * Real.pi / 19) := by
      rw [show 49 * ((1 : ℕ) : ℝ) * (Real.pi / 19) = 11 * Real.pi / 19 + 2 * Real.pi by push_cast; ring,
        Real.sin_add_two_pi]
    dsimp [sR, sR19]; rw [h11]
    have p1 := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < (1 : ℝ) * (Real.pi / 19)) (by linarith)
    have p2 := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < 7 * (1 : ℝ) * (Real.pi / 19)) (by linarith)
    have p3 := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < 11 * Real.pi / 19) (by linarith)
    linarith
  have hrel1 : -(evalZ19 z19G).im * cR 1 = sR 1 * (7 - 2 * cR 1) := by
    have hC := evalZ19_eq_zero_of_isZero z19_sin_cos_1
    rw [evalZ19_sub, evalZ19_mul, evalZ19_mul, evalZ19_scale, evalZ19_sub,
      evalZ19_const, evalZ19_scale, evalZ19_C, evalZ19_Si] at hC
    have hge : evalZ19 z19G = (evalZ19 z19G).im * Complex.I := by apply Complex.ext <;> simp [hg_re]
    rw [hge] at hC
    have hC' : ((evalZ19 z19G).im * Complex.I) * (cR 1 : ℂ) +
        (Complex.I * (sR 1 : ℂ)) * (7 - 2 * (cR 1 : ℂ)) = 0 := by
      have : -(evalZ19 z19G).im * Complex.I * (cR 1 : ℂ) -
        Complex.I * (sR 1 : ℂ) * (7 - 2 * (cR 1 : ℂ)) = 0 := by simpa [cR, cR19, sR, sR19] using hC
      linear_combination -this
    have him := congrArg Complex.im hC'
    simp [Complex.add_im, Complex.mul_im] at him; linarith
  have hg_im : -(evalZ19 z19G).im = Real.sqrt 19 := by
    have hpos : 0 < -(evalZ19 z19G).im := by nlinarith
    have hsq : (-(evalZ19 z19G).im) ^ 2 = 19 := by linarith
    rw [← hsq, Real.sqrt_sq hpos.le]
  refine ⟨hs1_pos, ?_⟩
  rw [evalZ19_scale]
  have hge : evalZ19 z19G = (evalZ19 z19G).im * Complex.I := by apply Complex.ext <;> simp [hg_re]
  rw [hge]; push_cast
  rw [← hg_im]; push_cast; ring

private lemma ex3_part :
    (∀ k : ℕ, (k = 1 ∨ k = 3 ∨ k = 9) →
      Real.cos (k * (Real.pi / 19)) + Real.cos (7 * k * (Real.pi / 19)) +
        Real.cos (49 * k * (Real.pi / 19)) ≠ 0 ∧
      (OMA.S_mo_86401_c2.root19Cos k) ^ 3 - 19 * OMA.S_mo_86401_c2.root19Cos k + 19 = 0) ∧
    (OMA.S_mo_86401_c2.root19Cos 1 ≠ OMA.S_mo_86401_c2.root19Cos 3 ∧
     OMA.S_mo_86401_c2.root19Cos 1 ≠ OMA.S_mo_86401_c2.root19Cos 9 ∧
     OMA.S_mo_86401_c2.root19Cos 3 ≠ OMA.S_mo_86401_c2.root19Cos 9) ∧
    (∀ r : ℝ, r ^ 3 - 19 * r + 19 = 0 →
      r = OMA.S_mo_86401_c2.root19Cos 1 ∨
      r = OMA.S_mo_86401_c2.root19Cos 3 ∨
      r = OMA.S_mo_86401_c2.root19Cos 9) ∧
    (∀ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 9) →
      Real.sin (k * (Real.pi / 19)) ≠ 0 ∧
      Real.sin (7 * k * (Real.pi / 19)) ≠ 0 ∧
      Real.sin (49 * k * (Real.pi / 19)) ≠ 0 ∧
      Real.sin (k * (Real.pi / 19)) + Real.sin (7 * k * (Real.pi / 19)) +
        Real.sin (49 * k * (Real.pi / 19)) ≠ 0 ∧
      OMA.S_mo_86401_c2.root19Sin k = OMA.S_mo_86401_c2.root19Csc k ∧
      (OMA.S_mo_86401_c2.root19Sin k) ^ 3 - 19 * OMA.S_mo_86401_c2.root19Sin k + 19 = 0) ∧
    (OMA.S_mo_86401_c2.root19Sin 1 = OMA.S_mo_86401_c2.root19Cos 1 ∧
     OMA.S_mo_86401_c2.root19Sin 2 = OMA.S_mo_86401_c2.root19Cos 3 ∧
     OMA.S_mo_86401_c2.root19Sin 9 = OMA.S_mo_86401_c2.root19Cos 9) ∧
    (OMA.S_mo_86401_c2.root19Sin 3 = -OMA.S_mo_86401_c2.root19Cos 3 ∧
     OMA.S_mo_86401_c2.root19Csc 3 = -OMA.S_mo_86401_c2.root19Cos 3 ∧
      (OMA.S_mo_86401_c2.root19Sin 3) ^ 3 - 19 * OMA.S_mo_86401_c2.root19Sin 3 + 19 ≠ 0) ∧
    (4 * (19 : ℤ) ^ 3 - 27 * (19 : ℤ) ^ 2 = 133 ^ 2) := by
  rcases ex3_cos_part with ⟨hc_ne0, ⟨hc1_gt, hc1_lt⟩, hcos_root, hd13, hd19, hd39⟩
  rcases ex3_gauss_part hc1_gt hc1_lt with ⟨hs1_pos, hneg_g_eq⟩
  let cR := cR19
  let sR := sR19
  have hpi := Real.pi_pos
  have hsin_eq_cos_1 : OMA.S_mo_86401_c2.root19Sin 1 = OMA.S_mo_86401_c2.root19Cos 1 := by
    have hC := evalZ19_eq_zero_of_isZero z19_sin_cos_1
    rw [evalZ19_sub, evalZ19_mul, evalZ19_mul, evalZ19_sub, evalZ19_const, hneg_g_eq,
      evalZ19_scale, evalZ19_C, evalZ19_Si] at hC
    have hR : Real.sqrt 19 * cR 1 = sR 1 * (7 - 2 * cR 1) :=
      ex3_rel_sub (by simp only [Int.cast_ofNat, Nat.cast_ofNat] at hC; exact hC)
    change Real.sqrt 19 / sR 1 = 7 / cR 1 - 2
    have hsne : sR 1 ≠ 0 := hs1_pos.ne'
    have hcne : cR 1 ≠ 0 := hc_ne0 1 (Or.inl rfl)
    field_simp; linarith
  have hsin_eq_cos_9 : OMA.S_mo_86401_c2.root19Sin 9 = OMA.S_mo_86401_c2.root19Cos 9 := by
    have hC := evalZ19_eq_zero_of_isZero z19_sin_cos_9
    rw [evalZ19_sub, evalZ19_mul, evalZ19_mul, evalZ19_sub, evalZ19_const, hneg_g_eq,
      evalZ19_scale, evalZ19_C, evalZ19_Si] at hC
    have hR : Real.sqrt 19 * cR 9 = sR 9 * (7 - 2 * cR 9) :=
      ex3_rel_sub (by simp only [Int.cast_ofNat, Nat.cast_ofNat] at hC; exact hC)
    have hsne : sR 9 ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hR
      have : 0 < Real.sqrt 19 := Real.sqrt_pos.mpr (by norm_num)
      exact (mul_ne_zero this.ne' (hc_ne0 9 (Or.inr (Or.inr rfl)))) hR
    change Real.sqrt 19 / sR 9 = 7 / cR 9 - 2
    have hcne : cR 9 ≠ 0 := hc_ne0 9 (Or.inr (Or.inr rfl))
    field_simp; linarith
  have hsin_eq_neg_cos_3 : OMA.S_mo_86401_c2.root19Sin 3 = -OMA.S_mo_86401_c2.root19Cos 3 := by
    have hC := evalZ19_eq_zero_of_isZero z19_sin_cos_3
    rw [evalZ19_add, evalZ19_mul, evalZ19_mul, evalZ19_sub, evalZ19_const, hneg_g_eq,
      evalZ19_scale, evalZ19_C, evalZ19_Si] at hC
    have hR : Real.sqrt 19 * cR 3 = -(sR 3 * (7 - 2 * cR 3)) :=
      ex3_rel_add (by simp only [Int.cast_ofNat, Nat.cast_ofNat] at hC; exact hC)
    have hsne : sR 3 ≠ 0 := fun h0 => by
      rw [h0, zero_mul, neg_zero] at hR
      have : 0 < Real.sqrt 19 := Real.sqrt_pos.mpr (by norm_num)
      exact (mul_ne_zero this.ne' (hc_ne0 3 (Or.inr (Or.inl rfl)))) hR
    change Real.sqrt 19 / sR 3 = -(7 / cR 3 - 2)
    have hcne : cR 3 ≠ 0 := hc_ne0 3 (Or.inr (Or.inl rfl))
    field_simp; linarith
  have hs2_eq_neg_s3 : sR 2 = -sR 3 := by
    have e1 : Real.sin ((2 : ℝ) * (Real.pi / 19)) = -Real.sin (7 * (3 : ℝ) * (Real.pi / 19)) := by
      rw [show 7 * (3 : ℝ) * (Real.pi / 19) = 2 * (Real.pi / 19) + Real.pi by ring, Real.sin_add_pi]; ring
    have e2 : Real.sin (7 * (2 : ℝ) * (Real.pi / 19)) = -Real.sin (49 * (3 : ℝ) * (Real.pi / 19)) := by
      rw [show 49 * (3 : ℝ) * (Real.pi / 19) = ((4 : ℕ) : ℝ) * (2 * Real.pi) - 5 * Real.pi / 19 by push_cast; ring,
        Real.sin_nat_mul_two_pi_sub,
        show 7 * (2 : ℝ) * (Real.pi / 19) = Real.pi - 5 * Real.pi / 19 by ring,
        Real.sin_pi_sub]; ring
    have e3 : Real.sin (49 * (2 : ℝ) * (Real.pi / 19)) = -Real.sin ((3 : ℝ) * (Real.pi / 19)) := by
      rw [show 49 * (2 : ℝ) * (Real.pi / 19) = (3 * (Real.pi / 19) + Real.pi) + ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
    dsimp [sR, sR19]; linarith
  have hsin_eq_cos_2 : OMA.S_mo_86401_c2.root19Sin 2 = OMA.S_mo_86401_c2.root19Cos 3 := by
    have : OMA.S_mo_86401_c2.root19Sin 2 = -OMA.S_mo_86401_c2.root19Sin 3 := by
      change Real.sqrt 19 / sR 2 = -(Real.sqrt 19 / sR 3)
      rw [hs2_eq_neg_s3, div_neg]
    rw [this, hsin_eq_neg_cos_3, neg_neg]
  have hsin_ne0 : ∀ (m : ℕ), ¬ 19 ∣ m → Real.sin ((m : ℝ) * (Real.pi / 19)) ≠ 0 := fun m hm h0 => by
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    have : ((19 * n : ℤ) : ℝ) = (m : ℤ) := by push_cast; nlinarith [hn]
    have h' : 19 * n = (m : ℤ) := by exact_mod_cast this
    have : (19 : ℤ) ∣ (m : ℤ) := ⟨n, h'.symm⟩
    exact hm (by exact_mod_cast this)
  have hcsc_eq_sin : ∀ k : ℕ, (k = 1 ∨ k = 3 ∨ k = 9) →
      OMA.S_mo_86401_c2.root19Sin k = OMA.S_mo_86401_c2.root19Csc k := fun k hk => by
    have hd1 : ¬ 19 ∣ k := by rcases hk with rfl | rfl | rfl <;> omega
    have hd2 : ¬ 19 ∣ 7 * k := by rcases hk with rfl | rfl | rfl <;> omega
    have hd3 : ¬ 19 ∣ 49 * k := by rcases hk with rfl | rfl | rfl <;> omega
    have hs1 := hsin_ne0 k hd1
    have hs2 := hsin_ne0 (7 * k) hd2
    have hs3 := hsin_ne0 (49 * k) hd3
    set a1 := Real.sin ((k : ℝ) * (Real.pi / 19))
    set a2 := Real.sin (7 * (k : ℝ) * (Real.pi / 19))
    set a3 := Real.sin (49 * (k : ℝ) * (Real.pi / 19))
    have hC := evalZ19_eq_zero_of_isZero (z19_csc_check k (by rcases hk with rfl | rfl | rfl <;> decide))
    rw [evalZ19_add, evalZ19_add, evalZ19_add, evalZ19_mul, evalZ19_mul, evalZ19_mul,
      evalZ19_mul, evalZ19_mul, evalZ19_mul, evalZ19_add, evalZ19_add,
      evalZ19_sin2i, evalZ19_sin2i, evalZ19_sin2i] at hC
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI4 : Complex.I ^ 4 = 1 := by rw [show 4 = 2 * 2 by omega, pow_mul, hI2]; norm_num
    have hR : 4 * a1 * a2 * a3 * (a1 + a2 + a3) = a2 * a3 + a1 * a3 + a1 * a2 := by
      have hre := congrArg Complex.re hC
      simp only [Complex.zero_re] at hre
      have heq : (Complex.I * ((2 * a2 : ℝ) : ℂ)) * (Complex.I * ((2 * a3 : ℝ) : ℂ)) +
          (Complex.I * ((2 * a1 : ℝ) : ℂ)) * (Complex.I * ((2 * a3 : ℝ) : ℂ)) +
          (Complex.I * ((2 * a1 : ℝ) : ℂ)) * (Complex.I * ((2 * a2 : ℝ) : ℂ)) +
          (Complex.I * ((2 * a1 : ℝ) : ℂ)) * (Complex.I * ((2 * a2 : ℝ) : ℂ)) *
            (Complex.I * ((2 * a3 : ℝ) : ℂ)) *
            (Complex.I * ((2 * a1 : ℝ) : ℂ) + Complex.I * ((2 * a2 : ℝ) : ℂ) +
              Complex.I * ((2 * a3 : ℝ) : ℂ)) =
          ((16 * a1 * a2 * a3 * (a1 + a2 + a3) - 4 * (a2 * a3 + a1 * a3 + a1 * a2) : ℝ) : ℂ) := by
        push_cast; ring_nf; rw [hI2, hI4]; ring
      push_cast at hC
      have hC' : (Complex.I * ((2 * a2 : ℝ) : ℂ)) * (Complex.I * ((2 * a3 : ℝ) : ℂ)) +
          (Complex.I * ((2 * a1 : ℝ) : ℂ)) * (Complex.I * ((2 * a3 : ℝ) : ℂ)) +
          (Complex.I * ((2 * a1 : ℝ) : ℂ)) * (Complex.I * ((2 * a2 : ℝ) : ℂ)) +
          (Complex.I * ((2 * a1 : ℝ) : ℂ)) * (Complex.I * ((2 * a2 : ℝ) : ℂ)) *
            (Complex.I * ((2 * a3 : ℝ) : ℂ)) *
            (Complex.I * ((2 * a1 : ℝ) : ℂ) + Complex.I * ((2 * a2 : ℝ) : ℂ) +
              Complex.I * ((2 * a3 : ℝ) : ℂ)) = 0 := by simpa [a1, a2, a3] using hC
      have hre' := congrArg Complex.re (heq.symm.trans hC')
      simp at hre'; linarith
    have hs2' : Real.sin (7 * (k : ℝ) * (Real.pi / 19)) ≠ 0 := by simpa [mul_assoc] using hs2
    have hs3' : Real.sin (49 * (k : ℝ) * (Real.pi / 19)) ≠ 0 := by simpa [mul_assoc] using hs3
    exact ex3_csc_aux hs1 hs2' hs3' hR
  have hcsc_eq_sin_2 : OMA.S_mo_86401_c2.root19Sin 2 = OMA.S_mo_86401_c2.root19Csc 2 := by
    have hc2_eq : OMA.S_mo_86401_c2.root19Csc 2 = -OMA.S_mo_86401_c2.root19Csc 3 :=
      ex3_csc2_eq_neg_csc3
    have hc3 : OMA.S_mo_86401_c2.root19Sin 3 = OMA.S_mo_86401_c2.root19Csc 3 :=
      hcsc_eq_sin 3 (Or.inr (Or.inl rfl))
    have hc2_cos : OMA.S_mo_86401_c2.root19Csc 2 = OMA.S_mo_86401_c2.root19Cos 3 := by
      rw [hc2_eq, ← hc3, hsin_eq_neg_cos_3, neg_neg]
    exact hsin_eq_cos_2.trans hc2_cos.symm
  have hsin_ne_sum : ∀ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 9) → sR k ≠ 0 := fun k hk h0 => by
    rcases hk with rfl | rfl | rfl
    · exact hs1_pos.ne' h0
    · rw [hs2_eq_neg_s3] at h0
      have hs3_0 : sR 3 = 0 := by linarith
      have hC := evalZ19_eq_zero_of_isZero z19_sin_cos_3
      rw [evalZ19_add, evalZ19_mul, evalZ19_mul, evalZ19_sub, evalZ19_const, hneg_g_eq,
        evalZ19_scale, evalZ19_C, evalZ19_Si] at hC
      have hR : Real.sqrt 19 * cR 3 = -(sR 3 * (7 - 2 * cR 3)) :=
        ex3_rel_add (by simp only [Int.cast_ofNat, Nat.cast_ofNat] at hC; exact hC)
      rw [hs3_0, zero_mul, neg_zero] at hR
      exact mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (hc_ne0 3 (Or.inr (Or.inl rfl))) hR
    · have hC := evalZ19_eq_zero_of_isZero z19_sin_cos_9
      rw [evalZ19_sub, evalZ19_mul, evalZ19_mul, evalZ19_sub, evalZ19_const, hneg_g_eq,
        evalZ19_scale, evalZ19_C, evalZ19_Si] at hC
      have hR : Real.sqrt 19 * cR 9 = sR 9 * (7 - 2 * cR 9) :=
        ex3_rel_sub (by simp only [Int.cast_ofNat, Nat.cast_ofNat] at hC; exact hC)
      rw [h0, zero_mul] at hR
      exact mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (hc_ne0 9 (Or.inr (Or.inr rfl))) hR
  refine ⟨hcos_root, ⟨hd13, hd19, hd39⟩, ?_, ?_,
    ⟨hsin_eq_cos_1, hsin_eq_cos_2, hsin_eq_cos_9⟩,
    ⟨hsin_eq_neg_cos_3, by rw [← hcsc_eq_sin 3 (Or.inr (Or.inl rfl)), hsin_eq_neg_cos_3], ?_⟩,
    by decide⟩
  · exact cubic_three_roots_complete
      (hcos_root 1 (Or.inl rfl)).2
      (hcos_root 3 (Or.inr (Or.inl rfl))).2
      (hcos_root 9 (Or.inr (Or.inr rfl))).2 hd13 hd19 hd39
  · intro k hk
    have hd1 : ¬ 19 ∣ k := by rcases hk with rfl | rfl | rfl <;> omega
    have hd2 : ¬ 19 ∣ 7 * k := by rcases hk with rfl | rfl | rfl <;> omega
    have hd3 : ¬ 19 ∣ 49 * k := by rcases hk with rfl | rfl | rfl <;> omega
    have hne7 : Real.sin (7 * (k : ℝ) * (Real.pi / 19)) ≠ 0 := by
      have h := hsin_ne0 (7 * k) hd2; rwa [Nat.cast_mul, Nat.cast_ofNat] at h
    have hne49 : Real.sin (49 * (k : ℝ) * (Real.pi / 19)) ≠ 0 := by
      have h := hsin_ne0 (49 * k) hd3; rwa [Nat.cast_mul, Nat.cast_ofNat] at h
    refine ⟨hsin_ne0 k hd1, hne7, hne49,
      fun h0 => hsin_ne_sum k hk (by dsimp [sR, sR19]; linarith), ?_, ?_⟩
    · rcases hk with rfl | rfl | rfl
      · exact hcsc_eq_sin 1 (Or.inl rfl)
      · exact hcsc_eq_sin_2
      · exact hcsc_eq_sin 9 (Or.inr (Or.inr rfl))
    · rcases hk with rfl | rfl | rfl
      · rw [hsin_eq_cos_1]; exact (hcos_root 1 (Or.inl rfl)).2
      · rw [hsin_eq_cos_2]; exact (hcos_root 3 (Or.inr (Or.inl rfl))).2
      · rw [hsin_eq_cos_9]; exact (hcos_root 9 (Or.inr (Or.inr rfl))).2
  · rw [hsin_eq_neg_cos_3]
    have h3 := (hcos_root 3 (Or.inr (Or.inl rfl))).2
    intro hneg
    have : (38 : ℝ) = 0 := by linear_combination h3 + hneg
    norm_num at this

end OMA.P_mo_86401_c2

/-! ### Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_86401_c2.main := by
  refine ⟨OMA.P_mo_86401_c2.niceTrigField_iff, ?_,
    OMA.P_mo_86401_c2.depressedCubic_reducible_roots, ?_, ?_,
    OMA.P_mo_86401_c2.disc_identity,
    OMA.P_mo_86401_c2.ex1_part,
    OMA.P_mo_86401_c2.ex2_part,
    OMA.P_mo_86401_c2.ex3_part⟩
  · intro a b hirr
    have hall : ∀ (hsq : IsSquare (4 * a ^ 3 - 27 * b ^ 2)) (r : ℂ),
        r ^ 3 - (a : ℂ) * r + (b : ℂ) = 0 → r.im = 0 ∧ r.re ∈ OMA.S_mo_86401_c2.NiceTrigField :=
      OMA.P_mo_86401_c2.forward_cyclic_cubic a b hirr
    have hroot_exists : ∃ r : ℂ, r ^ 3 - (a : ℂ) * r + (b : ℂ) = 0 := by
      have hdeg : (X ^ 3 - C (a : ℂ) * X + C (b : ℂ)).degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree (by
          intro h0; have := congrArg (fun p => p.coeff 3) h0; simp at this)]
        have : (X ^ 3 - C (a : ℂ) * X + C (b : ℂ)).natDegree = 3 := by compute_degree!
        rw [this]; norm_num
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
      exact ⟨r, by simpa using hr⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · constructor
      · rintro ⟨r, hrmem, hr⟩
        obtain ⟨N, hN, hrc⟩ := (OMA.P_mo_86401_c2.niceTrigField_iff r).mp hrmem
        exact OMA.P_mo_86401_c2.converse_cyclic_cubic a b hirr N hN (r : ℂ)
          (OMA.P_mo_86401_c2.adjoin_cos_le_cyclo N hN hrc) (by exact_mod_cast hr)
      · intro hsq
        obtain ⟨r, hr⟩ := hroot_exists
        obtain ⟨him, hre⟩ := hall hsq r hr
        refine ⟨r.re, hre, ?_⟩
        have hrc : (r.re : ℂ) = r := by apply Complex.ext <;> simp [him]
        exact_mod_cast (by rw [hrc]; exact hr : ((r.re : ℂ)) ^ 3 - (a : ℂ) * (r.re : ℂ) + (b : ℂ) = 0)
    · constructor
      · intro h
        obtain ⟨r, hr⟩ := hroot_exists
        obtain ⟨him, hre⟩ := h r hr
        obtain ⟨N, hN, hrc⟩ := (OMA.P_mo_86401_c2.niceTrigField_iff r.re).mp hre
        have hrc' : r = (r.re : ℂ) := by apply Complex.ext <;> simp [him]
        exact OMA.P_mo_86401_c2.converse_cyclic_cubic a b hirr N hN r
          (by rw [hrc']; exact OMA.P_mo_86401_c2.adjoin_cos_le_cyclo N hN hrc) hr
      · exact hall
    · constructor
      · rintro ⟨N, r, hN, hrc, hr⟩
        exact OMA.P_mo_86401_c2.converse_cyclic_cubic a b hirr N hN (r : ℂ)
          (OMA.P_mo_86401_c2.adjoin_cos_le_cyclo N hN hrc) (by exact_mod_cast hr)
      · intro hsq
        obtain ⟨r, hr⟩ := hroot_exists
        obtain ⟨him, hre⟩ := hall hsq r hr
        obtain ⟨N, hN, hrc⟩ := (OMA.P_mo_86401_c2.niceTrigField_iff r.re).mp hre
        have hrc' : (r.re : ℂ) = r := by apply Complex.ext <;> simp [him]
        exact ⟨N, r.re, hN, hrc,
          by exact_mod_cast (by rw [hrc']; exact hr : ((r.re : ℂ)) ^ 3 - (a : ℂ) * (r.re : ℂ) + (b : ℂ) = 0)⟩
    · constructor
      · rintro ⟨N, r, hN, hrc, hr⟩
        exact OMA.P_mo_86401_c2.converse_cyclic_cubic a b hirr N hN r hrc hr
      · intro hsq
        obtain ⟨r, hr⟩ := hroot_exists
        obtain ⟨him, hre⟩ := hall hsq r hr
        obtain ⟨N, hN, hrc⟩ := (OMA.P_mo_86401_c2.niceTrigField_iff r.re).mp hre
        have hrc' : r = (r.re : ℂ) := by apply Complex.ext <;> simp [him]
        exact ⟨N, r, hN, by rw [hrc']; exact OMA.P_mo_86401_c2.adjoin_cos_le_cyclo N hN hrc, hr⟩
  · intro a b hsq r hr
    by_cases hirr : Irreducible (OMA.S_mo_86401_c2.depressedCubic a b)
    · exact OMA.P_mo_86401_c2.forward_cyclic_cubic a b hirr hsq r hr
    · obtain ⟨q, rfl⟩ := OMA.P_mo_86401_c2.depressedCubic_reducible_roots a b hirr hsq r hr
      exact ⟨by simp, by simpa using OMA.S_mo_86401_c2.NiceTrigField.algebraMap_mem q⟩
  · intro a b
    have h := OMA.P_mo_86401_c2.isSquare_rat_iff_int (4 * a ^ 3 - 27 * b ^ 2)
    push_cast at h
    exact h
