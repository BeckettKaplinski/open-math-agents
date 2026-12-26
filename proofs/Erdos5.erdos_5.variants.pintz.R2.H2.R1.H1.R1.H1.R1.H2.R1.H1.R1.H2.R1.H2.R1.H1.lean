import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos5.erdos_5.variants.banks_freiberg_maynard.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @leonardofz

namespace Erdos5R2H1

open Finset Real Complex ArithmeticFunction

private lemma sum_vonMangoldt_prime_powers_le_log {p x : ℕ} (hp : p.Prime) (hx : 1 ≤ x) :
    ∑ n ∈ (Finset.Icc 1 x).filter (fun n => p ∣ n), vonMangoldt n ≤ Real.log (x : ℝ) := by
  have hp2 : 2 ≤ p := hp.two_le
  -- Every n ∈ Icc 1 x with p ∣ n and vonMangoldt n ≠ 0 is p ^ k with 1 ≤ k ≤ Nat.log p x.
  have hsub : ∑ n ∈ (Finset.Icc 1 x).filter (fun n => p ∣ n), vonMangoldt n ≤
      ∑ k ∈ Finset.Icc 1 (Nat.log p x), Real.log (p : ℝ) := by
    have h1 : ∑ n ∈ (Finset.Icc 1 x).filter (fun n => p ∣ n), vonMangoldt n =
        ∑ n ∈ (Finset.Icc 1 x).filter (fun n => p ∣ n ∧ IsPrimePow n), vonMangoldt n := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hpn : p ∣ n
      · by_cases hpp : IsPrimePow n
        · simp [hpn, hpp]
        · simp [hpn, hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
      · simp [hpn]
    rw [h1]
    have hmap : ∑ n ∈ (Finset.Icc 1 x).filter (fun n => p ∣ n ∧ IsPrimePow n), vonMangoldt n =
        ∑ n ∈ (Finset.Icc 1 x).filter (fun n => p ∣ n ∧ IsPrimePow n), Real.log (p : ℝ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := Finset.mem_filter.mp hn
      obtain ⟨r, k, hr, hk, rfl⟩ := hn'.2.2
      have hpr : p ∣ r := hp.dvd_of_dvd_pow hn'.2.1
      have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr.nat_prime).mp hpr
      subst heq
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [hmap]
    have hcard : ((Finset.Icc 1 x).filter (fun n => p ∣ n ∧ IsPrimePow n)).card ≤
        (Finset.Icc 1 (Nat.log p x)).card := by
      refine Finset.card_le_card_of_injOn (fun n => Nat.log p n) ?_ ?_
      · intro n hn
        have hn' := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
        have hle : n ≤ x := (Finset.mem_Icc.mp hn'.1).2
        have hp_le_n : p ≤ n := Nat.le_of_dvd (Finset.mem_Icc.mp hn'.1).1 hn'.2.1
        rw [Finset.mem_coe, Finset.mem_Icc]
        exact ⟨Nat.le_log_of_pow_le hp.one_lt (by simpa using hp_le_n),
          Nat.log_mono_right hle⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        have h1' := Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)
        have h2' := Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)
        obtain ⟨r₁, k₁, hr₁, hk₁, rfl⟩ := h1'.2.2
        obtain ⟨r₂, k₂, hr₂, hk₂, rfl⟩ := h2'.2.2
        have e1 : p = r₁ := (Nat.prime_dvd_prime_iff_eq hp hr₁.nat_prime).mp (hp.dvd_of_dvd_pow h1'.2.1)
        have e2 : p = r₂ := (Nat.prime_dvd_prime_iff_eq hp hr₂.nat_prime).mp (hp.dvd_of_dvd_pow h2'.2.1)
        subst e1; subst e2
        dsimp only at heq
        rw [Nat.log_pow hp.one_lt, Nat.log_pow hp.one_lt] at heq
        rw [heq]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogp_nn
  refine hsub.trans ?_
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [← Real.log_pow]
  have hpow_le : (p : ℝ) ^ Nat.log p x ≤ (x : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self p (by omega)
  exact Real.log_le_log (by positivity) hpow_le

end Erdos5R2H1

theorem OMA.solution :
    OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro q hq χ hχ x T E hT hE hcond happrox
  haveI : NeZero q := ⟨hq.ne'⟩
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, norm_zero,
      Nat.cast_zero, Real.log_zero, mul_zero, add_zero]
    positivity
  let d := χ.conductor
  let ψ := χ.primitiveCharacter
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ)
  haveI : NeZero d := ⟨hd_pos.ne'⟩
  have hd_dvd : d ∣ q := DirichletCharacter.conductor_dvd_level χ
  have hψ_ne : ψ ≠ 1 := by
    intro h1
    apply hχ
    change χ.primitiveCharacter = 1 at h1
    rw [← χ.changeLevel_primitiveCharacter, h1, DirichletCharacter.changeLevel_one]
  -- Split ∑_{n=1}^x χ(n) Λ(n) = ∑_{n=1}^x ψ(n) Λ(n) + ∑_{n=1}^x (χ(n) - ψ(n)) Λ(n).
  have hsplit : ∑ n ∈ Finset.Icc 1 x, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) =
      (∑ n ∈ Finset.Icc 1 x, ψ (n : ZMod d) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) +
      (∑ n ∈ Finset.Icc 1 x, (χ (n : ZMod q) - ψ (n : ZMod d)) *
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- Bound ‖∑_{n=1}^x ψ(n) Λ(n)‖ ≤ T * E.
    let Λsum := ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n
    -- Group by residue classes a : ZMod d.
    have hgroup : ∑ n ∈ Finset.Icc 1 x, ψ (n : ZMod d) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) =
        ∑ a : ZMod d, ψ a *
          ((∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % d = a.val),
              ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
      have h1 : ∀ n ∈ Finset.Icc 1 x,
          ψ (n : ZMod d) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) =
          ∑ a : ZMod d, if n % d = a.val then
            ψ a * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) else 0 := by
        intro n _
        rw [Finset.sum_eq_single (n : ZMod d)]
        · rw [ZMod.val_natCast, if_pos rfl]
        · intro a _ hne
          rw [if_neg]
          intro heq
          apply hne
          rw [← ZMod.natCast_zmod_val a, ← heq, ZMod.natCast_mod]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_filter, Complex.ofReal_sum, Finset.mul_sum]
    rw [hgroup]
    -- Subtract (Λsum / φ(d)) from each term using ∑ a : ZMod d, ψ a = 0.
    have hsum_psi : ∑ a : ZMod d, ψ a = 0 := MulChar.sum_eq_zero_of_ne_one hψ_ne
    have hsub : ∑ a : ZMod d, ψ a *
        ((∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % d = a.val),
            ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) =
        ∑ a : ZMod d, ψ a *
          (((∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % d = a.val),
              ArithmeticFunction.vonMangoldt n) - Λsum / (d.totient : ℝ) : ℝ) : ℂ) := by
      have hzero : ∑ a : ZMod d, ψ a * ((Λsum / (d.totient : ℝ) : ℝ) : ℂ) = 0 := by
        rw [← Finset.sum_mul, hsum_psi, zero_mul]
      rw [← sub_zero (∑ a : ZMod d, _), ← hzero, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by push_cast; ring
    rw [hsub]
    calc ‖∑ a : ZMod d, ψ a *
            (((∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % d = a.val),
                ArithmeticFunction.vonMangoldt n) - Λsum / (d.totient : ℝ) : ℝ) : ℂ)‖
        ≤ ∑ a : ZMod d, ‖ψ a *
            (((∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % d = a.val),
                ArithmeticFunction.vonMangoldt n) - Λsum / (d.totient : ℝ) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ a : ZMod d, if IsUnit a then E else 0 := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases ha : IsUnit a
          · rw [if_pos ha, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have h1 : ‖ψ a‖ ≤ 1 := DirichletCharacter.norm_le_one ψ a
            have hcop : Nat.Coprime a.val d := by
              have : IsUnit (a.val : ZMod d) := by rw [ZMod.natCast_zmod_val]; exact ha
              exact (ZMod.isUnit_iff_coprime _ _).mp this
            have h2 := happrox d hd_pos hcond a.val hcop
            rw [Nat.mod_eq_of_lt a.val_lt] at h2
            calc ‖ψ a‖ * |(∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % d = a.val),
                    ArithmeticFunction.vonMangoldt n) - Λsum / (d.totient : ℝ)|
                ≤ 1 * E := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
              _ = E := one_mul E
          · rw [if_neg ha, MulChar.map_nonunit ψ ha, zero_mul, norm_zero]
      _ = (d.totient : ℝ) * E := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcard : (Finset.univ.filter (fun a : ZMod d => IsUnit a)).card = d.totient := by
            rw [← ZMod.card_units_eq_totient, ← Fintype.card_subtype]
            exact Fintype.card_congr
              { toFun := fun ⟨u, hu⟩ => hu.unit
                invFun := fun u => ⟨u.1, u.isUnit⟩
                left_inv := fun ⟨u, hu⟩ => Subtype.ext hu.unit_spec
                right_inv := fun u => Units.ext (IsUnit.unit_spec u.isUnit) }
          exact_mod_cast hcard
      _ ≤ T * E := by
          have hle : (d.totient : ℝ) ≤ T := (by exact_mod_cast Nat.totient_le d : (d.totient : ℝ) ≤ d).trans hcond
          exact mul_le_mul_of_nonneg_right hle hE
  · -- Bound ‖∑_{n=1}^x (χ(n) - ψ(n)) Λ(n)‖ ≤ q * log x.
    calc ‖∑ n ∈ Finset.Icc 1 x, (χ (n : ZMod q) - ψ (n : ZMod d)) *
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖
        ≤ ∑ n ∈ Finset.Icc 1 x, ‖(χ (n : ZMod q) - ψ (n : ZMod d)) *
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ Nat.Coprime n q),
            ArithmeticFunction.vonMangoldt n := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun n _ => ?_
          by_cases hcop : Nat.Coprime n q
          · rw [if_neg (not_not.mpr hcop)]
            have hcop_z : IsCoprime (n : ℤ) (q : ℕ) := by exact_mod_cast hcop
            have heq := DirichletCharacter.primitiveCharacter_apply_of_isCoprime (χ := χ) hcop_z
            simp only [Int.cast_natCast] at heq
            change ‖(χ (n : ZMod q) - ψ (n : ZMod d)) * _‖ ≤ 0
            rw [heq, sub_self, zero_mul, norm_zero]
          · rw [if_pos hcop, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            -- Since ¬ Nat.Coprime n q, χ n = 0, so ‖χ n - ψ n‖ = ‖ψ n‖ ≤ 1!
            have hnu : ¬ IsUnit (n : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
            rw [MulChar.map_nonunit χ hnu, zero_sub, norm_neg]
            calc ‖ψ (n : ZMod d)‖ * ArithmeticFunction.vonMangoldt n
                ≤ 1 * ArithmeticFunction.vonMangoldt n :=
                  mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one ψ _)
                    ArithmeticFunction.vonMangoldt_nonneg
              _ = ArithmeticFunction.vonMangoldt n := one_mul _
      _ ≤ ∑ p ∈ q.primeFactors,
            ∑ n ∈ (Finset.Icc 1 x).filter (fun n => p ∣ n), ArithmeticFunction.vonMangoldt n := by
          have h1 : ∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ Nat.Coprime n q),
                ArithmeticFunction.vonMangoldt n ≤
              ∑ n ∈ Finset.Icc 1 x, ∑ p ∈ q.primeFactors,
                if p ∣ n then ArithmeticFunction.vonMangoldt n else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun n _ => ?_
            by_cases hcop : Nat.Coprime n q
            · rw [if_neg (not_not.mpr hcop)]
              exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
            · rw [if_pos hcop]
              have hgcd : Nat.gcd n q ≠ 1 := fun h => hcop (Nat.coprime_iff_gcd_eq_one.mpr h)
              obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hgcd
              have hp_mem : p ∈ q.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpg (Nat.gcd_dvd_right _ _), hq.ne'⟩
              have hpn : p ∣ n := dvd_trans hpg (Nat.gcd_dvd_left _ _)
              calc ArithmeticFunction.vonMangoldt n
                  = if p ∣ n then ArithmeticFunction.vonMangoldt n else 0 := by rw [if_pos hpn]
                _ ≤ ∑ r ∈ q.primeFactors, if r ∣ n then ArithmeticFunction.vonMangoldt n else 0 :=
                    Finset.single_le_sum (f := fun r => if r ∣ n then ArithmeticFunction.vonMangoldt n else 0)
                      (fun _ _ => by split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]) hp_mem
          refine h1.trans_eq ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => (Finset.sum_filter _ _).symm
      _ ≤ ∑ _p ∈ q.primeFactors, Real.log (x : ℝ) :=
          Finset.sum_le_sum fun p hp =>
            Erdos5R2H1.sum_vonMangoldt_prime_powers_le_log (Nat.prime_of_mem_primeFactors hp) hx
      _ = (q.primeFactors.card : ℝ) * Real.log (x : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * Real.log (x : ℝ) := by
          have hcard_le : q.primeFactors.card ≤ q := by
            have hsub : q.primeFactors ⊆ Finset.Icc 1 q := fun p hp =>
              Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
                Nat.le_of_dvd hq (Nat.dvd_of_mem_primeFactors hp)⟩
            simpa [Nat.card_Icc] using Finset.card_le_card hsub
          have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hlogx_nn
