import OMAStatements.S_mo_313834

-- Reduction mo-313834.R1 of Distribution of binary quadratic forms in a given genus
-- Credit: @para1lel
-- Proves the complete local-to-elementary arithmetic characterization of InPrincipalGenus
-- (eliminating GL2(R), GL2(Z_p), and PadicInt via Hensel's lemma at all primes including p = 2),
-- resolves all positive-square slices a = m^2 (m != 0) unconditionally via periodicity mod 8*|m|,
-- and reduces the remaining analytic counting asymptotics to three elementary hypotheses H1, H2, H3.

namespace OMA.R_mo_313834_R1

open Filter OMA.S_mo_313834
open scoped Topology

/-! ### Part 1: Equivalence to representation of 1 over R and Z_p -/

private lemma principalForm_eval_one_zero {R : Type*} [CommRing R] (d : ℤ) :
    formEval (principalForm d).1 (principalForm d).2.1 (principalForm d).2.2 (1 : R) 0 = 1 := by
  unfold principalForm formEval
  split_ifs <;> simp

private lemma principalForm_disc (a b c : ℤ) :
    let d := b ^ 2 - 4 * a * c
    let pf := principalForm d
    pf.1 = 1 ∧ pf.2.1 ^ 2 - 4 * pf.2.2 = d := by
  dsimp only [principalForm]
  have hb2 : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
    have hb : b % 2 = 0 ∨ b % 2 = 1 := Int.emod_two_eq_zero_or_one b
    rcases hb with hb | hb
    · left
      have : b = 2 * (b / 2) := by omega
      rw [this]; ring_nf; omega
    · right
      have : b = 2 * (b / 2) + 1 := by omega
      rw [this]; ring_nf; omega
  have hmod : (b ^ 2 - 4 * a * c) % 4 = 0 ∨ (b ^ 2 - 4 * a * c) % 4 = 1 := by
    have h4 : (b ^ 2 - 4 * a * c) % 4 = b ^ 2 % 4 := by
      have : b ^ 2 - 4 * a * c = b ^ 2 + 4 * (-a * c) := by ring
      rw [this, Int.add_mul_emod_self_left]
    rw [h4]; exact hb2
  split_ifs with h0
  · refine ⟨rfl, ?_⟩
    dsimp only
    omega
  · refine ⟨rfl, ?_⟩
    dsimp only
    have h1 : (b ^ 2 - 4 * a * c) % 4 = 1 := hmod.resolve_left h0
    omega

private lemma exists_repr_one_of_formEquiv {R : Type*} [CommRing R] (a b c : ℤ)
    (h : FormEquiv R (a, b, c) (principalForm (formDisc (a, b, c)))) :
    ∃ x y : R, formEval a b c x y = 1 := by
  rcases h with ⟨g, hg⟩
  refine ⟨(g : Matrix (Fin 2) (Fin 2) R) 0 0 * 1 + (g : Matrix (Fin 2) (Fin 2) R) 0 1 * 0,
    (g : Matrix (Fin 2) (Fin 2) R) 1 0 * 1 + (g : Matrix (Fin 2) (Fin 2) R) 1 1 * 0, ?_⟩
  rw [hg 1 0]
  exact principalForm_eval_one_zero (formDisc (a, b, c))

private lemma formEquiv_swap {R : Type*} [CommRing R] (a b c : ℤ) (pf : ℤ × ℤ × ℤ)
    (h : FormEquiv R (c, b, a) pf) : FormEquiv R (a, b, c) pf := by
  rcases h with ⟨g, hg⟩
  let S : Matrix (Fin 2) (Fin 2) R := !![0, 1; 1, 0]
  have hS : S * S = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  let sUnit : Matrix.GeneralLinearGroup (Fin 2) R := ⟨S, S, hS, hS⟩
  refine ⟨sUnit * g, fun x y => ?_⟩
  have hmul :
      ((sUnit * g : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
        S * (g : Matrix (Fin 2) (Fin 2) R) := rfl
  rw [hmul]
  have h00 : (S * (g : Matrix (Fin 2) (Fin 2) R)) 0 0 = (g : Matrix (Fin 2) (Fin 2) R) 1 0 := by
    simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (S * (g : Matrix (Fin 2) (Fin 2) R)) 0 1 = (g : Matrix (Fin 2) (Fin 2) R) 1 1 := by
    simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (S * (g : Matrix (Fin 2) (Fin 2) R)) 1 0 = (g : Matrix (Fin 2) (Fin 2) R) 0 0 := by
    simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (S * (g : Matrix (Fin 2) (Fin 2) R)) 1 1 = (g : Matrix (Fin 2) (Fin 2) R) 0 1 := by
    simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h00, h01, h10, h11]
  have hfe : ∀ u v : R, formEval a b c u v = formEval c b a v u := by
    intro u v; unfold formEval; ring
  rw [hfe]
  exact hg x y

private lemma formEquiv_of_unit_first {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (a b c : ℤ) (u : Rˣ) (y₀ t : R)
    (hrepr : formEval a b c (u : R) y₀ = 1)
    (ht : 2 * t + ((b : R) + 2 * (c : R) * y₀ * u.inv) =
      ((principalForm (formDisc (a, b, c))).2.1 : R)) :
    FormEquiv R (a, b, c) (principalForm (formDisc (a, b, c))) := by
  let M : Matrix (Fin 2) (Fin 2) R :=
    !![(u : R), (u : R) * t; y₀, y₀ * t + u.inv]
  let Minv : Matrix (Fin 2) (Fin 2) R :=
    !![y₀ * t + u.inv, -((u : R) * t); -y₀, (u : R)]
  have hu1 : (u : R) * u.inv = 1 := u.val_inv
  have hM1 : M * Minv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [M, Minv, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, ite_true, ite_false, Fin.zero_eta, Fin.mk_one,
        zero_ne_one, one_ne_zero] <;>
      ring_nf <;> simp [u.val_inv, u.inv_val]
  have hM2 : Minv * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [M, Minv, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, ite_true, ite_false, Fin.zero_eta, Fin.mk_one,
        zero_ne_one, one_ne_zero] <;>
      ring_nf <;> simp [u.val_inv, u.inv_val]
  let g : Matrix.GeneralLinearGroup (Fin 2) R := ⟨M, Minv, hM1, hM2⟩
  refine ⟨g, fun x y => ?_⟩
  set B : R := (b : R) + 2 * (c : R) * y₀ * u.inv
  set C : R := (c : R) * u.inv ^ 2
  have hdisc_BC : B ^ 2 - 4 * C = ((formDisc (a, b, c) : ℤ) : R) := by
    have h1 : (a : R) * (u : R) ^ 2 + (b : R) * (u : R) * y₀ + (c : R) * y₀ ^ 2 = 1 := hrepr
    have hC : C = (c : R) * u.inv ^ 2 * 1 := by simp [C]
    rw [← h1] at hC
    simp only [formDisc, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
    linear_combination -4 * hC +
      (-4 * (a : R) * (c : R) * ((u : R) * u.inv + 1) - 4 * (b : R) * (c : R) * y₀ * u.inv) * hu1
  have hpf := principalForm_disc a b c
  have hpf1 : ((principalForm (formDisc (a, b, c))).1 : R) = 1 := by
    exact_mod_cast hpf.1
  have hpf_disc :
      ((principalForm (formDisc (a, b, c))).2.1 : R) ^ 2 -
        4 * ((principalForm (formDisc (a, b, c))).2.2 : R) =
      ((formDisc (a, b, c) : ℤ) : R) := by
    exact_mod_cast hpf.2
  have hC' : t ^ 2 + B * t + C = ((principalForm (formDisc (a, b, c))).2.2 : R) := by
    have h4 : (4 : R) * (t ^ 2 + B * t + C) =
        (4 : R) * ((principalForm (formDisc (a, b, c))).2.2 : R) := by
      have h4a : (4 : R) * (t ^ 2 + B * t + C) = (2 * t + B) ^ 2 - (B ^ 2 - 4 * C) := by ring
      rw [h4a, ht, hdisc_BC, ← hpf_disc]
      ring
    exact mul_left_cancel₀ (by norm_num : (4 : R) ≠ 0) h4
  have hcoeff :
      formEval a b c
        (((g : Matrix (Fin 2) (Fin 2) R) 0 0) * x + ((g : Matrix (Fin 2) (Fin 2) R) 0 1) * y)
        (((g : Matrix (Fin 2) (Fin 2) R) 1 0) * x + ((g : Matrix (Fin 2) (Fin 2) R) 1 1) * y) =
      (x + t * y) ^ 2 + B * (x + t * y) * y + C * y ^ 2 := by
    simp only [g, M, formEval, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    have h1 : (a : R) * (u : R) ^ 2 + (b : R) * (u : R) * y₀ + (c : R) * y₀ ^ 2 = 1 := hrepr
    linear_combination (x + t * y) ^ 2 * h1 + ((b : R) * (x + t * y) * y) * hu1
  rw [hcoeff]
  unfold formEval
  rw [hpf1, ← ht, ← hC']
  ring

private lemma formEquiv_real_iff_exists_repr_one (a b c : ℤ) :
    FormEquiv ℝ (a, b, c) (principalForm (formDisc (a, b, c))) ↔
      ∃ x y : ℝ, formEval a b c x y = 1 := by
  constructor
  · exact exists_repr_one_of_formEquiv a b c
  · rintro ⟨x₀, y₀, hxy⟩
    by_cases hx : x₀ ≠ 0
    · let u : ℝˣ := Units.mk0 x₀ hx
      let B : ℝ := (b : ℝ) + 2 * (c : ℝ) * y₀ * u.inv
      let t : ℝ := (((principalForm (formDisc (a, b, c))).2.1 : ℝ) - B) / 2
      exact formEquiv_of_unit_first a b c u y₀ t hxy (by dsimp [t, B]; ring)
    · push_neg at hx
      have hy : y₀ ≠ 0 := by
        intro hy0
        rw [hx, hy0] at hxy
        simp [formEval] at hxy
      have hdisc_eq : formDisc (c, b, a) = formDisc (a, b, c) := by
        unfold formDisc; ring
      apply formEquiv_swap
      rw [← hdisc_eq]
      let u : ℝˣ := Units.mk0 y₀ hy
      have hrepr' : formEval c b a (u : ℝ) x₀ = 1 := by
        simpa [u, formEval, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc]
          using hxy
      let B : ℝ := (b : ℝ) + 2 * (a : ℝ) * x₀ * u.inv
      let t : ℝ := (((principalForm (formDisc (c, b, a))).2.1 : ℝ) - B) / 2
      exact formEquiv_of_unit_first c b a u x₀ t hrepr' (by dsimp [t, B]; ring)

private lemma padic_exists_half_diff {p : ℕ} [Fact p.Prime] (a b c : ℤ) (B C : ℤ_[p])
    (hdisc : B ^ 2 - 4 * C = ((formDisc (a, b, c) : ℤ) : ℤ_[p])) :
    ∃ t : ℤ_[p], 2 * t + B = ((principalForm (formDisc (a, b, c))).2.1 : ℤ_[p]) := by
  by_cases hp2 : p = 2
  · subst hp2
    have hmod : (formDisc (a, b, c)) % 4 = 0 ∨ (formDisc (a, b, c)) % 4 = 1 := by
      unfold formDisc
      have hb2 : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
        have hb : b % 2 = 0 ∨ b % 2 = 1 := Int.emod_two_eq_zero_or_one b
        rcases hb with hb | hb
        · left; have : b = 2 * (b / 2) := by omega
          rw [this]; ring_nf; omega
        · right; have : b = 2 * (b / 2) + 1 := by omega
          rw [this]; ring_nf; omega
      have h4 : (b ^ 2 - 4 * a * c) % 4 = b ^ 2 % 4 := by
        have : b ^ 2 - 4 * a * c = b ^ 2 + 4 * (-a * c) := by ring
        rw [this, Int.add_mul_emod_self_left]
      rw [h4]; exact hb2
    have hd2 : ∀ z : ℤ_[2], PadicInt.toZMod z = 0 → (2 : ℤ_[2]) ∣ z := by
      intro z hz
      change ((2 : ℕ) : ℤ_[2]) ∣ z
      rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff]
      rintro ⟨u, rfl⟩
      have h1 : PadicInt.toZMod ((u : ℤ_[2]) * u.inv) = 1 := by
        rw [u.val_inv, map_one]
      rw [map_mul, hz, zero_mul] at h1
      exact zero_ne_one h1
    have h40 : (4 : ZMod 2) = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff 4 2).mpr (by decide)
    rcases hmod with h0 | h1
    · have hpf : ((principalForm (formDisc (a, b, c))).2.1 : ℤ_[2]) = 0 := by
        simp [principalForm, h0]
      have hB0 : PadicInt.toZMod B = 0 := by
        have hsq : (PadicInt.toZMod B) ^ 2 = 0 := by
          have h := congrArg PadicInt.toZMod hdisc
          simp only [map_sub, map_pow, map_mul, map_ofNat, map_intCast] at h
          have hd0 : ((formDisc (a, b, c) : ℤ) : ZMod 2) = 0 := by
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
            omega
          rw [hd0, h40, zero_mul, sub_zero] at h
          exact h
        exact sq_eq_zero_iff.mp hsq
      rcases hd2 B hB0 with ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      rw [hpf, hk]; ring
    · have hpf : ((principalForm (formDisc (a, b, c))).2.1 : ℤ_[2]) = 1 := by
        have hne : formDisc (a, b, c) % 4 ≠ 0 := by omega
        simp [principalForm, hne]
      have hB1 : PadicInt.toZMod (1 - B) = 0 := by
        have hsq : (PadicInt.toZMod B) ^ 2 = 1 := by
          have h := congrArg PadicInt.toZMod hdisc
          simp only [map_sub, map_pow, map_mul, map_ofNat, map_intCast] at h
          have hd1 : ((formDisc (a, b, c) : ℤ) : ZMod 2) = 1 := by
            have hsub : ((formDisc (a, b, c) - 1 : ℤ) : ZMod 2) = 0 := by
              rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
            rw [Int.cast_sub, Int.cast_one, sub_eq_zero] at hsub
            exact hsub
          rw [hd1, h40, zero_mul, sub_zero] at h
          exact h
        have hB_eq : PadicInt.toZMod B = 1 := by
          rcases eq_or_ne (PadicInt.toZMod B) 0 with h0 | hne
          · rw [h0] at hsq; simp at hsq
          · have hlt : (PadicInt.toZMod B).val < 2 := ZMod.val_lt _
            have hv0 : (PadicInt.toZMod B).val ≠ 0 := by
              intro hv
              apply hne
              rw [← ZMod.natCast_zmod_val (PadicInt.toZMod B), hv, Nat.cast_zero]
            have hv1 : (PadicInt.toZMod B).val = 1 := by omega
            rw [← ZMod.natCast_zmod_val (PadicInt.toZMod B), hv1, Nat.cast_one]
        rw [map_sub, map_one, hB_eq, sub_self]
      rcases hd2 (1 - B) hB1 with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hpf]
      linear_combination -hk
  · have h2u : IsUnit (2 : ℤ_[p]) := by
      rw [PadicInt.isUnit_iff]
      have hp : p.Prime := Fact.out
      have hcop : p.Coprime 2 := by
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hdvd
        exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) hdvd) hp.two_le)
      exact_mod_cast PadicInt.norm_natCast_eq_one_iff.mpr hcop
    rcases h2u with ⟨u2, hu2⟩
    refine ⟨(((principalForm (formDisc (a, b, c))).2.1 : ℤ_[p]) - B) * u2.inv, ?_⟩
    have hmul : (2 : ℤ_[p]) * u2.inv = 1 := by
      rw [← hu2]; exact u2.val_inv
    linear_combination (((principalForm (formDisc (a, b, c))).2.1 : ℤ_[p]) - B) * hmul

private lemma formEquiv_padic_iff_exists_repr_one {p : ℕ} [Fact p.Prime] (a b c : ℤ) :
    FormEquiv ℤ_[p] (a, b, c) (principalForm (formDisc (a, b, c))) ↔
      ∃ x y : ℤ_[p], formEval a b c x y = 1 := by
  constructor
  · exact exists_repr_one_of_formEquiv a b c
  · rintro ⟨x₀, y₀, hxy⟩
    have hun : IsUnit x₀ ∨ IsUnit y₀ := by
      by_contra h
      push_neg at h
      have hx : PadicInt.toZMod x₀ = 0 := by
        rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
        exact h.1
      have hy : PadicInt.toZMod y₀ = 0 := by
        rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
        exact h.2
      have h0 := congrArg PadicInt.toZMod hxy
      simp [formEval, hx, hy] at h0
    rcases hun with ⟨u, hu⟩ | ⟨u, hu⟩
    · subst hu
      set B : ℤ_[p] := (b : ℤ_[p]) + 2 * (c : ℤ_[p]) * y₀ * u.inv
      set C : ℤ_[p] := (c : ℤ_[p]) * u.inv ^ 2
      have hdisc_BC : B ^ 2 - 4 * C = ((formDisc (a, b, c) : ℤ) : ℤ_[p]) := by
        have h1 : (a : ℤ_[p]) * (u : ℤ_[p]) ^ 2 + (b : ℤ_[p]) * (u : ℤ_[p]) * y₀ +
            (c : ℤ_[p]) * y₀ ^ 2 = 1 := hxy
        have hC : C = (c : ℤ_[p]) * u.inv ^ 2 * 1 := by simp [C]
        rw [← h1] at hC
        have hu1 : (u : ℤ_[p]) * u.inv = 1 := u.val_inv
        simp only [formDisc, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
        linear_combination -4 * hC +
          (-4 * (a : ℤ_[p]) * (c : ℤ_[p]) * ((u : ℤ_[p]) * u.inv + 1) -
            4 * (b : ℤ_[p]) * (c : ℤ_[p]) * y₀ * u.inv) * hu1
      rcases padic_exists_half_diff a b c B C hdisc_BC with ⟨t, ht⟩
      exact formEquiv_of_unit_first a b c u y₀ t hxy ht
    · subst hu
      have hdisc_eq : formDisc (c, b, a) = formDisc (a, b, c) := by
        unfold formDisc; ring
      apply formEquiv_swap
      rw [← hdisc_eq]
      have hrepr' : formEval c b a (u : ℤ_[p]) x₀ = 1 := by
        simpa [formEval, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc]
          using hxy
      set B : ℤ_[p] := (b : ℤ_[p]) + 2 * (a : ℤ_[p]) * x₀ * u.inv
      set C : ℤ_[p] := (a : ℤ_[p]) * u.inv ^ 2
      have hdisc_BC : B ^ 2 - 4 * C = ((formDisc (c, b, a) : ℤ) : ℤ_[p]) := by
        have h1 : (c : ℤ_[p]) * (u : ℤ_[p]) ^ 2 + (b : ℤ_[p]) * (u : ℤ_[p]) * x₀ +
            (a : ℤ_[p]) * x₀ ^ 2 = 1 := hrepr'
        have hC : C = (a : ℤ_[p]) * u.inv ^ 2 * 1 := by simp [C]
        rw [← h1] at hC
        have hu1 : (u : ℤ_[p]) * u.inv = 1 := u.val_inv
        simp only [formDisc, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
        linear_combination -4 * hC +
          (-4 * (c : ℤ_[p]) * (a : ℤ_[p]) * ((u : ℤ_[p]) * u.inv + 1) -
            4 * (b : ℤ_[p]) * (a : ℤ_[p]) * x₀ * u.inv) * hu1
      rcases padic_exists_half_diff c b a B C hdisc_BC with ⟨t, ht⟩
      exact formEquiv_of_unit_first c b a u x₀ t hrepr' ht

/-! ### Part 2: Elementary local characterizations at R, p = 2, and odd primes p -/

private lemma formEquiv_real_iff (a b c : ℤ) :
    FormEquiv ℝ (a, b, c) (principalForm (formDisc (a, b, c))) ↔
      0 < b ^ 2 - 4 * a * c ∨ 0 < a ∨ 0 < c := by
  rw [formEquiv_real_iff_exists_repr_one]
  constructor
  · rintro ⟨x, y, hxy⟩
    by_contra h
    push_neg at h
    rcases h with ⟨hd, ha, hc⟩
    have haR : (a : ℝ) ≤ 0 := by exact_mod_cast ha
    have hcR : (c : ℝ) ≤ 0 := by exact_mod_cast hc
    have hdR : (b : ℝ) ^ 2 - 4 * (a : ℝ) * (c : ℝ) ≤ 0 := by exact_mod_cast hd
    rcases eq_or_lt_of_le haR with ha0 | ha_neg
    · have hb0 : (b : ℝ) = 0 := by
        rw [ha0] at hdR
        nlinarith [sq_nonneg (b : ℝ)]
      have hval : formEval a b c x y = (c : ℝ) * y ^ 2 := by
        unfold formEval; rw [ha0, hb0]; ring
      rw [hval] at hxy
      nlinarith [sq_nonneg y]
    · have hid : 4 * (a : ℝ) * formEval a b c x y =
          (2 * (a : ℝ) * x + (b : ℝ) * y) ^ 2 - ((b : ℝ) ^ 2 - 4 * (a : ℝ) * (c : ℝ)) * y ^ 2 := by
        unfold formEval; ring
      rw [hxy, mul_one] at hid
      nlinarith [sq_nonneg (2 * (a : ℝ) * x + (b : ℝ) * y), sq_nonneg y]
  · intro h
    rcases h with hd | ha | hc
    · by_cases ha : 0 < a
      · have haR : (0 : ℝ) < a := by exact_mod_cast ha
        refine ⟨1 / Real.sqrt a, 0, ?_⟩
        unfold formEval
        simp [div_pow, Real.sq_sqrt haR.le, haR.ne']
      · push_neg at ha
        rcases eq_or_lt_of_le ha with rfl | ha_neg
        · have hb : (b : ℝ) ≠ 0 := by
            intro hb0
            have : b = 0 := by exact_mod_cast hb0
            subst this; norm_num at hd
          refine ⟨(1 - (c : ℝ)) / (b : ℝ), 1, ?_⟩
          unfold formEval
          field_simp [hb]
          ring
        · have haR : (a : ℝ) < 0 := by exact_mod_cast ha_neg
          have hdR : (0 : ℝ) < (b : ℝ) ^ 2 - 4 * (a : ℝ) * (c : ℝ) := by exact_mod_cast hd
          have hpos : (0 : ℝ) < -(a : ℝ) * ((b : ℝ) ^ 2 - 4 * (a : ℝ) * (c : ℝ)) := by nlinarith
          set r := Real.sqrt (-(a : ℝ) * ((b : ℝ) ^ 2 - 4 * (a : ℝ) * (c : ℝ)))
          have hr2 : r ^ 2 = -(a : ℝ) * ((b : ℝ) ^ 2 - 4 * (a : ℝ) * (c : ℝ)) :=
            Real.sq_sqrt hpos.le
          have hrne : r ≠ 0 := by
            intro hr0; rw [hr0] at hr2; linarith
          refine ⟨-(b : ℝ) / r, 2 * (a : ℝ) / r, ?_⟩
          unfold formEval
          field_simp [hrne]
          linarith [hr2]
    · have haR : (0 : ℝ) < a := by exact_mod_cast ha
      refine ⟨1 / Real.sqrt a, 0, ?_⟩
      unfold formEval
      simp [div_pow, Real.sq_sqrt haR.le, haR.ne']
    · have hcR : (0 : ℝ) < c := by exact_mod_cast hc
      refine ⟨0, 1 / Real.sqrt c, ?_⟩
      unfold formEval
      simp [div_pow, Real.sq_sqrt hcR.le, hcR.ne']

private lemma hensel_lift_x {p : ℕ} [Fact p.Prime] (a b c x₁ y₁ : ℤ)
    (hnorm : ‖((a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 - 1 : ℤ) : ℤ_[p])‖ <
      ‖((2 * a * x₁ + b * y₁ : ℤ) : ℤ_[p])‖ ^ 2) :
    ∃ x : ℤ_[p], formEval a b c x (y₁ : ℤ_[p]) = 1 := by
  let F : Polynomial ℤ :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C (b * y₁) * Polynomial.X +
      Polynomial.C (c * y₁ ^ 2 - 1)
  have hF_eval : F.aeval (x₁ : ℤ_[p]) =
      ((a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 - 1 : ℤ) : ℤ_[p]) := by
    simp [F]; ring
  have hF_deriv : F.derivative.aeval (x₁ : ℤ_[p]) = ((2 * a * x₁ + b * y₁ : ℤ) : ℤ_[p]) := by
    have hd : F.derivative = Polynomial.C (2 * a) * Polynomial.X + Polynomial.C (b * y₁) := by
      simp only [F, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_C, Polynomial.derivative_X, Nat.cast_ofNat, pow_one, mul_one,
        zero_mul, zero_add, add_zero, map_mul, map_ofNat]
      ring
    rw [hd, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
    simp
  have hcond : ‖F.aeval (x₁ : ℤ_[p])‖ < ‖F.derivative.aeval (x₁ : ℤ_[p])‖ ^ 2 := by
    rw [hF_eval, hF_deriv]; exact hnorm
  rcases hensels_lemma hcond with ⟨z, hz, _, _, _⟩
  refine ⟨z, ?_⟩
  have hval : F.aeval z = formEval a b c z (y₁ : ℤ_[p]) - 1 := by
    simp [F, formEval]; ring
  rw [hval, sub_eq_zero] at hz
  exact hz

private lemma hensel_lift_y {p : ℕ} [Fact p.Prime] (a b c x₁ y₁ : ℤ)
    (hnorm : ‖((a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 - 1 : ℤ) : ℤ_[p])‖ <
      ‖((b * x₁ + 2 * c * y₁ : ℤ) : ℤ_[p])‖ ^ 2) :
    ∃ y : ℤ_[p], formEval a b c (x₁ : ℤ_[p]) y = 1 := by
  have hnorm' : ‖((c * y₁ ^ 2 + b * y₁ * x₁ + a * x₁ ^ 2 - 1 : ℤ) : ℤ_[p])‖ <
      ‖((2 * c * y₁ + b * x₁ : ℤ) : ℤ_[p])‖ ^ 2 := by
    have h1 : c * y₁ ^ 2 + b * y₁ * x₁ + a * x₁ ^ 2 - 1 =
        a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 - 1 := by ring
    have h2 : 2 * c * y₁ + b * x₁ = b * x₁ + 2 * c * y₁ := by ring
    rw [h1, h2]; exact hnorm
  rcases hensel_lift_x c b a y₁ x₁ hnorm' with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  simpa [formEval, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using hy

private lemma formEquiv_two_iff (a b c : ℤ) :
    FormEquiv ℤ_[2] (a, b, c) (principalForm (formDisc (a, b, c))) ↔
      ∃ x y : ZMod 8,
        (a : ZMod 8) * x ^ 2 + (b : ZMod 8) * x * y + (c : ZMod 8) * y ^ 2 = 1 := by
  rw [formEquiv_padic_iff_exists_repr_one]
  constructor
  · rintro ⟨x, y, hxy⟩
    have hmap := congrArg (PadicInt.toZModPow 3) hxy
    simp only [formEval, map_add, map_mul, map_pow, map_intCast, map_one] at hmap
    exact ⟨PadicInt.toZModPow 3 x, PadicInt.toZModPow 3 y, hmap⟩
  · rintro ⟨x₀, y₀, hxy⟩
    let x₁ : ℤ := (x₀.val : ℤ)
    let y₁ : ℤ := (y₀.val : ℤ)
    have hx₁ : (x₁ : ZMod 8) = x₀ := by simp [x₁]
    have hy₁ : (y₁ : ZMod 8) = y₀ := by simp [y₁]
    have hdvd8 : (8 : ℤ) ∣ a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 - 1 := by
      change ((8 : ℕ) : ℤ) ∣ a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 - 1
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [hx₁, hy₁, hxy]
    have hval_norm : ‖((a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 - 1 : ℤ) : ℤ_[2])‖ ≤ (1 : ℝ) / 8 := by
      have h : ‖((a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 - 1 : ℤ) : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(3 : ℕ) : ℤ) := by
        rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton, PadicInt.pow_p_dvd_int_iff]
        simpa using hdvd8
      exact h.trans (by norm_num)
    have hodd_val : (a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2) % 2 = 1 := by omega
    by_cases hb : b % 2 = 0
    · set k : ℤ := b / 2
      have hbk : b = 2 * k := by omega
      have heuler : x₁ * (a * x₁ + k * y₁) + y₁ * (k * x₁ + c * y₁) =
          a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 := by
        rw [hbk]; ring
      have hnotboth : ¬ ((2 : ℤ) ∣ (a * x₁ + k * y₁) ∧ (2 : ℤ) ∣ (k * x₁ + c * y₁)) := by
        rintro ⟨h1, h2⟩
        have h2d : (2 : ℤ) ∣ a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 := by
          rw [← heuler]
          exact dvd_add (dvd_mul_of_dvd_right h1 x₁) (dvd_mul_of_dvd_right h2 y₁)
        omega
      by_cases hu : ¬ (2 : ℤ) ∣ (a * x₁ + k * y₁)
      · have hnorm_u : ‖((a * x₁ + k * y₁ : ℤ) : ℤ_[2])‖ = 1 := by
          have hlt : ¬ ‖((a * x₁ + k * y₁ : ℤ) : ℤ_[2])‖ < 1 := by
            rw [PadicInt.norm_intCast_lt_one_iff]; exact_mod_cast hu
          exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hlt)
        have hdx : ((2 * a * x₁ + b * y₁ : ℤ) : ℤ_[2]) =
            (2 : ℤ_[2]) * ((a * x₁ + k * y₁ : ℤ) : ℤ_[2]) := by
          have : 2 * a * x₁ + b * y₁ = 2 * (a * x₁ + k * y₁) := by rw [hbk]; ring
          rw [this]; push_cast; ring
        have hnorm_dx : ‖((2 * a * x₁ + b * y₁ : ℤ) : ℤ_[2])‖ = (1 : ℝ) / 2 := by
          rw [hdx, norm_mul, hnorm_u, mul_one]
          have h2p : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
            simpa using (PadicInt.norm_p (p := 2))
          rw [h2p]; norm_num
        have hlt : ‖((a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 - 1 : ℤ) : ℤ_[2])‖ <
            ‖((2 * a * x₁ + b * y₁ : ℤ) : ℤ_[2])‖ ^ 2 := by
          rw [hnorm_dx]; linarith
        rcases hensel_lift_x a b c x₁ y₁ hlt with ⟨x, hx⟩
        exact ⟨x, (y₁ : ℤ_[2]), hx⟩
      · push_neg at hu
        have hv : ¬ (2 : ℤ) ∣ (k * x₁ + c * y₁) := fun hv => hnotboth ⟨hu, hv⟩
        have hnorm_v : ‖((k * x₁ + c * y₁ : ℤ) : ℤ_[2])‖ = 1 := by
          have hlt : ¬ ‖((k * x₁ + c * y₁ : ℤ) : ℤ_[2])‖ < 1 := by
            rw [PadicInt.norm_intCast_lt_one_iff]; exact_mod_cast hv
          exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hlt)
        have hdy : ((b * x₁ + 2 * c * y₁ : ℤ) : ℤ_[2]) =
            (2 : ℤ_[2]) * ((k * x₁ + c * y₁ : ℤ) : ℤ_[2]) := by
          have : b * x₁ + 2 * c * y₁ = 2 * (k * x₁ + c * y₁) := by rw [hbk]; ring
          rw [this]; push_cast; ring
        have hnorm_dy : ‖((b * x₁ + 2 * c * y₁ : ℤ) : ℤ_[2])‖ = (1 : ℝ) / 2 := by
          rw [hdy, norm_mul, hnorm_v, mul_one]
          have h2p : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
            simpa using (PadicInt.norm_p (p := 2))
          rw [h2p]; norm_num
        have hlt : ‖((a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 - 1 : ℤ) : ℤ_[2])‖ <
            ‖((b * x₁ + 2 * c * y₁ : ℤ) : ℤ_[2])‖ ^ 2 := by
          rw [hnorm_dy]; linarith
        rcases hensel_lift_y a b c x₁ y₁ hlt with ⟨y, hy⟩
        exact ⟨(x₁ : ℤ_[2]), y, hy⟩
    · have hnotboth : ¬ ((2 : ℤ) ∣ (2 * a * x₁ + b * y₁) ∧ (2 : ℤ) ∣ (b * x₁ + 2 * c * y₁)) := by
        rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
        have hb_eq : b = 2 * (b / 2) + 1 := by omega
        have hy_even : (2 : ℤ) ∣ y₁ := ⟨k1 - a * x₁ - (b / 2) * y₁, by rw [hb_eq] at hk1; linarith⟩
        have hx_even : (2 : ℤ) ∣ x₁ := ⟨k2 - c * y₁ - (b / 2) * x₁, by rw [hb_eq] at hk2; linarith⟩
        rcases hx_even with ⟨rx, hrx⟩
        rcases hy_even with ⟨ry, hry⟩
        rw [hrx, hry] at hodd_val
        have h2d : (2 : ℤ) ∣ a * (2 * rx) ^ 2 + b * (2 * rx) * (2 * ry) + c * (2 * ry) ^ 2 :=
          ⟨2 * a * rx ^ 2 + 2 * b * rx * ry + 2 * c * ry ^ 2, by ring⟩
        omega
      by_cases hu : ¬ (2 : ℤ) ∣ (2 * a * x₁ + b * y₁)
      · have hnorm_dx : ‖((2 * a * x₁ + b * y₁ : ℤ) : ℤ_[2])‖ = 1 := by
          have hlt : ¬ ‖((2 * a * x₁ + b * y₁ : ℤ) : ℤ_[2])‖ < 1 := by
            rw [PadicInt.norm_intCast_lt_one_iff]; exact_mod_cast hu
          exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hlt)
        have hlt : ‖((a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 - 1 : ℤ) : ℤ_[2])‖ <
            ‖((2 * a * x₁ + b * y₁ : ℤ) : ℤ_[2])‖ ^ 2 := by
          rw [hnorm_dx]; linarith
        rcases hensel_lift_x a b c x₁ y₁ hlt with ⟨x, hx⟩
        exact ⟨x, (y₁ : ℤ_[2]), hx⟩
      · push_neg at hu
        have hv : ¬ (2 : ℤ) ∣ (b * x₁ + 2 * c * y₁) := fun hv => hnotboth ⟨hu, hv⟩
        have hnorm_dy : ‖((b * x₁ + 2 * c * y₁ : ℤ) : ℤ_[2])‖ = 1 := by
          have hlt : ¬ ‖((b * x₁ + 2 * c * y₁ : ℤ) : ℤ_[2])‖ < 1 := by
            rw [PadicInt.norm_intCast_lt_one_iff]; exact_mod_cast hv
          exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hlt)
        have hlt : ‖((a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 - 1 : ℤ) : ℤ_[2])‖ <
            ‖((b * x₁ + 2 * c * y₁ : ℤ) : ℤ_[2])‖ ^ 2 := by
          rw [hnorm_dy]; linarith
        rcases hensel_lift_y a b c x₁ y₁ hlt with ⟨y, hy⟩
        exact ⟨(x₁ : ℤ_[2]), y, hy⟩

private lemma zmod_exists_sq_sub_mul_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (d₀ t₀ : ZMod p) (hd : d₀ ≠ 0) :
    ∃ u y : ZMod p, u ^ 2 - d₀ * y ^ 2 = t₀ := by
  let S₁ : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  let S₂ : Finset (ZMod p) := S₁.image (fun s : ZMod p => t₀ + d₀ * s)
  have hS₁_card : p + 1 ≤ 2 * S₁.card := by
    have h0mem : (0 : ZMod p) ∈ S₁ := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    have hsum :
        (Finset.univ : Finset (ZMod p)).card =
          ∑ s ∈ S₁, ((Finset.univ : Finset (ZMod p)).filter (fun x => x ^ 2 = s)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp [S₁]
      · intro s₁ _ s₂ _ hne
        exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
          simp only [Finset.mem_filter] at hx1 hx2
          exact hne (hx1.2.symm.trans hx2.2)
    have hfib0 : ((Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p => x ^ 2 = 0)).card = 1 := by
      have hset : (Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p => x ^ 2 = 0) = {0} := by
        ext x
        simp [sq_eq_zero_iff]
      rw [hset, Finset.card_singleton]
    have hfib_le : ∀ s ∈ S₁,
        ((Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p => x ^ 2 = s)).card ≤ 2 := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨r, _, rfl⟩
      have hsub : (Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p => x ^ 2 = r ^ 2) ⊆
          ({r, -r} : Finset (ZMod p)) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hx
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hsplit : ∑ s ∈ S₁, ((Finset.univ : Finset (ZMod p)).filter (fun x => x ^ 2 = s)).card =
        ((Finset.univ : Finset (ZMod p)).filter (fun x => x ^ 2 = 0)).card +
        ∑ s ∈ S₁.erase 0, ((Finset.univ : Finset (ZMod p)).filter (fun x => x ^ 2 = s)).card := by
      rw [← Finset.add_sum_erase _ _ h0mem]
    have herase_le :
        ∑ s ∈ S₁.erase 0, ((Finset.univ : Finset (ZMod p)).filter (fun x => x ^ 2 = s)).card ≤
          2 * (S₁.erase 0).card := by
      calc ∑ s ∈ S₁.erase 0, ((Finset.univ : Finset (ZMod p)).filter (fun x => x ^ 2 = s)).card
          ≤ ∑ _s ∈ S₁.erase 0, 2 := Finset.sum_le_sum (fun s hs => hfib_le s (Finset.mem_of_mem_erase hs))
        _ = (S₁.erase 0).card * 2 := by simp
        _ = 2 * (S₁.erase 0).card := mul_comm _ _
    have hcard_erase : (S₁.erase 0).card + 1 = S₁.card := Finset.card_erase_add_one h0mem
    have huniv : (Finset.univ : Finset (ZMod p)).card = p := by simp [ZMod.card]
    omega
  have hS₂_card : S₂.card = S₁.card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    have : d₀ * x = d₀ * y := add_left_cancel hxy
    exact mul_left_cancel₀ hd this
  have hinter : (S₁ ∩ S₂).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hunion : (S₁ ∪ S₂).card = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
    have hle : (S₁ ∪ S₂).card ≤ p := by
      simpa [ZMod.card] using Finset.card_le_univ (S₁ ∪ S₂)
    omega
  rcases hinter with ⟨w, hw⟩
  rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
  rcases Finset.mem_image.mp hw1 with ⟨u, _, hu⟩
  rcases Finset.mem_image.mp hw2 with ⟨s, hs, hs2⟩
  rcases Finset.mem_image.mp hs with ⟨y, _, hy⟩
  refine ⟨u, y, ?_⟩
  linear_combination hu - hs2 - d₀ * hy

private lemma formEquiv_odd_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a b c : ℤ) :
    FormEquiv ℤ_[p] (a, b, c) (principalForm (formDisc (a, b, c))) ↔
      ¬ ((p : ℤ) ∣ b ^ 2 - 4 * a * c) ∨
        (¬ ((p : ℤ) ∣ a) ∧ IsSquare (a : ZMod p)) ∨
        (¬ ((p : ℤ) ∣ c) ∧ IsSquare (c : ZMod p)) := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) hdvd) hp.two_le)
  rw [formEquiv_padic_iff_exists_repr_one]
  constructor
  · rintro ⟨x, y, hxy⟩
    by_cases hd : (p : ℤ) ∣ b ^ 2 - 4 * a * c
    · right
      have hmap := congrArg PadicInt.toZMod hxy
      simp only [formEval, map_add, map_mul, map_pow, map_intCast, map_one] at hmap
      set x₀ := PadicInt.toZMod x
      set y₀ := PadicInt.toZMod y
      have hd0 : (b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p) = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (b ^ 2 - 4 * a * c) p).mpr hd
        simpa using h
      by_cases ha : (p : ℤ) ∣ a
      · right
        have ha0 : (a : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr ha
        have hb0 : (b : ZMod p) = 0 := by
          rw [ha0] at hd0
          have : (b : ZMod p) ^ 2 = 0 := by linear_combination hd0
          exact sq_eq_zero_iff.mp this
        rw [ha0, hb0] at hmap
        have hc_eq : (c : ZMod p) * y₀ ^ 2 = 1 := by linear_combination hmap
        have hc0 : (c : ZMod p) ≠ 0 := by
          intro h; rw [h, zero_mul] at hc_eq; exact zero_ne_one hc_eq
        refine ⟨fun hc => hc0 ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mpr hc), ?_⟩
        refine ⟨y₀⁻¹, ?_⟩
        have hy0 : y₀ ≠ 0 := by
          intro h; rw [h] at hc_eq; simp at hc_eq
        field_simp [hy0]
        linear_combination hc_eq
      · left
        refine ⟨ha, ?_⟩
        have hid : (2 * (a : ZMod p) * x₀ + (b : ZMod p) * y₀) ^ 2 =
            4 * (a : ZMod p) * ((a : ZMod p) * x₀ ^ 2 + (b : ZMod p) * x₀ * y₀ + (c : ZMod p) * y₀ ^ 2) +
              ((b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p)) * y₀ ^ 2 := by ring
        rw [hmap, hd0] at hid
        refine ⟨(2 * (a : ZMod p) * x₀ + (b : ZMod p) * y₀) * (2 : ZMod p)⁻¹, ?_⟩
        field_simp [h2ne]
        linear_combination -hid
    · exact Or.inl hd
  · intro h
    have hlift : ∀ x₀ y₀ : ZMod p,
        (a : ZMod p) * x₀ ^ 2 + (b : ZMod p) * x₀ * y₀ + (c : ZMod p) * y₀ ^ 2 = 1 →
        ∃ x y : ℤ_[p], formEval a b c x y = 1 := by
      intro x₀ y₀ hxy0
      let x₁ : ℤ := (x₀.val : ℤ)
      let y₁ : ℤ := (y₀.val : ℤ)
      have hx₁ : (x₁ : ZMod p) = x₀ := by simp [x₁]
      have hy₁ : (y₁ : ZMod p) = y₀ := by simp [y₁]
      have hdvd : (p : ℤ) ∣ a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp [hx₁, hy₁, hxy0]
      have hval_lt : ‖((a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 - 1 : ℤ) : ℤ_[p])‖ < 1 := by
        rw [PadicInt.norm_intCast_lt_one_iff]; exact hdvd
      have heuler : x₀ * (2 * (a : ZMod p) * x₀ + (b : ZMod p) * y₀) +
          y₀ * ((b : ZMod p) * x₀ + 2 * (c : ZMod p) * y₀) = 2 := by
        linear_combination 2 * hxy0
      by_cases hdx : (2 * (a : ZMod p) * x₀ + (b : ZMod p) * y₀) ≠ 0
      · have hnotdvd : ¬ ((p : ℤ) ∣ 2 * a * x₁ + b * y₁) := by
          intro hdiv
          apply hdx
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * a * x₁ + b * y₁) p).mpr hdiv
          simpa [hx₁, hy₁] using h0
        have hnorm_dx : ‖((2 * a * x₁ + b * y₁ : ℤ) : ℤ_[p])‖ = 1 := by
          have hlt : ¬ ‖((2 * a * x₁ + b * y₁ : ℤ) : ℤ_[p])‖ < 1 := by
            rw [PadicInt.norm_intCast_lt_one_iff]; exact hnotdvd
          exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hlt)
        have hlt : ‖((a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 - 1 : ℤ) : ℤ_[p])‖ <
            ‖((2 * a * x₁ + b * y₁ : ℤ) : ℤ_[p])‖ ^ 2 := by
          rw [hnorm_dx, one_pow]; exact hval_lt
        rcases hensel_lift_x a b c x₁ y₁ hlt with ⟨x, hx⟩
        exact ⟨x, (y₁ : ℤ_[p]), hx⟩
      · push_neg at hdx
        have hdy : ((b : ZMod p) * x₀ + 2 * (c : ZMod p) * y₀) ≠ 0 := by
          intro hdy0
          rw [hdx, hdy0] at heuler
          simp at heuler
          exact h2ne heuler.symm
        have hnotdvd : ¬ ((p : ℤ) ∣ b * x₁ + 2 * c * y₁) := by
          intro hdiv
          apply hdy
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (b * x₁ + 2 * c * y₁) p).mpr hdiv
          simpa [hx₁, hy₁] using h0
        have hnorm_dy : ‖((b * x₁ + 2 * c * y₁ : ℤ) : ℤ_[p])‖ = 1 := by
          have hlt : ¬ ‖((b * x₁ + 2 * c * y₁ : ℤ) : ℤ_[p])‖ < 1 := by
            rw [PadicInt.norm_intCast_lt_one_iff]; exact hnotdvd
          exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hlt)
        have hlt : ‖((a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 - 1 : ℤ) : ℤ_[p])‖ <
            ‖((b * x₁ + 2 * c * y₁ : ℤ) : ℤ_[p])‖ ^ 2 := by
          rw [hnorm_dy, one_pow]; exact hval_lt
        rcases hensel_lift_y a b c x₁ y₁ hlt with ⟨y, hy⟩
        exact ⟨(x₁ : ℤ_[p]), y, hy⟩
    rcases h with hd | ⟨ha, ⟨r, hr⟩⟩ | ⟨hc, ⟨r, hr⟩⟩
    · have hd0 : (b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p) ≠ 0 := by
        intro h0
        apply hd
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa using h0
      by_cases ha0 : (a : ZMod p) = 0
      · have hb0 : (b : ZMod p) ≠ 0 := by
          intro hb; rw [ha0, hb] at hd0; simp at hd0
        apply hlift ((1 - (c : ZMod p)) * (b : ZMod p)⁻¹) 1
        rw [ha0]
        field_simp [hb0]
        ring
      · rcases zmod_exists_sq_sub_mul_sq hp2 ((b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p))
            (4 * (a : ZMod p)) hd0 with ⟨u, y₀, huy⟩
        apply hlift ((u - (b : ZMod p) * y₀) * (2 * (a : ZMod p))⁻¹) y₀
        have h2a : (2 * (a : ZMod p)) ≠ 0 := mul_ne_zero h2ne ha0
        have h4a : (4 * (a : ZMod p)) ≠ 0 := by
          have : (4 : ZMod p) = 2 * 2 := by norm_num
          rw [this, mul_assoc]
          exact mul_ne_zero h2ne h2a
        have hmul : (2 * (a : ZMod p)) ^ 2 *
            ((a : ZMod p) * ((u - (b : ZMod p) * y₀) * (2 * (a : ZMod p))⁻¹) ^ 2 +
              (b : ZMod p) * ((u - (b : ZMod p) * y₀) * (2 * (a : ZMod p))⁻¹) * y₀ +
              (c : ZMod p) * y₀ ^ 2) = (2 * (a : ZMod p)) ^ 2 * 1 := by
          have hinv : (2 * (a : ZMod p)) * (2 * (a : ZMod p))⁻¹ = 1 := mul_inv_cancel₀ h2a
          linear_combination
            (a : ZMod p) * (u - (b : ZMod p) * y₀) ^ 2 *
              ((2 * (a : ZMod p)) * (2 * (a : ZMod p))⁻¹ + 1) * hinv +
            (b : ZMod p) * (u - (b : ZMod p) * y₀) * y₀ * (2 * (a : ZMod p)) * hinv +
            (a : ZMod p) * huy
        exact mul_left_cancel₀ (pow_ne_zero 2 h2a) hmul
    · have ha0 : (a : ZMod p) ≠ 0 := by
        intro h0; exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
      have hr0 : r ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hr; exact ha0 hr
      apply hlift r⁻¹ 0
      rw [hr]
      field_simp [hr0]
      ring
    · have hc0 : (c : ZMod p) ≠ 0 := by
        intro h0; exact hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
      have hr0 : r ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hr; exact hc0 hr
      apply hlift 0 r⁻¹
      rw [hr]
      field_simp [hr0]
      ring

private lemma inPrincipalGenus_iff (a b c : ℤ) :
    InPrincipalGenus (a, b, c) ↔
      (0 < b ^ 2 - 4 * a * c ∨ 0 < a ∨ 0 < c) ∧
      (∃ x y : ZMod 8,
        (a : ZMod 8) * x ^ 2 + (b : ZMod 8) * x * y + (c : ZMod 8) * y ^ 2 = 1) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ b ^ 2 - 4 * a * c →
        (¬ (p : ℤ) ∣ a ∧ IsSquare (a : ZMod p)) ∨
        (¬ (p : ℤ) ∣ c ∧ IsSquare (c : ZMod p)) := by
  dsimp only [InPrincipalGenus]
  rw [formEquiv_real_iff]
  constructor
  · rintro ⟨hR, hP⟩
    refine ⟨hR, ?_, ?_⟩
    · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact (formEquiv_two_iff a b c).mp (hP 2)
    · intro p hp hp2 hd
      haveI : Fact p.Prime := ⟨hp⟩
      have h := (formEquiv_odd_iff hp2 a b c).mp (hP p)
      exact h.resolve_left (not_not.mpr hd)
  · rintro ⟨hR, h2, hodd⟩
    refine ⟨hR, fun p hp => ?_⟩
    by_cases hp2 : p = 2
    · subst hp2
      exact (formEquiv_two_iff a b c).mpr h2
    · rw [formEquiv_odd_iff hp2 a b c]
      by_cases hd : (p : ℤ) ∣ b ^ 2 - 4 * a * c
      · exact Or.inr (hodd p hp.out hp2 hd)
      · exact Or.inl hd

/-! ### Part 3: Unconditional asymptotic for all positive-square slices a = m^2 (m != 0) -/

private lemma inPrincipalGenus_sq_periodic (m : ℤ) (hm : m ≠ 0)
    (b₁ b₂ c₁ c₂ : ℤ)
    (hb : (8 * m : ℤ) ∣ b₁ - b₂) (hc : (8 * m : ℤ) ∣ c₁ - c₂) :
    InPrincipalGenus (m ^ 2, b₁, c₁) ↔ InPrincipalGenus (m ^ 2, b₂, c₂) := by
  have h8b : (b₁ : ZMod 8) = (b₂ : ZMod 8) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_trans (dvd_mul_right 8 m) hb
  have h8c : (c₁ : ZMod 8) = (c₂ : ZMod 8) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_trans (dvd_mul_right 8 m) hc
  have hm_pos : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  rw [inPrincipalGenus_iff, inPrincipalGenus_iff]
  have hodd_iff : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (((p : ℤ) ∣ b₁ ^ 2 - 4 * m ^ 2 * c₁ →
        (¬ (p : ℤ) ∣ m ^ 2 ∧ IsSquare ((m ^ 2 : ℤ) : ZMod p)) ∨
        (¬ (p : ℤ) ∣ c₁ ∧ IsSquare (c₁ : ZMod p))) ↔
      ((p : ℤ) ∣ b₂ ^ 2 - 4 * m ^ 2 * c₂ →
        (¬ (p : ℤ) ∣ m ^ 2 ∧ IsSquare ((m ^ 2 : ℤ) : ZMod p)) ∨
        (¬ (p : ℤ) ∣ c₂ ∧ IsSquare (c₂ : ZMod p)))) := by
    intro p hp _
    by_cases hpm : (p : ℤ) ∣ m
    · have hpb : (p : ℤ) ∣ b₁ - b₂ := dvd_trans (dvd_mul_of_dvd_right hpm 8) hb
      have hpc : (p : ℤ) ∣ c₁ - c₂ := dvd_trans (dvd_mul_of_dvd_right hpm 8) hc
      have hpb_z : (b₁ : ZMod p) = (b₂ : ZMod p) := by
        rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hpb
      have hpc_z : (c₁ : ZMod p) = (c₂ : ZMod p) := by
        rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hpc
      have hd_iff : (p : ℤ) ∣ b₁ ^ 2 - 4 * m ^ 2 * c₁ ↔ (p : ℤ) ∣ b₂ ^ 2 - 4 * m ^ 2 * c₂ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp [hpb_z, hpc_z]
      have hc_iff : (p : ℤ) ∣ c₁ ↔ (p : ℤ) ∣ c₂ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hpc_z]
      rw [hd_iff, hc_iff, hpc_z]
    · have hpm2 : ¬ (p : ℤ) ∣ m ^ 2 := by
        intro hd
        have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hp'.dvd_or_dvd (by simpa [sq] using hd) with h | h <;> exact hpm h
      have hsq : IsSquare ((m : ZMod p) ^ 2) := ⟨(m : ZMod p), sq _⟩
      simp [hpm2, hsq]
  simp only [hm_pos, true_or, or_true, true_and, h8b, h8c]
  constructor
  · rintro ⟨h2, ho⟩
    exact ⟨h2, fun p hp hp2 => (hodd_iff p hp hp2).mp (ho p hp hp2)⟩
  · rintro ⟨h2, ho⟩
    exact ⟨h2, fun p hp hp2 => (hodd_iff p hp hp2).mpr (ho p hp hp2)⟩

private lemma inPrincipalGenus_sq_zero_one (m : ℤ) (hm : m ≠ 0) :
    InPrincipalGenus (m ^ 2, 0, 1) := by
  rw [inPrincipalGenus_iff]
  refine ⟨Or.inr (Or.inl (sq_pos_of_ne_zero hm)), ⟨0, 1, by simp⟩, ?_⟩
  intro p hp _ _
  right
  exact ⟨by exact_mod_cast hp.not_dvd_one, ⟨1, by simp⟩⟩

private lemma card_filter_periodic_Ico (P : ℤ × ℤ → Prop) [DecidablePred P]
    (M : ℕ) (hM : 0 < M)
    (hper : ∀ b₁ b₂ c₁ c₂ : ℤ, (M : ℤ) ∣ b₁ - b₂ → (M : ℤ) ∣ c₁ - c₂ → (P (b₁, c₁) ↔ P (b₂, c₂)))
    (a₀ : ℤ) (n : ℕ) :
    ((Finset.Ico a₀ (a₀ + (n * M : ℕ)) ×ˢ Finset.Ico a₀ (a₀ + (n * M : ℕ))).filter P).card =
      n ^ 2 * ((Finset.range M ×ˢ Finset.range M).filter (fun rs => P (rs.1, rs.2))).card := by
  have hM_int : (0 : ℤ) < M := by exact_mod_cast hM
  let B := (Finset.range M ×ˢ Finset.range M).filter (fun rs => P (rs.1, rs.2))
  let S := (Finset.range n ×ˢ Finset.range n) ×ˢ B
  have hScard : S.card = n ^ 2 * B.card := by
    simp [S, Finset.card_product, sq]
  rw [← hScard]
  symm
  refine Finset.card_bij
    (fun p _ =>
      (a₀ + (p.1.1 : ℤ) * M + ((p.2.1 : ℤ) - a₀) % M,
       a₀ + (p.1.2 : ℤ) * M + ((p.2.2 : ℤ) - a₀) % M))
    ?_ ?_ ?_
  · intro p hp
    simp only [S, B, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hp
    rcases hp with ⟨⟨hi, hj⟩, ⟨⟨hr, hs⟩, hPrs⟩⟩
    have hrem1_nonneg : 0 ≤ ((p.2.1 : ℤ) - a₀) % M := Int.emod_nonneg _ hM_int.ne'
    have hrem1_lt : ((p.2.1 : ℤ) - a₀) % M < M := Int.emod_lt_of_pos _ hM_int
    have hrem2_nonneg : 0 ≤ ((p.2.2 : ℤ) - a₀) % M := Int.emod_nonneg _ hM_int.ne'
    have hrem2_lt : ((p.2.2 : ℤ) - a₀) % M < M := Int.emod_lt_of_pos _ hM_int
    have h1_lt : (p.1.1 : ℤ) * M + ((p.2.1 : ℤ) - a₀) % M < (n * M : ℕ) := by
      have hle : ((p.1.1 + 1 : ℕ) : ℤ) * M ≤ (n : ℤ) * M := by
        exact_mod_cast Nat.mul_le_mul_right M hi
      push_cast at hle ⊢
      nlinarith
    have h2_lt : (p.1.2 : ℤ) * M + ((p.2.2 : ℤ) - a₀) % M < (n * M : ℕ) := by
      have hle : ((p.1.2 + 1 : ℕ) : ℤ) * M ≤ (n : ℤ) * M := by
        exact_mod_cast Nat.mul_le_mul_right M hj
      push_cast at hle ⊢
      nlinarith
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    refine ⟨⟨⟨by nlinarith, by linarith⟩, ⟨by nlinarith, by linarith⟩⟩, ?_⟩
    have hd1 : (M : ℤ) ∣ (a₀ + (p.1.1 : ℤ) * M + ((p.2.1 : ℤ) - a₀) % M) - (p.2.1 : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod ((p.2.1 : ℤ) - a₀) M
      refine ⟨(p.1.1 : ℤ) - ((p.2.1 : ℤ) - a₀) / M, ?_⟩
      linarith
    have hd2 : (M : ℤ) ∣ (a₀ + (p.1.2 : ℤ) * M + ((p.2.2 : ℤ) - a₀) % M) - (p.2.2 : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod ((p.2.2 : ℤ) - a₀) M
      refine ⟨(p.1.2 : ℤ) - ((p.2.2 : ℤ) - a₀) / M, ?_⟩
      linarith
    exact (hper _ _ _ _ hd1 hd2).mpr hPrs
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [S, B, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hp₁ hp₂
    rcases Prod.mk.inj heq with ⟨heq1, heq2⟩
    have hcomp : ∀ (i₁ i₂ r₁ r₂ : ℕ), r₁ < M → r₂ < M →
        a₀ + (i₁ : ℤ) * M + ((r₁ : ℤ) - a₀) % M = a₀ + (i₂ : ℤ) * M + ((r₂ : ℤ) - a₀) % M →
        i₁ = i₂ ∧ r₁ = r₂ := by
      intro i₁ i₂ r₁ r₂ hr₁ hr₂ h
      have hsub : (i₁ : ℤ) * M + ((r₁ : ℤ) - a₀) % M = (i₂ : ℤ) * M + ((r₂ : ℤ) - a₀) % M := by
        linarith
      have h1_nn : 0 ≤ ((r₁ : ℤ) - a₀) % M := Int.emod_nonneg _ hM_int.ne'
      have h1_lt : ((r₁ : ℤ) - a₀) % M < M := Int.emod_lt_of_pos _ hM_int
      have h2_nn : 0 ≤ ((r₂ : ℤ) - a₀) % M := Int.emod_nonneg _ hM_int.ne'
      have h2_lt : ((r₂ : ℤ) - a₀) % M < M := Int.emod_lt_of_pos _ hM_int
      have hi_eq : (i₁ : ℤ) = (i₂ : ℤ) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (i₁ : ℤ) + 1 ≤ (i₂ : ℤ) := Int.add_one_le_of_lt hlt
          have hmle := mul_le_mul_of_nonneg_right hle hM_int.le
          linarith
        · have hle : (i₂ : ℤ) + 1 ≤ (i₁ : ℤ) := Int.add_one_le_of_lt hgt
          have hmle := mul_le_mul_of_nonneg_right hle hM_int.le
          linarith
      have hmod_eq : ((r₁ : ℤ) - a₀) % M = ((r₂ : ℤ) - a₀) % M := by
        rw [hi_eq] at hsub; linarith
      have hdvd : (M : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) := by
        have h1 := Int.mul_ediv_add_emod ((r₁ : ℤ) - a₀) M
        have h2 := Int.mul_ediv_add_emod ((r₂ : ℤ) - a₀) M
        refine ⟨((r₁ : ℤ) - a₀) / M - ((r₂ : ℤ) - a₀) / M, ?_⟩
        linarith
      rcases hdvd with ⟨k, hk⟩
      have hr₁Z : (r₁ : ℤ) < M := by exact_mod_cast hr₁
      have hr₂Z : (r₂ : ℤ) < M := by exact_mod_cast hr₂
      have hk0 : k = 0 := by
        by_contra hk_ne
        rcases lt_or_gt_of_ne hk_ne with hk_lt | hk_gt
        · have hle : k ≤ -1 := Int.le_sub_one_of_lt hk_lt
          have hmle := mul_le_mul_of_nonneg_left hle hM_int.le
          linarith
        · have hle : 1 ≤ k := Int.add_one_le_of_lt hk_gt
          have hmle := mul_le_mul_of_nonneg_left hle hM_int.le
          linarith
      rw [hk0, mul_zero] at hk
      have hr_eq : (r₁ : ℤ) = (r₂ : ℤ) := by linarith
      exact ⟨Int.ofNat.inj hi_eq, Int.ofNat.inj hr_eq⟩
    have h1 := hcomp p₁.1.1 p₂.1.1 p₁.2.1 p₂.2.1 hp₁.2.1.1 hp₂.2.1.1 heq1
    have h2 := hcomp p₁.1.2 p₂.1.2 p₁.2.2 p₂.2.2 hp₁.2.1.2 hp₂.2.1.2 heq2
    rcases p₁ with ⟨⟨i₁, j₁⟩, ⟨r₁, s₁⟩⟩
    rcases p₂ with ⟨⟨i₂, j₂⟩, ⟨r₂, s₂⟩⟩
    simp only at h1 h2
    simp [h1.1, h1.2, h2.1, h2.2]
  · intro bc hbc
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hbc
    rcases hbc with ⟨⟨⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩, hPbc⟩
    let i : ℕ := ((bc.1 - a₀) / M).toNat
    let j : ℕ := ((bc.2 - a₀) / M).toNat
    let r : ℕ := (bc.1 % M).toNat
    let s : ℕ := (bc.2 % M).toNat
    have hi_coe : (i : ℤ) = (bc.1 - a₀) / M :=
      Int.toNat_of_nonneg (Int.ediv_nonneg (by linarith) hM_int.le)
    have hj_coe : (j : ℤ) = (bc.2 - a₀) / M :=
      Int.toNat_of_nonneg (Int.ediv_nonneg (by linarith) hM_int.le)
    have hr_coe : (r : ℤ) = bc.1 % M :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hM_int.ne')
    have hs_coe : (s : ℤ) = bc.2 % M :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hM_int.ne')
    have hi_lt : i < n := by
      have hdiv_lt : (bc.1 - a₀) / M < n := by
        rw [Int.ediv_lt_iff_lt_mul hM_int]
        have : (n : ℤ) * M = ((n * M : ℕ) : ℤ) := by push_cast; ring
        linarith
      omega
    have hj_lt : j < n := by
      have hdiv_lt : (bc.2 - a₀) / M < n := by
        rw [Int.ediv_lt_iff_lt_mul hM_int]
        have : (n : ℤ) * M = ((n * M : ℕ) : ℤ) := by push_cast; ring
        linarith
      omega
    have hr_lt : r < M := by
      have := Int.emod_lt_of_pos bc.1 hM_int
      omega
    have hs_lt : s < M := by
      have := Int.emod_lt_of_pos bc.2 hM_int
      omega
    have hPrs : P ((r : ℤ), (s : ℤ)) := by
      have hd1 : (M : ℤ) ∣ (r : ℤ) - bc.1 := by
        rw [hr_coe]
        refine ⟨-(bc.1 / M), ?_⟩
        linarith [Int.mul_ediv_add_emod bc.1 M]
      have hd2 : (M : ℤ) ∣ (s : ℤ) - bc.2 := by
        rw [hs_coe]
        refine ⟨-(bc.2 / M), ?_⟩
        linarith [Int.mul_ediv_add_emod bc.2 M]
      exact (hper _ _ _ _ hd1 hd2).mpr hPbc
    refine ⟨((i, j), (r, s)), ?_, ?_⟩
    · simp only [S, B, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
      exact ⟨⟨hi_lt, hj_lt⟩, ⟨⟨hr_lt, hs_lt⟩, hPrs⟩⟩
    · ext
      · dsimp only
        rw [hi_coe, hr_coe]
        have hmod : (bc.1 % M - a₀) % M = (bc.1 - a₀) % M := by
          rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
        rw [hmod]
        have hdiv := Int.mul_ediv_add_emod (bc.1 - a₀) M
        linarith
      · dsimp only
        rw [hj_coe, hs_coe]
        have hmod : (bc.2 % M - a₀) % M = (bc.2 - a₀) % M := by
          rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
        rw [hmod]
        have hdiv := Int.mul_ediv_add_emod (bc.2 - a₀) M
        linarith

private lemma card_filter_periodic_grid (P : ℤ × ℤ → Prop) [DecidablePred P]
    (M : ℕ) (hM : 0 < M)
    (hper : ∀ b₁ b₂ c₁ c₂ : ℤ, (M : ℤ) ∣ b₁ - b₂ → (M : ℤ) ∣ c₁ - c₂ → (P (b₁, c₁) ↔ P (b₂, c₂)))
    (X : ℕ) :
    let K := ((Finset.range M ×ˢ Finset.range M).filter (fun rs => P (rs.1, rs.2))).card
    ((2 * X + 1) / M) ^ 2 * K ≤
      ((Finset.Icc (-(X : ℤ)) X ×ˢ Finset.Icc (-(X : ℤ)) X).filter P).card ∧
    ((Finset.Icc (-(X : ℤ)) X ×ˢ Finset.Icc (-(X : ℤ)) X).filter P).card ≤
      ((2 * X + 1) / M + 1) ^ 2 * K := by
  intro K
  set q := (2 * X + 1) / M
  have hsub1 : Finset.Ico (-(X : ℤ)) (-(X : ℤ) + (q * M : ℕ)) ⊆ Finset.Icc (-(X : ℤ)) X := by
    intro z hz
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hz ⊢
    have hqM : q * M ≤ 2 * X + 1 := Nat.div_mul_le_self (2 * X + 1) M
    omega
  have hsub2 : Finset.Icc (-(X : ℤ)) X ⊆ Finset.Ico (-(X : ℤ)) (-(X : ℤ) + ((q + 1) * M : ℕ)) := by
    intro z hz
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hz ⊢
    have hqM : 2 * X + 1 < (q + 1) * M := by
      have hdiv : M * q + (2 * X + 1) % M = 2 * X + 1 := Nat.div_add_mod (2 * X + 1) M
      have hmod := Nat.mod_lt (2 * X + 1) hM
      nlinarith
    omega
  constructor
  · rw [← card_filter_periodic_Ico P M hM hper (-(X : ℤ)) q]
    exact Finset.card_le_card (Finset.filter_subset_filter P (Finset.product_subset_product hsub1 hsub1))
  · rw [← card_filter_periodic_Ico P M hM hper (-(X : ℤ)) (q + 1)]
    exact Finset.card_le_card (Finset.filter_subset_filter P (Finset.product_subset_product hsub2 hsub2))

private lemma tendsto_div_mul_nat (M : ℕ) (hM : 0 < M) :
    Tendsto (fun X : ℕ => (((2 * X + 1) / M : ℕ) : ℝ) / (X : ℝ)) atTop (𝓝 (2 / (M : ℝ))) := by
  have hM_real : (0 : ℝ) < M := by exact_mod_cast hM
  have hinv : Tendsto (fun X : ℕ => (1 : ℝ) / (X : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlow : Tendsto (fun X : ℕ => 2 / (M : ℝ) + (1 / (M : ℝ) - 1) * ((1 : ℝ) / (X : ℝ)))
      atTop (𝓝 (2 / (M : ℝ))) := by
    simpa using (tendsto_const_nhds (x := 2 / (M : ℝ))).add (hinv.const_mul (1 / (M : ℝ) - 1))
  have hhigh : Tendsto (fun X : ℕ => 2 / (M : ℝ) + (1 / (M : ℝ)) * ((1 : ℝ) / (X : ℝ)))
      atTop (𝓝 (2 / (M : ℝ))) := by
    simpa using (tendsto_const_nhds (x := 2 / (M : ℝ))).add (hinv.const_mul (1 / (M : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with X hX
    have hX_pos : (0 : ℝ) < X := by exact_mod_cast hX
    have hdiv : ((2 * X + 1 : ℕ) : ℝ) - M ≤ (((2 * X + 1) / M : ℕ) : ℝ) * M := by
      have h1 : 2 * X + 1 < ((2 * X + 1) / M + 1) * M := by
        have hda := Nat.div_add_mod (2 * X + 1) M
        have hml := Nat.mod_lt (2 * X + 1) hM
        nlinarith
      have h2 : ((2 * X + 1 : ℕ) : ℝ) < ((((2 * X + 1) / M : ℕ) : ℝ) + 1) * (M : ℝ) := by
        exact_mod_cast h1
      linarith
    have h1 : (2 * (X : ℝ) + 1) / (M : ℝ) - 1 ≤ (((2 * X + 1) / M : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hM_real]
      push_cast at hdiv
      linarith
    have h2 : ((2 * (X : ℝ) + 1) / (M : ℝ) - 1) / (X : ℝ) ≤
        (((2 * X + 1) / M : ℕ) : ℝ) / (X : ℝ) :=
      div_le_div_of_nonneg_right h1 hX_pos.le
    have heq : 2 / (M : ℝ) + (1 / (M : ℝ) - 1) * (1 / (X : ℝ)) =
        ((2 * (X : ℝ) + 1) / (M : ℝ) - 1) / (X : ℝ) := by
      field_simp [hX_pos.ne', hM_real.ne']
      ring
    linarith
  · filter_upwards [eventually_ge_atTop 1] with X hX
    have hX_pos : (0 : ℝ) < X := by exact_mod_cast hX
    have hdiv : (((2 * X + 1) / M : ℕ) : ℝ) * M ≤ ((2 * X + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (2 * X + 1) M
    have h1 : (((2 * X + 1) / M : ℕ) : ℝ) ≤ (2 * (X : ℝ) + 1) / (M : ℝ) := by
      rw [le_div_iff₀ hM_real]
      push_cast at hdiv
      linarith
    have h2 : (((2 * X + 1) / M : ℕ) : ℝ) / (X : ℝ) ≤
        ((2 * (X : ℝ) + 1) / (M : ℝ)) / (X : ℝ) :=
      div_le_div_of_nonneg_right h1 hX_pos.le
    have heq : 2 / (M : ℝ) + 1 / (M : ℝ) * (1 / (X : ℝ)) =
        ((2 * (X : ℝ) + 1) / (M : ℝ)) / (X : ℝ) := by
      field_simp [hX_pos.ne', hM_real.ne']
    linarith

private lemma slice_asymptotic_of_pos_sq (m : ℤ) (hm : m ≠ 0) :
    ∃ c α β : ℝ, 0 < c ∧
      Tendsto
        (fun X : ℕ =>
          ((principalGenusSlice (m ^ 2) X).card : ℝ) / ((X : ℝ) ^ α * (Real.log (X : ℝ)) ^ β))
        atTop (𝓝 c) := by
  classical
  set M : ℕ := 8 * m.natAbs
  have hM : 0 < M := Nat.mul_pos (by norm_num) (Int.natAbs_pos.mpr hm)
  have hM_dvd : ∀ x : ℤ, (M : ℤ) ∣ x → (8 * m : ℤ) ∣ x := by
    intro x hx
    have h1 : (8 * m : ℤ) ∣ (M : ℤ) := by
      have : (m : ℤ) ∣ (m.natAbs : ℤ) := Int.dvd_natAbs.mpr dvd_rfl
      simpa [M] using mul_dvd_mul_left (8 : ℤ) this
    exact dvd_trans h1 hx
  have hper : ∀ b₁ b₂ c₁ c₂ : ℤ, (M : ℤ) ∣ b₁ - b₂ → (M : ℤ) ∣ c₁ - c₂ →
      (InPrincipalGenus (m ^ 2, b₁, c₁) ↔ InPrincipalGenus (m ^ 2, b₂, c₂)) := by
    intro b₁ b₂ c₁ c₂ hb hc
    exact inPrincipalGenus_sq_periodic m hm b₁ b₂ c₁ c₂ (hM_dvd _ hb) (hM_dvd _ hc)
  set K : ℕ :=
    ((Finset.range M ×ˢ Finset.range M).filter (fun rs => InPrincipalGenus (m ^ 2, rs.1, rs.2))).card
  have hK_pos : 0 < K := by
    apply Finset.card_pos.mpr
    refine ⟨(0, 1), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨hM, by omega⟩, ?_⟩
    simpa using inPrincipalGenus_sq_zero_one m hm
  refine ⟨4 * (K : ℝ) / (M : ℝ) ^ 2, 2, 0, by positivity, ?_⟩
  have hq := tendsto_div_mul_nat M hM
  have hinv : Tendsto (fun X : ℕ => (1 : ℝ) / (X : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hq1 : Tendsto (fun X : ℕ => ((((2 * X + 1) / M + 1 : ℕ) : ℝ)) / (X : ℝ))
      atTop (𝓝 (2 / (M : ℝ))) := by
    have hadd : Tendsto (fun X : ℕ => (((2 * X + 1) / M : ℕ) : ℝ) / (X : ℝ) + (1 : ℝ) / (X : ℝ))
        atTop (𝓝 (2 / (M : ℝ) + 0)) := hq.add hinv
    rw [add_zero] at hadd
    refine hadd.congr (fun X => ?_)
    push_cast
    rw [add_div]
  have hlow : Tendsto (fun X : ℕ => ((((2 * X + 1) / M : ℕ) : ℝ) / (X : ℝ)) ^ 2 * (K : ℝ))
      atTop (𝓝 (4 * (K : ℝ) / (M : ℝ) ^ 2)) := by
    have h := (hq.pow 2).mul_const (K : ℝ)
    convert h using 1
    ring
  have hhigh : Tendsto (fun X : ℕ => ((((2 * X + 1) / M + 1 : ℕ) : ℝ) / (X : ℝ)) ^ 2 * (K : ℝ))
      atTop (𝓝 (4 * (K : ℝ) / (M : ℝ) ^ 2)) := by
    have h := (hq1.pow 2).mul_const (K : ℝ)
    convert h using 1
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with X hX
    have hX_pos : (0 : ℝ) < X := by exact_mod_cast hX
    have hbd := (card_filter_periodic_grid (fun bc => InPrincipalGenus (m ^ 2, bc.1, bc.2)) M hM hper X).1
    have hbdR : ((((2 * X + 1) / M) ^ 2 * K : ℕ) : ℝ) ≤ ((principalGenusSlice (m ^ 2) X).card : ℝ) := by
      simpa [principalGenusSlice] using (Nat.cast_le (α := ℝ)).mpr hbd
    have hdenom : (X : ℝ) ^ (2 : ℝ) * (Real.log (X : ℝ)) ^ (0 : ℝ) = (X : ℝ) ^ 2 := by
      rw [Real.rpow_zero, mul_one, Real.rpow_two]
    rw [hdenom]
    have hdiv := div_le_div_of_nonneg_right hbdR (sq_nonneg (X : ℝ))
    refine le_trans ?_ hdiv
    push_cast
    rw [div_pow, mul_div_right_comm]
  · filter_upwards [eventually_ge_atTop 1] with X hX
    have hbd := (card_filter_periodic_grid (fun bc => InPrincipalGenus (m ^ 2, bc.1, bc.2)) M hM hper X).2
    have hbdR : ((principalGenusSlice (m ^ 2) X).card : ℝ) ≤ ((((2 * X + 1) / M + 1) ^ 2 * K : ℕ) : ℝ) := by
      simpa [principalGenusSlice] using (Nat.cast_le (α := ℝ)).mpr hbd
    have hdenom : (X : ℝ) ^ (2 : ℝ) * (Real.log (X : ℝ)) ^ (0 : ℝ) = (X : ℝ) ^ 2 := by
      rw [Real.rpow_zero, mul_one, Real.rpow_two]
    rw [hdenom]
    have hdiv := div_le_div_of_nonneg_right hbdR (sq_nonneg (X : ℝ))
    refine le_trans hdiv ?_
    push_cast
    rw [div_pow, mul_div_right_comm]

def H1 : Prop :=
  ∃ c α β : ℝ, 0 < c ∧
    Tendsto
      (fun X : ℕ =>
        (({f : ℤ × ℤ × ℤ |
            |f.1| ≤ (X : ℤ) ∧ |f.2.1| ≤ (X : ℤ) ∧ |f.2.2| ≤ (X : ℤ) ∧
            (0 < f.2.1 ^ 2 - 4 * f.1 * f.2.2 ∨ 0 < f.1 ∨ 0 < f.2.2) ∧
            (∃ x y : ZMod 8,
              (f.1 : ZMod 8) * x ^ 2 + (f.2.1 : ZMod 8) * x * y + (f.2.2 : ZMod 8) * y ^ 2 = 1) ∧
            ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ f.2.1 ^ 2 - 4 * f.1 * f.2.2 →
              (¬ (p : ℤ) ∣ f.1 ∧ IsSquare (f.1 : ZMod p)) ∨
              (¬ (p : ℤ) ∣ f.2.2 ∧ IsSquare (f.2.2 : ZMod p))}).ncard : ℝ) /
          ((X : ℝ) ^ α * (Real.log (X : ℝ)) ^ β))
      atTop (𝓝 c)

def H2 : Prop :=
  ∃ c α β : ℝ, 0 < c ∧
    Tendsto
      (fun X : ℕ =>
        (({bc : ℤ × ℤ |
            |bc.1| ≤ (X : ℤ) ∧ |bc.2| ≤ (X : ℤ) ∧
            (bc.1 ≠ 0 ∨ 0 < bc.2) ∧
            (∃ x y : ZMod 8,
              (bc.1 : ZMod 8) * x * y + (bc.2 : ZMod 8) * y ^ 2 = 1) ∧
            ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ bc.1 →
              ¬ (p : ℤ) ∣ bc.2 ∧ IsSquare (bc.2 : ZMod p)}).ncard : ℝ) /
          ((X : ℝ) ^ α * (Real.log (X : ℝ)) ^ β))
      atTop (𝓝 c)

def H3 : Prop :=
  ∀ a : ℤ, (∀ m : ℤ, a ≠ m ^ 2) →
    ∃ c α β : ℝ, 0 < c ∧
      Tendsto
        (fun X : ℕ =>
          (({bc : ℤ × ℤ |
              |bc.1| ≤ (X : ℤ) ∧ |bc.2| ≤ (X : ℤ) ∧
              (0 < bc.1 ^ 2 - 4 * a * bc.2 ∨ 0 < a ∨ 0 < bc.2) ∧
              (∃ x y : ZMod 8,
                (a : ZMod 8) * x ^ 2 + (bc.1 : ZMod 8) * x * y + (bc.2 : ZMod 8) * y ^ 2 = 1) ∧
              ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ bc.1 ^ 2 - 4 * a * bc.2 →
                (¬ (p : ℤ) ∣ a ∧ IsSquare (a : ZMod p)) ∨
                (¬ (p : ℤ) ∣ bc.2 ∧ IsSquare (bc.2 : ZMod p))}).ncard : ℝ) /
            ((X : ℝ) ^ α * (Real.log (X : ℝ)) ^ β))
        atTop (𝓝 c)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_313834.main := by
  intro h1 h2 h3
  constructor
  · rcases h1 with ⟨c, α, β, hc, ht⟩
    refine ⟨c, α, β, hc, ?_⟩
    have hcard : ∀ X : ℕ, (principalGenusBox X).card =
        ({f : ℤ × ℤ × ℤ |
            |f.1| ≤ (X : ℤ) ∧ |f.2.1| ≤ (X : ℤ) ∧ |f.2.2| ≤ (X : ℤ) ∧
            (0 < f.2.1 ^ 2 - 4 * f.1 * f.2.2 ∨ 0 < f.1 ∨ 0 < f.2.2) ∧
            (∃ x y : ZMod 8,
              (f.1 : ZMod 8) * x ^ 2 + (f.2.1 : ZMod 8) * x * y + (f.2.2 : ZMod 8) * y ^ 2 = 1) ∧
            ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ f.2.1 ^ 2 - 4 * f.1 * f.2.2 →
              (¬ (p : ℤ) ∣ f.1 ∧ IsSquare (f.1 : ZMod p)) ∨
              (¬ (p : ℤ) ∣ f.2.2 ∧ IsSquare (f.2.2 : ZMod p))}).ncard := by
      intro X
      rw [← Set.ncard_coe_finset]
      congr 1
      ext ⟨a, b, c⟩
      simp only [Finset.mem_coe, principalGenusBox, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc, Set.mem_ofPred_eq, abs_le]
      rw [inPrincipalGenus_iff]
      exact ⟨fun ⟨⟨ha, hb, hc⟩, h⟩ => ⟨ha, hb, hc, h⟩, fun ⟨ha, hb, hc, h⟩ => ⟨⟨ha, hb, hc⟩, h⟩⟩
    simpa [hcard] using ht
  · intro a
    by_cases ha0 : a = 0
    · subst ha0
      rcases h2 with ⟨c, α, β, hc, ht⟩
      refine ⟨c, α, β, hc, ?_⟩
      have hcard : ∀ X : ℕ, (principalGenusSlice 0 X).card =
          ({bc : ℤ × ℤ |
              |bc.1| ≤ (X : ℤ) ∧ |bc.2| ≤ (X : ℤ) ∧
              (bc.1 ≠ 0 ∨ 0 < bc.2) ∧
              (∃ x y : ZMod 8,
                (bc.1 : ZMod 8) * x * y + (bc.2 : ZMod 8) * y ^ 2 = 1) ∧
              ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ bc.1 →
                ¬ (p : ℤ) ∣ bc.2 ∧ IsSquare (bc.2 : ZMod p)}).ncard := by
        intro X
        rw [← Set.ncard_coe_finset]
        congr 1
        ext ⟨b, c⟩
        simp only [Finset.mem_coe, principalGenusSlice, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, Set.mem_ofPred_eq, abs_le]
        rw [inPrincipalGenus_iff]
        have hpos : (0 < b ^ 2 - 4 * 0 * c ∨ (0 : ℤ) < 0 ∨ 0 < c) ↔ (b ≠ 0 ∨ 0 < c) := by
          simp [sq_pos_iff]
        have h2eq : (∃ x y : ZMod 8,
              ((0 : ℤ) : ZMod 8) * x ^ 2 + (b : ZMod 8) * x * y + (c : ZMod 8) * y ^ 2 = 1) ↔
            (∃ x y : ZMod 8, (b : ZMod 8) * x * y + (c : ZMod 8) * y ^ 2 = 1) := by
          simp
        have hodd :
            (∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ b ^ 2 - 4 * 0 * c →
              (¬ (p : ℤ) ∣ (0 : ℤ) ∧ IsSquare ((0 : ℤ) : ZMod p)) ∨
              (¬ (p : ℤ) ∣ c ∧ IsSquare (c : ZMod p))) ↔
            (∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ b →
              ¬ (p : ℤ) ∣ c ∧ IsSquare (c : ZMod p)) := by
          constructor <;> intro h p hp hp2 hd
          · have hd2 : (p : ℤ) ∣ b ^ 2 - 4 * 0 * c := by
              simpa [sq] using dvd_mul_of_dvd_left hd b
            simpa using h p hp hp2 hd2
          · right
            have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
            have hdb : (p : ℤ) ∣ b := by
              have : (p : ℤ) ∣ b * b := by simpa [sq] using hd
              exact (hp'.dvd_or_dvd this).elim id id
            exact h p hp hp2 hdb
        rw [hpos, h2eq, hodd]
        exact ⟨fun ⟨⟨hb, hc⟩, h⟩ => ⟨hb, hc, h⟩, fun ⟨hb, hc, h⟩ => ⟨⟨hb, hc⟩, h⟩⟩
      simpa [hcard] using ht
    · by_cases hsq : ∃ m : ℤ, a = m ^ 2
      · rcases hsq with ⟨m, rfl⟩
        have hm : m ≠ 0 := by intro hm0; subst hm0; exact ha0 (by norm_num)
        exact slice_asymptotic_of_pos_sq m hm
      · push_neg at hsq
        rcases h3 a hsq with ⟨c, α, β, hc, ht⟩
        refine ⟨c, α, β, hc, ?_⟩
        have hcard : ∀ X : ℕ, (principalGenusSlice a X).card =
            ({bc : ℤ × ℤ |
                |bc.1| ≤ (X : ℤ) ∧ |bc.2| ≤ (X : ℤ) ∧
                (0 < bc.1 ^ 2 - 4 * a * bc.2 ∨ 0 < a ∨ 0 < bc.2) ∧
                (∃ x y : ZMod 8,
                  (a : ZMod 8) * x ^ 2 + (bc.1 : ZMod 8) * x * y + (bc.2 : ZMod 8) * y ^ 2 = 1) ∧
                ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ bc.1 ^ 2 - 4 * a * bc.2 →
                  (¬ (p : ℤ) ∣ a ∧ IsSquare (a : ZMod p)) ∨
                  (¬ (p : ℤ) ∣ bc.2 ∧ IsSquare (bc.2 : ZMod p))}).ncard := by
          intro X
          rw [← Set.ncard_coe_finset]
          congr 1
          ext ⟨b, c⟩
          simp only [Finset.mem_coe, principalGenusSlice, Finset.mem_filter, Finset.mem_product,
            Finset.mem_Icc, Set.mem_ofPred_eq, abs_le]
          rw [inPrincipalGenus_iff]
          exact ⟨fun ⟨⟨hb, hc⟩, h⟩ => ⟨hb, hc, h⟩, fun ⟨hb, hc, h⟩ => ⟨⟨hb, hc⟩, h⟩⟩
        simpa [hcard] using ht

end OMA.R_mo_313834_R1
