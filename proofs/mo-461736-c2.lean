import OMAStatements.S_mo_461736_c2

open Polynomial WeierstrassCurve
open scoped Classical

namespace OMA_mo_461736_c2_aux

/-! ## Section 1: Elementary DVR helpers -/

lemma monic_deg2 {R : Type*} [CommRing R] (a b : R) :
    (X ^ 2 + C a * X - C b).Monic := by
  have heq : X ^ 2 + C a * X - C b = X ^ 2 + (C a * X - C b) := by ring
  rw [heq]
  apply Polynomial.monic_X_pow_add
  refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
      (lt_of_le_of_lt (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le) (by decide))
  · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)

lemma monic_deg3 {R : Type*} [CommRing R] (a b c : R) :
    (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by
  have heq : X ^ 3 + C a * X ^ 2 + C b * X + C c = X ^ 3 + (C a * X ^ 2 + C b * X + C c) := by ring
  rw [heq]
  apply Polynomial.monic_X_pow_add
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 a) (by decide)
    · exact lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
        (lt_of_le_of_lt (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le) (by decide))
  · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)

lemma monic_deg4 {R : Type*} [CommRing R] (a b c d : R) :
    (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).Monic := by
  have heq : X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d =
      X ^ 4 + (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) := by ring
  rw [heq]
  apply Polynomial.monic_X_pow_add
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 3 a) (by decide)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 b) (by decide)
    · exact lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
        (lt_of_le_of_lt (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le) (by decide))
  · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)


lemma zpow_cancel_nat {K : Type*} [Field K] {a : K} (ha : a ≠ 0)
    (p q : ℕ) (k : ℤ) (h : (p : ℤ) + k = 1 + (q : ℤ)) :
    a ^ p * a ^ k = a * a ^ q := by
  rw [← zpow_natCast a p, ← zpow_add₀ ha, h, zpow_add₀ ha, zpow_one, zpow_natCast]

lemma zpow_cancel_zero {K : Type*} [Field K] {a : K} (ha : a ≠ 0)
    (p : ℕ) (k : ℤ) (h : (p : ℤ) + k = 0) :
    a ^ p * a ^ k = 1 := by
  rw [← zpow_natCast a p, ← zpow_add₀ ha, h, zpow_zero]

lemma shortW_three_smul_zero {K : Type*} [Field K] [CharZero K] {a b α β : K}
    (hP : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve K).toAffine.Nonsingular α β)
    (hβ : β ≠ 0) (hcurve : β ^ 2 = α ^ 3 + a * α + b)
    (hα : 3 * α ^ 4 + 6 * a * α ^ 2 + 12 * b * α - a ^ 2 = 0) :
    3 • (WeierstrassCurve.Affine.Point.some α β hP :
      (⟨0, 0, 0, a, b⟩ : WeierstrassCurve K).toAffine.Point) = 0 := by
  let W : WeierstrassCurve K := ⟨0, 0, 0, a, b⟩
  have hne_neg : β ≠ W.toAffine.negY α β := by
    intro hy
    simp only [W, WeierstrassCurve.Affine.negY, zero_mul, sub_zero] at hy
    have : (2 : K) * β = 0 := by linear_combination hy
    exact hβ ((mul_eq_zero.mp this).resolve_left (by norm_num))
  have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne (h₁ := hP) (h₂ := hP) hne_neg
  set ℓ : K := W.toAffine.slope α α β β
  have hℓ_eq : ℓ = (3 * α ^ 2 + a) / (2 * β) := by
    dsimp only [ℓ]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne_neg]
    simp only [W, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
    congr 1 <;> ring
  have h2β_ne : 2 * β ≠ 0 := mul_ne_zero (by norm_num) hβ
  have hx_eq : W.toAffine.addX α α ℓ = α := by
    rw [WeierstrassCurve.Affine.addX, hℓ_eq]
    simp only [W]
    field_simp [h2β_ne]
    linear_combination -hα - 12 * α * hcurve
  set y2 : K := W.toAffine.addY α α β ℓ
  have hEq2 : W.toAffine.Equation α y2 := by
    have := (WeierstrassCurve.Affine.nonsingular_add hP hP (fun h => hne_neg h.2)).1
    rwa [hx_eq] at this
  rw [WeierstrassCurve.Affine.equation_iff] at hEq2
  have hy_sq : y2 ^ 2 = β ^ 2 := by
    simp only [W, zero_mul, add_zero] at hEq2
    linear_combination hEq2 - hcurve
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hpos | hneg
  · exfalso
    have h2eqP : (WeierstrassCurve.Affine.Point.some α β hP : W.toAffine.Point) +
        .some α β hP = .some α β hP := by
      rw [hadd]; congr 1
    exact WeierstrassCurve.Affine.Point.some_ne_zero hP (add_left_cancel (a := .some α β hP) (h2eqP.trans (add_zero _).symm))
  · have h2eq_neg : (WeierstrassCurve.Affine.Point.some α β hP : W.toAffine.Point) +
        .some α β hP = -.some α β hP := by
      rw [hadd, WeierstrassCurve.Affine.Point.neg_some]
      congr 1
      simp only [W, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
      exact hneg
    rw [show (3 : ℕ) • (WeierstrassCurve.Affine.Point.some α β hP : W.toAffine.Point) =
        (.some α β hP + .some α β hP) + .some α β hP by rw [succ_nsmul, two_nsmul],
        h2eq_neg, neg_add_cancel]

lemma exists_in_O_of_isIntegral {O K : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    {x : K} (hx : IsIntegral O x) : ∃ o : O, algebraMap O K o = x :=
  IsIntegrallyClosed.isIntegral_iff.mp hx

lemma dvr_mem_of_monic_eval_zero {O K : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    {x : K} {p : O[X]} (hp : p.Monic) (he : p.eval₂ (algebraMap O K) x = 0) :
    ∃ o : O, algebraMap O K o = x :=
  exists_in_O_of_isIntegral ⟨p, hp, he⟩

lemma dvr_y_integral_of_x_integral {O K : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    (W_int : WeierstrassCurve O) {x y : K}
    (hEq : (W_int.baseChange K).toAffine.Equation x y)
    (hx : ∃ ox : O, algebraMap O K ox = x) :
    OMA.S_mo_461736_c2.IsIntegralCoords O x y := by
  obtain ⟨ox, rfl⟩ := hx
  let p : O[X] :=
    X ^ 2 + C (W_int.a₁ * ox + W_int.a₃) * X -
      C (ox ^ 3 + W_int.a₂ * ox ^ 2 + W_int.a₄ * ox + W_int.a₆)
  have hp : p.Monic := monic_deg2 _ _
  have he : p.eval₂ (algebraMap O K) y = 0 := by
    rw [WeierstrassCurve.Affine.equation_iff] at hEq
    dsimp only [p]
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
      map_add, map_mul, map_pow, WeierstrassCurve.baseChange,
      map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at hEq ⊢
    linear_combination hEq
  obtain ⟨oy, hoy⟩ := dvr_mem_of_monic_eval_zero hp he
  exact ⟨ox, oy, rfl, hoy⟩

lemma algebraMap_pi_ne_zero {O K : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    {π : O} (hπ : Irreducible π) : algebraMap O K π ≠ 0 := by
  intro h
  exact hπ.ne_zero (IsFractionRing.injective O K (by rw [map_zero]; exact h))

lemma dvr_rep {O K : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    {π : O} (hπ : Irreducible π) {x : K} (hx : x ≠ 0) :
    ∃ (u : Oˣ) (n : ℤ), x = algebraMap O K (u : O) * (algebraMap O K π) ^ n := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := fun h0 => hx (by simp [h0])
  obtain ⟨na, ua, ha_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hπ
  obtain ⟨nb, ub, hb_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hπ
  have hπK : algebraMap O K π ≠ 0 := algebraMap_pi_ne_zero hπ
  have hubK : algebraMap O K (ub : O) ≠ 0 := fun h =>
    ub.ne_zero (IsFractionRing.injective O K (by simpa using h))
  refine ⟨ua * ub⁻¹, (na : ℤ) - (nb : ℤ), ?_⟩
  rw [ha_eq, hb_eq, map_mul, map_mul, map_pow, map_pow, zpow_sub₀ hπK,
    zpow_natCast, zpow_natCast, Units.val_mul, map_mul]
  have hubinv : algebraMap O K ((ub⁻¹ : Oˣ) : O) = (algebraMap O K (ub : O))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  rw [hubinv]
  field_simp [hπK, hubK]

lemma dvr_unit_ne_pi_mul {O K : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    {π : O} (hπ : Irreducible π) (u : Oˣ) (o : O) :
    algebraMap O K (u : O) ≠ algebraMap O K π * algebraMap O K o := by
  intro h
  have ho : (u : O) = π * o := IsFractionRing.injective O K (by simpa [map_mul] using h)
  have hunit : IsUnit (π * o) := ho ▸ u.isUnit
  exact hπ.not_isUnit (isUnit_of_mul_isUnit_left hunit)

lemma dvr_not_mem_O_iff {O K : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    {π : O} (hπ : Irreducible π) {x : K} :
    (¬ ∃ o : O, algebraMap O K o = x) ↔
      ∃ (u : Oˣ) (k : ℕ), 0 < k ∧ x = algebraMap O K (u : O) * (algebraMap O K π) ^ (-(k : ℤ)) := by
  have hπK : algebraMap O K π ≠ 0 := algebraMap_pi_ne_zero hπ
  constructor
  · intro hnot
    have hx0 : x ≠ 0 := fun h0 => hnot ⟨0, by simp [h0]⟩
    obtain ⟨u, n, hxn⟩ := dvr_rep hπ hx0
    by_cases hn : 0 ≤ n
    · exfalso
      apply hnot
      refine ⟨(u : O) * π ^ n.toNat, ?_⟩
      rw [map_mul, map_pow, hxn, ← zpow_natCast, Int.toNat_of_nonneg hn]
    · push Not at hn
      refine ⟨u, (-n).toNat, by omega, ?_⟩
      rw [hxn]
      congr 2
      omega
  · rintro ⟨u, k, hk, rfl⟩ ⟨o, ho⟩
    have hmul : algebraMap O K (u : O) = algebraMap O K π * algebraMap O K (o * π ^ (k - 1)) := by
      have hk1 : k = (k - 1) + 1 := by omega
      have : algebraMap O K o * (algebraMap O K π) ^ k = algebraMap O K (u : O) := by
        rw [ho, mul_assoc, ← zpow_natCast, ← zpow_add₀ hπK]
        simp
      rw [map_mul, map_pow]
      calc algebraMap O K (u : O)
          = algebraMap O K o * (algebraMap O K π) ^ k := this.symm
        _ = algebraMap O K o * (algebraMap O K π) ^ ((k - 1) + 1) := by rw [← hk1]
        _ = algebraMap O K π * (algebraMap O K o * (algebraMap O K π) ^ (k - 1)) := by
            rw [pow_succ]; ring
    exact dvr_unit_ne_pi_mul hπ u (o * π ^ (k - 1)) hmul

lemma dvr_mem_maximal_of_pi_dvd {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {π : O} (hπ : Irreducible π) {o : O} (h : π ∣ o) :
    o ∈ IsLocalRing.maximalIdeal O := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact hπ.not_isUnit (isUnit_of_dvd_unit h hu)

/-! ## Section 2: `redPt` properties and general injectivity -/

lemma redPt_some_eq {O K : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    (W_int : WeierstrassCurve O)
    [(W_int.baseChange (IsLocalRing.ResidueField O)).IsElliptic]
    {x y : K} (h : (W_int.baseChange K).toAffine.Nonsingular x y)
    {ox oy : O} (hox : algebraMap O K ox = x) (hoy : algebraMap O K oy = y)
    (hk : (W_int.baseChange (IsLocalRing.ResidueField O)).toAffine.Nonsingular
      (IsLocalRing.residue O ox) (IsLocalRing.residue O oy)) :
    OMA.S_mo_461736_c2.redPt O K W_int (.some x y h) =
      .some (IsLocalRing.residue O ox) (IsLocalRing.residue O oy) hk := by
  have hI : OMA.S_mo_461736_c2.IsIntegralCoords O x y := ⟨ox, oy, hox, hoy⟩
  unfold OMA.S_mo_461736_c2.redPt
  simp only [hI, ↓reduceDIte]
  have hspec := hI.choose_spec.choose_spec
  have h1 : hI.choose = ox := IsFractionRing.injective O K (hspec.1.trans hox.symm)
  have h2 : hI.choose_spec.choose = oy := IsFractionRing.injective O K (hspec.2.trans hoy.symm)
  congr 1
  · exact congr_arg (IsLocalRing.residue O) h1
  · exact congr_arg (IsLocalRing.residue O) h2

lemma redPt_neg_eq {O K : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    (W_int : WeierstrassCurve O)
    [(W_int.baseChange (IsLocalRing.ResidueField O)).IsElliptic]
    (P : (W_int.baseChange K).toAffine.Point) :
    OMA.S_mo_461736_c2.redPt O K W_int (-P) = -(OMA.S_mo_461736_c2.redPt O K W_int P) := by
  cases P with
  | zero =>
    change OMA.S_mo_461736_c2.redPt O K W_int (-0) = -(OMA.S_mo_461736_c2.redPt O K W_int 0)
    rw [neg_zero]; rfl
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    by_cases hI : OMA.S_mo_461736_c2.IsIntegralCoords O x y
    · obtain ⟨ox, oy, hox, hoy⟩ := hI
      have hny : algebraMap O K (W_int.toAffine.negY ox oy) =
          (W_int.baseChange K).toAffine.negY x y := by
        rw [← hox, ← hoy]
        simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, map_sub, map_neg, map_mul]
      have hEqO : W_int.toAffine.Equation ox oy := by
        have hEqK : (W_int.baseChange K).toAffine.Equation (algebraMap O K ox) (algebraMap O K oy) := by
          rw [hox, hoy]; exact h.1
        rw [WeierstrassCurve.Affine.equation_iff] at hEqK ⊢
        apply IsFractionRing.injective O K
        simpa [WeierstrassCurve.baseChange, map_add, map_sub, map_mul, map_pow] using hEqK
      have hk : (W_int.baseChange (IsLocalRing.ResidueField O)).toAffine.Nonsingular
          (IsLocalRing.residue O ox) (IsLocalRing.residue O oy) := by
        apply (WeierstrassCurve.Affine.equation_iff_nonsingular).mp
        simpa [WeierstrassCurve.baseChange] using hEqO.map (IsLocalRing.residue O)
      have hk_neg : (W_int.baseChange (IsLocalRing.ResidueField O)).toAffine.Nonsingular
          (IsLocalRing.residue O ox) (IsLocalRing.residue O (W_int.toAffine.negY ox oy)) := by
        have hmap : IsLocalRing.residue O (W_int.toAffine.negY ox oy) =
            (W_int.baseChange (IsLocalRing.ResidueField O)).toAffine.negY
              (IsLocalRing.residue O ox) (IsLocalRing.residue O oy) := by
          simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, map_sub, map_neg, map_mul]
        rw [hmap]
        exact (WeierstrassCurve.Affine.nonsingular_neg _ _).mpr hk
      rw [redPt_some_eq W_int h hox hoy hk,
          redPt_some_eq W_int _ hox hny hk_neg,
          WeierstrassCurve.Affine.Point.neg_some]
      simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, map_sub, map_neg, map_mul]
    · have hI' : ¬ OMA.S_mo_461736_c2.IsIntegralCoords O x
          ((W_int.baseChange K).toAffine.negY x y) := by
        intro ⟨ox, oy', hox, hoy'⟩
        apply hI
        refine ⟨ox, -oy' - W_int.a₁ * ox - W_int.a₃, hox, ?_⟩
        simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange,
          map_a₁, map_a₃] at hoy'
        simp only [map_sub, map_neg, map_mul]
        rw [← hox] at hoy'; linear_combination -hoy'
      unfold OMA.S_mo_461736_c2.redPt
      simp only [hI, ↓reduceDIte]
      exact (dif_neg (by simpa [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, map_a₁, map_a₃] using hI')).trans
        (neg_zero (G := (W_int.baseChange (IsLocalRing.ResidueField O)).toAffine.Point)).symm

lemma reducesToInfty_of_not_integral {O K : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    (W_int : WeierstrassCurve O) {x y : K}
    (hEq : (W_int.baseChange K).toAffine.Equation x y)
    (hnot : ¬ OMA.S_mo_461736_c2.IsIntegralCoords O x y) :
    OMA.S_mo_461736_c2.ReducesToInfty O x y := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hπK : algebraMap O K π ≠ 0 := algebraMap_pi_ne_zero hπ
  have hx_not : ¬ ∃ ox : O, algebraMap O K ox = x :=
    fun hx => hnot (dvr_y_integral_of_x_integral W_int hEq hx)
  obtain ⟨u, m, hm_pos, hx_eq⟩ := (dvr_not_mem_O_iff hπ).mp hx_not
  have hy_not : ¬ ∃ oy : O, algebraMap O K oy = y := by
    rintro ⟨oy, rfl⟩
    apply hx_not
    let p : O[X] :=
      X ^ 3 + C W_int.a₂ * X ^ 2 + C (W_int.a₄ - W_int.a₁ * oy) * X +
        C (W_int.a₆ - oy ^ 2 - W_int.a₃ * oy)
    have hp : p.Monic := monic_deg3 _ _ _
    have he : p.eval₂ (algebraMap O K) x = 0 := by
      rw [WeierstrassCurve.Affine.equation_iff] at hEq
      dsimp only [p]
      simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
        map_sub, map_mul, map_pow, WeierstrassCurve.baseChange,
        map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at hEq ⊢
      linear_combination -hEq
    exact dvr_mem_of_monic_eval_zero hp he
  obtain ⟨w, n, hn_pos, hy_eq⟩ := (dvr_not_mem_O_iff hπ).mp hy_not
  rw [WeierstrassCurve.Affine.equation_iff] at hEq
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at hEq
  have h3m_eq_2n : 3 * m = 2 * n := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hw2 : algebraMap O K ((w : O) ^ 2) =
          algebraMap O K π * (
            -algebraMap O K W_int.a₁ * algebraMap O K (u : O) * algebraMap O K (w : O) *
              (algebraMap O K π) ^ (n - m - 1)
            - algebraMap O K W_int.a₃ * algebraMap O K (w : O) * (algebraMap O K π) ^ (n - 1)
            + algebraMap O K (u : O) ^ 3 * (algebraMap O K π) ^ (2 * n - 3 * m - 1)
            + algebraMap O K W_int.a₂ * algebraMap O K (u : O) ^ 2 *
              (algebraMap O K π) ^ (2 * n - 2 * m - 1)
            + algebraMap O K W_int.a₄ * algebraMap O K (u : O) *
              (algebraMap O K π) ^ (2 * n - m - 1)
            + algebraMap O K W_int.a₆ * (algebraMap O K π) ^ (2 * n - 1)) := by
        have hmul := congr_arg ((algebraMap O K π) ^ (2 * n) * ·) hEq
        rw [hx_eq, hy_eq] at hmul
        have h1 : (algebraMap O K π) ^ (2 * n) * ((algebraMap O K (w : O) * (algebraMap O K π) ^ (-(n : ℤ))) ^ 2) =
            algebraMap O K ((w : O) ^ 2) := by
          rw [mul_pow, ← zpow_natCast ((algebraMap O K π) ^ (-(n : ℤ))) 2, ← zpow_mul, map_pow]
          linear_combination algebraMap O K (w : O) ^ 2 * zpow_cancel_zero hπK (2 * n) (-(n : ℤ) * 2) (by omega)
        have h2 : (algebraMap O K π) ^ (2 * n) *
            (algebraMap O K W_int.a₁ * (algebraMap O K (u : O) * (algebraMap O K π) ^ (-(m : ℤ))) *
              (algebraMap O K (w : O) * (algebraMap O K π) ^ (-(n : ℤ)))) =
            algebraMap O K π * (algebraMap O K W_int.a₁ * algebraMap O K (u : O) *
              algebraMap O K (w : O) * (algebraMap O K π) ^ (n - m - 1)) := by
          have hz := zpow_cancel_nat hπK (2 * n) (n - m - 1) (-(m : ℤ) + -(n : ℤ)) (by omega)
          rw [zpow_add₀ hπK] at hz
          linear_combination algebraMap O K W_int.a₁ * algebraMap O K (u : O) * algebraMap O K (w : O) * hz
        have h3 : (algebraMap O K π) ^ (2 * n) *
            (algebraMap O K W_int.a₃ * (algebraMap O K (w : O) * (algebraMap O K π) ^ (-(n : ℤ)))) =
            algebraMap O K π * (algebraMap O K W_int.a₃ * algebraMap O K (w : O) *
              (algebraMap O K π) ^ (n - 1)) := by
          linear_combination algebraMap O K W_int.a₃ * algebraMap O K (w : O) *
            zpow_cancel_nat hπK (2 * n) (n - 1) (-(n : ℤ)) (by omega)
        have h4 : (algebraMap O K π) ^ (2 * n) *
            ((algebraMap O K (u : O) * (algebraMap O K π) ^ (-(m : ℤ))) ^ 3) =
            algebraMap O K π * (algebraMap O K (u : O) ^ 3 *
              (algebraMap O K π) ^ (2 * n - 3 * m - 1)) := by
          rw [mul_pow, ← zpow_natCast ((algebraMap O K π) ^ (-(m : ℤ))) 3, ← zpow_mul]
          linear_combination algebraMap O K (u : O) ^ 3 *
            zpow_cancel_nat hπK (2 * n) (2 * n - 3 * m - 1) (-(m : ℤ) * 3) (by omega)
        have h5 : (algebraMap O K π) ^ (2 * n) *
            (algebraMap O K W_int.a₂ * (algebraMap O K (u : O) * (algebraMap O K π) ^ (-(m : ℤ))) ^ 2) =
            algebraMap O K π * (algebraMap O K W_int.a₂ * algebraMap O K (u : O) ^ 2 *
              (algebraMap O K π) ^ (2 * n - 2 * m - 1)) := by
          rw [mul_pow, ← zpow_natCast ((algebraMap O K π) ^ (-(m : ℤ))) 2, ← zpow_mul]
          linear_combination algebraMap O K W_int.a₂ * algebraMap O K (u : O) ^ 2 *
            zpow_cancel_nat hπK (2 * n) (2 * n - 2 * m - 1) (-(m : ℤ) * 2) (by omega)
        have h6 : (algebraMap O K π) ^ (2 * n) *
            (algebraMap O K W_int.a₄ * (algebraMap O K (u : O) * (algebraMap O K π) ^ (-(m : ℤ)))) =
            algebraMap O K π * (algebraMap O K W_int.a₄ * algebraMap O K (u : O) *
              (algebraMap O K π) ^ (2 * n - m - 1)) := by
          linear_combination algebraMap O K W_int.a₄ * algebraMap O K (u : O) *
            zpow_cancel_nat hπK (2 * n) (2 * n - m - 1) (-(m : ℤ)) (by omega)
        have h7 : (algebraMap O K π) ^ (2 * n) * algebraMap O K W_int.a₆ =
            algebraMap O K π * (algebraMap O K W_int.a₆ * (algebraMap O K π) ^ (2 * n - 1)) := by
          have hk : 2 * n = (2 * n - 1) + 1 := by omega
          conv_lhs => rw [hk, pow_succ]
          ring
        linear_combination hmul - h1 - h2 - h3 + h4 + h5 + h6 + h7
      let o' : O :=
        -W_int.a₁ * (u : O) * (w : O) * π ^ (n - m - 1)
        - W_int.a₃ * (w : O) * π ^ (n - 1)
        + (u : O) ^ 3 * π ^ (2 * n - 3 * m - 1)
        + W_int.a₂ * (u : O) ^ 2 * π ^ (2 * n - 2 * m - 1)
        + W_int.a₄ * (u : O) * π ^ (2 * n - m - 1)
        + W_int.a₆ * π ^ (2 * n - 1)
      have h' : algebraMap O K ((w ^ 2 : Oˣ) : O) = algebraMap O K π * algebraMap O K o' := by
        simpa [o', map_add, map_sub, map_mul, map_neg, map_pow] using hw2
      exact dvr_unit_ne_pi_mul hπ (w ^ 2) o' h'
    · have hu3 : algebraMap O K ((u : O) ^ 3) =
          algebraMap O K π * (
            algebraMap O K (w : O) ^ 2 * (algebraMap O K π) ^ (3 * m - 2 * n - 1)
            + algebraMap O K W_int.a₁ * algebraMap O K (u : O) * algebraMap O K (w : O) *
              (algebraMap O K π) ^ (2 * m - n - 1)
            + algebraMap O K W_int.a₃ * algebraMap O K (w : O) * (algebraMap O K π) ^ (3 * m - n - 1)
            - algebraMap O K W_int.a₂ * algebraMap O K (u : O) ^ 2 * (algebraMap O K π) ^ (m - 1)
            - algebraMap O K W_int.a₄ * algebraMap O K (u : O) * (algebraMap O K π) ^ (2 * m - 1)
            - algebraMap O K W_int.a₆ * (algebraMap O K π) ^ (3 * m - 1)) := by
        have hmul := congr_arg ((algebraMap O K π) ^ (3 * m) * ·) hEq
        rw [hx_eq, hy_eq] at hmul
        have h1 : (algebraMap O K π) ^ (3 * m) *
            ((algebraMap O K (w : O) * (algebraMap O K π) ^ (-(n : ℤ))) ^ 2) =
            algebraMap O K π * (algebraMap O K (w : O) ^ 2 *
              (algebraMap O K π) ^ (3 * m - 2 * n - 1)) := by
          rw [mul_pow, ← zpow_natCast ((algebraMap O K π) ^ (-(n : ℤ))) 2, ← zpow_mul]
          linear_combination algebraMap O K (w : O) ^ 2 *
            zpow_cancel_nat hπK (3 * m) (3 * m - 2 * n - 1) (-(n : ℤ) * 2) (by omega)
        have h2 : (algebraMap O K π) ^ (3 * m) *
            (algebraMap O K W_int.a₁ * (algebraMap O K (u : O) * (algebraMap O K π) ^ (-(m : ℤ))) *
              (algebraMap O K (w : O) * (algebraMap O K π) ^ (-(n : ℤ)))) =
            algebraMap O K π * (algebraMap O K W_int.a₁ * algebraMap O K (u : O) *
              algebraMap O K (w : O) * (algebraMap O K π) ^ (2 * m - n - 1)) := by
          have hz := zpow_cancel_nat hπK (3 * m) (2 * m - n - 1) (-(m : ℤ) + -(n : ℤ)) (by omega)
          rw [zpow_add₀ hπK] at hz
          linear_combination algebraMap O K W_int.a₁ * algebraMap O K (u : O) * algebraMap O K (w : O) * hz
        have h3 : (algebraMap O K π) ^ (3 * m) *
            (algebraMap O K W_int.a₃ * (algebraMap O K (w : O) * (algebraMap O K π) ^ (-(n : ℤ)))) =
            algebraMap O K π * (algebraMap O K W_int.a₃ * algebraMap O K (w : O) *
              (algebraMap O K π) ^ (3 * m - n - 1)) := by
          linear_combination algebraMap O K W_int.a₃ * algebraMap O K (w : O) *
            zpow_cancel_nat hπK (3 * m) (3 * m - n - 1) (-(n : ℤ)) (by omega)
        have h4 : (algebraMap O K π) ^ (3 * m) *
            ((algebraMap O K (u : O) * (algebraMap O K π) ^ (-(m : ℤ))) ^ 3) =
            algebraMap O K ((u : O) ^ 3) := by
          rw [mul_pow, ← zpow_natCast ((algebraMap O K π) ^ (-(m : ℤ))) 3, ← zpow_mul, map_pow]
          linear_combination algebraMap O K (u : O) ^ 3 * zpow_cancel_zero hπK (3 * m) (-(m : ℤ) * 3) (by omega)
        have h5 : (algebraMap O K π) ^ (3 * m) *
            (algebraMap O K W_int.a₂ * (algebraMap O K (u : O) * (algebraMap O K π) ^ (-(m : ℤ))) ^ 2) =
            algebraMap O K π * (algebraMap O K W_int.a₂ * algebraMap O K (u : O) ^ 2 *
              (algebraMap O K π) ^ (m - 1)) := by
          rw [mul_pow, ← zpow_natCast ((algebraMap O K π) ^ (-(m : ℤ))) 2, ← zpow_mul]
          linear_combination algebraMap O K W_int.a₂ * algebraMap O K (u : O) ^ 2 *
            zpow_cancel_nat hπK (3 * m) (m - 1) (-(m : ℤ) * 2) (by omega)
        have h6 : (algebraMap O K π) ^ (3 * m) *
            (algebraMap O K W_int.a₄ * (algebraMap O K (u : O) * (algebraMap O K π) ^ (-(m : ℤ)))) =
            algebraMap O K π * (algebraMap O K W_int.a₄ * algebraMap O K (u : O) *
              (algebraMap O K π) ^ (2 * m - 1)) := by
          linear_combination algebraMap O K W_int.a₄ * algebraMap O K (u : O) *
            zpow_cancel_nat hπK (3 * m) (2 * m - 1) (-(m : ℤ)) (by omega)
        have h7 : (algebraMap O K π) ^ (3 * m) * algebraMap O K W_int.a₆ =
            algebraMap O K π * (algebraMap O K W_int.a₆ * (algebraMap O K π) ^ (3 * m - 1)) := by
          have hk : 3 * m = (3 * m - 1) + 1 := by omega
          conv_lhs => rw [hk, pow_succ]
          ring
        linear_combination -hmul + h1 + h2 + h3 - h4 - h5 - h6 - h7
      let o' : O :=
        (w : O) ^ 2 * π ^ (3 * m - 2 * n - 1)
        + W_int.a₁ * (u : O) * (w : O) * π ^ (2 * m - n - 1)
        + W_int.a₃ * (w : O) * π ^ (3 * m - n - 1)
        - W_int.a₂ * (u : O) ^ 2 * π ^ (m - 1)
        - W_int.a₄ * (u : O) * π ^ (2 * m - 1)
        - W_int.a₆ * π ^ (3 * m - 1)
      have h' : algebraMap O K ((u ^ 3 : Oˣ) : O) = algebraMap O K π * algebraMap O K o' := by
        simpa [o', map_add, map_sub, map_mul, map_neg, map_pow] using hu3
      exact dvr_unit_ne_pi_mul hπ (u ^ 3) o' h'
  have hr_pos : 0 < n - m := by omega
  refine ⟨(algebraMap O K π) ^ n, pow_ne_zero n hπK, ?_, ?_, ?_⟩
  · refine ⟨π ^ n, dvr_mem_maximal_of_pi_dvd hπ (dvd_pow_self π (by omega)), map_pow _ _ _⟩
  · refine ⟨(u : O) * π ^ (n - m),
      dvr_mem_maximal_of_pi_dvd hπ (dvd_mul_of_dvd_right (dvd_pow_self π (by omega)) _), ?_⟩
    rw [map_mul, map_pow, hx_eq, mul_left_comm, ← zpow_natCast (algebraMap O K π) n,
        ← zpow_add₀ hπK, show (n : ℤ) + -(m : ℤ) = ((n - m : ℕ) : ℤ) by omega, zpow_natCast]
  · refine ⟨(w : O), w.isUnit, ?_⟩
    rw [hy_eq, mul_left_comm, ← zpow_natCast (algebraMap O K π) n,
        ← zpow_add₀ hπK, show (n : ℤ) + -(n : ℤ) = 0 by omega, zpow_zero, mul_one]

lemma slope_mem_O_of_addX_mem_O {O K : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    (W_int : WeierstrassCurve O) {x₁ x₂ ℓ : K}
    (hx₁ : ∃ o : O, algebraMap O K o = x₁)
    (hx₂ : ∃ o : O, algebraMap O K o = x₂)
    (hadd : ∃ o : O, algebraMap O K o = (W_int.baseChange K).toAffine.addX x₁ x₂ ℓ) :
    ∃ o : O, algebraMap O K o = ℓ := by
  by_contra hnot
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hπK : algebraMap O K π ≠ 0 := algebraMap_pi_ne_zero hπ
  obtain ⟨u, k, hk, hℓ⟩ := (dvr_not_mem_O_iff hπ).mp hnot
  obtain ⟨ox₁, rfl⟩ := hx₁
  obtain ⟨ox₂, rfl⟩ := hx₂
  obtain ⟨or, hor⟩ := hadd
  unfold WeierstrassCurve.Affine.addX at hor
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂] at hor
  have hmul := congr_arg ((algebraMap O K π) ^ (2 * k) * ·) hor
  rw [hℓ] at hmul
  have h1 : (algebraMap O K π) ^ (2 * k) *
      ((algebraMap O K (u : O) * (algebraMap O K π) ^ (-(k : ℤ))) ^ 2) =
      algebraMap O K ((u : O) ^ 2) := by
    rw [mul_pow, ← zpow_natCast ((algebraMap O K π) ^ (-(k : ℤ))) 2, ← zpow_mul, map_pow]
    linear_combination algebraMap O K (u : O) ^ 2 * zpow_cancel_zero hπK (2 * k) (-(k : ℤ) * 2) (by omega)
  have h2 : (algebraMap O K π) ^ (2 * k) *
      (algebraMap O K W_int.a₁ * (algebraMap O K (u : O) * (algebraMap O K π) ^ (-(k : ℤ)))) =
      algebraMap O K π * (algebraMap O K W_int.a₁ * algebraMap O K (u : O) *
        (algebraMap O K π) ^ (k - 1)) := by
    linear_combination algebraMap O K W_int.a₁ * algebraMap O K (u : O) *
      zpow_cancel_nat hπK (2 * k) (k - 1) (-(k : ℤ)) (by omega)
  have h3 : (algebraMap O K π) ^ (2 * k) *
      (algebraMap O K or + algebraMap O K W_int.a₂ + algebraMap O K ox₁ + algebraMap O K ox₂) =
      algebraMap O K π * ((algebraMap O K or + algebraMap O K W_int.a₂ +
        algebraMap O K ox₁ + algebraMap O K ox₂) * (algebraMap O K π) ^ (2 * k - 1)) := by
    have hpow : 2 * k = (2 * k - 1) + 1 := by omega
    conv_lhs => rw [hpow, pow_succ]
    ring
  let o' : O :=
    (or + W_int.a₂ + ox₁ + ox₂) * π ^ (2 * k - 1) -
      W_int.a₁ * (u : O) * π ^ (k - 1)
  have hu2 : algebraMap O K ((u ^ 2 : Oˣ) : O) = algebraMap O K π * algebraMap O K o' := by
    simp only [o', Units.val_pow_eq_pow_val, map_sub, map_add, map_mul, map_pow]
    rw [map_pow] at h1
    linear_combination -hmul - h1 - h2 + h3
  exact dvr_unit_ne_pi_mul hπ (u ^ 2) o' hu2

lemma redPt_injective_on_integral_subgroup {O K : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    (W_int : WeierstrassCurve O)
    [(W_int.baseChange K).IsElliptic]
    [(W_int.baseChange (IsLocalRing.ResidueField O)).IsElliptic]
    (H : AddSubgroup (W_int.baseChange K).toAffine.Point)
    (hH : ∀ x y h, WeierstrassCurve.Affine.Point.some x y h ∈ H →
      OMA.S_mo_461736_c2.IsIntegralCoords O x y)
    {P Q : (W_int.baseChange K).toAffine.Point} (hP : P ∈ H) (hQ : Q ∈ H)
    (heq : OMA.S_mo_461736_c2.redPt O K W_int P = OMA.S_mo_461736_c2.redPt O K W_int Q) :
    P = Q := by
  by_contra hne
  have hR_mem : P + (-Q) ∈ H := H.add_mem hP (H.neg_mem hQ)
  have hR_ne : P + (-Q) ≠ 0 := fun h0 =>
    hne (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0))
  cases hPc : P with
  | zero =>
    cases hQc : Q with
    | zero => exact hne (hPc.trans hQc.symm)
    | some xQ yQ hQn =>
      obtain ⟨oxQ, oyQ, hoxQ, hoyQ⟩ := hH xQ yQ hQn (hQc ▸ hQ)
      have hEqO : W_int.toAffine.Equation oxQ oyQ := by
        have hEqK : (W_int.baseChange K).toAffine.Equation (algebraMap O K oxQ) (algebraMap O K oyQ) := by
          rw [hoxQ, hoyQ]; exact hQn.1
        rw [WeierstrassCurve.Affine.equation_iff] at hEqK ⊢
        apply IsFractionRing.injective O K
        simpa [WeierstrassCurve.baseChange, map_add, map_sub, map_mul, map_pow] using hEqK
      have hkQ : (W_int.baseChange (IsLocalRing.ResidueField O)).toAffine.Nonsingular
          (IsLocalRing.residue O oxQ) (IsLocalRing.residue O oyQ) :=
        (WeierstrassCurve.Affine.equation_iff_nonsingular).mp
          (by simpa [WeierstrassCurve.baseChange] using hEqO.map (IsLocalRing.residue O))
      rw [hPc, hQc, redPt_some_eq W_int hQn hoxQ hoyQ hkQ] at heq
      exact WeierstrassCurve.Affine.Point.some_ne_zero hkQ heq.symm
  | some xP yP hPn =>
    cases hQc : Q with
    | zero =>
      obtain ⟨oxP, oyP, hoxP, hoyP⟩ := hH xP yP hPn (hPc ▸ hP)
      have hEqO : W_int.toAffine.Equation oxP oyP := by
        have hEqK : (W_int.baseChange K).toAffine.Equation (algebraMap O K oxP) (algebraMap O K oyP) := by
          rw [hoxP, hoyP]; exact hPn.1
        rw [WeierstrassCurve.Affine.equation_iff] at hEqK ⊢
        apply IsFractionRing.injective O K
        simpa [WeierstrassCurve.baseChange, map_add, map_sub, map_mul, map_pow] using hEqK
      have hkP : (W_int.baseChange (IsLocalRing.ResidueField O)).toAffine.Nonsingular
          (IsLocalRing.residue O oxP) (IsLocalRing.residue O oyP) :=
        (WeierstrassCurve.Affine.equation_iff_nonsingular).mp
          (by simpa [WeierstrassCurve.baseChange] using hEqO.map (IsLocalRing.residue O))
      rw [hPc, hQc, redPt_some_eq W_int hPn hoxP hoyP hkP] at heq
      exact WeierstrassCurve.Affine.Point.some_ne_zero hkP heq
    | some xQ yQ hQn =>
      obtain ⟨oxP, oyP, hoxP, hoyP⟩ := hH xP yP hPn (hPc ▸ hP)
      obtain ⟨oxQ, oyQ, hoxQ, hoyQ⟩ := hH xQ yQ hQn (hQc ▸ hQ)
      have hEqOP : W_int.toAffine.Equation oxP oyP := by
        have hEqK : (W_int.baseChange K).toAffine.Equation (algebraMap O K oxP) (algebraMap O K oyP) := by
          rw [hoxP, hoyP]; exact hPn.1
        rw [WeierstrassCurve.Affine.equation_iff] at hEqK ⊢
        apply IsFractionRing.injective O K
        simpa [WeierstrassCurve.baseChange, map_add, map_sub, map_mul, map_pow] using hEqK
      have hEqOQ : W_int.toAffine.Equation oxQ oyQ := by
        have hEqK : (W_int.baseChange K).toAffine.Equation (algebraMap O K oxQ) (algebraMap O K oyQ) := by
          rw [hoxQ, hoyQ]; exact hQn.1
        rw [WeierstrassCurve.Affine.equation_iff] at hEqK ⊢
        apply IsFractionRing.injective O K
        simpa [WeierstrassCurve.baseChange, map_add, map_sub, map_mul, map_pow] using hEqK
      have hkP : (W_int.baseChange (IsLocalRing.ResidueField O)).toAffine.Nonsingular
          (IsLocalRing.residue O oxP) (IsLocalRing.residue O oyP) :=
        (WeierstrassCurve.Affine.equation_iff_nonsingular).mp
          (by simpa [WeierstrassCurve.baseChange] using hEqOP.map (IsLocalRing.residue O))
      have hkQ : (W_int.baseChange (IsLocalRing.ResidueField O)).toAffine.Nonsingular
          (IsLocalRing.residue O oxQ) (IsLocalRing.residue O oyQ) :=
        (WeierstrassCurve.Affine.equation_iff_nonsingular).mp
          (by simpa [WeierstrassCurve.baseChange] using hEqOQ.map (IsLocalRing.residue O))
      rw [hPc, hQc, redPt_some_eq W_int hPn hoxP hoyP hkP,
          redPt_some_eq W_int hQn hoxQ hoyQ hkQ] at heq
      have hres_x : IsLocalRing.residue O oxP = IsLocalRing.residue O oxQ := by
        simpa using congr_arg (fun p => match p with | .some x _ _ => x | .zero => 0) heq
      have hres_y : IsLocalRing.residue O oyP = IsLocalRing.residue O oyQ := by
        simpa using congr_arg (fun p => match p with | .some _ y _ => y | .zero => 0) heq
      rw [hPc, hQc, WeierstrassCurve.Affine.Point.neg_some] at hR_mem hR_ne
      set y₂ : K := (W_int.baseChange K).toAffine.negY xQ yQ
      set oy₂ : O := W_int.toAffine.negY oxQ oyQ
      have hoy₂ : algebraMap O K oy₂ = y₂ := by
        dsimp only [y₂, oy₂]
        rw [← hoxQ, ← hoyQ]
        simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, map_sub, map_neg, map_mul]
      have hne_neg : ¬ (xP = xQ ∧ yP = (W_int.baseChange K).toAffine.negY xQ y₂) := by
        rintro ⟨hx, hy⟩
        apply hR_ne
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy]
      set ℓ : K := (W_int.baseChange K).toAffine.slope xP xQ yP y₂
      have hR_eq : (WeierstrassCurve.Affine.Point.some xP yP hPn :
          (W_int.baseChange K).toAffine.Point) +
          .some xQ y₂ ((WeierstrassCurve.Affine.nonsingular_neg _ _).mpr hQn) =
          .some ((W_int.baseChange K).toAffine.addX xP xQ ℓ)
                ((W_int.baseChange K).toAffine.addY xP xQ yP ℓ)
                (WeierstrassCurve.Affine.nonsingular_add hPn
                  ((WeierstrassCurve.Affine.nonsingular_neg _ _).mpr hQn) hne_neg) := by
        by_cases hx : xP = xQ
        · subst hx; exact WeierstrassCurve.Affine.Point.add_of_Y_ne (fun h => hne_neg ⟨rfl, h⟩)
        · exact WeierstrassCurve.Affine.Point.add_of_X_ne hx
      rw [hR_eq] at hR_mem
      obtain ⟨oxR, _, hoxR, _⟩ := hH _ _ _ hR_mem
      obtain ⟨oℓ, hoℓ⟩ := slope_mem_O_of_addX_mem_O W_int ⟨oxP, hoxP⟩ ⟨oxQ, hoxQ⟩ ⟨oxR, hoxR⟩
      have hdy_zero : 2 * IsLocalRing.residue O oyP +
          IsLocalRing.residue O W_int.a₁ * IsLocalRing.residue O oxP +
          IsLocalRing.residue O W_int.a₃ = 0 := by
        by_cases hx : xP = xQ
        · have hox_eq : oxP = oxQ := IsFractionRing.injective O K (hoxP.trans (hx.trans hoxQ.symm))
          have hy_eq_neg : yP = y₂ := by
            have hy_ne : yP ≠ yQ := fun hy => hne (by rw [hPc, hQc]; congr 1)
            have hE1 := hPn.1; have hE2 := hQn.1
            rw [WeierstrassCurve.Affine.equation_iff] at hE1 hE2
            rw [← hx] at hE2
            have hfac : (yP - yQ) * (yP + yQ + (W_int.baseChange K).a₁ * xP +
                (W_int.baseChange K).a₃) = 0 := by linear_combination hE1 - hE2
            have hsum := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hy_ne)
            dsimp only [y₂, WeierstrassCurve.Affine.negY]
            rw [← hx]; linear_combination hsum
          have hoy_eq : oyP = oy₂ := IsFractionRing.injective O K (hoyP.trans (hy_eq_neg.trans hoy₂.symm))
          have hres := congr_arg (IsLocalRing.residue O) hoy_eq
          dsimp only [oy₂, WeierstrassCurve.Affine.negY] at hres
          rw [map_sub, map_sub, map_neg, map_mul, ← hox_eq] at hres
          linear_combination hres + hres_y
        · have hslope_eq := WeierstrassCurve.Affine.slope_of_X_ne (W := (W_int.baseChange K).toAffine)
            (y₁ := yP) (y₂ := y₂) hx
          have hmulK : ℓ * (xP - xQ) = yP - y₂ := by
            have := congr_arg (· * (xP - xQ)) hslope_eq
            dsimp only [ℓ]
            rw [this, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
          have hmulO : oℓ * (oxP - oxQ) = oyP - oy₂ := by
            apply IsFractionRing.injective O K
            simpa [map_mul, map_sub, hoℓ, hoxP, hoxQ, hoyP, hoy₂] using hmulK
          have hres := congr_arg (IsLocalRing.residue O) hmulO
          dsimp only [oy₂, WeierstrassCurve.Affine.negY] at hres
          rw [map_mul, map_sub, map_sub, map_sub, map_sub, map_neg, map_mul] at hres
          linear_combination -hres + (IsLocalRing.residue O oℓ) * hres_x + hres_y + (IsLocalRing.residue O W_int.a₁) * hres_x
      have hdx_zero : 3 * IsLocalRing.residue O oxP ^ 2 +
          2 * IsLocalRing.residue O W_int.a₂ * IsLocalRing.residue O oxP +
          IsLocalRing.residue O W_int.a₄ -
          IsLocalRing.residue O W_int.a₁ * IsLocalRing.residue O oyP = 0 := by
        by_cases hx : xP = xQ
        · have hy : yP ≠ (W_int.baseChange K).toAffine.negY xQ y₂ := fun h => hne_neg ⟨hx, h⟩
          have hslope_eq := WeierstrassCurve.Affine.slope_of_Y_ne (W := (W_int.baseChange K).toAffine)
            hx hy
          have hden_ne : yP - (W_int.baseChange K).toAffine.negY xQ y₂ ≠ 0 := sub_ne_zero.mpr hy
          have hny_y : y₂ = yP := by
            have hy_ne : yP ≠ yQ := fun hy => hne (by rw [hPc, hQc]; congr 1)
            have hE1 := hPn.1; have hE2 := hQn.1
            rw [WeierstrassCurve.Affine.equation_iff] at hE1 hE2
            rw [← hx] at hE2
            have hfac : (yP - yQ) * (yP + yQ + (W_int.baseChange K).a₁ * xP +
                (W_int.baseChange K).a₃) = 0 := by linear_combination hE1 - hE2
            have hsum := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hy_ne)
            dsimp only [y₂, WeierstrassCurve.Affine.negY]
            rw [← hx]; linear_combination -hsum
          have hmulK : ℓ * (yP - (W_int.baseChange K).toAffine.negY xQ y₂) =
              3 * xP ^ 2 + 2 * (W_int.baseChange K).a₂ * xP + (W_int.baseChange K).a₄ -
                (W_int.baseChange K).a₁ * yP := by
            have hden' : yP - (W_int.baseChange K).toAffine.negY xP yP ≠ 0 := by
              rwa [← hx, hny_y] at hden_ne
            have hs : (W_int.baseChange K).toAffine.slope xP xP yP yP =
                (3 * xP ^ 2 + 2 * (W_int.baseChange K).a₂ * xP + (W_int.baseChange K).a₄ -
                  (W_int.baseChange K).a₁ * yP) /
                (yP - (W_int.baseChange K).toAffine.negY xP yP) :=
              WeierstrassCurve.Affine.slope_of_Y_ne (W := (W_int.baseChange K).toAffine) rfl (by rwa [← hx, hny_y] at hy)
            dsimp only [ℓ]
            rw [← hx, hny_y, hs, div_mul_cancel₀ _ hden']
          have hmulO : oℓ * (2 * oyP + W_int.a₁ * oxP + W_int.a₃) =
              3 * oxP ^ 2 + 2 * W_int.a₂ * oxP + W_int.a₄ - W_int.a₁ * oyP := by
            have hny_eq : (W_int.baseChange K).toAffine.negY xQ y₂ = -yP -
                (W_int.baseChange K).a₁ * xP - (W_int.baseChange K).a₃ := by
              rw [← hx, hny_y]; rfl
            apply IsFractionRing.injective O K
            rw [hny_eq] at hmulK
            simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄,
              map_add, map_sub, map_mul, map_pow, map_ofNat, hoℓ, hoxP, hoyP] at hmulK ⊢
            linear_combination hmulK
          have hres := congr_arg (IsLocalRing.residue O) hmulO
          simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hres
          rw [hdy_zero, mul_zero] at hres
          exact hres.symm
        · have hslope_eq := WeierstrassCurve.Affine.slope_of_X_ne (W := (W_int.baseChange K).toAffine)
            (y₁ := yP) (y₂ := y₂) hx
          have hmulK : ℓ * (xP - xQ) = yP - y₂ := by
            have := congr_arg (· * (xP - xQ)) hslope_eq
            dsimp only [ℓ]
            rw [this, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
          have hmulO : oℓ * (oxP - oxQ) = oyP - oy₂ := by
            apply IsFractionRing.injective O K
            simpa [map_mul, map_sub, hoℓ, hoxP, hoxQ, hoyP, hoy₂] using hmulK
          have hEq2 : W_int.toAffine.Equation oxQ oy₂ :=
            (WeierstrassCurve.Affine.equation_neg _ _).mpr hEqOQ
          have hEP := hEqOP; have hE2 := hEq2
          rw [WeierstrassCurve.Affine.equation_iff] at hEP hE2
          have hid : (oyP - oy₂) * (oyP + oy₂ + W_int.a₁ * oxP + W_int.a₃) =
              (oxP - oxQ) * (oxP ^ 2 + oxP * oxQ + oxQ ^ 2 + W_int.a₂ * (oxP + oxQ) +
                W_int.a₄ - W_int.a₁ * oy₂) := by
            linear_combination hEP - hE2
          rw [← hmulO, mul_assoc] at hid
          have hox_ne : oxP - oxQ ≠ 0 := by
            intro h0
            apply hx
            rw [← hoxP, ← hoxQ, sub_eq_zero.mp h0]
          have hcancel : oℓ * (oyP + oy₂ + W_int.a₁ * oxP + W_int.a₃) =
              oxP ^ 2 + oxP * oxQ + oxQ ^ 2 + W_int.a₂ * (oxP + oxQ) +
                W_int.a₄ - W_int.a₁ * oy₂ :=
            mul_left_cancel₀ hox_ne (by linear_combination hid)
          have hres := congr_arg (IsLocalRing.residue O) hcancel
          dsimp only [oy₂, WeierstrassCurve.Affine.negY] at hres
          simp only [map_add, map_sub, map_mul, map_neg, map_pow] at hres
          rw [← hres_x, ← hres_y] at hres
          have hlhs : IsLocalRing.residue O oℓ *
              (IsLocalRing.residue O oyP +
                (-IsLocalRing.residue O oyP - IsLocalRing.residue O W_int.a₁ * IsLocalRing.residue O oxP -
                  IsLocalRing.residue O W_int.a₃) +
                IsLocalRing.residue O W_int.a₁ * IsLocalRing.residue O oxP +
                IsLocalRing.residue O W_int.a₃) = 0 := by ring
          rw [hlhs] at hres
          linear_combination -hres - IsLocalRing.residue O W_int.a₁ * hdy_zero
      rw [WeierstrassCurve.Affine.nonsingular_iff] at hkP
      rcases hkP.2 with h1 | h2
      · apply h1
        simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₄]
        change IsLocalRing.residue O W_int.a₁ * IsLocalRing.residue O oyP =
          3 * IsLocalRing.residue O oxP ^ 2 + 2 * IsLocalRing.residue O W_int.a₂ * IsLocalRing.residue O oxP +
            IsLocalRing.residue O W_int.a₄
        linear_combination -hdx_zero
      · apply h2
        simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃,
          show algebraMap O (IsLocalRing.ResidueField O) = IsLocalRing.residue O from rfl]
        linear_combination hdy_zero

/-! ## Section 3: Exact `m = 2` and `m = 3` theorems -/

lemma isUnit_two_of_a1_a3_zero {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (W_int : WeierstrassCurve O)
    [(W_int.baseChange (IsLocalRing.ResidueField O)).IsElliptic]
    (h1 : W_int.a₁ = 0) (h3 : W_int.a₃ = 0) : IsUnit (2 : O) := by
  have hd : IsUnit (W_int.baseChange (IsLocalRing.ResidueField O)).Δ :=
    WeierstrassCurve.IsElliptic.isUnit
  have h2_ne : (2 : IsLocalRing.ResidueField O) ≠ 0 := by
    intro h2
    have hΔ : (W_int.baseChange (IsLocalRing.ResidueField O)).Δ = 0 := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.baseChange,
        map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, h1, h3, map_zero]
      have h64 : (64 : IsLocalRing.ResidueField O) = 0 := by linear_combination 32 * h2
      have h432 : (432 : IsLocalRing.ResidueField O) = 0 := by linear_combination 216 * h2
      have h16 : (16 : IsLocalRing.ResidueField O) = 0 := by linear_combination 8 * h2
      have h288 : (288 : IsLocalRing.ResidueField O) = 0 := by linear_combination 144 * h2
      ring_nf; rw [h16, h64, h432, h288]; ring
    exact hd.ne_zero hΔ
  have hres : IsLocalRing.residue O (2 : O) ≠ 0 := by simpa [map_ofNat] using h2_ne
  by_contra hnu
  exact hres ((IsLocalRing.residue_eq_zero_iff (2 : O)).mpr
    ((IsLocalRing.mem_maximalIdeal (2 : O)).mpr hnu))

lemma two_torsion_integral {O K : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    (W_int : WeierstrassCurve O)
    [(W_int.baseChange K).IsElliptic]
    [(W_int.baseChange (IsLocalRing.ResidueField O)).IsElliptic]
    (hcond : IsUnit (2 : O) ∨ (W_int.a₁ = 0 ∧ W_int.a₃ = 0))
    {x y : K} {h : (W_int.baseChange K).toAffine.Nonsingular x y}
    (h2 : 2 • (WeierstrassCurve.Affine.Point.some x y h :
      (W_int.baseChange K).toAffine.Point) = 0) :
    OMA.S_mo_461736_c2.IsIntegralCoords O x y := by
  have hu2 : IsUnit (2 : O) := hcond.elim id (fun hc => isUnit_two_of_a1_a3_zero W_int hc.1 hc.2)
  have hu4 : IsUnit (4 : O) := by
    rw [show (4 : O) = 2 * 2 by norm_num]; exact hu2.mul hu2
  obtain ⟨u4, hu4_eq⟩ := hu4
  have hneg : (WeierstrassCurve.Affine.Point.some x y h :
      (W_int.baseChange K).toAffine.Point) = -.some x y h :=
    eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using h2)
  rw [WeierstrassCurve.Affine.Point.neg_some] at hneg
  have hy_eq : 2 * y + (W_int.baseChange K).a₁ * x + (W_int.baseChange K).a₃ = 0 := by
    have hy : y = (W_int.baseChange K).toAffine.negY x y := by
      injection hneg with _ hy
    dsimp only [WeierstrassCurve.Affine.negY] at hy
    linear_combination hy
  have hEq := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at hEq
  have hΨ₂ : 4 * x ^ 3 + algebraMap O K W_int.b₂ * x ^ 2 +
      2 * algebraMap O K W_int.b₄ * x + algebraMap O K W_int.b₆ = 0 := by
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      map_add, map_mul, map_pow, map_ofNat] at hEq hy_eq ⊢
    linear_combination -4 * hEq + (2 * y + algebraMap O K W_int.a₁ * x + algebraMap O K W_int.a₃) * hy_eq
  let ui : O := ((u4⁻¹ : Oˣ) : O)
  let p : O[X] :=
    X ^ 3 + C (ui * W_int.b₂) * X ^ 2 + C (ui * (2 * W_int.b₄)) * X + C (ui * W_int.b₆)
  have hp : p.Monic := monic_deg3 _ _ _
  have he : p.eval₂ (algebraMap O K) x = 0 := by
    have h4ui : algebraMap O K ui * 4 = 1 := by
      have : ui * 4 = 1 := by rw [← hu4_eq]; exact congr_arg Units.val (inv_mul_cancel u4)
      simpa [map_mul, map_ofNat] using congr_arg (algebraMap O K) this
    dsimp only [p]
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_ofNat, map_mul, map_ofNat]
    linear_combination algebraMap O K ui * hΨ₂ - x ^ 3 * h4ui
  exact dvr_y_integral_of_x_integral W_int h.1 (dvr_mem_of_monic_eval_zero hp he)

lemma psi3_eval_zero_of_three_smul {K : Type*} [Field K]
    (W : WeierstrassCurve K) {x y : K} {h : W.toAffine.Nonsingular x y}
    (h3 : 3 • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = 0) :
    W.Ψ₃.eval x = 0 := by
  have h2eq : 2 • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = -.some x y h :=
    eq_neg_of_add_eq_zero_left (by simpa [succ_nsmul] using h3)
  have hne_neg : y ≠ W.toAffine.negY x y := by
    intro hy
    have hPneg : (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = -.some x y h := by
      rw [WeierstrassCurve.Affine.Point.neg_some]; congr 1
    have h2z : 2 • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = 0 := by
      rw [two_nsmul]; exact add_eq_zero_iff_eq_neg.mpr hPneg
    rw [h2z] at h2eq
    exact WeierstrassCurve.Affine.Point.some_ne_zero h (neg_eq_zero.mp h2eq.symm)
  have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne (h₁ := h) (h₂ := h) hne_neg
  rw [← two_nsmul, h2eq, WeierstrassCurve.Affine.Point.neg_some] at hadd
  set ℓ : K := W.toAffine.slope x x y y
  have hx_eq : W.toAffine.addX x x ℓ = x := by
    injection hadd with hx_eq _; exact hx_eq.symm
  have hD_ne : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    intro h0; apply hne_neg
    dsimp only [WeierstrassCurve.Affine.negY]; linear_combination h0
  have hℓ_eq : ℓ = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (2 * y + W.a₁ * x + W.a₃) := by
    dsimp only [ℓ]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne_neg]
    congr 1; dsimp only [WeierstrassCurve.Affine.negY]; ring
  rw [WeierstrassCurve.Affine.addX, hℓ_eq] at hx_eq
  have hmul : (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ^ 2 +
      W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) * (2 * y + W.a₁ * x + W.a₃) -
      (W.a₂ + 3 * x) * (2 * y + W.a₁ * x + W.a₃) ^ 2 = 0 := by
    set N : K := 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y
    set D : K := 2 * y + W.a₁ * x + W.a₃
    have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD_ne
    rw [div_pow] at hx_eq
    have := congr_arg (· * D ^ 2) hx_eq
    simp only [add_mul, sub_mul] at this
    rw [div_mul_cancel₀ _ hD2, show W.a₁ * (N / D) * D ^ 2 = W.a₁ * N * D by field_simp [hD_ne]] at this
    linear_combination this
  have hEq := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at hEq
  rw [WeierstrassCurve.Ψ₃]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination -hmul - (W.a₁ ^ 2 + 4 * W.a₂ + 12 * x) * hEq

lemma three_torsion_integral {O K : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    (W_int : WeierstrassCurve O) (hu3 : IsUnit (3 : O))
    {x y : K} {h : (W_int.baseChange K).toAffine.Nonsingular x y}
    (h3 : 3 • (WeierstrassCurve.Affine.Point.some x y h :
      (W_int.baseChange K).toAffine.Point) = 0) :
    (W_int.baseChange K).Ψ₃.eval x = 0 ∧ OMA.S_mo_461736_c2.IsIntegralCoords O x y := by
  have hpsi := psi3_eval_zero_of_three_smul (W_int.baseChange K) h3
  refine ⟨hpsi, ?_⟩
  obtain ⟨u3, hu3_eq⟩ := hu3
  let ui : O := ((u3⁻¹ : Oˣ) : O)
  let p : O[X] :=
    X ^ 4 + C (ui * W_int.b₂) * X ^ 3 + C (ui * (3 * W_int.b₄)) * X ^ 2 +
      C (ui * (3 * W_int.b₆)) * X + C (ui * W_int.b₈)
  have hp : p.Monic := monic_deg4 _ _ _ _
  have he : p.eval₂ (algebraMap O K) x = 0 := by
    have h3ui : algebraMap O K ui * 3 = 1 := by
      have : ui * 3 = 1 := by rw [← hu3_eq]; exact congr_arg Units.val (inv_mul_cancel u3)
      simpa [map_mul, map_ofNat] using congr_arg (algebraMap O K) this
    have hpsi' : 3 * x ^ 4 + algebraMap O K W_int.b₂ * x ^ 3 +
        3 * algebraMap O K W_int.b₄ * x ^ 2 + 3 * algebraMap O K W_int.b₆ * x +
        algebraMap O K W_int.b₈ = 0 := by
      rw [WeierstrassCurve.Ψ₃] at hpsi
      simpa [WeierstrassCurve.baseChange, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, map_add, map_sub, map_mul, map_pow, map_ofNat]
        using hpsi
    dsimp only [p]
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_ofNat, map_mul, map_ofNat]
    linear_combination algebraMap O K ui * hpsi' - x ^ 4 * h3ui
  exact dvr_y_integral_of_x_integral W_int h.1 (dvr_mem_of_monic_eval_zero hp he)

def nsmul_subgroup (G : Type*) [AddCommGroup G] (m : ℕ) : AddSubgroup G where
  carrier := {P : G | m • P = 0}
  zero_mem' := smul_zero m
  add_mem' := fun ha hb => by change m • _ = 0; rw [smul_add, ha, hb, add_zero]
  neg_mem' := fun ha => by change m • _ = 0; rw [smul_neg, ha, neg_zero]

/-! ## Section 4: `ℚ` short-Weierstrass 3-torsion integrality -/

lemma rat_short_weierstrass_three_torsion_int (A B : ℤ)
    {x y : ℚ} {h : (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ).toAffine.Nonsingular x y}
    (h3 : 3 • (WeierstrassCurve.Affine.Point.some x y h :
      (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ).toAffine.Point) = 0) :
    ∃ nx ny : ℤ, (nx : ℚ) = x ∧ (ny : ℚ) = y := by
  have hpsi := psi3_eval_zero_of_three_smul (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ) (x := x) (y := y) (h := h) (by convert h3)
  rw [WeierstrassCurve.Ψ₃] at hpsi
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] at hpsi
  have hpsi' : 3 * x ^ 4 + 6 * (A : ℚ) * x ^ 2 + 12 * (B : ℚ) * x - (A : ℚ) ^ 2 = 0 := by
    linear_combination hpsi
  have hxd_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
  have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hZ : (3 : ℤ) * x.num ^ 4 + 6 * A * x.num ^ 2 * (x.den : ℤ) ^ 2 +
      12 * B * x.num * (x.den : ℤ) ^ 3 - A ^ 2 * (x.den : ℤ) ^ 4 = 0 := by
    rw [hx_eq] at hpsi'
    have := congr_arg (· * (x.den : ℚ) ^ 4) hpsi'
    field_simp [hxd_ne] at this
    have hZq : ((3 * x.num ^ 4 + 6 * A * x.num ^ 2 * (x.den : ℤ) ^ 2 +
        12 * B * x.num * (x.den : ℤ) ^ 3 - A ^ 2 * (x.den : ℤ) ^ 4 : ℤ) : ℚ) = 0 := by
      push_cast; linear_combination this
    exact_mod_cast hZq
  have hxd_one : x.den = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpdZ : (p : ℤ) ∣ (x.den : ℤ) := Int.natCast_dvd_natCast.mpr hpd
    have hp_dvd_3num : (p : ℤ) ∣ 3 * x.num ^ 4 := by
      have : (3 : ℤ) * x.num ^ 4 = (x.den : ℤ) *
          (-(6 * A * x.num ^ 2 * x.den) - 12 * B * x.num * (x.den : ℤ) ^ 2 +
            A ^ 2 * (x.den : ℤ) ^ 3) := by linear_combination hZ
      rw [this]; exact dvd_mul_of_dvd_left hpdZ _
    have hp_cop : ¬ (p : ℤ) ∣ x.num := by
      intro hpn
      have : p ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd (Int.natCast_dvd.mp hpn) hpd
      rw [x.reduced] at this; exact hp.not_dvd_one this
    have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp3 : p = 3 := by
      rcases hp_primeZ.dvd_or_dvd hp_dvd_3num with h3d | hnd
      · exact (Nat.prime_three.eq_one_or_self_of_dvd p (Int.natCast_dvd_natCast.mp h3d)).resolve_left hp.ne_one
      · exact (hp_cop (hp_primeZ.dvd_of_dvd_pow hnd)).elim
    subst hp3
    have h9 : (9 : ℤ) ∣ (3 : ℤ) * x.num ^ 4 := by
      have h9d : (9 : ℤ) ∣ (x.den : ℤ) ^ 2 := by
        obtain ⟨k, hk⟩ := hpdZ; exact ⟨k ^ 2, by rw [hk]; ring⟩
      have : (3 : ℤ) * x.num ^ 4 = (x.den : ℤ) ^ 2 *
          (-(6 * A * x.num ^ 2) - 12 * B * x.num * x.den + A ^ 2 * (x.den : ℤ) ^ 2) := by
        linear_combination hZ
      rw [this]; exact dvd_mul_of_dvd_left h9d _
    have h3n4 : (3 : ℤ) ∣ x.num ^ 4 := by obtain ⟨k, hk⟩ := h9; exact ⟨k, by linarith⟩
    exact hp_cop ((Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_of_dvd_pow h3n4)
  have hx_int : (x.num : ℚ) = x := by conv_rhs => rw [hx_eq, hxd_one, Nat.cast_one, div_one]
  have hEq := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at hEq
  rw [← hx_int] at hEq; simp only [zero_mul, add_zero] at hEq
  have hyd_ne : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.pos.ne'
  have hy_eq : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
  have hYZ : y.num ^ 2 = (x.num ^ 3 + A * x.num + B) * (y.den : ℤ) ^ 2 := by
    rw [hy_eq] at hEq
    have := congr_arg (· * (y.den : ℚ) ^ 2) hEq
    field_simp [hyd_ne] at this
    have hYZq : ((y.num ^ 2 : ℤ) : ℚ) =
        (((x.num ^ 3 + A * x.num + B) * (y.den : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast; linear_combination this
    exact_mod_cast hYZq
  have hyd_one : y.den = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpdZ : (p : ℤ) ∣ (y.den : ℤ) := Int.natCast_dvd_natCast.mpr hpd
    have hp_y2 : (p : ℤ) ∣ y.num ^ 2 := by
      rw [hYZ]; exact dvd_mul_of_dvd_right (dvd_pow hpdZ (by norm_num)) _
    have hp_y : p ∣ y.num.natAbs :=
      Int.natCast_dvd.mp ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hp_y2)
    have : p ∣ Nat.gcd y.num.natAbs y.den := Nat.dvd_gcd hp_y hpd
    rw [y.reduced] at this; exact hp.not_dvd_one this
  exact ⟨x.num, y.num, hx_int, by conv_rhs => rw [hy_eq, hyd_one, Nat.cast_one, div_one]⟩

/-! ## Section 5: Localization as a subring of a field & counterexamples -/

lemma ringEquiv_isDVR {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] (e : A ≃+* B) : IsDiscreteValuationRing B := by
  letI hloc : IsLocalRing B := IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun b =>
    (IsLocalRing.isUnit_or_isUnit_one_sub_self (e.symm b)).imp
      (fun h => by simpa using h.map e.toRingHom)
      (fun h => by simpa [map_sub, map_one] using h.map e.toRingHom))
  have hprinB : IsPrincipalIdealRing B := ⟨fun I => by
    refine ⟨⟨e (Submodule.IsPrincipal.generator (I.comap e.toRingHom)), ?_⟩⟩
    ext b
    simp only [Submodule.mem_span_singleton, smul_eq_mul]
    constructor
    · intro hb
      have hmem : e.symm b ∈ I.comap e.toRingHom := by
        rw [Ideal.mem_comap]; simpa using hb
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        ((Submodule.IsPrincipal.span_singleton_generator (I.comap e.toRingHom)).symm ▸ hmem)
      refine ⟨e c, ?_⟩
      simpa [smul_eq_mul, map_mul] using congr_arg e hc
    · rintro ⟨c, rfl⟩
      have hmem : Submodule.IsPrincipal.generator (I.comap e.toRingHom) ∈
          I.comap e.toRingHom := Submodule.IsPrincipal.generator_mem _
      exact I.mul_mem_left c (Ideal.mem_comap.mp hmem)
  ⟩
  have hnotfield : IsLocalRing.maximalIdeal B ≠ ⊥ := by
    intro hmax
    apply IsDiscreteValuationRing.not_a_field A
    ext a
    simp only [Submodule.mem_bot]
    constructor
    · intro ha
      have hb : e a ∈ IsLocalRing.maximalIdeal B := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
        intro hu
        exact ha (by simpa using hu.map e.symm.toRingHom)
      rw [hmax, Submodule.mem_bot] at hb
      exact e.injective (by simpa using hb)
    · rintro rfl; exact Ideal.zero_mem _
  exact { principal := hprinB.principal, toIsLocalRing := hloc, not_a_field' := hnotfield }

lemma exists_dvr_subring_at_prime {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (v : Ideal R) [hv : v.IsPrime] (hv_ne : v ≠ ⊥) :
    ∃ (O : Subring K) (_ : IsDiscreteValuationRing O) (_ : IsFractionRing O K)
      (hmem : ∀ r : R, algebraMap R K r ∈ O),
      (∀ r : R, r ∈ v → ¬ IsUnit (⟨algebraMap R K r, hmem r⟩ : O)) := by
  letI : IsDiscreteValuationRing (Localization.AtPrime v) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hv_ne _
  let φ : Localization.AtPrime v →+* K :=
    IsLocalization.lift (M := v.primeCompl) (g := algebraMap R K) (fun y =>
      isUnit_iff_ne_zero.mpr (fun h0 =>
        y.2 (by
          have hy0 : (y : R) = 0 := IsFractionRing.injective R K (by simpa using h0)
          simpa [hy0] using v.zero_mem)))
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective v.primeCompl x
    rw [← hab] at hx ⊢
    have hmul : φ (IsLocalization.mk' (Localization.AtPrime v) a b) * algebraMap R K (b : R) =
        algebraMap R K a := by
      have h1 : IsLocalization.mk' (Localization.AtPrime v) a b *
          algebraMap R (Localization.AtPrime v) (b : R) =
          algebraMap R (Localization.AtPrime v) a := IsLocalization.mk'_spec _ a b
      have h2 := congr_arg φ h1
      rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at h2
      exact h2
    rw [hx, zero_mul] at hmul
    have ha0 : a = 0 := IsFractionRing.injective R K (by simpa using hmul.symm)
    simp [ha0]
  let O : Subring K := φ.range
  let e : Localization.AtPrime v ≃+* O :=
    RingEquiv.ofBijective φ.rangeRestrict
      ⟨fun x y h => hφ_inj (congr_arg Subtype.val h), φ.rangeRestrict_surjective⟩
  have hDVR : IsDiscreteValuationRing O := ringEquiv_isDVR e
  have hmem : ∀ r : R, algebraMap R K r ∈ O := fun r =>
    ⟨algebraMap R (Localization.AtPrime v) r, by simp [φ, IsLocalization.lift_eq]⟩
  have hFrac : IsFractionRing O K := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      rw [isUnit_iff_ne_zero]
      intro h0
      exact nonZeroDivisors.ne_zero hx (Subtype.ext h0)
    · intro k
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) k
      have hb0 : algebraMap R K b ≠ 0 := fun h0 =>
        nonZeroDivisors.ne_zero hb (IsFractionRing.injective R K (by simpa using h0))
      refine ⟨⟨⟨algebraMap R K a, hmem a⟩, ⟨⟨algebraMap R K b, hmem b⟩, ?_⟩⟩, ?_⟩
      · rw [mem_nonZeroDivisors_iff_ne_zero]
        intro h0; exact hb0 (congr_arg Subtype.val h0)
      · change (algebraMap R K a / algebraMap R K b) * algebraMap R K b = algebraMap R K a
        exact div_mul_cancel₀ _ hb0
    · intro x y hxy
      exact ⟨1, by simpa using Subtype.ext hxy⟩
  refine ⟨O, hDVR, hFrac, hmem, fun r hr hu => ?_⟩
  have he_r : e (algebraMap R (Localization.AtPrime v) r) = ⟨algebraMap R K r, hmem r⟩ := by
    apply Subtype.ext; change φ (algebraMap R (Localization.AtPrime v) r) = algebraMap R K r
    exact IsLocalization.lift_eq _ _
  have hu' : IsUnit (algebraMap R (Localization.AtPrime v) r) := by
    rw [← he_r] at hu
    simpa using hu.map e.symm.toRingHom
  have hcomp : r ∈ v.primeCompl :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime v) v r).mp hu'
  exact hcomp hr

lemma isUnit_of_not_dvd_two {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (h2nu : ¬ IsUnit (2 : O)) (n : ℤ) (hn : n % 2 = 1) :
    IsUnit (n : O) := by
  by_contra hnu
  have hm2 : (2 : O) ∈ IsLocalRing.maximalIdeal O :=
    (IsLocalRing.mem_maximalIdeal (2 : O)).mpr h2nu
  have hmn : (n : O) ∈ IsLocalRing.maximalIdeal O :=
    (IsLocalRing.mem_maximalIdeal (n : O)).mpr hnu
  have h1 : (1 : O) ∈ IsLocalRing.maximalIdeal O := by
    have heq : (1 : O) = (n : O) - (2 : O) * ((n / 2 : ℤ) : O) := by
      have hZ : (1 : ℤ) = n - 2 * (n / 2) := by omega
      simpa [Int.cast_sub, Int.cast_mul, Int.cast_one, Int.cast_ofNat] using congr_arg (Int.cast (R := O)) hZ
    rw [heq]; exact Ideal.sub_mem _ hmn (Ideal.mul_mem_right _ _ hm2)
  exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top
    (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

lemma isUnit_of_not_dvd_three {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (h3nu : ¬ IsUnit (3 : O)) (n : ℤ) (hn : n % 3 ≠ 0) :
    IsUnit (n : O) := by
  by_contra hnu
  have hm3 : (3 : O) ∈ IsLocalRing.maximalIdeal O :=
    (IsLocalRing.mem_maximalIdeal (3 : O)).mpr h3nu
  have hmn : (n : O) ∈ IsLocalRing.maximalIdeal O :=
    (IsLocalRing.mem_maximalIdeal (n : O)).mpr hnu
  have hrem : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hrem with h1 | h2
  · have h1m : (1 : O) ∈ IsLocalRing.maximalIdeal O := by
      have heq : (1 : O) = (n : O) - (3 : O) * ((n / 3 : ℤ) : O) := by
        have hZ : (1 : ℤ) = n - 3 * (n / 3) := by omega
        simpa [Int.cast_sub, Int.cast_mul, Int.cast_one, Int.cast_ofNat] using congr_arg (Int.cast (R := O)) hZ
      rw [heq]; exact Ideal.sub_mem _ hmn (Ideal.mul_mem_right _ _ hm3)
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
  · have h1m : (1 : O) ∈ IsLocalRing.maximalIdeal O := by
      have heq : (1 : O) = (3 : O) * ((n / 3 + 1 : ℤ) : O) - (n : O) := by
        have hZ : (1 : ℤ) = 3 * (n / 3 + 1) - n := by omega
        simpa [Int.cast_sub, Int.cast_mul, Int.cast_one, Int.cast_ofNat] using congr_arg (Int.cast (R := O)) hZ
      rw [heq]; exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hm3) hmn
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)

lemma redPt_eq_zero_of_not_integral {O K : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    (W_int : WeierstrassCurve O)
    [(W_int.baseChange (IsLocalRing.ResidueField O)).IsElliptic]
    {x y : K} (h : (W_int.baseChange K).toAffine.Nonsingular x y)
    (hnot : ¬ OMA.S_mo_461736_c2.IsIntegralCoords O x y) :
    OMA.S_mo_461736_c2.redPt O K W_int (.some x y h) = 0 := by
  unfold OMA.S_mo_461736_c2.redPt
  simp [hnot]; rfl

lemma part6a :
    ∃ (O : Subring ℚ) (_ : IsDiscreteValuationRing O) (_ : IsFractionRing O ℚ),
      ¬ IsUnit (2 : O) ∧
      let W_int : WeierstrassCurve O := ⟨1, 0, 0, -4, -1⟩
      ∃ (_ : (W_int.baseChange ℚ).IsElliptic)
        (hred : (W_int.baseChange (IsLocalRing.ResidueField O)).IsElliptic)
        (hP : (W_int.baseChange ℚ).toAffine.Nonsingular (-1 / 4 : ℚ) (1 / 8 : ℚ)),
        (WeierstrassCurve.Affine.Point.some (-1 / 4 : ℚ) (1 / 8 : ℚ) hP :
          (W_int.baseChange ℚ).toAffine.Point) ≠ 0 ∧
        2 • (WeierstrassCurve.Affine.Point.some (-1 / 4 : ℚ) (1 / 8 : ℚ) hP :
          (W_int.baseChange ℚ).toAffine.Point) = 0 ∧
        ¬ OMA.S_mo_461736_c2.IsIntegralCoords O (-1 / 4 : ℚ) (1 / 8 : ℚ) ∧
        OMA.S_mo_461736_c2.ReducesToInfty O (-1 / 4 : ℚ) (1 / 8 : ℚ) ∧
        @OMA.S_mo_461736_c2.redPt O _ _ _ ℚ _ _ _ W_int hred
            (.some (-1 / 4 : ℚ) (1 / 8 : ℚ) hP) =
          @OMA.S_mo_461736_c2.redPt O _ _ _ ℚ _ _ _ W_int hred 0 := by
  haveI : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  have hne : Ideal.span {(2 : ℤ)} ≠ ⊥ := by
    intro h0
    have : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := h0 ▸ Ideal.subset_span (Set.mem_singleton (2 : ℤ))
    norm_num at this
  obtain ⟨O, hDVR, hFrac, _, hnu⟩ :=
    exists_dvr_subring_at_prime (R := ℤ) (K := ℚ) (Ideal.span {(2 : ℤ)}) hne
  letI : IsDiscreteValuationRing O := hDVR
  letI : IsFractionRing O ℚ := hFrac
  have h2nu : ¬ IsUnit (2 : O) := by
    have := hnu 2 (Ideal.subset_span (Set.mem_singleton (2 : ℤ)))
    exact fun hu => this (by convert hu using 1; apply Subtype.ext; change (algebraMap ℤ ℚ) 2 = 2; norm_num)
  let W_int : WeierstrassCurve O := ⟨1, 0, 0, -4, -1⟩
  have hΔO : W_int.Δ = (3969 : O) := by
    simp only [W_int, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  have hΔ_unit : IsUnit W_int.Δ := by
    rw [hΔO]; exact isUnit_of_not_dvd_two h2nu 3969 (by norm_num)
  have hEllK : (W_int.baseChange ℚ).IsElliptic := by
    refine ⟨?_⟩
    have : (W_int.baseChange ℚ).Δ = algebraMap O ℚ W_int.Δ := by
      simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    rw [this]; exact hΔ_unit.map (algebraMap O ℚ)
  have hEllk : (W_int.baseChange (IsLocalRing.ResidueField O)).IsElliptic := by
    refine ⟨?_⟩
    have : (W_int.baseChange (IsLocalRing.ResidueField O)).Δ =
        IsLocalRing.residue O W_int.Δ := by
      simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    rw [this]; exact hΔ_unit.map (IsLocalRing.residue O)
  letI : (W_int.baseChange ℚ).IsElliptic := hEllK
  have hEq : (W_int.baseChange ℚ).toAffine.Equation (-1 / 4 : ℚ) (1 / 8 : ℚ) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [W_int, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      map_one, map_zero, map_neg, map_ofNat]
    norm_num
  have hP : (W_int.baseChange ℚ).toAffine.Nonsingular (-1 / 4 : ℚ) (1 / 8 : ℚ) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp hEq
  have h2P : 2 • (WeierstrassCurve.Affine.Point.some (-1 / 4 : ℚ) (1 / 8 : ℚ) hP :
      (W_int.baseChange ℚ).toAffine.Point) = 0 := by
    rw [two_nsmul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some]
    congr 1
    simp only [W_int, WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange,
      map_a₁, map_a₃, map_one, map_zero]
    norm_num
  have hnotI : ¬ OMA.S_mo_461736_c2.IsIntegralCoords O (-1 / 4 : ℚ) (1 / 8 : ℚ) := by
    rintro ⟨ox, _, hox, _⟩
    apply h2nu
    refine isUnit_iff_exists_inv.mpr ⟨-2 * ox, ?_⟩
    apply IsFractionRing.injective O ℚ
    simp only [map_mul, map_neg, map_ofNat, map_one, hox]
    norm_num
  have hredInf : OMA.S_mo_461736_c2.ReducesToInfty O (-1 / 4 : ℚ) (1 / 8 : ℚ) := by
    have hm2 : (2 : O) ∈ IsLocalRing.maximalIdeal O :=
      (IsLocalRing.mem_maximalIdeal (2 : O)).mpr h2nu
    refine ⟨(8 : ℚ), by norm_num, ?_, ?_, ?_⟩
    · refine ⟨(8 : O), ?_, by simp [map_ofNat]⟩
      rw [show (8 : O) = 4 * 2 by norm_num]; exact Ideal.mul_mem_left _ 4 hm2
    · refine ⟨(-2 : O), ?_, by change ((-2 : ℚ)) = 8 * (-1 / 4); norm_num⟩
      rw [show (-2 : O) = (-1) * 2 by norm_num]; exact Ideal.mul_mem_left _ (-1) hm2
    · exact ⟨(1 : O), isUnit_one, by norm_num⟩
  refine ⟨O, hDVR, hFrac, h2nu, hEllK, hEllk, hP,
    WeierstrassCurve.Affine.Point.some_ne_zero hP, h2P, hnotI, hredInf, ?_⟩
  rw [redPt_eq_zero_of_not_integral W_int hP hnotI]
  rfl

lemma part6b :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (O : Subring K) (_ : IsDiscreteValuationRing O) (_ : IsFractionRing O K),
      (∀ z : NumberField.RingOfIntegers K, (z : K) ∈ O) ∧
      ¬ IsUnit (3 : O) ∧
      let W_int : WeierstrassCurve O := ⟨0, 0, 0, 1, 1⟩
      ∃ (_ : (W_int.baseChange K).IsElliptic)
        (hred : (W_int.baseChange (IsLocalRing.ResidueField O)).IsElliptic)
        (α β : K) (hP : (W_int.baseChange K).toAffine.Nonsingular α β),
        3 * α ^ 4 + 6 * α ^ 2 + 12 * α - 1 = 0 ∧
        (WeierstrassCurve.Affine.Point.some α β hP : (W_int.baseChange K).toAffine.Point) ≠ 0 ∧
        3 • (WeierstrassCurve.Affine.Point.some α β hP : (W_int.baseChange K).toAffine.Point) = 0 ∧
        ¬ OMA.S_mo_461736_c2.IsIntegralCoords O α β ∧
        OMA.S_mo_461736_c2.ReducesToInfty O α β ∧
        @OMA.S_mo_461736_c2.redPt O _ _ _ K _ _ _ W_int hred (.some α β hP) =
          @OMA.S_mo_461736_c2.redPt O _ _ _ K _ _ _ W_int hred 0 := by
  let p : ℚ[X] := 3 * X ^ 4 + 6 * X ^ 2 + 12 * X - 1
  have hp_deg : p.natDegree = 4 := by dsimp only [p]; compute_degree!
  have hp_ne : p ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree)
  have hp_nu : ¬ IsUnit p := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨f, hf_irr, hf_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hp_nu hp_ne
  letI : Fact (Irreducible f) := ⟨hf_irr⟩
  let K₁ : Type := AdjoinRoot f
  have hf_ne : f ≠ 0 := hf_irr.ne_zero
  haveI : Module.Finite ℚ K₁ := (AdjoinRoot.powerBasis hf_ne).finite
  let α₁ : K₁ := AdjoinRoot.root f
  have hα₁ : 3 * α₁ ^ 4 + 6 * α₁ ^ 2 + 12 * α₁ - 1 = 0 := by
    obtain ⟨r, hr⟩ := hf_dvd
    have hev : Polynomial.aeval α₁ p = 0 := by
      rw [hr, map_mul, show Polynomial.aeval α₁ f = 0 from (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self, zero_mul]
    simpa [p, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one] using hev
  let q : K₁[X] := X ^ 2 - C (α₁ ^ 3 + α₁ + 1)
  have hq_deg : q.natDegree = 2 := by dsimp only [q]; compute_degree!
  have hq_ne : q ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < q.natDegree)
  have hq_nu : ¬ IsUnit q := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hq_nu hq_ne
  letI : Fact (Irreducible g) := ⟨hg_irr⟩
  let K : Type := AdjoinRoot g
  have hg_ne : g ≠ 0 := hg_irr.ne_zero
  haveI : Module.Finite K₁ K := (AdjoinRoot.powerBasis hg_ne).finite
  haveI : Module.Finite ℚ K := Module.Finite.trans K₁ K
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hNF : NumberField K := ⟨⟩
  letI : NumberField K := hNF
  let α : K := algebraMap K₁ K α₁
  let β : K := AdjoinRoot.root g
  have hα : 3 * α ^ 4 + 6 * α ^ 2 + 12 * α - 1 = 0 := by
    simpa [α, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one] using
      congr_arg (algebraMap K₁ K) hα₁
  have hβ : β ^ 2 = α ^ 3 + α + 1 := by
    obtain ⟨r, hr⟩ := hg_dvd
    have hev : Polynomial.aeval β q = 0 := by
      rw [hr, map_mul, show Polynomial.aeval β g = 0 from (AdjoinRoot.aeval_eq g).trans AdjoinRoot.mk_self, zero_mul]
    dsimp only [q] at hev
    simp only [map_sub, map_pow, aeval_X, aeval_C, map_add, map_one] at hev
    exact sub_eq_zero.mp hev
  let R := NumberField.RingOfIntegers K
  have hspan_ne_top : Ideal.span {(3 : R)} ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ Ideal.span {(3 : R)} := htop ▸ Submodule.mem_top
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp h1
    have hzK : (3 : K) * (z : K) = 1 := by
      simpa [map_mul, map_ofNat, map_one] using congr_arg (algebraMap R K) hz.symm
    have hz_eq : (z : K) = algebraMap ℚ K (1 / 3 : ℚ) := by
      rw [map_div₀, map_one, map_ofNat]
      have h3ne : (3 : K) ≠ 0 := by norm_num
      rw [eq_div_iff h3ne]; linear_combination hzK
    have hint_K : IsIntegral ℤ (algebraMap ℚ K (1 / 3 : ℚ)) := by
      rw [← hz_eq]; exact z.2
    have hint_Q : IsIntegral ℤ (1 / 3 : ℚ) :=
      (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp hint_K
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_Q
    have h3n : (3 : ℤ) * n = 1 := by
      have : (3 : ℚ) * (n : ℚ) = 1 := by rw [show (n : ℚ) = 1 / 3 from hn]; norm_num
      exact_mod_cast this
    omega
  obtain ⟨v, hv_max, hv_le⟩ := Ideal.exists_le_maximal (Ideal.span {(3 : R)}) hspan_ne_top
  have h3v : (3 : R) ∈ v := hv_le (Ideal.subset_span (Set.mem_singleton (3 : R)))
  letI : v.IsPrime := hv_max.isPrime
  have hv_ne : v ≠ ⊥ := by
    intro h0
    have : (3 : R) ∈ (⊥ : Ideal R) := h0 ▸ h3v
    rw [Submodule.mem_bot] at this
    have : (3 : K) = 0 := by simpa [map_ofNat] using congr_arg (algebraMap R K) this
    norm_num at this
  obtain ⟨O, hDVR, hFrac, hmem, hnu⟩ :=
    exists_dvr_subring_at_prime (R := R) (K := K) v hv_ne
  letI : IsDiscreteValuationRing O := hDVR
  letI : IsFractionRing O K := hFrac
  have h3nu : ¬ IsUnit (3 : O) := by
    have := hnu 3 h3v
    exact fun hu => this (by convert hu using 1; apply Subtype.ext; change (algebraMap R K) 3 = 3; simp [map_ofNat])
  let W_int : WeierstrassCurve O := ⟨0, 0, 0, 1, 1⟩
  have hΔO : W_int.Δ = (-496 : O) := by
    simp only [W_int, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  have hΔ_unit : IsUnit W_int.Δ := by
    rw [hΔO]; simpa [Int.cast_neg, Int.cast_ofNat] using isUnit_of_not_dvd_three h3nu (-496) (by decide)
  have hEllK : (W_int.baseChange K).IsElliptic := by
    refine ⟨?_⟩
    have : (W_int.baseChange K).Δ = algebraMap O K W_int.Δ := by
      simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    rw [this]; exact hΔ_unit.map (algebraMap O K)
  have hEllk : (W_int.baseChange (IsLocalRing.ResidueField O)).IsElliptic := by
    refine ⟨?_⟩
    have : (W_int.baseChange (IsLocalRing.ResidueField O)).Δ =
        IsLocalRing.residue O W_int.Δ := by
      simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    rw [this]; exact hΔ_unit.map (IsLocalRing.residue O)
  letI : (W_int.baseChange K).IsElliptic := hEllK
  have hEq : (W_int.baseChange K).toAffine.Equation α β := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [W_int, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      map_zero, map_one]
    linear_combination hβ
  have hP : (W_int.baseChange K).toAffine.Nonsingular α β :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp hEq
  have hnotI : ¬ OMA.S_mo_461736_c2.IsIntegralCoords O α β := by
    rintro ⟨oα, _, hoα, _⟩
    have hm3 : (3 : O) ∈ IsLocalRing.maximalIdeal O :=
      (IsLocalRing.mem_maximalIdeal (3 : O)).mpr h3nu
    have h1O : (1 : O) = (3 : O) * (oα ^ 4 + 2 * oα ^ 2 + 4 * oα) := by
      apply IsFractionRing.injective O K
      simp only [map_one, map_mul, map_add, map_pow, map_ofNat, hoα]
      linear_combination -hα
    have h1m : (1 : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [h1O]; exact Ideal.mul_mem_right _ _ hm3
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
  have hβ_ne : β ≠ 0 := by
    intro h0
    apply hnotI
    refine dvr_y_integral_of_x_integral W_int hEq ?_
    let p0 : O[X] := X ^ 3 + X + 1
    have hp0 : p0.Monic := by
      have heq : p0 = X ^ 3 + C (0 : O) * X ^ 2 + C (1 : O) * X + C (1 : O) := by
        dsimp only [p0]; simp
      rw [heq]; exact monic_deg3 _ _ _
    have he0 : p0.eval₂ (algebraMap O K) α = 0 := by
      dsimp only [p0]
      simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
      rw [h0] at hβ; linear_combination -hβ
    exact dvr_mem_of_monic_eval_zero hp0 he0
  have h3P : 3 • (WeierstrassCurve.Affine.Point.some α β hP :
      (W_int.baseChange K).toAffine.Point) = 0 := by
    have hW_eq : W_int.baseChange K = (⟨0, 0, 0, (1 : K), (1 : K)⟩ : WeierstrassCurve K) := by
      ext <;> simp [W_int, WeierstrassCurve.baseChange]
    exact shortW_three_smul_zero (a := (1 : K)) (b := (1 : K))
      (hP := by rwa [← hW_eq]) hβ_ne (by linear_combination hβ) (by linear_combination hα)
  have hredInf : OMA.S_mo_461736_c2.ReducesToInfty O α β :=
    reducesToInfty_of_not_integral W_int hEq hnotI
  refine ⟨K, inferInstance, hNF, O, hDVR, hFrac, fun z => hmem z, h3nu,
    hEllK, hEllk, α, β, hP, hα, WeierstrassCurve.Affine.Point.some_ne_zero hP,
    h3P, hnotI, hredInf, ?_⟩
  rw [redPt_eq_zero_of_not_integral W_int hP hnotI]
  rfl

end OMA_mo_461736_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_461736_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, OMA_mo_461736_c2_aux.part6a, OMA_mo_461736_c2_aux.part6b, ?_⟩
  · intro O _ _ _ K _ _ _ W_int _ _
    refine ⟨fun x y hEq hnot => OMA_mo_461736_c2_aux.reducesToInfty_of_not_integral W_int hEq hnot,
      rfl,
      fun P => OMA_mo_461736_c2_aux.redPt_neg_eq W_int P,
      fun H hH P hP Q hQ heq =>
        OMA_mo_461736_c2_aux.redPt_injective_on_integral_subgroup W_int H hH hP hQ heq⟩
  · intro O _ _ _ K _ _ _ W_int _ _ hcond
    have hint : ∀ x y h, 2 • (WeierstrassCurve.Affine.Point.some x y h :
        (W_int.baseChange K).toAffine.Point) = 0 →
        OMA.S_mo_461736_c2.IsIntegralCoords O x y :=
      fun x y h h2 => OMA_mo_461736_c2_aux.two_torsion_integral W_int hcond h2
    refine ⟨hint, fun P Q hP hQ heq => ?_⟩
    exact OMA_mo_461736_c2_aux.redPt_injective_on_integral_subgroup W_int
      (OMA_mo_461736_c2_aux.nsmul_subgroup _ 2) (fun x y h h2 => hint x y h (by exact h2)) hP hQ heq
  · intro O _ _ _ K _ _ _ W_int _ _ hu3
    have hint : ∀ x y h, 3 • (WeierstrassCurve.Affine.Point.some x y h :
        (W_int.baseChange K).toAffine.Point) = 0 →
        (W_int.baseChange K).Ψ₃.eval x = 0 ∧ OMA.S_mo_461736_c2.IsIntegralCoords O x y :=
      fun x y h h3 => OMA_mo_461736_c2_aux.three_torsion_integral W_int hu3 h3
    refine ⟨hint, fun P Q hP hQ heq => ?_⟩
    exact OMA_mo_461736_c2_aux.redPt_injective_on_integral_subgroup W_int
      (OMA_mo_461736_c2_aux.nsmul_subgroup _ 3) (fun x y h h3 => (hint x y h (by exact h3)).2) hP hQ heq
  · intro O _ _ _ K _ _ _ _ B
    let W_B : WeierstrassCurve O := ⟨0, 0, 0, 0, B⟩
    have hint : ∀ x y h, 3 • (WeierstrassCurve.Affine.Point.some x y h :
        (W_B.baseChange K).toAffine.Point) = 0 →
        (x = 0 ∨ x ^ 3 = -4 * algebraMap O K B) ∧ OMA.S_mo_461736_c2.IsIntegralCoords O x y := by
      intro x y h h3
      have hpsi := OMA_mo_461736_c2_aux.psi3_eval_zero_of_three_smul (W_B.baseChange K) h3
      rw [WeierstrassCurve.Ψ₃] at hpsi
      simp only [W_B, WeierstrassCurve.baseChange, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, eval_add, eval_mul, eval_pow, eval_X, eval_C,
        eval_ofNat, eval_zero, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero, map_add, map_mul,
        map_pow, map_ofNat] at hpsi
      have hfac : (3 : K) * x * (x ^ 3 + 4 * algebraMap O K B) = 0 := by linear_combination hpsi
      have h3ne : (3 : K) ≠ 0 := by norm_num
      have hx_or : x = 0 ∨ x ^ 3 = -4 * algebraMap O K B := by
        rcases mul_eq_zero.mp hfac with h3x | hcub
        · exact Or.inl ((mul_eq_zero.mp h3x).resolve_left h3ne)
        · exact Or.inr (by linear_combination hcub)
      have hx_int : ∃ ox : O, algebraMap O K ox = x := by
        rcases hx_or with rfl | hcub
        · exact ⟨0, map_zero _⟩
        · let p : O[X] := X ^ 3 + C (4 * B)
          have hp : p.Monic := by
            dsimp only [p]
            exact (monic_X_pow 3).add_of_left (by compute_degree!)
          have he : p.eval₂ (algebraMap O K) x = 0 := by
            dsimp only [p]
            simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, eval₂_mul, eval₂_ofNat, map_mul, map_ofNat]
            linear_combination hcub
          exact OMA_mo_461736_c2_aux.dvr_mem_of_monic_eval_zero hp he
      exact ⟨hx_or, OMA_mo_461736_c2_aux.dvr_y_integral_of_x_integral W_B h.1 hx_int⟩
    refine ⟨hint, fun hu6B => ?_⟩
    have hu6 : IsUnit (6 : O) := isUnit_of_mul_isUnit_left hu6B
    have huB : IsUnit B := isUnit_of_mul_isUnit_right hu6B
    have hu2 : IsUnit (2 : O) := isUnit_of_mul_isUnit_left ((by norm_num : (6 : O) = 2 * 3) ▸ hu6)
    have hu3 : IsUnit (3 : O) := isUnit_of_mul_isUnit_right ((by norm_num : (6 : O) = 2 * 3) ▸ hu6)
    have hΔ_eq : W_B.Δ = -(2 : O) ^ 4 * (3 : O) ^ 3 * B ^ 2 := by
      simp only [W_B, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have hΔ_unit : IsUnit W_B.Δ := by
      rw [hΔ_eq]; exact (((hu2.pow 4).neg).mul (hu3.pow 3)).mul (huB.pow 2)
    have hEllK : (W_B.baseChange K).IsElliptic := by
      refine ⟨?_⟩
      have : (W_B.baseChange K).Δ = algebraMap O K W_B.Δ := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
      rw [this]; exact hΔ_unit.map (algebraMap O K)
    have hEllk : (W_B.baseChange (IsLocalRing.ResidueField O)).IsElliptic := by
      refine ⟨?_⟩
      have : (W_B.baseChange (IsLocalRing.ResidueField O)).Δ = IsLocalRing.residue O W_B.Δ := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
      rw [this]; exact hΔ_unit.map (IsLocalRing.residue O)
    let _ : (W_B.baseChange K).IsElliptic := hEllK
    refine ⟨hEllK, hEllk, fun P Q hP hQ heq => ?_⟩
    exact OMA_mo_461736_c2_aux.redPt_injective_on_integral_subgroup W_B
      (OMA_mo_461736_c2_aux.nsmul_subgroup _ 3) (fun x y h h3 => (hint x y h (by exact h3)).2) hP hQ heq
  · intro A B W x y h h3
    exact OMA_mo_461736_c2_aux.rat_short_weierstrass_three_torsion_int A B h3
  · intro K _ _ x y B hy hcurve
    have h2y : (2 : K) * y ≠ 0 := mul_ne_zero (by norm_num) hy
    constructor
    · intro h
      field_simp [h2y] at h
      linear_combination -3 * h - 12 * x * hcurve
    · intro h
      field_simp [h2y]
      rw [hcurve]
      linear_combination -(1 / 3 : K) * h
