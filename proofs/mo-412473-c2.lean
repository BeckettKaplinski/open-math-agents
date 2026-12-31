import OMAStatements.S_mo_412473_c2

open OMA.S_mo_412473_c2 Filter Topology

/-! ### Helper lemmas for short Weierstrass curves, cross-ratio, and Möbius maps -/

private lemma shortCurve_Δ (A B : ℂ) :
    (shortCurve A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
  simp [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma shortCurve_eq_iff (A B x y : ℂ) :
    (shortCurve A B).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + A * x + B := by
  simp [WeierstrassCurve.Affine.equation_iff, shortCurve]

private lemma shortCurve_add_twoTorsion (A B a b e : ℂ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (he : e ^ 3 + A * e + B = 0)
    (hb : b ^ 2 = a ^ 3 + A * a + B)
    (hne : a ≠ e) :
    ∃ (hP : (shortCurve A B).toAffine.Nonsingular a b)
      (hT : (shortCurve A B).toAffine.Nonsingular e 0)
      (hS : (shortCurve A B).toAffine.Nonsingular
        ((b / (a - e)) ^ 2 - a - e) (-b * (3 * e ^ 2 + A) / (a - e) ^ 2)),
      WeierstrassCurve.Affine.Point.some _ _ hP +
        WeierstrassCurve.Affine.Point.some _ _ hT =
        WeierstrassCurve.Affine.Point.some _ _ hS := by
  have hΔ' : (shortCurve A B).Δ ≠ 0 := by
    rw [shortCurve_Δ]; exact mul_ne_zero (by norm_num) hΔ
  have hP : (shortCurve A B).toAffine.Nonsingular a b :=
    ((shortCurve A B).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ').mp
      ((shortCurve_eq_iff A B a b).mpr hb)
  have hT : (shortCurve A B).toAffine.Nonsingular e 0 :=
    ((shortCurve A B).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ').mp
      ((shortCurve_eq_iff A B e 0).mpr (by linear_combination -he))
  have hsub : a - e ≠ 0 := sub_ne_zero.mpr hne
  have hslope : (shortCurve A B).toAffine.slope a e b 0 = b / (a - e) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hne]; ring
  have haddX : (shortCurve A B).toAffine.addX a e ((shortCurve A B).toAffine.slope a e b 0) =
      (b / (a - e)) ^ 2 - a - e := by
    rw [hslope]; simp [WeierstrassCurve.Affine.addX, shortCurve]
  have haddY : (shortCurve A B).toAffine.addY a e b ((shortCurve A B).toAffine.slope a e b 0) =
      -b * (3 * e ^ 2 + A) / (a - e) ^ 2 := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, haddX, hslope]
    simp only [shortCurve, zero_mul, sub_zero]
    field_simp [hsub]
    linear_combination -b * (hb + he)
  have hS_orig := WeierstrassCurve.Affine.nonsingular_add hP hT (fun hxy => hne hxy.1)
  have hS : (shortCurve A B).toAffine.Nonsingular
      ((b / (a - e)) ^ 2 - a - e) (-b * (3 * e ^ 2 + A) / (a - e) ^ 2) := by
    rwa [haddX, haddY] at hS_orig
  refine ⟨hP, hT, hS, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨haddX, haddY⟩

private lemma mobius_of_same_cr (u v : Fin 4 → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hcr : crossRatio (u 0) (u 1) (u 2) (u 3) = crossRatio (v 0) (v 1) (v 2) (v 3)) :
    MobiusEquiv4 u v := by
  have hu01 : u 0 ≠ u 1 := fun h => by have := hu h; simp at this
  have hu02 : u 0 ≠ u 2 := fun h => by have := hu h; simp at this
  have hu03 : u 0 ≠ u 3 := fun h => by have := hu h; simp at this
  have hu13 : u 1 ≠ u 3 := fun h => by have := hu h; simp at this
  have hu23 : u 2 ≠ u 3 := fun h => by have := hu h; simp at this
  have hv01 : v 0 ≠ v 1 := fun h => by have := hv h; simp at this
  have hv02 : v 0 ≠ v 2 := fun h => by have := hv h; simp at this
  have hv03 : v 0 ≠ v 3 := fun h => by have := hv h; simp at this
  have hv13 : v 1 ≠ v 3 := fun h => by have := hv h; simp at this
  let a₁ := u 1 - u 3; let b₁ := -u 0 * (u 1 - u 3)
  let c₁ := u 1 - u 0; let d₁ := -u 3 * (u 1 - u 0)
  let a₂ := v 1 - v 3; let b₂ := -v 0 * (v 1 - v 3)
  let c₂ := v 1 - v 0; let d₂ := -v 3 * (v 1 - v 0)
  let α := d₂ * a₁ + (-b₂) * c₁
  let β := d₂ * b₁ + (-b₂) * d₁
  let γ := (-c₂) * a₁ + a₂ * c₁
  let δ := (-c₂) * b₁ + a₂ * d₁
  have hdet₁ : a₁ * d₁ - b₁ * c₁ ≠ 0 := by
    have : a₁ * d₁ - b₁ * c₁ = (u 1 - u 3) * (u 1 - u 0) * (u 0 - u 3) := by
      dsimp only [a₁, b₁, c₁, d₁]; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hu13) (sub_ne_zero.mpr hu01.symm))
      (sub_ne_zero.mpr hu03)
  have hdet₂ : a₂ * d₂ - b₂ * c₂ ≠ 0 := by
    have : a₂ * d₂ - b₂ * c₂ = (v 1 - v 3) * (v 1 - v 0) * (v 0 - v 3) := by
      dsimp only [a₂, b₂, c₂, d₂]; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hv13) (sub_ne_zero.mpr hv01.symm))
      (sub_ne_zero.mpr hv03)
  have hdet : α * δ - β * γ ≠ 0 := by
    have : α * δ - β * γ = (a₁ * d₁ - b₁ * c₁) * (a₂ * d₂ - b₂ * c₂) := by
      dsimp only [α, β, γ, δ]; ring
    rw [this]; exact mul_ne_zero hdet₁ hdet₂
  have hcr_eq : ((u 0 - u 1) * (u 2 - u 3)) * ((v 0 - v 2) * (v 1 - v 3)) =
      ((v 0 - v 1) * (v 2 - v 3)) * ((u 0 - u 2) * (u 1 - u 3)) := by
    unfold crossRatio at hcr
    have hdu : (u 0 - u 2) * (u 1 - u 3) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hu02) (sub_ne_zero.mpr hu13)
    have hdv : (v 0 - v 2) * (v 1 - v 3) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hv02) (sub_ne_zero.mpr hv13)
    exact (div_eq_div_iff hdu hdv).mp hcr
  refine ⟨α, β, γ, δ, hdet, Equiv.refl (Fin 4), ?_⟩
  intro i
  fin_cases i
  · change γ * u 0 + δ ≠ 0 ∧ (α * u 0 + β) / (γ * u 0 + δ) = v 0
    have hd0 : γ * u 0 + δ ≠ 0 := by
      have : γ * u 0 + δ = (v 1 - v 3) * (u 1 - u 0) * (u 0 - u 3) := by
        dsimp only [γ, δ, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂]; ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hv13) (sub_ne_zero.mpr hu01.symm))
        (sub_ne_zero.mpr hu03)
    exact ⟨hd0, (div_eq_iff hd0).mpr (by dsimp only [α, β, γ, δ, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂]; ring)⟩
  · change γ * u 1 + δ ≠ 0 ∧ (α * u 1 + β) / (γ * u 1 + δ) = v 1
    have hd1 : γ * u 1 + δ ≠ 0 := by
      have : γ * u 1 + δ = (v 0 - v 3) * (u 1 - u 3) * (u 1 - u 0) := by
        dsimp only [γ, δ, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂]; ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hv03) (sub_ne_zero.mpr hu13))
        (sub_ne_zero.mpr hu01.symm)
    exact ⟨hd1, (div_eq_iff hd1).mpr (by dsimp only [α, β, γ, δ, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂]; ring)⟩
  · change γ * u 2 + δ ≠ 0 ∧ (α * u 2 + β) / (γ * u 2 + δ) = v 2
    have hmul : (v 2 - v 3) * (γ * u 2 + δ) =
        (v 1 - v 3) * (u 2 - u 3) * (u 1 - u 0) * (v 0 - v 3) := by
      dsimp only [γ, δ, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂]
      linear_combination hcr_eq
    have hd2 : γ * u 2 + δ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      have hr : (v 1 - v 3) * (u 2 - u 3) * (u 1 - u 0) * (v 0 - v 3) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hv13) (sub_ne_zero.mpr hu23))
          (sub_ne_zero.mpr hu01.symm)) (sub_ne_zero.mpr hv03)
      exact hr hmul.symm
    exact ⟨hd2, (div_eq_iff hd2).mpr (by
      have hsub : (α * u 2 + β) - v 2 * (γ * u 2 + δ) = 0 := by
        dsimp only [α, β, γ, δ, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂]
        linear_combination -hcr_eq
      linear_combination hsub)⟩
  · change γ * u 3 + δ ≠ 0 ∧ (α * u 3 + β) / (γ * u 3 + δ) = v 3
    have hd3 : γ * u 3 + δ ≠ 0 := by
      have : γ * u 3 + δ = (v 1 - v 0) * (u 1 - u 3) * (u 0 - u 3) := by
        dsimp only [γ, δ, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂]; ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hv01.symm) (sub_ne_zero.mpr hu13))
        (sub_ne_zero.mpr hu03)
    exact ⟨hd3, (div_eq_iff hd3).mpr (by dsimp only [α, β, γ, δ, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂]; ring)⟩

private lemma crJ_eq_of_six (t : ℂ) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    crJ (1 / t) = crJ t ∧ crJ (1 - t) = crJ t := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  constructor
  · unfold crJ; field_simp [ht0, ht1', h1t]; ring
  · unfold crJ; field_simp [ht0, ht1', h1t]; ring

private lemma crJ_crossRatio_perm (z : Fin 4 → ℂ) (hz : Function.Injective z)
    (σ : Equiv.Perm (Fin 4)) :
    crJ (crossRatio (z (σ 0)) (z (σ 1)) (z (σ 2)) (z (σ 3))) =
      crJ (crossRatio (z 0) (z 1) (z 2) (z 3)) := by
  have hsw : ∀ (w : Fin 4 → ℂ), Function.Injective w →
      (crJ (crossRatio (w 1) (w 0) (w 2) (w 3)) = crJ (crossRatio (w 0) (w 1) (w 2) (w 3))) ∧
      (crJ (crossRatio (w 0) (w 2) (w 1) (w 3)) = crJ (crossRatio (w 0) (w 1) (w 2) (w 3))) ∧
      (crJ (crossRatio (w 0) (w 1) (w 3) (w 2)) = crJ (crossRatio (w 0) (w 1) (w 2) (w 3))) := by
    intro w hw
    have d01 : w 0 - w 1 ≠ 0 := sub_ne_zero.mpr fun h => by have := hw h; simp at this
    have d02 : w 0 - w 2 ≠ 0 := sub_ne_zero.mpr fun h => by have := hw h; simp at this
    have d03 : w 0 - w 3 ≠ 0 := sub_ne_zero.mpr fun h => by have := hw h; simp at this
    have d12 : w 1 - w 2 ≠ 0 := sub_ne_zero.mpr fun h => by have := hw h; simp at this
    have d13 : w 1 - w 3 ≠ 0 := sub_ne_zero.mpr fun h => by have := hw h; simp at this
    have d23 : w 2 - w 3 ≠ 0 := sub_ne_zero.mpr fun h => by have := hw h; simp at this
    set t := crossRatio (w 0) (w 1) (w 2) (w 3)
    have ht0 : t ≠ 0 := div_ne_zero (mul_ne_zero d01 d23) (mul_ne_zero d02 d13)
    have ht1 : t ≠ 1 := by
      intro h
      have heq := (div_eq_one_iff_eq (mul_ne_zero d02 d13)).mp h
      exact mul_ne_zero d03 d12 (by linear_combination -heq)
    have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
    have h01 : crossRatio (w 1) (w 0) (w 2) (w 3) = t / (t - 1) := by
      dsimp only [t, crossRatio]
      rw [div_sub_one (mul_ne_zero d02 d13), div_div_div_cancel_right₀ (mul_ne_zero d02 d13)]
      have hd12' : w 1 - w 2 ≠ 0 := d12
      have hd03' : w 0 - w 3 ≠ 0 := d03
      have hdnum : (w 0 - w 1) * (w 2 - w 3) - (w 0 - w 2) * (w 1 - w 3) =
          -((w 1 - w 2) * (w 0 - w 3)) := by ring
      rw [hdnum]; field_simp [hd12', hd03']; ring
    have h12 : crossRatio (w 0) (w 2) (w 1) (w 3) = 1 / t := by
      dsimp only [t, crossRatio]; field_simp [d01, d23, d02, d13]
    have h23 : crossRatio (w 0) (w 1) (w 3) (w 2) = t / (t - 1) := by
      dsimp only [t, crossRatio]
      rw [div_sub_one (mul_ne_zero d02 d13), div_div_div_cancel_right₀ (mul_ne_zero d02 d13)]
      have hdnum : (w 0 - w 1) * (w 2 - w 3) - (w 0 - w 2) * (w 1 - w 3) =
          -((w 0 - w 3) * (w 1 - w 2)) := by ring
      rw [hdnum]; field_simp [d03, d12]; ring
    have hdiv : crJ (t / (t - 1)) = crJ t := by
      unfold crJ; field_simp [ht0, ht1']; ring
    exact ⟨by rw [h01, hdiv], by rw [h12, (crJ_eq_of_six t ht0 ht1).1], by rw [h23, hdiv]⟩
  have h01 : ∀ w : Fin 4 → ℂ, Function.Injective w →
      crJ (crossRatio (w (Equiv.swap 0 1 0)) (w (Equiv.swap 0 1 1))
        (w (Equiv.swap 0 1 2)) (w (Equiv.swap 0 1 3))) =
        crJ (crossRatio (w 0) (w 1) (w 2) (w 3)) := fun w hw => by
    simpa [Equiv.swap_apply_def] using (hsw w hw).1
  have h12 : ∀ w : Fin 4 → ℂ, Function.Injective w →
      crJ (crossRatio (w (Equiv.swap 1 2 0)) (w (Equiv.swap 1 2 1))
        (w (Equiv.swap 1 2 2)) (w (Equiv.swap 1 2 3))) =
        crJ (crossRatio (w 0) (w 1) (w 2) (w 3)) := fun w hw => by
    simpa [Equiv.swap_apply_def] using (hsw w hw).2.1
  have h23 : ∀ w : Fin 4 → ℂ, Function.Injective w →
      crJ (crossRatio (w (Equiv.swap 2 3 0)) (w (Equiv.swap 2 3 1))
        (w (Equiv.swap 2 3 2)) (w (Equiv.swap 2 3 3))) =
        crJ (crossRatio (w 0) (w 1) (w 2) (w 3)) := fun w hw => by
    simpa [Equiv.swap_apply_def] using (hsw w hw).2.2
  have hs : ∀ (τ₁ τ₂ : Equiv.Perm (Fin 4)),
      (∀ w, Function.Injective w → crJ (crossRatio (w (τ₁ 0)) (w (τ₁ 1)) (w (τ₁ 2)) (w (τ₁ 3))) =
        crJ (crossRatio (w 0) (w 1) (w 2) (w 3))) →
      (∀ w, Function.Injective w → crJ (crossRatio (w (τ₂ 0)) (w (τ₂ 1)) (w (τ₂ 2)) (w (τ₂ 3))) =
        crJ (crossRatio (w 0) (w 1) (w 2) (w 3))) →
      ∀ w, Function.Injective w →
        crJ (crossRatio (w ((τ₁ * τ₂) 0)) (w ((τ₁ * τ₂) 1)) (w ((τ₁ * τ₂) 2)) (w ((τ₁ * τ₂) 3))) =
          crJ (crossRatio (w 0) (w 1) (w 2) (w 3)) := by
    intro τ₁ τ₂ h₁ h₂ w hw
    change crJ (crossRatio ((w ∘ τ₁) (τ₂ 0)) ((w ∘ τ₁) (τ₂ 1))
      ((w ∘ τ₁) (τ₂ 2)) ((w ∘ τ₁) (τ₂ 3))) = _
    rw [h₂ (w ∘ τ₁) (hw.comp τ₁.injective)]
    exact h₁ w hw
  have h02 := hs _ _ (hs _ _ h01 h12) h01
  have h02_eq : Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2 * Equiv.swap 0 1 = Equiv.swap 0 2 := by
    ext i; fin_cases i <;> rfl
  have h02' : ∀ w : Fin 4 → ℂ, Function.Injective w →
      crJ (crossRatio (w (Equiv.swap 0 2 0)) (w (Equiv.swap 0 2 1))
        (w (Equiv.swap 0 2 2)) (w (Equiv.swap 0 2 3))) =
        crJ (crossRatio (w 0) (w 1) (w 2) (w 3)) := by simpa only [h02_eq] using h02
  have h13 := hs _ _ (hs _ _ h12 h23) h12
  have h13_eq : Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3 * Equiv.swap 1 2 = Equiv.swap 1 3 := by
    ext i; fin_cases i <;> rfl
  have h13' : ∀ w : Fin 4 → ℂ, Function.Injective w →
      crJ (crossRatio (w (Equiv.swap 1 3 0)) (w (Equiv.swap 1 3 1))
        (w (Equiv.swap 1 3 2)) (w (Equiv.swap 1 3 3))) =
        crJ (crossRatio (w 0) (w 1) (w 2) (w 3)) := by simpa only [h13_eq] using h13
  have h03 := hs _ _ (hs _ _ h01 h13') h01
  have h03_eq : Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 3 * Equiv.swap 0 1 = Equiv.swap 0 3 := by
    ext i; fin_cases i <;> rfl
  have h03' : ∀ w : Fin 4 → ℂ, Function.Injective w →
      crJ (crossRatio (w (Equiv.swap 0 3 0)) (w (Equiv.swap 0 3 1))
        (w (Equiv.swap 0 3 2)) (w (Equiv.swap 0 3 3))) =
        crJ (crossRatio (w 0) (w 1) (w 2) (w 3)) := by simpa only [h03_eq] using h03
  have hgen : ∀ (a b : Fin 4) (w : Fin 4 → ℂ), Function.Injective w →
      crJ (crossRatio (w (Equiv.swap a b 0)) (w (Equiv.swap a b 1))
        (w (Equiv.swap a b 2)) (w (Equiv.swap a b 3))) =
        crJ (crossRatio (w 0) (w 1) (w 2) (w 3)) := by
    intro a b w hw
    match a, b with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => simp
    | 0, 1 => exact h01 w hw
    | 1, 0 => rw [Equiv.swap_comm]; exact h01 w hw
    | 1, 2 => exact h12 w hw
    | 2, 1 => rw [Equiv.swap_comm]; exact h12 w hw
    | 2, 3 => exact h23 w hw
    | 3, 2 => rw [Equiv.swap_comm]; exact h23 w hw
    | 0, 2 => exact h02' w hw
    | 2, 0 => rw [Equiv.swap_comm]; exact h02' w hw
    | 1, 3 => exact h13' w hw
    | 3, 1 => rw [Equiv.swap_comm]; exact h13' w hw
    | 0, 3 => exact h03' w hw
    | 3, 0 => rw [Equiv.swap_comm]; exact h03' w hw
  induction σ using Equiv.Perm.swap_induction_on generalizing z with
  | one => rfl
  | swap_mul τ a b hab ih =>
    change crJ (crossRatio ((z ∘ Equiv.swap a b) (τ 0)) ((z ∘ Equiv.swap a b) (τ 1))
      ((z ∘ Equiv.swap a b) (τ 2)) ((z ∘ Equiv.swap a b) (τ 3))) = _
    rw [ih (z ∘ Equiv.swap a b) (hz.comp (Equiv.swap a b).injective)]
    exact hgen a b z hz

private lemma crJ_mobius_invariant (u v : Fin 4 → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hm : MobiusEquiv4 u v) :
    crJ (crossRatio (u 0) (u 1) (u 2) (u 3)) = crJ (crossRatio (v 0) (v 1) (v 2) (v 3)) := by
  obtain ⟨α, β, γ, δ, hdet, σ, hσ⟩ := hm
  have hcr_m : crossRatio (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) =
      crossRatio (u 0) (u 1) (u 2) (u 3) := by
    rw [← (hσ 0).2, ← (hσ 1).2, ← (hσ 2).2, ← (hσ 3).2]
    have hd0 := (hσ 0).1; have hd1 := (hσ 1).1; have hd2 := (hσ 2).1; have hd3 := (hσ 3).1
    have hdiff : ∀ i j : Fin 4,
        (α * u i + β) / (γ * u i + δ) - (α * u j + β) / (γ * u j + δ) =
          (α * δ - β * γ) * (u i - u j) / ((γ * u i + δ) * (γ * u j + δ)) := by
      intro i j; rw [div_sub_div _ _ (hσ i).1 (hσ j).1]; congr 1; ring
    unfold crossRatio
    rw [hdiff 0 1, hdiff 2 3, hdiff 0 2, hdiff 1 3]
    have du02 : u 0 - u 2 ≠ 0 := sub_ne_zero.mpr fun h => by have := hu h; simp at this
    have du13 : u 1 - u 3 ≠ 0 := sub_ne_zero.mpr fun h => by have := hu h; simp at this
    field_simp [hd0, hd1, hd2, hd3, hdet, du02, du13]
  rw [← hcr_m]
  exact crJ_crossRatio_perm v hv σ

private lemma omega_props {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ 2 = -ω - 1 ∧ ω ^ 3 = 1 ∧ ω ^ 4 = ω ∧ ω ^ 5 = -ω - 1 ∧ ω ^ 6 = 1 ∧
    ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 ≠ 1 ∧ ω ≠ ω ^ 2 ∧ 1 + ω ≠ 0 := by
  have h2 : ω ^ 2 = -ω - 1 := by linear_combination hω
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have h4 : ω ^ 4 = ω := by linear_combination ω * h3
  have h5 : ω ^ 5 = -ω - 1 := by linear_combination ω ^ 2 * h3 + h2
  have h6 : ω ^ 6 = 1 := by linear_combination (ω ^ 3 + 1) * h3
  have hn0 : ω ≠ 0 := fun h => by rw [h] at hω; norm_num at hω
  have hn1 : ω ≠ 1 := fun h => by rw [h] at hω; norm_num at hω
  have hn21 : ω ^ 2 ≠ 1 := fun h => by
    have : ω = -2 := by linear_combination hω - h
    rw [this] at hω; norm_num at hω
  have hnn : ω ≠ ω ^ 2 := fun h => by
    have : ω * (1 - ω) = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).elim hn0 fun h1 => hn1 (sub_eq_zero.mp h1).symm
  have h1p : 1 + ω ≠ 0 := fun h => by
    have : ω ^ 2 = 0 := by linear_combination hω - h
    exact hn0 (eq_zero_of_pow_eq_zero this)
  exact ⟨h2, h3, h4, h5, h6, hn0, hn1, hn21, hnn, h1p⟩

private lemma cube_roots_factor (B c ω : ℂ) (hc : c ^ 3 = B) (hω : ω ^ 2 + ω + 1 = 0) :
    ∀ x : ℂ, x ^ 3 + B = (x + c) * (x + ω * c) * (x + ω ^ 2 * c) := by
  intro x
  obtain ⟨h2, h3, _, _, _, _, _, _, _, _⟩ := omega_props hω
  rw [← hc]; ring_nf; rw [h3, h2]; ring

private lemma yTuple_j0_inj (B c ω a b : ℂ) (hB : B ≠ 0) (hc : c ^ 3 = B)
    (hω : ω ^ 2 + ω + 1 = 0) (hb : b ^ 2 = a ^ 3 + B) (hb0 : b ≠ 0) :
    Function.Injective (yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c))) ↔
      a ≠ 0 ∧ a ^ 3 ≠ 8 * B := by
  obtain ⟨h2, h3, h4, h5, h6, hω_ne0, hω_ne1, hω2_ne1, hω_ne_ω2, _⟩ := omega_props hω
  have hc0 : c ≠ 0 := fun h => hB (by rw [← hc, h]; ring)
  have hprod : (a + c) * (a + ω * c) * (a + ω ^ 2 * c) ≠ 0 := by
    rw [← cube_roots_factor B c ω hc hω a, ← hb]; exact pow_ne_zero 2 hb0
  have ha1 : a + c ≠ 0 := fun h => hprod (by rw [h]; ring)
  have ha2 : a + ω * c ≠ 0 := fun h => hprod (by rw [h]; ring)
  have ha3 : a + ω ^ 2 * c ≠ 0 := fun h => hprod (by rw [h]; ring)
  have hfac8 : a ^ 3 - 8 * B = (a - 2 * c) * (a - 2 * ω * c) * (a - 2 * ω ^ 2 * c) := by
    rw [← hc]; ring_nf; rw [h3, h2]; ring
  have h01 : yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 0 -
      yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 1 =
      b * (a - 2 * ω * c) * (a - 2 * ω ^ 2 * c) / (a + c) ^ 2 := by
    change b - (-b * (3 * (-c) ^ 2 + 0) / (a - -c) ^ 2) = _
    rw [show a - -c = a + c by ring]
    have heq : b * (a + c) ^ 2 + b * (3 * (-c) ^ 2 + 0) = b * (a - 2 * ω * c) * (a - 2 * ω ^ 2 * c) := by
      ring_nf; simp only [h3, h2]; ring
    rw [show b - -b * (3 * (-c) ^ 2 + 0) / (a + c) ^ 2 = (b * (a + c) ^ 2 + b * (3 * (-c) ^ 2 + 0)) / (a + c) ^ 2 by
      rw [add_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 ha1)]; ring, heq]
  have h02 : yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 0 -
      yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 2 =
      b * (a - 2 * c) * (a - 2 * ω ^ 2 * c) / (a + ω * c) ^ 2 := by
    change b - (-b * (3 * (-(ω * c)) ^ 2 + 0) / (a - -(ω * c)) ^ 2) = _
    rw [show a - -(ω * c) = a + ω * c by ring]
    have heq : b * (a + ω * c) ^ 2 + b * (3 * (-(ω * c)) ^ 2 + 0) = b * (a - 2 * c) * (a - 2 * ω ^ 2 * c) := by
      ring_nf; simp only [h2]; ring
    rw [show b - -b * (3 * (-(ω * c)) ^ 2 + 0) / (a + ω * c) ^ 2 = (b * (a + ω * c) ^ 2 + b * (3 * (-(ω * c)) ^ 2 + 0)) / (a + ω * c) ^ 2 by
      rw [add_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 ha2)]; ring, heq]
  have h03 : yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 0 -
      yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 3 =
      b * (a - 2 * c) * (a - 2 * ω * c) / (a + ω ^ 2 * c) ^ 2 := by
    change b - (-b * (3 * (-(ω ^ 2 * c)) ^ 2 + 0) / (a - -(ω ^ 2 * c)) ^ 2) = _
    rw [show a - -(ω ^ 2 * c) = a + ω ^ 2 * c by ring]
    have heq : b * (a + ω ^ 2 * c) ^ 2 + b * (3 * (-(ω ^ 2 * c)) ^ 2 + 0) = b * (a - 2 * c) * (a - 2 * ω * c) := by
      ring_nf; simp only [h4, h2]; ring
    rw [show b - -b * (3 * (-(ω ^ 2 * c)) ^ 2 + 0) / (a + ω ^ 2 * c) ^ 2 = (b * (a + ω ^ 2 * c) ^ 2 + b * (3 * (-(ω ^ 2 * c)) ^ 2 + 0)) / (a + ω ^ 2 * c) ^ 2 by
      rw [add_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 ha3)]; ring, heq]
  have h12 : yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 1 -
      yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 2 =
      -3 * b * c ^ 2 * (1 - ω ^ 2) * a * (a - 2 * ω ^ 2 * c) / ((a + c) ^ 2 * (a + ω * c) ^ 2) := by
    change (-b * (3 * (-c) ^ 2 + 0) / (a - -c) ^ 2) - (-b * (3 * (-(ω * c)) ^ 2 + 0) / (a - -(ω * c)) ^ 2) = _
    rw [show a - -c = a + c by ring, show a - -(ω * c) = a + ω * c by ring,
      div_sub_div _ _ (pow_ne_zero 2 ha1) (pow_ne_zero 2 ha2)]
    congr 1; ring_nf; simp only [h4, h2]; ring
  have h13 : yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 1 -
      yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 3 =
      -3 * b * c ^ 2 * (1 - ω) * a * (a - 2 * ω * c) / ((a + c) ^ 2 * (a + ω ^ 2 * c) ^ 2) := by
    change (-b * (3 * (-c) ^ 2 + 0) / (a - -c) ^ 2) - (-b * (3 * (-(ω ^ 2 * c)) ^ 2 + 0) / (a - -(ω ^ 2 * c)) ^ 2) = _
    rw [show a - -c = a + c by ring, show a - -(ω ^ 2 * c) = a + ω ^ 2 * c by ring,
      div_sub_div _ _ (pow_ne_zero 2 ha1) (pow_ne_zero 2 ha3)]
    congr 1; ring_nf; simp only [h4, h2]; ring
  have h23 : yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 2 -
      yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 3 =
      -3 * b * c ^ 2 * (ω ^ 2 - ω) * a * (a - 2 * c) / ((a + ω * c) ^ 2 * (a + ω ^ 2 * c) ^ 2) := by
    change (-b * (3 * (-(ω * c)) ^ 2 + 0) / (a - -(ω * c)) ^ 2) - (-b * (3 * (-(ω ^ 2 * c)) ^ 2 + 0) / (a - -(ω ^ 2 * c)) ^ 2) = _
    rw [show a - -(ω * c) = a + ω * c by ring, show a - -(ω ^ 2 * c) = a + ω ^ 2 * c by ring,
      div_sub_div _ _ (pow_ne_zero 2 ha2) (pow_ne_zero 2 ha3)]
    congr 1; ring_nf; simp only [h5, h4, h2]; ring
  have h1mω2 : 1 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hω2_ne1.symm
  have h1mω : 1 - ω ≠ 0 := sub_ne_zero.mpr hω_ne1.symm
  have hω2mω : ω ^ 2 - ω ≠ 0 := sub_ne_zero.mpr hω_ne_ω2.symm
  constructor
  · intro hinj
    have hd : ∀ i j : Fin 4, i ≠ j →
        yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) i -
        yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) j ≠ 0 :=
      fun i j hij h => hij (hinj (sub_eq_zero.mp h))
    refine ⟨?_, ?_⟩
    · intro ha0
      have := hd 1 2 (by decide); rw [h12, ha0] at this; simp at this
    · intro ha8
      have hz : (a - 2 * c) * (a - 2 * ω * c) * (a - 2 * ω ^ 2 * c) = 0 := by
        rw [← hfac8, ha8]; ring
      rcases mul_eq_zero.mp hz with h12' | h3'
      · rcases mul_eq_zero.mp h12' with h1' | h2'
        · have := hd 0 2 (by decide); rw [h02, h1'] at this; simp at this
        · have := hd 0 1 (by decide); rw [h01, h2'] at this; simp at this
      · have := hd 0 1 (by decide); rw [h01, h3'] at this; simp at this
  · rintro ⟨ha0, ha8⟩ i j hij
    have hz : (a - 2 * c) * (a - 2 * ω * c) * (a - 2 * ω ^ 2 * c) ≠ 0 := by
      rw [← hfac8]; exact sub_ne_zero.mpr ha8
    have hs1 : a - 2 * c ≠ 0 := fun h => hz (by rw [h]; ring)
    have hs2 : a - 2 * ω * c ≠ 0 := fun h => hz (by rw [h]; ring)
    have hs3 : a - 2 * ω ^ 2 * c ≠ 0 := fun h => hz (by rw [h]; ring)
    have n01 : yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 0 -
        yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 1 ≠ 0 := by
      rw [h01]; exact div_ne_zero (mul_ne_zero (mul_ne_zero hb0 hs2) hs3) (pow_ne_zero 2 ha1)
    have n02 : yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 0 -
        yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 2 ≠ 0 := by
      rw [h02]; exact div_ne_zero (mul_ne_zero (mul_ne_zero hb0 hs1) hs3) (pow_ne_zero 2 ha2)
    have n03 : yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 0 -
        yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 3 ≠ 0 := by
      rw [h03]; exact div_ne_zero (mul_ne_zero (mul_ne_zero hb0 hs1) hs2) (pow_ne_zero 2 ha3)
    have n12 : yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 1 -
        yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 2 ≠ 0 := by
      rw [h12]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) hb0) (pow_ne_zero 2 hc0)) h1mω2) ha0) hs3)
        (mul_ne_zero (pow_ne_zero 2 ha1) (pow_ne_zero 2 ha2))
    have n13 : yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 1 -
        yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 3 ≠ 0 := by
      rw [h13]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) hb0) (pow_ne_zero 2 hc0)) h1mω) ha0) hs2)
        (mul_ne_zero (pow_ne_zero 2 ha1) (pow_ne_zero 2 ha3))
    have n23 : yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 2 -
        yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 3 ≠ 0 := by
      rw [h23]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) hb0) (pow_ne_zero 2 hc0)) hω2mω) ha0) hs1)
        (mul_ne_zero (pow_ne_zero 2 ha2) (pow_ne_zero 2 ha3))
    match i, j, hij with
    | 0, 0, _ | 1, 1, _ | 2, 2, _ | 3, 3, _ => rfl
    | 0, 1, h => exact absurd (sub_eq_zero.mpr h) n01
    | 1, 0, h => exact absurd (sub_eq_zero.mpr h.symm) n01
    | 0, 2, h => exact absurd (sub_eq_zero.mpr h) n02
    | 2, 0, h => exact absurd (sub_eq_zero.mpr h.symm) n02
    | 0, 3, h => exact absurd (sub_eq_zero.mpr h) n03
    | 3, 0, h => exact absurd (sub_eq_zero.mpr h.symm) n03
    | 1, 2, h => exact absurd (sub_eq_zero.mpr h) n12
    | 2, 1, h => exact absurd (sub_eq_zero.mpr h.symm) n12
    | 1, 3, h => exact absurd (sub_eq_zero.mpr h) n13
    | 3, 1, h => exact absurd (sub_eq_zero.mpr h.symm) n13
    | 2, 3, h => exact absurd (sub_eq_zero.mpr h) n23
    | 3, 2, h => exact absurd (sub_eq_zero.mpr h.symm) n23

private lemma cr_j0_eq (B c ω a b : ℂ) (hB : B ≠ 0) (hc : c ^ 3 = B)
    (hω : ω ^ 2 + ω + 1 = 0) (hb : b ^ 2 = a ^ 3 + B) (hb0 : b ≠ 0)
    (ha0 : a ≠ 0) (ha8 : a ^ 3 ≠ 8 * B) :
    let u := yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c))
    crossRatio (u 0) (u 1) (u 2) (u 3) = 1 / (1 + ω) := by
  obtain ⟨h2, h3, h4, h5, h6, _, _, _, _, h1pω⟩ := omega_props hω
  have hinj := (yTuple_j0_inj B c ω a b hB hc hω hb hb0).mpr ⟨ha0, ha8⟩
  have hprod : (a + c) * (a + ω * c) * (a + ω ^ 2 * c) ≠ 0 := by
    rw [← cube_roots_factor B c ω hc hω a, ← hb]; exact pow_ne_zero 2 hb0
  have ha1 : a + c ≠ 0 := fun h => hprod (by rw [h]; ring)
  have ha2 : a + ω * c ≠ 0 := fun h => hprod (by rw [h]; ring)
  have ha3 : a + ω ^ 2 * c ≠ 0 := fun h => hprod (by rw [h]; ring)
  have h02 : yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 0 -
      yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 2 ≠ 0 :=
    sub_ne_zero.mpr fun h => by have := hinj h; simp at this
  have h13 : yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 1 -
      yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 3 ≠ 0 :=
    sub_ne_zero.mpr fun h => by have := hinj h; simp at this
  dsimp only
  unfold crossRatio
  rw [div_eq_div_iff (mul_ne_zero h02 h13) h1pω]
  have e0 : yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 0 = b := rfl
  have e1 : yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 1 = -3 * b * c ^ 2 / (a + c) ^ 2 := by
    change -b * (3 * (-c) ^ 2 + 0) / (a - -c) ^ 2 = _; congr 1 <;> ring
  have e2 : yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 2 = -3 * b * ω ^ 2 * c ^ 2 / (a + ω * c) ^ 2 := by
    change -b * (3 * (-(ω * c)) ^ 2 + 0) / (a - -(ω * c)) ^ 2 = _; congr 1 <;> ring
  have e3 : yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) 3 = -3 * b * ω * c ^ 2 / (a + ω ^ 2 * c) ^ 2 := by
    change -b * (3 * (-(ω ^ 2 * c)) ^ 2 + 0) / (a - -(ω ^ 2 * c)) ^ 2 = _
    congr 1; · rw [show (-(ω ^ 2 * c)) ^ 2 = ω ^ 4 * c ^ 2 by ring, h4]; ring
    · ring
  rw [e0, e1, e2, e3]
  have hd1 := pow_ne_zero 2 ha1; have hd2 := pow_ne_zero 2 ha2; have hd3 := pow_ne_zero 2 ha3
  rw [show (b - -3 * b * c ^ 2 / (a + c) ^ 2) * (-3 * b * ω ^ 2 * c ^ 2 / (a + ω * c) ^ 2 - -3 * b * ω * c ^ 2 / (a + ω ^ 2 * c) ^ 2) =
        (b * ((a + c) ^ 2 + 3 * c ^ 2)) / (a + c) ^ 2 *
        ((-3 * b * ω ^ 2 * c ^ 2 * (a + ω ^ 2 * c) ^ 2 + 3 * b * ω * c ^ 2 * (a + ω * c) ^ 2) / ((a + ω * c) ^ 2 * (a + ω ^ 2 * c) ^ 2)) by
        congr 1
        · rw [mul_add, add_div, mul_div_cancel_right₀ _ hd1]; ring
        · rw [div_sub_div _ _ hd2 hd3]; congr 1; ring,
      show (b - -3 * b * ω ^ 2 * c ^ 2 / (a + ω * c) ^ 2) * (-3 * b * c ^ 2 / (a + c) ^ 2 - -3 * b * ω * c ^ 2 / (a + ω ^ 2 * c) ^ 2) =
        (b * ((a + ω * c) ^ 2 + 3 * ω ^ 2 * c ^ 2)) / (a + ω * c) ^ 2 *
        ((-3 * b * c ^ 2 * (a + ω ^ 2 * c) ^ 2 + 3 * b * ω * c ^ 2 * (a + c) ^ 2) / ((a + c) ^ 2 * (a + ω ^ 2 * c) ^ 2)) by
        congr 1
        · rw [mul_add, add_div, mul_div_cancel_right₀ _ hd2]; ring
        · rw [div_sub_div _ _ hd1 hd3]; congr 1; ring]
  rw [div_mul_div_comm, div_mul_div_comm,
      show (a + ω * c) ^ 2 * ((a + c) ^ 2 * (a + ω ^ 2 * c) ^ 2) = (a + c) ^ 2 * ((a + ω * c) ^ 2 * (a + ω ^ 2 * c) ^ 2) by ring,
      div_mul_eq_mul_div, one_mul]
  congr 1
  have h7 : ω ^ 7 = ω := by linear_combination (ω ^ 4 + ω) * h3
  have h8 : ω ^ 8 = -ω - 1 := by linear_combination (ω ^ 5 + ω ^ 2) * h3 + h2
  have h9 : ω ^ 9 = 1 := by linear_combination (ω ^ 6 + ω ^ 3 + 1) * h3
  ring_nf
  simp only [h7, h6, h5, h4, h3, h2]
  ring

private lemma perm_roots_j0 (B c ω e₁ e₂ e₃ : ℂ) (hB : B ≠ 0) (hc : c ^ 3 = B)
    (hω : ω ^ 2 + ω + 1 = 0)
    (hfac : ∀ x : ℂ, x ^ 3 + B = (x - e₁) * (x - e₂) * (x - e₃)) :
    ∃ τ : Equiv.Perm (Fin 3),
      ![e₁, e₂, e₃] = fun i => ![(-c), -(ω * c), -(ω ^ 2 * c)] (τ i) := by
  have hroot_mem : ∀ e : ℂ, e = e₁ ∨ e = e₂ ∨ e = e₃ →
      e = -c ∨ e = -(ω * c) ∨ e = -(ω ^ 2 * c) := by
    intro e he
    have h0 : e ^ 3 + B = 0 := by rw [hfac e]; rcases he with rfl | rfl | rfl <;> ring
    rw [cube_roots_factor B c ω hc hω e] at h0
    rcases mul_eq_zero.mp h0 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (by linear_combination h1)
      · exact Or.inr (Or.inl (by linear_combination h2))
    · exact Or.inr (Or.inr (by linear_combination h3))
  have hd_e : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ := by
    have hrep_abs : ∀ u w : ℂ, (∀ x : ℂ, x ^ 3 + B = (x - u) ^ 2 * (x - w)) → False := by
      intro u w hfu
      have h0 := hfu u; simp at h0
      have h1 := hfu (u + 1); have hm1 := hfu (u - 1); have h2 := hfu (u + 2)
      have hu2 : 3 * u ^ 2 = 0 := by linear_combination (h1 - hm1) / 2
      have hu0 : u = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination hu2 / 3)
      rw [hu0] at h0; simp at h0; exact hB h0
    refine ⟨fun h => hrep_abs e₁ e₃ (fun x => by rw [hfac x, h]; ring),
            fun h => hrep_abs e₁ e₂ (fun x => by rw [hfac x, h]; ring),
            fun h => hrep_abs e₂ e₁ (fun x => by rw [hfac x, h]; ring)⟩
  rcases hroot_mem e₁ (Or.inl rfl) with h1 | h1 | h1 <;>
  rcases hroot_mem e₂ (Or.inr (Or.inl rfl)) with h2 | h2 | h2 <;>
  rcases hroot_mem e₃ (Or.inr (Or.inr rfl)) with h3 | h3 | h3
  all_goals first
    | exact absurd (h1.trans h2.symm) hd_e.1
    | exact absurd (h1.trans h3.symm) hd_e.2.1
    | exact absurd (h2.trans h3.symm) hd_e.2.2
    | (refine ⟨Equiv.refl _, ?_⟩; funext i; fin_cases i <;> dsimp [Equiv.swap_apply_def] <;> (first | exact h1 | exact h2 | exact h3))
    | (refine ⟨Equiv.swap 1 2, ?_⟩; funext i; fin_cases i <;> dsimp [Equiv.swap_apply_def] <;> (first | exact h1 | exact h2 | exact h3))
    | (refine ⟨Equiv.swap 0 1, ?_⟩; funext i; fin_cases i <;> dsimp [Equiv.swap_apply_def] <;> (first | exact h1 | exact h2 | exact h3))
    | (refine ⟨Equiv.swap 0 2, ?_⟩; funext i; fin_cases i <;> dsimp [Equiv.swap_apply_def] <;> (first | exact h1 | exact h2 | exact h3))
    | (refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ?_⟩; funext i; fin_cases i <;> dsimp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] <;> (first | exact h1 | exact h2 | exact h3))
    | (refine ⟨Equiv.swap 0 2 * Equiv.swap 1 2, ?_⟩; funext i; fin_cases i <;> dsimp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] <;> (first | exact h1 | exact h2 | exact h3))

private lemma exists_sqrt_complex (z : ℂ) : ∃ b : ℂ, b ^ 2 = z := by
  exact IsAlgClosed.exists_pow_nat_eq z (n := 2) (by norm_num)

private lemma exists_cbrt_complex (z : ℂ) : ∃ c : ℂ, c ^ 3 = z := by
  exact IsAlgClosed.exists_pow_nat_eq z (n := 3) (by norm_num)

private lemma tendsto_natCast_inv_complex :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ε⁻¹
  refine ⟨max 1 N₀, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hN))
  have hNgt : ε⁻¹ < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hN))
  rw [dist_zero_right, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ < (ε⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr hε) hNgt
    _ = ε := inv_inv ε

private lemma not_all_mobius_of_A_ne_zero (A B e₁ e₂ e₃ : ℂ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hfac : ∀ x : ℂ, x ^ 3 + A * x + B = (x - e₁) * (x - e₂) * (x - e₃))
    (hA : A ≠ 0) :
    ¬ ∀ a₁ b₁ a₂ b₂ : ℂ,
      b₁ ^ 2 = a₁ ^ 3 + A * a₁ + B →
      Function.Injective (yTuple A a₁ b₁ e₁ e₂ e₃) →
      b₂ ^ 2 = a₂ ^ 3 + A * a₂ + B →
      Function.Injective (yTuple A a₂ b₂ e₁ e₂ e₃) →
      MobiusEquiv4 (yTuple A a₁ b₁ e₁ e₂ e₃) (yTuple A a₂ b₂ e₁ e₂ e₃) := by
  intro hall
  have hvieta : e₁ + e₂ + e₃ = 0 ∧ e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = A ∧ e₁ * e₂ * e₃ = -B := by
    have h0 := hfac 0; have h1 := hfac 1; have hm1 := hfac (-1)
    refine ⟨by linear_combination (h1 + hm1) / 2 - h0,
            by linear_combination -(h1 - hm1) / 2,
            by linear_combination h0⟩
  obtain ⟨hs1, hs2, hs3⟩ := hvieta
  have he_root : ∀ e, e = e₁ ∨ e = e₂ ∨ e = e₃ → e ^ 3 + A * e + B = 0 := by
    intro e he; rw [hfac e]; rcases he with rfl | rfl | rfl <;> ring
  have he_dist : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ := by
    have hdiscr : ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 = -(4 * A ^ 3 + 27 * B ^ 2) := by
      have hs1' : e₃ = -(e₁ + e₂) := by linear_combination hs1
      have hs2' : A = e₁ * e₂ + e₁ * e₃ + e₂ * e₃ := hs2.symm
      have hs3' : B = -(e₁ * e₂ * e₃) := by linear_combination hs3
      rw [hs2', hs3', hs1']; ring
    have hne : (e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃) ≠ 0 := by
      intro h0; rw [h0] at hdiscr; simp at hdiscr; exact hΔ (by linear_combination hdiscr)
    exact ⟨fun h => hne (by rw [h]; ring), fun h => hne (by rw [h]; ring),
      fun h => hne (by rw [h]; ring)⟩
  obtain ⟨he12, he13, he23⟩ := he_dist
  let f1 := 3 * e₁ ^ 2 + A
  let f2 := 3 * e₂ ^ 2 + A
  let f3 := 3 * e₃ ^ 2 + A
  have hf1_ne : f1 ≠ 0 := by
    have : f1 = (e₁ - e₂) * (e₁ - e₃) := by dsimp only [f1]; rw [← hs2]; linear_combination 2 * e₁ * hs1
    rw [this]; exact mul_ne_zero (sub_ne_zero.mpr he12) (sub_ne_zero.mpr he13)
  have hf2_ne : f2 ≠ 0 := by
    have : f2 = (e₂ - e₁) * (e₂ - e₃) := by dsimp only [f2]; rw [← hs2]; linear_combination 2 * e₂ * hs1
    rw [this]; exact mul_ne_zero (sub_ne_zero.mpr he12.symm) (sub_ne_zero.mpr he23)
  have hf3_ne : f3 ≠ 0 := by
    have : f3 = (e₃ - e₁) * (e₃ - e₂) := by dsimp only [f3]; rw [← hs2]; linear_combination 2 * e₃ * hs1
    rw [this]; exact mul_ne_zero (sub_ne_zero.mpr he13.symm) (sub_ne_zero.mpr he23.symm)
  let g : ℂ → Fin 4 → ℂ := fun a =>
    ![1, -f1 / (a - e₁) ^ 2, -f2 / (a - e₂) ^ 2, -f3 / (a - e₃) ^ 2]
  have hg_scale : ∀ a b : ℂ, yTuple A a b e₁ e₂ e₃ = fun i => b * g a i := by
    intro a b; funext i; fin_cases i <;> simp [yTuple, g, f1, f2, f3] <;> ring
  have hcr_scale : ∀ a b : ℂ, b ≠ 0 →
      crossRatio (yTuple A a b e₁ e₂ e₃ 0) (yTuple A a b e₁ e₂ e₃ 1)
        (yTuple A a b e₁ e₂ e₃ 2) (yTuple A a b e₁ e₂ e₃ 3) =
      crossRatio (g a 0) (g a 1) (g a 2) (g a 3) := by
    intro a b hb0
    rw [hg_scale a b]; unfold crossRatio
    have hmul : ∀ x y z w : ℂ,
        (b * x - b * y) * (b * z - b * w) = b ^ 2 * ((x - y) * (z - w)) := fun _ _ _ _ => by ring
    rw [hmul, hmul, mul_div_mul_left _ _ (pow_ne_zero 2 hb0)]
  have hbad : ∀ (i j : ℂ), (i = e₁ ∨ i = e₂ ∨ i = e₃) → (j = e₁ ∨ j = e₂ ∨ j = e₃) → i ≠ j →
      ∃ R : ℝ, ∀ N : ℕ, R < (N : ℝ) →
        -(3 * i ^ 2 + A) / ((N : ℂ) - i) ^ 2 ≠ -(3 * j ^ 2 + A) / ((N : ℂ) - j) ^ 2 := by
    intro i j _ hj hij
    let fi := 3 * i ^ 2 + A; let fj := 3 * j ^ 2 + A
    have hfj : fj ≠ 0 := by rcases hj with rfl | rfl | rfl <;> assumption
    let c2 := fi - fj; let c1 := 2 * (fj * i - fi * j); let c0 := fi * j ^ 2 - fj * i ^ 2
    by_cases hc2 : c2 = 0
    · have hfeq : fi = fj := sub_eq_zero.mp hc2
      have hc1 : c1 ≠ 0 := by
        dsimp only [c1]; rw [hfeq, show 2 * (fj * i - fj * j) = 2 * fj * (i - j) by ring]
        exact mul_ne_zero (mul_ne_zero (by norm_num) hfj) (sub_ne_zero.mpr hij)
      refine ⟨max (max ‖i‖ ‖j‖) (‖c0‖ / ‖c1‖) + 1, fun N hN heq => ?_⟩
      have hNi : (N : ℂ) - i ≠ 0 := by
        intro h0; have hn := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp h0)
        rw [Complex.norm_natCast] at hn
        linarith [le_trans (le_max_left ‖i‖ ‖j‖) (le_max_left _ (‖c0‖ / ‖c1‖))]
      have hNj : (N : ℂ) - j ≠ 0 := by
        intro h0; have hn := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp h0)
        rw [Complex.norm_natCast] at hn
        linarith [le_trans (le_max_right ‖i‖ ‖j‖) (le_max_left _ (‖c0‖ / ‖c1‖))]
      have hpoly : c1 * (N : ℂ) + c0 = 0 := by
        have hm := (div_eq_div_iff (pow_ne_zero 2 hNi) (pow_ne_zero 2 hNj)).mp heq
        have hz : c2 * (N : ℂ) ^ 2 + c1 * (N : ℂ) + c0 = 0 := by
          dsimp only [c2, c1, c0, fi, fj]; linear_combination -hm
        rwa [hc2, zero_mul, zero_add] at hz
      have h1pos : 0 < ‖c1‖ := norm_pos_iff.mpr hc1
      have hnorm : ‖c1‖ * (N : ℝ) = ‖c0‖ := by
        have : c1 * (N : ℂ) = -c0 := by linear_combination hpoly
        calc ‖c1‖ * (N : ℝ) = ‖c1 * (N : ℂ)‖ := by rw [← Complex.norm_natCast N, ← norm_mul]
          _ = ‖c0‖ := by rw [this, norm_neg]
      have hgt : ‖c0‖ / ‖c1‖ < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) (by linarith)
      linarith [(div_lt_iff₀ h1pos).mp hgt]
    · refine ⟨max (max ‖i‖ ‖j‖) (1 + (‖c1‖ + ‖c0‖) / ‖c2‖) + 1, fun N hN heq => ?_⟩
      have hNi : (N : ℂ) - i ≠ 0 := by
        intro h0; have hn := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp h0)
        rw [Complex.norm_natCast] at hn
        linarith [le_trans (le_max_left ‖i‖ ‖j‖) (le_max_left _ (1 + (‖c1‖ + ‖c0‖) / ‖c2‖))]
      have hNj : (N : ℂ) - j ≠ 0 := by
        intro h0; have hn := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp h0)
        rw [Complex.norm_natCast] at hn
        linarith [le_trans (le_max_right ‖i‖ ‖j‖) (le_max_left _ (1 + (‖c1‖ + ‖c0‖) / ‖c2‖))]
      have hpoly : c2 * (N : ℂ) ^ 2 + c1 * (N : ℂ) + c0 = 0 := by
        have hm := (div_eq_div_iff (pow_ne_zero 2 hNi) (pow_ne_zero 2 hNj)).mp heq
        dsimp only [c2, c1, c0, fi, fj]; linear_combination -hm
      have h2pos : 0 < ‖c2‖ := norm_pos_iff.mpr hc2
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
        linarith [le_trans (norm_nonneg i) (le_trans (le_max_left ‖i‖ ‖j‖)
          (le_max_left _ (1 + (‖c1‖ + ‖c0‖) / ‖c2‖)))]
      have hb1 : ‖c2‖ * (N : ℝ) ^ 2 ≤ (‖c1‖ + ‖c0‖) * (N : ℝ) := by
        have : c2 * (N : ℂ) ^ 2 = -(c1 * (N : ℂ) + c0) := by linear_combination hpoly
        calc ‖c2‖ * (N : ℝ) ^ 2 = ‖c2 * (N : ℂ) ^ 2‖ := by rw [norm_mul, norm_pow, Complex.norm_natCast]
          _ = ‖c1 * (N : ℂ) + c0‖ := by rw [this, norm_neg]
          _ ≤ ‖c1 * (N : ℂ)‖ + ‖c0‖ := norm_add_le _ _
          _ = ‖c1‖ * (N : ℝ) + ‖c0‖ := by rw [norm_mul, Complex.norm_natCast]
          _ ≤ ‖c1‖ * (N : ℝ) + ‖c0‖ * (N : ℝ) := by nlinarith [norm_nonneg c0]
          _ = (‖c1‖ + ‖c0‖) * (N : ℝ) := by ring
      have hgt : 1 + (‖c1‖ + ‖c0‖) / ‖c2‖ < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) (by linarith)
      have hdiv_lt : (‖c1‖ + ‖c0‖) / ‖c2‖ < (N : ℝ) := by linarith [hgt]
      have hmul_gt : ‖c1‖ + ‖c0‖ < ‖c2‖ * (N : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ h2pos).mp hdiv_lt
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      have hcmp : (‖c1‖ + ‖c0‖) * (N : ℝ) < (‖c2‖ * (N : ℝ)) * (N : ℝ) := mul_lt_mul_of_pos_right hmul_gt hNpos
      linarith [hb1]
  have hbig_inj : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℂ) ≠ e₁ ∧ (N : ℂ) ≠ e₂ ∧ (N : ℂ) ≠ e₃ ∧
      Function.Injective (g (N : ℂ)) := by
    obtain ⟨R12, hR12⟩ := hbad e₁ e₂ (Or.inl rfl) (Or.inr (Or.inl rfl)) he12
    obtain ⟨R13, hR13⟩ := hbad e₁ e₃ (Or.inl rfl) (Or.inr (Or.inr rfl)) he13
    obtain ⟨R23, hR23⟩ := hbad e₂ e₃ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) he23
    let R0 : ℝ := max (max (max R12 R13) R23) (max (max ‖e₁‖ ‖e₂‖) ‖e₃‖ + 1 + max (max ‖f1‖ ‖f2‖) ‖f3‖)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt R0
    refine ⟨N₀, fun N hN => ?_⟩
    have hNR : R0 < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN)
    have hgt_e : ∀ e, (e = e₁ ∨ e = e₂ ∨ e = e₃) → ‖e‖ + 1 + max (max ‖f1‖ ‖f2‖) ‖f3‖ < (N : ℝ) := by
      intro e he
      have : ‖e‖ ≤ max (max ‖e₁‖ ‖e₂‖) ‖e₃‖ := by
        rcases he with rfl | rfl | rfl
        · exact le_trans (le_max_left _ _) (le_max_left _ _)
        · exact le_trans (le_max_right _ _) (le_max_left _ _)
        · exact le_max_right _ _
      exact lt_of_le_of_lt (by linarith) (lt_of_le_of_lt (le_max_right _ _) hNR)
    have hne_i : ∀ e, (e = e₁ ∨ e = e₂ ∨ e = e₃) → (N : ℂ) ≠ e := by
      intro e he h0; have hn := congrArg (fun z : ℂ => ‖z‖) h0
      rw [Complex.norm_natCast] at hn
      linarith [hgt_e e he, le_trans (norm_nonneg f1) (le_trans (le_max_left ‖f1‖ ‖f2‖) (le_max_left (max ‖f1‖ ‖f2‖) ‖f3‖))]
    have h0_ne : ∀ e f, (e = e₁ ∨ e = e₂ ∨ e = e₃) → ‖f‖ ≤ max (max ‖f1‖ ‖f2‖) ‖f3‖ →
        (1 : ℂ) ≠ -f / ((N : ℂ) - e) ^ 2 := by
      intro e f he hf heq
      have hsub : 1 + ‖f‖ < ‖(N : ℂ) - e‖ := by
        have htri : ‖(N : ℂ)‖ - ‖e‖ ≤ ‖(N : ℂ) - e‖ := norm_sub_norm_le _ _
        rw [Complex.norm_natCast] at htri; linarith [hgt_e e he]
      have hpos : 0 < ‖(N : ℂ) - e‖ := by linarith [norm_nonneg f]
      have hlt : ‖-f / ((N : ℂ) - e) ^ 2‖ < 1 := by
        rw [norm_div, norm_neg, norm_pow, div_lt_one (pow_pos hpos 2)]
        nlinarith [norm_nonneg f]
      rw [← heq] at hlt; norm_num at hlt
    have hN12 : g (N : ℂ) 1 ≠ g (N : ℂ) 2 :=
      hR12 N (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hNR)
    have hN13 : g (N : ℂ) 1 ≠ g (N : ℂ) 3 :=
      hR13 N (lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hNR)
    have hN23 : g (N : ℂ) 2 ≠ g (N : ℂ) 3 :=
      hR23 N (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hNR)
    have h01' := h0_ne e₁ f1 (Or.inl rfl) (le_trans (le_max_left _ _) (le_max_left _ _))
    have h02' := h0_ne e₂ f2 (Or.inr (Or.inl rfl)) (le_trans (le_max_right _ _) (le_max_left _ _))
    have h03' := h0_ne e₃ f3 (Or.inr (Or.inr rfl)) (le_max_right _ _)
    refine ⟨hne_i e₁ (Or.inl rfl), hne_i e₂ (Or.inr (Or.inl rfl)), hne_i e₃ (Or.inr (Or.inr rfl)), ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact absurd hij h01' | exact absurd hij.symm h01'
      | exact absurd hij h02' | exact absurd hij.symm h02'
      | exact absurd hij h03' | exact absurd hij.symm h03'
      | exact absurd hij hN12 | exact absurd hij.symm hN12
      | exact absurd hij hN13 | exact absurd hij.symm hN13
      | exact absurd hij hN23 | exact absurd hij.symm hN23
  obtain ⟨N₀, hN₀⟩ := hbig_inj
  obtain ⟨b₀, hb₀⟩ := exists_sqrt_complex ((N₀ : ℂ) ^ 3 + A * (N₀ : ℂ) + B)
  have hinj_y : ∀ N : ℕ, N₀ ≤ N → ∀ b : ℂ, b ^ 2 = (N : ℂ) ^ 3 + A * (N : ℂ) + B →
      b ≠ 0 ∧ Function.Injective (yTuple A (N : ℂ) b e₁ e₂ e₃) := by
    intro N hN b hb
    have ⟨h1, h2, h3, hginj⟩ := hN₀ N hN
    have hbne : b ≠ 0 := by
      intro h0; rw [h0] at hb; simp at hb; rw [hfac (N : ℂ)] at hb
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2))
        (sub_ne_zero.mpr h3) hb.symm
    refine ⟨hbne, ?_⟩
    rw [hg_scale (N : ℂ) b]
    exact fun i j hij => hginj (mul_left_cancel₀ hbne hij)
  let J₀ := crJ (crossRatio (g (N₀ : ℂ) 0) (g (N₀ : ℂ) 1) (g (N₀ : ℂ) 2) (g (N₀ : ℂ) 3))
  have hconst : ∀ N : ℕ, N₀ ≤ N →
      crJ (crossRatio (g (N : ℂ) 0) (g (N : ℂ) 1) (g (N : ℂ) 2) (g (N : ℂ) 3)) = J₀ := by
    intro N hN
    obtain ⟨b, hb⟩ := exists_sqrt_complex ((N : ℂ) ^ 3 + A * (N : ℂ) + B)
    have ⟨hbne, hinj⟩ := hinj_y N hN b hb
    have ⟨hb₀_ne, hinj₀⟩ := hinj_y N₀ le_rfl b₀ hb₀
    have hm := hall (N : ℂ) b (N₀ : ℂ) b₀ hb hinj hb₀ hinj₀
    have hcr := crJ_mobius_invariant _ _ hinj hinj₀ hm
    rwa [hcr_scale (N : ℂ) b hbne, hcr_scale (N₀ : ℂ) b₀ hb₀_ne] at hcr
  have ht_inv : Tendsto (fun N : ℕ => (N : ℂ)⁻¹) atTop (nhds 0) := tendsto_natCast_inv_complex
  have ht_g_scaled : ∀ e f : ℂ,
      Tendsto (fun N : ℕ => (N : ℂ) ^ 2 * (-f / ((N : ℂ) - e) ^ 2)) atTop (nhds (-f)) := by
    intro e f
    have hsq : Tendsto (fun N : ℕ => -f / (1 - e * (N : ℂ)⁻¹) ^ 2) atTop (nhds (-f / (1 - e * 0) ^ 2)) :=
      tendsto_const_nhds.div ((tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_inv)).pow 2) (by norm_num)
    simp only [mul_zero, sub_zero, one_pow, div_one] at hsq
    refine hsq.congr' (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
  have ht_diff : ∀ ei ej fi fj : ℂ,
      Tendsto (fun N : ℕ => (N : ℂ) ^ 2 * (-fi / ((N : ℂ) - ei) ^ 2 - (-fj / ((N : ℂ) - ej) ^ 2)))
        atTop (nhds (fj - fi)) := by
    intro ei ej fi fj
    have h := (ht_g_scaled ei fi).sub (ht_g_scaled ej fj)
    rw [show -fi - -fj = fj - fi by ring] at h
    exact h.congr fun N => by ring
  have ht_g_zero : ∀ e f : ℂ, Tendsto (fun N : ℕ => -f / ((N : ℂ) - e) ^ 2) atTop (nhds 0) := by
    intro e f
    have h := (ht_g_scaled e f).mul (ht_inv.pow 2)
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] at h
    refine h.congr' (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
  by_cases hB : B = 0
  · have h0root : e₁ = 0 ∨ e₂ = 0 ∨ e₃ = 0 := by
      have : e₁ * e₂ * e₃ = 0 := by rw [hs3, hB, neg_zero]
      rcases mul_eq_zero.mp this with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    have hperm_lim : ∃ r₁ r₂ r₃ : ℂ,
        (∃ τ : Equiv.Perm (Fin 3), ![r₁, r₂, r₃] = fun i => ![e₁, e₂, e₃] (τ i)) ∧
        r₃ = 0 ∧ r₂ = -r₁ ∧ r₁ ≠ 0 := by
      rcases h0root with h1 | h2 | h3
      · exact ⟨e₂, e₃, e₁, ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
          funext i; fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]⟩,
          h1, by linear_combination hs1 - h1, fun h => he12 (h1.trans h.symm)⟩
      · exact ⟨e₁, e₃, e₂, ⟨Equiv.swap 1 2, by
          funext i; fin_cases i <;> simp [Equiv.swap_apply_def]⟩,
          h2, by linear_combination hs1 - h2, fun h => he12 (h.trans h2.symm)⟩
      · exact ⟨e₁, e₂, e₃, ⟨Equiv.refl _, by funext i; fin_cases i <;> simp⟩,
          h3, by linear_combination hs1 - h3, fun h => he13 (h.trans h3.symm)⟩
    obtain ⟨r₁, r₂, r₃, ⟨τ, hτ⟩, hr3, hr2, hr1⟩ := hperm_lim
    let gr : ℂ → Fin 4 → ℂ := fun a =>
      ![1, -(3 * r₁ ^ 2 + A) / (a - r₁) ^ 2, -(3 * r₂ ^ 2 + A) / (a - r₂) ^ 2,
        -(3 * r₃ ^ 2 + A) / (a - r₃) ^ 2]
    let σ4 : Equiv.Perm (Fin 4) :=
      { toFun := fun i => Fin.cases 0 (fun j => (τ j).succ) i
        invFun := fun i => Fin.cases 0 (fun j => (τ.symm j).succ) i
        left_inv := fun i => Fin.cases rfl (fun j => by simp) i
        right_inv := fun i => Fin.cases rfl (fun j => by simp) i }
    have hgr_eq : ∀ a : ℂ, ∀ i : Fin 4, gr a i = g a (σ4 i) := by
      intro a i; fin_cases i
      · rfl
      · have h0 := congrFun hτ 0; simp only [Matrix.cons_val_zero] at h0
        change -(3 * r₁ ^ 2 + A) / (a - r₁) ^ 2 = g a (τ 0).succ
        rw [h0]; generalize τ 0 = k; fin_cases k <;> rfl
      · have h1 : r₂ = ![e₁, e₂, e₃] (τ 1) := congrFun hτ 1
        change -(3 * r₂ ^ 2 + A) / (a - r₂) ^ 2 = g a (τ 1).succ
        rw [h1]; generalize τ 1 = k; fin_cases k <;> rfl
      · have h2 := congrFun hτ 2; simp only [Matrix.cons_val] at h2
        change -(3 * r₃ ^ 2 + A) / (a - r₃) ^ 2 = g a (τ 2).succ
        rw [h2]; generalize τ 2 = k; fin_cases k <;> rfl
    have hcr_perm : ∀ N : ℕ, N₀ ≤ N →
        crJ (crossRatio (gr (N : ℂ) 0) (gr (N : ℂ) 1) (gr (N : ℂ) 2) (gr (N : ℂ) 3)) = J₀ := by
      intro N hN
      rw [hgr_eq (N : ℂ) 0, hgr_eq (N : ℂ) 1, hgr_eq (N : ℂ) 2, hgr_eq (N : ℂ) 3,
        crJ_crossRatio_perm _ (hN₀ N hN).2.2.2 σ4, hconst N hN]
    have hA_eq : A = -r₁ ^ 2 := by
      have hr1_eq : r₁ = e₁ ∨ r₁ = e₂ ∨ r₁ = e₃ := by
        have := congrFun hτ 0; simp only [Matrix.cons_val_zero] at this
        rw [this]; generalize τ 0 = k; fin_cases k <;> simp
      have h0 : r₁ ^ 3 + A * r₁ = 0 := by
        have := he_root r₁ hr1_eq; rwa [hB, add_zero] at this
      linear_combination (mul_eq_zero.mp (by linear_combination h0 : r₁ * (r₁ ^ 2 + A) = 0)).resolve_left hr1
    have hfr1 : 3 * r₁ ^ 2 + A = 2 * r₁ ^ 2 := by linear_combination hA_eq
    have hfr2 : 3 * r₂ ^ 2 + A = 2 * r₁ ^ 2 := by rw [hr2]; linear_combination hfr1
    have hfr3 : 3 * r₃ ^ 2 + A = -r₁ ^ 2 := by rw [hr3]; linear_combination hA_eq
    have hlim_cr : Tendsto (fun N : ℕ =>
        crossRatio (gr (N : ℂ) 0) (gr (N : ℂ) 1) (gr (N : ℂ) 2) (gr (N : ℂ) 3)) atTop (nhds 1) := by
      have hnum : Tendsto (fun N : ℕ =>
          (1 - gr (N : ℂ) 1) * ((N : ℂ) ^ 2 * (gr (N : ℂ) 2 - gr (N : ℂ) 3)))
          atTop (nhds ((1 - 0) * ((3 * r₃ ^ 2 + A) - (3 * r₂ ^ 2 + A)))) :=
        (tendsto_const_nhds.sub (ht_g_zero r₁ (3 * r₁ ^ 2 + A))).mul
          (ht_diff r₂ r₃ (3 * r₂ ^ 2 + A) (3 * r₃ ^ 2 + A))
      have hden : Tendsto (fun N : ℕ =>
          (1 - gr (N : ℂ) 2) * ((N : ℂ) ^ 2 * (gr (N : ℂ) 1 - gr (N : ℂ) 3)))
          atTop (nhds ((1 - 0) * ((3 * r₃ ^ 2 + A) - (3 * r₁ ^ 2 + A)))) :=
        (tendsto_const_nhds.sub (ht_g_zero r₂ (3 * r₂ ^ 2 + A))).mul
          (ht_diff r₁ r₃ (3 * r₁ ^ 2 + A) (3 * r₃ ^ 2 + A))
      rw [hfr2, hfr3] at hnum; rw [hfr1, hfr3] at hden
      have hdne : (1 - 0) * (-r₁ ^ 2 - 2 * r₁ ^ 2) ≠ 0 := by
        rw [show (1 - 0) * (-r₁ ^ 2 - 2 * r₁ ^ 2) = -3 * r₁ ^ 2 by ring]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hr1)
      have hq := hnum.div hden hdne
      rw [div_self hdne] at hq
      refine hq.congr' (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have hN0 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
      dsimp only [crossRatio, gr]
      have hg0' : (![1, -(3 * r₁ ^ 2 + A) / ((N : ℂ) - r₁) ^ 2,
          -(3 * r₂ ^ 2 + A) / ((N : ℂ) - r₂) ^ 2, -(3 * r₃ ^ 2 + A) / ((N : ℂ) - r₃) ^ 2] : Fin 4 → ℂ) 0 = 1 := rfl
      rw [hg0']
      calc (1 - -(3 * r₁ ^ 2 + A) / ((N : ℂ) - r₁) ^ 2) *
              ((N : ℂ) ^ 2 * (-(3 * r₂ ^ 2 + A) / ((N : ℂ) - r₂) ^ 2 - -(3 * r₃ ^ 2 + A) / ((N : ℂ) - r₃) ^ 2)) /
            ((1 - -(3 * r₂ ^ 2 + A) / ((N : ℂ) - r₂) ^ 2) *
              ((N : ℂ) ^ 2 * (-(3 * r₁ ^ 2 + A) / ((N : ℂ) - r₁) ^ 2 - -(3 * r₃ ^ 2 + A) / ((N : ℂ) - r₃) ^ 2)))
          = ((N : ℂ) ^ 2 * ((1 - -(3 * r₁ ^ 2 + A) / ((N : ℂ) - r₁) ^ 2) *
              (-(3 * r₂ ^ 2 + A) / ((N : ℂ) - r₂) ^ 2 - -(3 * r₃ ^ 2 + A) / ((N : ℂ) - r₃) ^ 2))) /
            ((N : ℂ) ^ 2 * ((1 - -(3 * r₂ ^ 2 + A) / ((N : ℂ) - r₂) ^ 2) *
              (-(3 * r₁ ^ 2 + A) / ((N : ℂ) - r₁) ^ 2 - -(3 * r₃ ^ 2 + A) / ((N : ℂ) - r₃) ^ 2))) := by
              congr 1 <;> ring
        _ = _ := mul_div_mul_left _ _ hN0
    have hnum_j : Tendsto (fun N : ℕ =>
        256 * ((crossRatio (gr (N : ℂ) 0) (gr (N : ℂ) 1) (gr (N : ℂ) 2) (gr (N : ℂ) 3)) ^ 2 -
          crossRatio (gr (N : ℂ) 0) (gr (N : ℂ) 1) (gr (N : ℂ) 2) (gr (N : ℂ) 3) + 1) ^ 3)
        atTop (nhds 256) := by
      have h := ((((hlim_cr.pow 2).sub hlim_cr).add (tendsto_const_nhds (x := (1 : ℂ)))).pow 3).const_mul (256 : ℂ)
      rw [show (256 : ℂ) * ((1 : ℂ) ^ 2 - 1 + 1) ^ 3 = 256 by norm_num] at h
      exact h
    have hprod_j : Tendsto (fun N : ℕ =>
        J₀ * ((crossRatio (gr (N : ℂ) 0) (gr (N : ℂ) 1) (gr (N : ℂ) 2) (gr (N : ℂ) 3)) ^ 2 *
          (crossRatio (gr (N : ℂ) 0) (gr (N : ℂ) 1) (gr (N : ℂ) 2) (gr (N : ℂ) 3) - 1) ^ 2))
        atTop (nhds 0) := by
      have h := ((hlim_cr.pow 2).mul ((hlim_cr.sub (tendsto_const_nhds (x := (1 : ℂ)))).pow 2)).const_mul J₀
      rw [show J₀ * ((1 : ℂ) ^ 2 * (1 - 1) ^ 2) = 0 by ring] at h
      exact h
    have hev : (fun N : ℕ =>
        256 * ((crossRatio (gr (N : ℂ) 0) (gr (N : ℂ) 1) (gr (N : ℂ) 2) (gr (N : ℂ) 3)) ^ 2 -
          crossRatio (gr (N : ℂ) 0) (gr (N : ℂ) 1) (gr (N : ℂ) 2) (gr (N : ℂ) 3) + 1) ^ 3) =ᶠ[atTop]
        (fun N : ℕ =>
        J₀ * ((crossRatio (gr (N : ℂ) 0) (gr (N : ℂ) 1) (gr (N : ℂ) 2) (gr (N : ℂ) 3)) ^ 2 *
          (crossRatio (gr (N : ℂ) 0) (gr (N : ℂ) 1) (gr (N : ℂ) 2) (gr (N : ℂ) 3) - 1) ^ 2)) := by
      refine eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
      have hgr_inj : Function.Injective (gr (N : ℂ)) := fun i j hij =>
        σ4.injective ((hN₀ N hN).2.2.2 (by rwa [← hgr_eq, ← hgr_eq]))
      have d01 : gr (N : ℂ) 0 - gr (N : ℂ) 1 ≠ 0 := sub_ne_zero.mpr fun h => by have := hgr_inj h; simp at this
      have d02 : gr (N : ℂ) 0 - gr (N : ℂ) 2 ≠ 0 := sub_ne_zero.mpr fun h => by have := hgr_inj h; simp at this
      have d03 : gr (N : ℂ) 0 - gr (N : ℂ) 3 ≠ 0 := sub_ne_zero.mpr fun h => by have := hgr_inj h; simp at this
      have d12 : gr (N : ℂ) 1 - gr (N : ℂ) 2 ≠ 0 := sub_ne_zero.mpr fun h => by have := hgr_inj h; simp at this
      have d13 : gr (N : ℂ) 1 - gr (N : ℂ) 3 ≠ 0 := sub_ne_zero.mpr fun h => by have := hgr_inj h; simp at this
      have d23 : gr (N : ℂ) 2 - gr (N : ℂ) 3 ≠ 0 := sub_ne_zero.mpr fun h => by have := hgr_inj h; simp at this
      have h0 : crossRatio (gr (N : ℂ) 0) (gr (N : ℂ) 1) (gr (N : ℂ) 2) (gr (N : ℂ) 3) ≠ 0 :=
        div_ne_zero (mul_ne_zero d01 d23) (mul_ne_zero d02 d13)
      have h1 : crossRatio (gr (N : ℂ) 0) (gr (N : ℂ) 1) (gr (N : ℂ) 2) (gr (N : ℂ) 3) - 1 ≠ 0 := by
        unfold crossRatio; rw [div_sub_one (mul_ne_zero d02 d13)]
        exact div_ne_zero (by
          rw [show (gr (N : ℂ) 0 - gr (N : ℂ) 1) * (gr (N : ℂ) 2 - gr (N : ℂ) 3) -
                (gr (N : ℂ) 0 - gr (N : ℂ) 2) * (gr (N : ℂ) 1 - gr (N : ℂ) 3) =
                -(gr (N : ℂ) 0 - gr (N : ℂ) 3) * (gr (N : ℂ) 1 - gr (N : ℂ) 2) by ring]
          exact mul_ne_zero (neg_ne_zero.mpr d03) d12) (mul_ne_zero d02 d13)
      exact (div_eq_iff (mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 h1))).mp (hcr_perm N hN)
    have h0_eq : (256 : ℂ) = 0 := tendsto_nhds_unique hnum_j (hprod_j.congr' hev.symm)
    norm_num at h0_eq
  · have he1_ne : e₁ ≠ 0 := fun h => hB (by rw [h] at hs3; simp at hs3; exact hs3)
    have he2_ne : e₂ ≠ 0 := fun h => hB (by rw [h] at hs3; simp at hs3; exact hs3)
    have hd32 : f3 - f2 = -3 * (e₃ - e₂) * e₁ := by
      dsimp only [f3, f2]; linear_combination 3 * (e₃ - e₂) * hs1
    have hd31 : f3 - f1 = -3 * (e₃ - e₁) * e₂ := by
      dsimp only [f3, f1]; linear_combination 3 * (e₃ - e₁) * hs1
    have hd32_ne : f3 - f2 ≠ 0 := by
      rw [hd32]; exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr he23.symm)) he1_ne
    have hd31_ne : f3 - f1 ≠ 0 := by
      rw [hd31]; exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr he13.symm)) he2_ne
    let T : ℕ → ℂ := fun N => crossRatio (g (N : ℂ) 0) (g (N : ℂ) 1) (g (N : ℂ) 2) (g (N : ℂ) 3)
    let t_inf : ℂ := (f3 - f2) / (f3 - f1)
    let p_num : ℂ → ℂ := fun z =>
      (1 + f1 * z ^ 2 / (1 - e₁ * z) ^ 2) * (f3 / (1 - e₃ * z) ^ 2 - f2 / (1 - e₂ * z) ^ 2)
    let p_den : ℂ → ℂ := fun z =>
      (1 + f2 * z ^ 2 / (1 - e₂ * z) ^ 2) * (f3 / (1 - e₃ * z) ^ 2 - f1 / (1 - e₁ * z) ^ 2)
    have hT_eq : ∀ N : ℕ, 1 ≤ N → (N : ℂ) ≠ e₁ → (N : ℂ) ≠ e₂ → (N : ℂ) ≠ e₃ →
        T N = p_num ((N : ℂ)⁻¹) / p_den ((N : ℂ)⁻¹) := by
      intro N hN h1 h2 h3
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub1 : (N : ℂ) - e₁ ≠ 0 := sub_ne_zero.mpr h1
      have hsub2 : (N : ℂ) - e₂ ≠ 0 := sub_ne_zero.mpr h2
      have hsub3 : (N : ℂ) - e₃ ≠ 0 := sub_ne_zero.mpr h3
      have hz1 : 1 - e₁ * (N : ℂ)⁻¹ ≠ 0 := by
        rw [show 1 - e₁ * (N : ℂ)⁻¹ = ((N : ℂ) - e₁) / (N : ℂ) by field_simp [hN0]]
        exact div_ne_zero hsub1 hN0
      have hz2 : 1 - e₂ * (N : ℂ)⁻¹ ≠ 0 := by
        rw [show 1 - e₂ * (N : ℂ)⁻¹ = ((N : ℂ) - e₂) / (N : ℂ) by field_simp [hN0]]
        exact div_ne_zero hsub2 hN0
      have hz3 : 1 - e₃ * (N : ℂ)⁻¹ ≠ 0 := by
        rw [show 1 - e₃ * (N : ℂ)⁻¹ = ((N : ℂ) - e₃) / (N : ℂ) by field_simp [hN0]]
        exact div_ne_zero hsub3 hN0
      dsimp only [T, crossRatio, g, p_num, p_den, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show (1 - -f1 / ((N : ℂ) - e₁) ^ 2) = 1 + f1 * (N : ℂ)⁻¹ ^ 2 / (1 - e₁ * (N : ℂ)⁻¹) ^ 2 by
            field_simp [hN0, hsub1, hz1]; ring,
          show (1 - -f2 / ((N : ℂ) - e₂) ^ 2) = 1 + f2 * (N : ℂ)⁻¹ ^ 2 / (1 - e₂ * (N : ℂ)⁻¹) ^ 2 by
            field_simp [hN0, hsub2, hz2]; ring,
          show (-f2 / ((N : ℂ) - e₂) ^ 2 - -f3 / ((N : ℂ) - e₃) ^ 2) =
            (N : ℂ)⁻¹ ^ 2 * (f3 / (1 - e₃ * (N : ℂ)⁻¹) ^ 2 - f2 / (1 - e₂ * (N : ℂ)⁻¹) ^ 2) by
            field_simp [hN0, hsub2, hsub3, hz2, hz3]; ring,
          show (-f1 / ((N : ℂ) - e₁) ^ 2 - -f3 / ((N : ℂ) - e₃) ^ 2) =
            (N : ℂ)⁻¹ ^ 2 * (f3 / (1 - e₃ * (N : ℂ)⁻¹) ^ 2 - f1 / (1 - e₁ * (N : ℂ)⁻¹) ^ 2) by
            field_simp [hN0, hsub1, hsub3, hz1, hz3]; ring]
      field_simp [pow_ne_zero 2 (inv_ne_zero hN0)]
    have hp_num_lim : Tendsto (fun N : ℕ => p_num ((N : ℂ)⁻¹)) atTop (nhds (f3 - f2)) := by
      have h1 : Tendsto (fun N : ℕ => 1 + f1 * (N : ℂ)⁻¹ ^ 2 / (1 - e₁ * (N : ℂ)⁻¹) ^ 2) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul (ht_inv.pow 2)).div
          ((tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_inv)).pow 2) (by norm_num))
      have h2 : Tendsto (fun N : ℕ => f3 / (1 - e₃ * (N : ℂ)⁻¹) ^ 2 - f2 / (1 - e₂ * (N : ℂ)⁻¹) ^ 2)
          atTop (nhds (f3 - f2)) := by
        have ht3 : Tendsto (fun N : ℕ => f3 / (1 - e₃ * (N : ℂ)⁻¹) ^ 2) atTop (nhds (f3 / (1 - e₃ * 0) ^ 2)) :=
          tendsto_const_nhds.div ((tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_inv)).pow 2) (by norm_num)
        have ht2 : Tendsto (fun N : ℕ => f2 / (1 - e₂ * (N : ℂ)⁻¹) ^ 2) atTop (nhds (f2 / (1 - e₂ * 0) ^ 2)) :=
          tendsto_const_nhds.div ((tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_inv)).pow 2) (by norm_num)
        simpa using ht3.sub ht2
      simpa [p_num] using h1.mul h2
    have hp_den_lim : Tendsto (fun N : ℕ => p_den ((N : ℂ)⁻¹)) atTop (nhds (f3 - f1)) := by
      have h1 : Tendsto (fun N : ℕ => 1 + f2 * (N : ℂ)⁻¹ ^ 2 / (1 - e₂ * (N : ℂ)⁻¹) ^ 2) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul (ht_inv.pow 2)).div
          ((tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_inv)).pow 2) (by norm_num))
      have h2 : Tendsto (fun N : ℕ => f3 / (1 - e₃ * (N : ℂ)⁻¹) ^ 2 - f1 / (1 - e₁ * (N : ℂ)⁻¹) ^ 2)
          atTop (nhds (f3 - f1)) := by
        have ht3 : Tendsto (fun N : ℕ => f3 / (1 - e₃ * (N : ℂ)⁻¹) ^ 2) atTop (nhds (f3 / (1 - e₃ * 0) ^ 2)) :=
          tendsto_const_nhds.div ((tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_inv)).pow 2) (by norm_num)
        have ht1 : Tendsto (fun N : ℕ => f1 / (1 - e₁ * (N : ℂ)⁻¹) ^ 2) atTop (nhds (f1 / (1 - e₁ * 0) ^ 2)) :=
          tendsto_const_nhds.div ((tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_inv)).pow 2) (by norm_num)
        simpa using ht3.sub ht1
      simpa [p_den] using h1.mul h2
    have hT_lim : Tendsto T atTop (nhds t_inf) :=
      (hp_num_lim.div hp_den_lim hd31_ne).congr' (eventually_atTop.mpr ⟨max 1 N₀, fun N hN => by
        have ⟨h1, h2, h3, _⟩ := hN₀ N (le_trans (le_max_right _ _) hN)
        exact (hT_eq N (le_trans (le_max_left _ _) hN) h1 h2 h3).symm⟩)
    have hf_e : ∀ e, e ^ 3 + A * e + B = 0 → (3 * e ^ 2 + A) * e = -2 * A * e - 3 * B :=
      fun e he => by linear_combination 3 * he
    have hdiff_lim : ∀ ei ej fi fj : ℂ,
        fi = 3 * ei ^ 2 + A → fj = 3 * ej ^ 2 + A →
        ei ^ 3 + A * ei + B = 0 → ej ^ 3 + A * ej + B = 0 →
        Tendsto (fun N : ℕ => (N : ℂ) * ((fi / (1 - ei * (N : ℂ)⁻¹) ^ 2 - fj / (1 - ej * (N : ℂ)⁻¹) ^ 2) - (fi - fj)))
          atTop (nhds (-4 * A * (ei - ej))) := by
      intro ei ej fi fj hfi hfj hei hej
      have hterm : ∀ e f : ℂ,
          Tendsto (fun N : ℕ => (N : ℂ) * (f / (1 - e * (N : ℂ)⁻¹) ^ 2 - f)) atTop (nhds (2 * f * e)) := by
        intro e f
        have h : Tendsto (fun N : ℕ => f * e * (2 - e * (N : ℂ)⁻¹) / (1 - e * (N : ℂ)⁻¹) ^ 2)
            atTop (nhds (f * e * (2 - e * 0) / (1 - e * 0) ^ 2)) :=
          (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_inv))).div
            ((tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_inv)).pow 2) (by norm_num)
        rw [show f * e * (2 - e * 0) / (1 - e * 0) ^ 2 = 2 * f * e by ring] at h
        refine h.congr' (eventually_atTop.mpr ⟨max 1 (Nat.ceil ‖e‖ + 1), fun N hN => ?_⟩)
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hNe : (N : ℂ) - e ≠ 0 := by
          intro h0
          have hgt : Nat.ceil ‖e‖ + 1 ≤ N := le_trans (le_max_right _ _) hN
          have : ‖e‖ < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil ‖e‖ < N))
          have hNnorm := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp h0)
          rw [Complex.norm_natCast] at hNnorm; linarith
        have hz : 1 - e * (N : ℂ)⁻¹ ≠ 0 := by
          rw [show 1 - e * (N : ℂ)⁻¹ = ((N : ℂ) - e) / (N : ℂ) by field_simp [hN0]]
          exact div_ne_zero hNe hN0
        field_simp [hN0, hz]; ring
      have hs := (hterm ei fi).sub (hterm ej fj)
      rw [show 2 * fi * ei - 2 * fj * ej = -4 * A * (ei - ej) by
        rw [hfi, hfj]; linear_combination 2 * hf_e ei hei - 2 * hf_e ej hej] at hs
      exact hs.congr fun N => by ring
    have hD32 := hdiff_lim e₃ e₂ f3 f2 rfl rfl (he_root e₃ (Or.inr (Or.inr rfl))) (he_root e₂ (Or.inr (Or.inl rfl)))
    have hD31 := hdiff_lim e₃ e₁ f3 f1 rfl rfl (he_root e₃ (Or.inr (Or.inr rfl))) (he_root e₁ (Or.inl rfl))
    have hzero_sq : ∀ e f : ℂ,
        Tendsto (fun N : ℕ => (N : ℂ) * (f * (N : ℂ)⁻¹ ^ 2 / (1 - e * (N : ℂ)⁻¹) ^ 2)) atTop (nhds 0) := by
      intro e f
      have h : Tendsto (fun N : ℕ => f * (N : ℂ)⁻¹ / (1 - e * (N : ℂ)⁻¹) ^ 2)
          atTop (nhds (f * 0 / (1 - e * 0) ^ 2)) :=
        (tendsto_const_nhds.mul ht_inv).div
          ((tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_inv)).pow 2) (by norm_num)
      simp only [mul_zero, zero_div] at h
      refine h.congr' (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hN0]
    have hnum_d : Tendsto (fun N : ℕ => (N : ℂ) * (p_num ((N : ℂ)⁻¹) - (f3 - f2)))
        atTop (nhds (-4 * A * (e₃ - e₂))) := by
      have h1 : Tendsto (fun N : ℕ => 1 + f1 * (N : ℂ)⁻¹ ^ 2 / (1 - e₁ * (N : ℂ)⁻¹) ^ 2) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul (ht_inv.pow 2)).div
          ((tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_inv)).pow 2) (by norm_num))
      have hs := (h1.mul hD32).add (tendsto_const_nhds.mul (hzero_sq e₁ f1) :
        Tendsto (fun N : ℕ => (f3 - f2) * ((N : ℂ) * (f1 * (N : ℂ)⁻¹ ^ 2 / (1 - e₁ * (N : ℂ)⁻¹) ^ 2))) _ _)
      simp only [one_mul, mul_zero, add_zero] at hs
      exact hs.congr fun N => by dsimp only [p_num]; ring
    have hden_d : Tendsto (fun N : ℕ => (N : ℂ) * (p_den ((N : ℂ)⁻¹) - (f3 - f1)))
        atTop (nhds (-4 * A * (e₃ - e₁))) := by
      have h1 : Tendsto (fun N : ℕ => 1 + f2 * (N : ℂ)⁻¹ ^ 2 / (1 - e₂ * (N : ℂ)⁻¹) ^ 2) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul (ht_inv.pow 2)).div
          ((tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_inv)).pow 2) (by norm_num))
      have hs := (h1.mul hD31).add (tendsto_const_nhds.mul (hzero_sq e₂ f2) :
        Tendsto (fun N : ℕ => (f3 - f1) * ((N : ℂ) * (f2 * (N : ℂ)⁻¹ ^ 2 / (1 - e₂ * (N : ℂ)⁻¹) ^ 2))) _ _)
      simp only [one_mul, mul_zero, add_zero] at hs
      exact hs.congr fun N => by dsimp only [p_den]; ring
    let L : ℂ := ((f3 - f1) * (-4 * A * (e₃ - e₂)) - (f3 - f2) * (-4 * A * (e₃ - e₁))) / (f3 - f1) ^ 2
    have hL_ne : L ≠ 0 := by
      dsimp only [L]
      rw [show (f3 - f1) * (-4 * A * (e₃ - e₂)) - (f3 - f2) * (-4 * A * (e₃ - e₁)) =
            12 * A * (e₃ - e₂) * (e₃ - e₁) * (e₂ - e₁) by rw [hd31, hd32]; ring]
      exact div_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA)
          (sub_ne_zero.mpr he23.symm)) (sub_ne_zero.mpr he13.symm)) (sub_ne_zero.mpr he12.symm))
        (pow_ne_zero 2 hd31_ne)
    have hslope_lim : Tendsto (fun N : ℕ => (N : ℂ) * (T N - t_inf)) atTop (nhds L) := by
      have hq := (((tendsto_const_nhds (x := f3 - f1)).mul hnum_d).sub
          ((tendsto_const_nhds (x := f3 - f2)).mul hden_d)).div
        (hp_den_lim.mul (tendsto_const_nhds (x := f3 - f1))) (mul_ne_zero hd31_ne hd31_ne)
      rw [show ((f3 - f1) * (-4 * A * (e₃ - e₂)) - (f3 - f2) * (-4 * A * (e₃ - e₁))) /
            ((f3 - f1) * (f3 - f1)) = L by dsimp only [L]; ring] at hq
      refine hq.congr' (eventually_atTop.mpr ⟨max 1 N₀, fun N hN => ?_⟩)
      have ⟨h1, h2, h3, hginj⟩ := hN₀ N (le_trans (le_max_right _ _) hN)
      have hT := hT_eq N (le_trans (le_max_left _ _) hN) h1 h2 h3
      have hd_ne : p_den ((N : ℂ)⁻¹) ≠ 0 := by
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsub1 : (N : ℂ) - e₁ ≠ 0 := sub_ne_zero.mpr h1
        have hsub2 : (N : ℂ) - e₂ ≠ 0 := sub_ne_zero.mpr h2
        have hsub3 : (N : ℂ) - e₃ ≠ 0 := sub_ne_zero.mpr h3
        have hz1 : 1 - e₁ * (N : ℂ)⁻¹ ≠ 0 := by
          rw [show 1 - e₁ * (N : ℂ)⁻¹ = ((N : ℂ) - e₁) / (N : ℂ) by field_simp [hN0]]
          exact div_ne_zero hsub1 hN0
        have hz2 : 1 - e₂ * (N : ℂ)⁻¹ ≠ 0 := by
          rw [show 1 - e₂ * (N : ℂ)⁻¹ = ((N : ℂ) - e₂) / (N : ℂ) by field_simp [hN0]]
          exact div_ne_zero hsub2 hN0
        have hz3 : 1 - e₃ * (N : ℂ)⁻¹ ≠ 0 := by
          rw [show 1 - e₃ * (N : ℂ)⁻¹ = ((N : ℂ) - e₃) / (N : ℂ) by field_simp [hN0]]
          exact div_ne_zero hsub3 hN0
        have hd02 : g (N : ℂ) 0 - g (N : ℂ) 2 ≠ 0 := sub_ne_zero.mpr fun h => by have := hginj h; simp at this
        have hd13' : g (N : ℂ) 1 - g (N : ℂ) 3 ≠ 0 := sub_ne_zero.mpr fun h => by have := hginj h; simp at this
        have hprod : (g (N : ℂ) 0 - g (N : ℂ) 2) * (g (N : ℂ) 1 - g (N : ℂ) 3) =
            (N : ℂ)⁻¹ ^ 2 * p_den ((N : ℂ)⁻¹) := by
          simp only [g, p_den, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          field_simp [hN0, hsub1, hsub2, hsub3, hz1, hz2, hz3]; ring
        intro h0; rw [h0, mul_zero] at hprod; exact mul_ne_zero hd02 hd13' hprod
      simp only [Pi.div_apply]; rw [hT]; dsimp only [t_inf]; field_simp [hd_ne, hd31_ne]; ring
    let Q : Polynomial ℂ :=
      Polynomial.C 256 * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
        Polynomial.C J₀ * Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have h1 : ((Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℂ) ^ 3).coeff 6 = 1 := by
        rw [show (Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℂ) ^ 3 =
              Polynomial.X ^ 6 - 3 * Polynomial.X ^ 5 + 6 * Polynomial.X ^ 4 -
              7 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 - 3 * Polynomial.X + 1 by ring]
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      have h2 : (Polynomial.X ^ 2 * (Polynomial.X - 1 : Polynomial ℂ) ^ 2).coeff 6 = 0 := by
        rw [show (Polynomial.X ^ 2 * (Polynomial.X - 1 : Polynomial ℂ) ^ 2) =
              Polynomial.X ^ 4 - 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 by ring]
        simp [Polynomial.coeff_X_pow]
      have heval : Q.coeff 6 = 256 := by
        dsimp only [Q]
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul, h1, h2]
        ring
      rw [h0, Polynomial.coeff_zero] at heval; norm_num at heval
    have hQ_root : ∀ N : ℕ, N₀ ≤ N → Q.eval (T N) = 0 := by
      intro N hN
      have hginj := (hN₀ N hN).2.2.2
      have d01 : g (N : ℂ) 0 - g (N : ℂ) 1 ≠ 0 := sub_ne_zero.mpr fun h => by have := hginj h; simp at this
      have d02 : g (N : ℂ) 0 - g (N : ℂ) 2 ≠ 0 := sub_ne_zero.mpr fun h => by have := hginj h; simp at this
      have d03 : g (N : ℂ) 0 - g (N : ℂ) 3 ≠ 0 := sub_ne_zero.mpr fun h => by have := hginj h; simp at this
      have d12 : g (N : ℂ) 1 - g (N : ℂ) 2 ≠ 0 := sub_ne_zero.mpr fun h => by have := hginj h; simp at this
      have d13 : g (N : ℂ) 1 - g (N : ℂ) 3 ≠ 0 := sub_ne_zero.mpr fun h => by have := hginj h; simp at this
      have d23 : g (N : ℂ) 2 - g (N : ℂ) 3 ≠ 0 := sub_ne_zero.mpr fun h => by have := hginj h; simp at this
      have ht0 : T N ≠ 0 := div_ne_zero (mul_ne_zero d01 d23) (mul_ne_zero d02 d13)
      have ht1 : T N - 1 ≠ 0 := by
        dsimp only [T, crossRatio]; rw [div_sub_one (mul_ne_zero d02 d13)]
        refine div_ne_zero ?_ (mul_ne_zero d02 d13)
        rw [show (g (N : ℂ) 0 - g (N : ℂ) 1) * (g (N : ℂ) 2 - g (N : ℂ) 3) -
              (g (N : ℂ) 0 - g (N : ℂ) 2) * (g (N : ℂ) 1 - g (N : ℂ) 3) =
              -(g (N : ℂ) 0 - g (N : ℂ) 3) * (g (N : ℂ) 1 - g (N : ℂ) 2) by ring]
        exact mul_ne_zero (neg_ne_zero.mpr d03) d12
      have hmul := (div_eq_iff (mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 ht1))).mp (hconst N hN)
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
      linear_combination hmul
    let bad := Q.roots.toFinset.erase t_inf
    have hev_eq : ∀ᶠ N : ℕ in atTop, T N = t_inf := by
      have hpos : ∀ᶠ N : ℕ in atTop, ∀ r ∈ bad, T N ≠ r := by
        rw [Filter.eventually_all_finset]
        exact fun r hr => hT_lim.eventually_ne (Finset.ne_of_mem_erase hr).symm
      filter_upwards [eventually_ge_atTop N₀, hpos] with N hN hnr
      by_contra hne
      have hmem : T N ∈ Q.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]; exact hQ_root N hN
      exact hnr (T N) (Finset.mem_erase.mpr ⟨hne, hmem⟩) rfl
    have hzero_lim : Tendsto (fun N : ℕ => (N : ℂ) * (T N - t_inf)) atTop (nhds 0) :=
      tendsto_const_nhds.congr' (hev_eq.mono fun N h => by dsimp only; rw [h, sub_self, mul_zero])
    exact hL_ne (tendsto_nhds_unique hslope_lim hzero_lim)

theorem OMA.solution : type_of% @OMA.S_mo_412473_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: parent algebraic addition identity verbatim
    intro a b l hb hl hne
    dsimp only
    constructor
    · have hx : (b / (a + l)) ^ 2 - a + l = (-a ^ 2 * l + a * l ^ 2 + 2) / (a + l) ^ 2 := by
        rw [div_pow, show (b ^ 2 / (a + l) ^ 2 - a + l) = (b ^ 2 + (-a + l) * (a + l) ^ 2) / (a + l) ^ 2 by
          rw [add_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hne)]; ring, hb]
        congr 1; linear_combination hl
      rw [hx]
      have hl4 : l ^ 4 = l := by linear_combination l * hl
      have hl5 : l ^ 5 = l ^ 2 := by linear_combination l ^ 2 * hl
      have hl6 : l ^ 6 = 1 := by linear_combination (l ^ 3 + 1) * hl
      field_simp [hne]
      ring_nf; simp only [hb, hl6, hl5, hl4, hl]; ring
    · field_simp [hne]
      have hl4 : l ^ 4 = l := by linear_combination l * hl
      have hb3 : b ^ 3 = b * (a ^ 3 + 1) := by rw [show b ^ 3 = b * b ^ 2 by ring, hb]
      ring_nf
      simp only [hb3, hl]
      ring
  · -- Part 2: actual WeierstrassCurve.Affine.Point group-law addition on y^2 = x^3 + B
    intro B c a b l hB hc hl hb hne
    have hΔ : 4 * (0 : ℂ) ^ 3 + 27 * B ^ 2 ≠ 0 := by simp [pow_ne_zero 2 hB]
    have he : (-(l * c)) ^ 3 + 0 * (-(l * c)) + B = 0 := by linear_combination -c ^ 3 * hl - hc
    have hne' : a ≠ -(l * c) := fun h => hne (by linear_combination h)
    obtain ⟨hP, hT, hS', hadd⟩ := shortCurve_add_twoTorsion 0 B a b (-(l * c)) hΔ he (by simpa using hb) hne'
    have hx_eq : (b / (a - -(l * c))) ^ 2 - a - -(l * c) = (b / (a + l * c)) ^ 2 - a + l * c := by ring
    have hy_eq : -b * (3 * (-(l * c)) ^ 2 + 0) / (a - -(l * c)) ^ 2 =
        -3 * l ^ 2 * c ^ 2 * b / (a + l * c) ^ 2 := by ring
    have hS : (shortCurve 0 B).toAffine.Nonsingular
        ((b / (a + l * c)) ^ 2 - a + l * c)
        (-3 * l ^ 2 * c ^ 2 * b / (a + l * c) ^ 2) := by rwa [hx_eq, hy_eq] at hS'
    refine ⟨hP, hT, hS,
      WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by simp [WeierstrassCurve.Affine.negY, shortCurve]), ?_⟩
    rw [hadd]; simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx_eq, hy_eq⟩
  · -- Part 3: exact distinctness iff on y^2 = x^3 + B
    exact yTuple_j0_inj
  · -- Part 4: constant cross-ratio, E[2] x-coordinate cross-ratio, crJ = 0
    intro B c ω a b hB hc hω hb hb0 ha0 ha8
    obtain ⟨h2, h3, _, _, _, hω_ne0, hω_ne1, _, _, h1pω⟩ := omega_props hω
    have hcr := cr_j0_eq B c ω a b hB hc hω hb hb0 ha0 ha8
    have hc0 : c ≠ 0 := fun h => hB (by rw [← hc, h]; ring)
    have hd_x : -c - -(ω * c) ≠ 0 := by
      rw [show -c - -(ω * c) = c * (ω - 1) by ring]
      exact mul_ne_zero hc0 (sub_ne_zero.mpr hω_ne1)
    refine ⟨hcr, ?_, ?_⟩
    · rw [div_eq_div_iff hd_x h1pω]; ring_nf; simp only [h3]; ring
    · rw [hcr]; unfold crJ
      have hnum : (1 / (1 + ω)) ^ 2 - 1 / (1 + ω) + 1 = 0 := by
        field_simp [h1pω]; linear_combination hω
      rw [hnum]; simp
  · -- Part 5: Möbius equivalence of any two regular 4-tuples on y^2 = x^3 + B
    intro B c ω a₁ b₁ a₂ b₂ hB hc hω hb₁ hb₁0 ha₁0 ha₁8 hb₂ hb₂0 ha₂0 ha₂8
    exact mobius_of_same_cr _ _
      ((yTuple_j0_inj B c ω a₁ b₁ hB hc hω hb₁ hb₁0).mpr ⟨ha₁0, ha₁8⟩)
      ((yTuple_j0_inj B c ω a₂ b₂ hB hc hω hb₂ hb₂0).mpr ⟨ha₂0, ha₂8⟩)
      ((cr_j0_eq B c ω a₁ b₁ hB hc hω hb₁ hb₁0 ha₁0 ha₁8).trans
        (cr_j0_eq B c ω a₂ b₂ hB hc hω hb₂ hb₂0 ha₂0 ha₂8).symm)
  · -- Part 6: order-3 automorphism explanation
    intro B c ω a b hB hc hω hb hb0 ha0 ha8
    obtain ⟨h2, h3, _, _, _, hω_ne0, _, _, _, _⟩ := omega_props hω
    have hprod : (a + c) * (a + ω * c) * (a + ω ^ 2 * c) ≠ 0 := by
      rw [← cube_roots_factor B c ω hc hω a, ← hb]; exact pow_ne_zero 2 hb0
    have ha1 : a + c ≠ 0 := fun h => hprod (by rw [h]; ring)
    have ha2 : a + ω * c ≠ 0 := fun h => hprod (by rw [h]; ring)
    have ha3 : a + ω ^ 2 * c ≠ 0 := fun h => hprod (by rw [h]; ring)
    have hinj := (yTuple_j0_inj B c ω a b hB hc hω hb hb0).mpr ⟨ha0, ha8⟩
    refine ⟨?_, ?_, ?_⟩
    · funext i; fin_cases i
      · rfl
      · change -b * (3 * (-c) ^ 2 + 0) / (ω * a - -c) ^ 2 = -b * (3 * (-(ω ^ 2 * c)) ^ 2 + 0) / (a - -(ω ^ 2 * c)) ^ 2
        rw [show ω * a - -c = ω * (a + ω ^ 2 * c) by linear_combination -c * h3,
            show a - -(ω ^ 2 * c) = a + ω ^ 2 * c by ring]
        field_simp [ha3, hω_ne0]; ring_nf; simp only [show ω ^ 6 = 1 by linear_combination (ω ^ 3 + 1) * h3]; ring
      · change -b * (3 * (-(ω * c)) ^ 2 + 0) / (ω * a - -(ω * c)) ^ 2 = -b * (3 * (-c) ^ 2 + 0) / (a - -c) ^ 2
        rw [show ω * a - -(ω * c) = ω * (a + c) by ring, show a - -c = a + c by ring]
        field_simp [ha1, hω_ne0]; ring
      · change -b * (3 * (-(ω ^ 2 * c)) ^ 2 + 0) / (ω * a - -(ω ^ 2 * c)) ^ 2 = -b * (3 * (-(ω * c)) ^ 2 + 0) / (a - -(ω * c)) ^ 2
        rw [show ω * a - -(ω ^ 2 * c) = ω * (a + ω * c) by ring, show a - -(ω * c) = a + ω * c by ring]
        field_simp [ha2, hω_ne0]; ring_nf
    · set u := yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c))
      have d02 : u 0 - u 2 ≠ 0 := sub_ne_zero.mpr fun h => by have := hinj h; simp at this
      have d03 : u 0 - u 3 ≠ 0 := sub_ne_zero.mpr fun h => by have := hinj h; simp at this
      have d12 : u 1 - u 2 ≠ 0 := sub_ne_zero.mpr fun h => by have := hinj h; simp at this
      have d13 : u 1 - u 3 ≠ 0 := sub_ne_zero.mpr fun h => by have := hinj h; simp at this
      unfold crossRatio
      have h1d : 1 - (u 0 - u 1) * (u 2 - u 3) / ((u 0 - u 2) * (u 1 - u 3)) =
          ((u 0 - u 3) * (u 1 - u 2)) / ((u 0 - u 2) * (u 1 - u 3)) := by
        rw [one_sub_div (mul_ne_zero d02 d13)]; congr 1; ring
      have hd21 : u 2 - u 1 ≠ 0 := sub_ne_zero.mpr fun h => by have := hinj h; simp at this
      rw [h1d, one_div_div]
      field_simp [d03, d12, d02, d13, hd21]; ring
    · intro t ht1 hteq
      have hpoly : t ^ 2 - t + 1 = 0 := by
        linear_combination -(eq_div_iff (sub_ne_zero.mpr ht1.symm)).mp hteq
      exact ⟨hpoly, by unfold crJ; rw [hpoly]; simp⟩
  · -- Part 7: complete characterization across all smooth short Weierstrass curves
    intro A B e₁ e₂ e₃ hΔ hfac
    refine ⟨fun a b e he hb hne => shortCurve_add_twoTorsion A B a b e hΔ he hb hne, ?_, ?_⟩
    · have hΔ' : (shortCurve A B).Δ ≠ 0 := by rw [shortCurve_Δ]; exact mul_ne_zero (by norm_num) hΔ
      let hE : (shortCurve A B).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ'⟩
      refine ⟨hE, ?_⟩
      let _ := hE
      have hj : (shortCurve A B).j = 1728 * (4 * A ^ 3) / (4 * A ^ 3 + 27 * B ^ 2) := by
        simp [WeierstrassCurve.j, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
          WeierstrassCurve.Δ, shortCurve]
        have hd2 : -(8 * (2 * A) ^ 3) - 27 * (4 * B) ^ 2 ≠ 0 := fun h => hΔ (by linear_combination -h / 16)
        rw [show (-(8 * (2 * A) ^ 3) - 27 * (4 * B) ^ 2)⁻¹ * (-(24 * (2 * A))) ^ 3 =
              (-(24 * (2 * A))) ^ 3 / (-(8 * (2 * A) ^ 3) - 27 * (4 * B) ^ 2) by ring,
            div_eq_div_iff hd2 hΔ]
        ring
      rw [hj, div_eq_zero_iff]
      constructor
      · rintro (h | h)
        · exact eq_zero_of_pow_eq_zero (by linear_combination h / 6912 : A ^ 3 = 0)
        · exact absurd h hΔ
      · intro hA; left; rw [hA]; ring
    · constructor
      · intro hall; by_contra hA; exact not_all_mobius_of_A_ne_zero A B e₁ e₂ e₃ hΔ hfac hA hall
      · intro hA; subst hA
        have hB : B ≠ 0 := fun h => hΔ (by simp [h])
        obtain ⟨c, hc⟩ := exists_cbrt_complex B
        let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
        have hω3 : ω ^ 3 = 1 := by
          dsimp only [ω]; rw [← Complex.exp_nat_mul]
          rw [show (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by push_cast; ring]
          exact Complex.exp_two_pi_mul_I
        have hω_ne1 : ω ≠ 1 := by
          intro h; have him := congrArg Complex.im h
          dsimp only [ω] at him
          rw [show (2 * (Real.pi : ℂ) * Complex.I / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
          linarith [Real.sin_pos_of_pos_of_lt_pi (show 0 < 2 * Real.pi / 3 by positivity)
            (show 2 * Real.pi / 3 < Real.pi by linarith [Real.pi_pos])]
        have hω : ω ^ 2 + ω + 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination hω3 : (ω - 1) * (ω ^ 2 + ω + 1) = 0)).resolve_left
            (sub_ne_zero.mpr hω_ne1)
        obtain ⟨τ, hτ⟩ := perm_roots_j0 B c ω e₁ e₂ e₃ hB hc hω (fun x => by simpa using hfac x)
        let σ4 : Equiv.Perm (Fin 4) :=
          { toFun := fun i => Fin.cases 0 (fun j => (τ j).succ) i
            invFun := fun i => Fin.cases 0 (fun j => (τ.symm j).succ) i
            left_inv := fun i => Fin.cases rfl (fun j => by simp) i
            right_inv := fun i => Fin.cases rfl (fun j => by simp) i }
        have hrel : ∀ a b : ℂ, yTuple 0 a b e₁ e₂ e₃ =
            fun i => yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) (σ4 i) := by
          intro a b; funext i; fin_cases i
          · rfl
          · have := congrFun hτ 0; simp only [Matrix.cons_val_zero] at this
            change -b * (3 * e₁ ^ 2 + 0) / (a - e₁) ^ 2 =
              yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) (τ 0).succ
            rw [this]; generalize τ 0 = k; fin_cases k <;> rfl
          · have h1 : e₂ = ![(-c), -(ω * c), -(ω ^ 2 * c)] (τ 1) := congrFun hτ 1
            change -b * (3 * e₂ ^ 2 + 0) / (a - e₂) ^ 2 =
              yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) (τ 1).succ
            rw [h1]; generalize τ 1 = k; fin_cases k <;> rfl
          · have := congrFun hτ 2; simp only [Matrix.cons_val] at this
            change -b * (3 * e₃ ^ 2 + 0) / (a - e₃) ^ 2 =
              yTuple 0 a b (-c) (-(ω * c)) (-(ω ^ 2 * c)) (τ 2).succ
            rw [this]; generalize τ 2 = k; fin_cases k <;> rfl
        intro a₁ b₁ a₂ b₂ hb₁ hinj₁ hb₂ hinj₂
        have hb₁0 : b₁ ≠ 0 := fun h0 => absurd (hinj₁ (by simp [yTuple, h0] :
          yTuple 0 a₁ b₁ e₁ e₂ e₃ 0 = yTuple 0 a₁ b₁ e₁ e₂ e₃ 1)) (by decide)
        have hb₂0 : b₂ ≠ 0 := fun h0 => absurd (hinj₂ (by simp [yTuple, h0] :
          yTuple 0 a₂ b₂ e₁ e₂ e₃ 0 = yTuple 0 a₂ b₂ e₁ e₂ e₃ 1)) (by decide)
        have hinj₁0 := hinj₁; have hinj₂0 := hinj₂
        rw [hrel a₁ b₁] at hinj₁; rw [hrel a₂ b₂] at hinj₂
        change MobiusEquiv4 (yTuple 0 a₁ b₁ e₁ e₂ e₃) (yTuple 0 a₂ b₂ e₁ e₂ e₃)
        rw [hrel a₁ b₁, hrel a₂ b₂]
        have hinj₁' : Function.Injective (yTuple 0 a₁ b₁ (-c) (-(ω * c)) (-(ω ^ 2 * c))) := by
          intro i j hij; have := hinj₁ (show yTuple 0 a₁ b₁ (-c) (-(ω * c)) (-(ω ^ 2 * c)) (σ4 (σ4.symm i)) =
            yTuple 0 a₁ b₁ (-c) (-(ω * c)) (-(ω ^ 2 * c)) (σ4 (σ4.symm j)) by simpa using hij)
          exact σ4.symm.injective this
        have hinj₂' : Function.Injective (yTuple 0 a₂ b₂ (-c) (-(ω * c)) (-(ω ^ 2 * c))) := by
          intro i j hij; have := hinj₂ (show yTuple 0 a₂ b₂ (-c) (-(ω * c)) (-(ω ^ 2 * c)) (σ4 (σ4.symm i)) =
            yTuple 0 a₂ b₂ (-c) (-(ω * c)) (-(ω ^ 2 * c)) (σ4 (σ4.symm j)) by simpa using hij)
          exact σ4.symm.injective this
        obtain ⟨ha₁0, ha₁8⟩ := (yTuple_j0_inj B c ω a₁ b₁ hB hc hω (by simpa using hb₁) hb₁0).mp hinj₁'
        obtain ⟨ha₂0, ha₂8⟩ := (yTuple_j0_inj B c ω a₂ b₂ hB hc hω (by simpa using hb₂) hb₂0).mp hinj₂'
        obtain ⟨α, β, γ, δ, hdet, π, hπ⟩ := mobius_of_same_cr _ _ hinj₁' hinj₂'
          ((cr_j0_eq B c ω a₁ b₁ hB hc hω (by simpa using hb₁) hb₁0 ha₁0 ha₁8).trans
            (cr_j0_eq B c ω a₂ b₂ hB hc hω (by simpa using hb₂) hb₂0 ha₂0 ha₂8).symm)
        refine ⟨α, β, γ, δ, hdet, σ4.trans (π.trans σ4.symm), fun i => ?_⟩
        obtain ⟨hd, heq⟩ := hπ (σ4 i)
        exact ⟨hd, by simpa [Equiv.trans_apply] using heq⟩
  · -- Part 8: Remark (y^2 = x^3 - x) + Rigid Lattès map
    refine ⟨?_, ?_, ?_⟩
    · intro a b l hl hb hne
      have hΔ : 4 * (-1 : ℂ) ^ 3 + 27 * (0 : ℂ) ^ 2 ≠ 0 := by norm_num
      have he : l ^ 3 + (-1) * l + 0 = 0 := by linear_combination hl
      obtain ⟨hP, hT, hS', hadd⟩ := shortCurve_add_twoTorsion (-1) 0 a b l hΔ he (by linear_combination hb) hne
      have hy_eq : -b * (3 * l ^ 2 + -1) / (a - l) ^ 2 = -b * (3 * l ^ 2 - 1) / (a - l) ^ 2 := by ring
      have hS : (shortCurve (-1) 0).toAffine.Nonsingular
          ((b / (a - l)) ^ 2 - a - l) (-b * (3 * l ^ 2 - 1) / (a - l) ^ 2) := by rwa [hy_eq] at hS'
      refine ⟨hP, hT, hS, ?_, ?_⟩
      · rw [hadd]; rfl
      · field_simp [sub_ne_zero.mpr hne]; linear_combination b * hl
    · intro a b hb ha0 ha1 ham1 hd1 hd2
      have h1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
      have hm1 : a + 1 ≠ 0 := fun h => ham1 (by linear_combination h)
      unfold crossRatio
      have hne_l1 : b - 2 * b / (a - 1) ^ 2 ≠ 0 := by
        rw [show b - 2 * b / (a - 1) ^ 2 = b * (a ^ 2 - 2 * a - 1) / (a - 1) ^ 2 by field_simp [h1]; ring]
        exact div_ne_zero (mul_ne_zero hb hd1) (pow_ne_zero 2 h1)
      have hne_l2 : -b / a ^ 2 - 2 * b / (a + 1) ^ 2 ≠ 0 := by
        rw [show -b / a ^ 2 - 2 * b / (a + 1) ^ 2 = -b * (3 * a ^ 2 + 2 * a + 1) / (a ^ 2 * (a + 1) ^ 2) by
          field_simp [ha0, hm1]; ring]
        exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) hd2)
          (mul_ne_zero (pow_ne_zero 2 ha0) (pow_ne_zero 2 hm1))
      rw [div_eq_div_iff (mul_ne_zero hne_l1 hne_l2) (mul_ne_zero hd1 hd2)]
      field_simp [ha0, h1, hm1]; ring
    · -- Rigid Lattès map commutative diagram & exact regular fibers
      intro ω a b hω hb hb0
      obtain ⟨h2, h3, h4, h5, h6, hω0, _, _, _, _⟩ := omega_props hω
      have hΔ : (shortCurve 0 1).Δ ≠ 0 := by rw [shortCurve_Δ]; norm_num
      have hP : (shortCurve 0 1).toAffine.Nonsingular a b :=
        ((shortCurve 0 1).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
          ((shortCurve_eq_iff 0 1 a b).mpr (by simpa using hb))
      have hYne : b ≠ (shortCurve 0 1).toAffine.negY a b := by
        simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero]
        intro h; exact hb0 (by linear_combination h / 2)
      let s := (shortCurve 0 1).toAffine.slope a a b b
      have hs : s = 3 * a ^ 2 / (2 * b) := by
        dsimp only [s]; rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hYne]
        simp only [WeierstrassCurve.Affine.negY, shortCurve]; field_simp [hb0]; ring
      let x' := (shortCurve 0 1).toAffine.addX a a s
      have hneg_add : -(WeierstrassCurve.Affine.Point.some _ _ hP +
          WeierstrassCurve.Affine.Point.some _ _ hP) =
          WeierstrassCurve.Affine.Point.some _ _
            (WeierstrassCurve.Affine.nonsingular_negAdd hP hP (fun h => hYne h.2)) := by
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne' hYne, neg_neg]
      have hQ_eq : (shortCurve 0 1).toAffine.Nonsingular x'
          ((shortCurve 0 1).toAffine.negAddY a a b s) :=
        WeierstrassCurve.Affine.nonsingular_negAdd hP hP (fun h => hYne h.2)
      have hy'_eq : (shortCurve 0 1).toAffine.negAddY a a b s =
          (27 * a ^ 6 - 36 * a ^ 3 * b ^ 2 + 8 * b ^ 4) / (8 * b ^ 3) := by
        rw [WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, hs]
        simp only [shortCurve]; field_simp [hb0]; ring
      have hlat : ((shortCurve 0 1).toAffine.negAddY a a b s + 1) / 2 =
          lattesF ((b + 1) / 2) := by
        rw [hy'_eq]; unfold lattesF
        rw [show 2 * ((b + 1) / 2) - 1 = b by ring]; field_simp [hb0]
        have ha3 : a ^ 3 = b ^ 2 - 1 := by linear_combination -hb
        have ha6 : a ^ 6 = (b ^ 2 - 1) ^ 2 := by rw [show a ^ 6 = (a ^ 3) ^ 2 by ring, ha3]
        ring_nf; rw [ha6, ha3]; ring
      dsimp only
      refine ⟨⟨hP, x', (shortCurve 0 1).toAffine.negAddY a a b s, hQ_eq, hneg_add, hlat⟩, ?_⟩
      intro ha0 ha8 z hz
      have hprod : (a + 1) * (a + ω) * (a + ω ^ 2) ≠ 0 := by
        have := cube_roots_factor 1 1 ω (by norm_num) hω a
        simp only [mul_one] at this; rw [← this, ← hb]; exact pow_ne_zero 2 hb0
      have ha1 : a + 1 ≠ 0 := fun h => hprod (by rw [h]; ring)
      have ha2 : a + ω ≠ 0 := fun h => hprod (by rw [h]; ring)
      have ha3 : a + ω ^ 2 ≠ 0 := fun h => hprod (by rw [h]; ring)
      set u := yTuple 0 a b (-1) (-ω) (-(ω ^ 2))
      set w := lattesF ((b + 1) / 2)
      have hmap : ∀ l : ℂ, l ^ 3 = 1 → a + l ≠ 0 →
          lattesF ((-3 * l ^ 2 * b / (a + l) ^ 2 + 1) / 2) = w := by
        intro l hl hne
        change lattesF ((-3 * l ^ 2 * b / (a + l) ^ 2 + 1) / 2) = lattesF ((b + 1) / 2)
        unfold lattesF
        have hl0 : l ≠ 0 := fun h => by rw [h] at hl; norm_num at hl
        have hu_ne : -3 * l ^ 2 * b / (a + l) ^ 2 ≠ 0 :=
          div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hl0)) hb0)
            (pow_ne_zero 2 hne)
        rw [show 2 * ((-3 * l ^ 2 * b / (a + l) ^ 2 + 1) / 2) - 1 = -3 * l ^ 2 * b / (a + l) ^ 2 by ring,
            show 2 * ((b + 1) / 2) - 1 = b by ring]
        field_simp [hb0, hne, hu_ne, hl0]
        have hB4 : b ^ 4 = (a ^ 3 + 1) ^ 2 := by rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, hb]
        have hB3 : b ^ 3 = b * (a ^ 3 + 1) := by rw [show b ^ 3 = b * b ^ 2 by ring, hb]
        have hL4 : l ^ 4 = l := by linear_combination l * hl
        have hL5 : l ^ 5 = l ^ 2 := by linear_combination l ^ 2 * hl
        have hL6 : l ^ 6 = 1 := by linear_combination (l ^ 3 + 1) * hl
        have hL7 : l ^ 7 = l := by linear_combination (l ^ 4 + l) * hl
        have hL8 : l ^ 8 = l ^ 2 := by linear_combination (l ^ 5 + l ^ 2) * hl
        ring_nf
        simp only [hB4, hB3, hb, hL8, hL7, hL6, hL5, hL4, hl]
        ring
      have hroot_all : ∀ i : Fin 4, lattesF ((u i + 1) / 2) = w := by
        intro i; fin_cases i
        · simp [u, yTuple, w]
        · have := hmap 1 (by norm_num) ha1
          convert this using 2; simp [u, yTuple]; ring
        · have := hmap ω h3 ha2
          convert this using 2; simp [u, yTuple]; ring
        · have := hmap (ω ^ 2) (by linear_combination (ω ^ 3 + 1) * h3) ha3
          convert this using 2; simp [u, yTuple]; ring
      constructor
      · intro hfz
        let P : Polynomial ℂ :=
          -Polynomial.X * (Polynomial.X - Polynomial.C 2) ^ 3 -
            Polynomial.C w * (Polynomial.C 2 * Polynomial.X - 1) ^ 3
        have hP_ne : P ≠ 0 := by
          intro h0
          have hv := congrArg (Polynomial.eval ((1 : ℂ) / 2)) h0
          simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
            Polynomial.eval_zero] at hv
          norm_num at hv
        have hP_deg : P.natDegree ≤ 4 := by
          have h1 : (-Polynomial.X * (Polynomial.X - Polynomial.C 2) ^ 3 : Polynomial ℂ).natDegree ≤ 4 := by
            compute_degree!
          have h2 : (Polynomial.C w * (Polynomial.C 2 * Polynomial.X - 1) ^ 3 : Polynomial ℂ).natDegree ≤ 4 := by
            compute_degree!
          exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)
        have hu_inj : Function.Injective u := by
          have h := (yTuple_j0_inj 1 1 ω a b one_ne_zero (by norm_num) hω (by simpa using hb) hb0).mpr
            ⟨ha0, by simpa using ha8⟩
          simpa [u] using h
        let S : Finset ℂ := Finset.univ.image (fun i : Fin 4 => (u i + 1) / 2)
        have hS_card : S.card = 4 := by
          rw [Finset.card_image_of_injective _ (fun i j h => hu_inj (by linear_combination 2 * h))]
          simp
        have hS_sub : S ⊆ P.roots.toFinset := by
          intro t ht
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
          have hfi := hroot_all i
          unfold lattesF at hfi
          have hdi : 2 * ((u i + 1) / 2) - 1 ≠ 0 := by
            rw [show 2 * ((u i + 1) / 2) - 1 = u i by ring]
            fin_cases i
            · exact hb0
            · simp only [u, yTuple, sub_neg_eq_add]
              exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb0) (by norm_num)) (pow_ne_zero 2 ha1)
            · change -b * (3 * (-ω) ^ 2 + 0) / (a - -ω) ^ 2 ≠ 0
              rw [show -b * (3 * (-ω) ^ 2 + 0) = -3 * b * ω ^ 2 by ring, show a - -ω = a + ω by ring]
              exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb0) (pow_ne_zero 2 hω0)) (pow_ne_zero 2 ha2)
            · change -b * (3 * (-(ω ^ 2)) ^ 2 + 0) / (a - -(ω ^ 2)) ^ 2 ≠ 0
              rw [show -b * (3 * (-(ω ^ 2)) ^ 2 + 0) = -3 * b * ω ^ 4 by ring, show a - -(ω ^ 2) = a + ω ^ 2 by ring]
              exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb0) (pow_ne_zero 4 hω0)) (pow_ne_zero 2 ha3)
          have hm := (div_eq_iff (pow_ne_zero 3 hdi)).mp hfi
          have hev : P.eval ((u i + 1) / 2) =
              -((u i + 1) / 2) * ((u i + 1) / 2 - 2) ^ 3 - w * (2 * ((u i + 1) / 2) - 1) ^ 3 := by
            simp [P]
          rw [Polynomial.IsRoot, hev]; linear_combination hm
        have hP_card : P.roots.toFinset.card ≤ 4 :=
          le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' P) hP_deg)
        have hS_eq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub (by omega)
        have hz_mem : z ∈ P.roots.toFinset := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
          unfold lattesF at hfz
          have hm := (div_eq_iff (pow_ne_zero 3 hz)).mp hfz
          have hev : P.eval z = -z * (z - 2) ^ 3 - w * (2 * z - 1) ^ 3 := by simp [P]
          rw [Polynomial.IsRoot, hev]; linear_combination hm
        rw [← hS_eq] at hz_mem
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz_mem
        exact ⟨i, hi.symm⟩
      · rintro ⟨i, rfl⟩; exact hroot_all i
