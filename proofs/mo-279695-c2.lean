import OMAStatements.S_mo_279695_c2

/-! # Proof of `mo-279695-c2`

1. Pointwise identity by `field_simp; ring`.
2. Angle lift `θ(s) = arg(x₀, -y₀) + ∫₀ˢ angForm V (γ u) du`: verify `x = r cos θ, y = -r sin θ`
   by differentiating `(x cos θ - y sin θ) / r` and `(x sin θ + y cos θ) / r`. Strict monotonicity
   of `θ` plus `γ(s + T) = γ(s)` implies `θ(T) - θ(0) = ±2πk` with `k ≥ 1`; if `k ≥ 2`, IVT on
   `g(t) = r(σ(t + 2π)) - r(σ(t))` yields a self-intersection contradicting `InjOn γ [0, T)`.
   Reparametrizing `γ` by `σ = θ⁻¹` (with `HasDerivAt.of_local_left_inverse` / direct 1D inverse)
   produces a `C¹` simple `2π`-periodic orbit `β` of `rescale V` with the same range.
3. For a linear center (`a + d = 0`, `a d - b c > 0`), completing the square shows
   `q(x, y) = b y² + 2 a x y - c x²` never vanishes on the unit circle; compactness gives
   `|q(x, y)| ≥ m (x² + y²)`, and `HasFDerivAt` controls the remainder on `0 < x² + y² < δ²`.
4. Explicit check of symmetry, positive definiteness, orthonormality, and arc-length integral `2π`.
5. For `quadEx (x, y) = (y, -x - x²)`, solve `r²/2 + r³ cos³ t / 3 = c` uniquely in `(0, R(t))`
   for every `t ∈ ℝ` and `c ∈ (0, 1/6)` by IVT + strict monotonicity; prove `HasDerivAt r_c`
   directly from the exact factorization of `g(t, r) - g(t, r₀)` (no IFT needed); then
   `β_c(t) = (r_c(t) cos t, -r_c(t) sin t)` is a `C¹` simple `2π`-periodic orbit of `rescale quadEx`
   with constant energy `c`, `r_c(t)² ≤ 6 c`, and every `p ∈ quadExDomain` lies on `β_{quadExH p}`.
-/

open OMA.S_mo_279695_c2 Set MeasureTheory

namespace Mo279695Proof

private theorem angForm_rescale (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ)
    (hr : p.1 ^ 2 + p.2 ^ 2 ≠ 0) (hc : cross V p ≠ 0) :
    angForm (rescale V) p = 1 := by
  simp only [angForm, rescale, cross] at hc ⊢
  field_simp [hr, hc]

private theorem polar_angle_lift (V : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ)
    (hγ : IsC1Orbit V γ)
    (hloc : ∀ s, (γ s).1 ^ 2 + (γ s).2 ^ 2 ≠ 0 ∧ cross V (γ s) ≠ 0) :
    ∃ θ : ℝ → ℝ,
      (∀ s, HasDerivAt θ (angForm V (γ s)) s) ∧
      (∀ s, (γ s).1 = Real.sqrt ((γ s).1 ^ 2 + (γ s).2 ^ 2) * Real.cos (θ s)) ∧
      (∀ s, (γ s).2 = -Real.sqrt ((γ s).1 ^ 2 + (γ s).2 ^ 2) * Real.sin (θ s)) := by
  let x : ℝ → ℝ := fun s => (γ s).1
  let y : ℝ → ℝ := fun s => (γ s).2
  let r2 : ℝ → ℝ := fun s => x s ^ 2 + y s ^ 2
  let r : ℝ → ℝ := fun s => Real.sqrt (r2 s)
  let ω : ℝ → ℝ := fun s => angForm V (γ s)
  have hγ_cont : Continuous γ := hγ.1.continuous
  have hx_deriv : ∀ s, HasDerivAt x (V (γ s)).1 s := fun s =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ.2 s)
  have hy_deriv : ∀ s, HasDerivAt y (V (γ s)).2 s := fun s =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ.2 s)
  have hV_cont : Continuous (fun s => V (γ s)) := by
    have hderiv_eq : deriv γ = fun s => V (γ s) := funext fun s => (hγ.2 s).deriv
    rw [← hderiv_eq]
    exact hγ.1.continuous_deriv le_rfl
  have hr2_pos : ∀ s, 0 < r2 s := fun s => by
    have hnn : 0 ≤ r2 s := by dsimp [r2]; positivity
    exact lt_of_le_of_ne hnn (Ne.symm (hloc s).1)
  have hr_pos : ∀ s, 0 < r s := fun s => Real.sqrt_pos.mpr (hr2_pos s)
  have hr_deriv : ∀ s, HasDerivAt r ((x s * (V (γ s)).1 + y s * (V (γ s)).2) / r s) s := by
    intro s
    have h1 : HasDerivAt r2 (2 * x s * (V (γ s)).1 + 2 * y s * (V (γ s)).2) s := by
      have hx2 : HasDerivAt (fun t => x t ^ 2) (2 * x s * (V (γ s)).1) s :=
        ((hx_deriv s).mul (hx_deriv s)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => sq (x t)) |>.congr_deriv (by ring)
      have hy2 : HasDerivAt (fun t => y t ^ 2) (2 * y s * (V (γ s)).2) s :=
        ((hy_deriv s).mul (hy_deriv s)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => sq (y t)) |>.congr_deriv (by ring)
      exact hx2.add hy2
    exact (h1.sqrt (hr2_pos s).ne').congr_deriv (by
      dsimp only [r]; field_simp [(hr_pos s).ne'])
  have hω_cont : Continuous ω := by
    have hnum : Continuous (fun s => cross V (γ s)) :=
      ((continuous_snd.comp hγ_cont).mul (continuous_fst.comp hV_cont)).sub
        ((continuous_fst.comp hγ_cont).mul (continuous_snd.comp hV_cont))
    have hden : Continuous r2 :=
      ((continuous_fst.comp hγ_cont).pow 2).add ((continuous_snd.comp hγ_cont).pow 2)
    exact hnum.div hden (fun s => (hr2_pos s).ne')
  let z0 : ℂ := ⟨x 0, -y 0⟩
  have hz0_norm : ‖z0‖ = r 0 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [z0, r, r2]
  have hz0_ne : z0 ≠ 0 := by
    intro h0
    have : ‖z0‖ = 0 := by simp [h0]
    linarith [hr_pos 0, hz0_norm]
  let θ0 : ℝ := z0.arg
  let θ : ℝ → ℝ := fun s => θ0 + ∫ u in (0 : ℝ)..s, ω u
  have hθ_deriv : ∀ s, HasDerivAt θ (ω s) s := by
    intro s
    have hint : HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, ω u) (ω s) s :=
      intervalIntegral.integral_hasDerivAt_right
        (hω_cont.intervalIntegrable 0 s)
        (hω_cont.stronglyMeasurableAtFilter volume (nhds s))
        hω_cont.continuousAt
    exact hint.const_add θ0
  let u : ℝ → ℝ := fun s => (x s * Real.cos (θ s) - y s * Real.sin (θ s)) / r s
  let v : ℝ → ℝ := fun s => (x s * Real.sin (θ s) + y s * Real.cos (θ s)) / r s
  have hu_deriv : ∀ s, HasDerivAt u 0 s := by
    intro s
    have hnum := ((hx_deriv s).mul ((hθ_deriv s).cos)).sub ((hy_deriv s).mul ((hθ_deriv s).sin))
    exact (hnum.div (hr_deriv s) (hr_pos s).ne').congr_deriv (div_eq_zero_iff.mpr (Or.inl (by
      have hr_sq : r s ^ 2 = x s ^ 2 + y s ^ 2 := Real.sq_sqrt (hr2_pos s).le
      have hrn : r s ≠ 0 := (hr_pos s).ne'
      have hr2n : x s ^ 2 + y s ^ 2 ≠ 0 := (hr2_pos s).ne'
      have hω_eq : ω s = (y s * (V (γ s)).1 - x s * (V (γ s)).2) / (x s ^ 2 + y s ^ 2) := rfl
      change (((V (γ s)).1 * Real.cos (θ s) + x s * (-Real.sin (θ s) * ω s)) -
          ((V (γ s)).2 * Real.sin (θ s) + y s * (Real.cos (θ s) * ω s))) * r s -
          (x s * Real.cos (θ s) - y s * Real.sin (θ s)) *
          ((x s * (V (γ s)).1 + y s * (V (γ s)).2) / r s) = 0
      rw [hω_eq]
      field_simp [hrn, hr2n]
      rw [hr_sq]
      ring)))
  have hv_deriv : ∀ s, HasDerivAt v 0 s := by
    intro s
    have hnum := ((hx_deriv s).mul ((hθ_deriv s).sin)).add ((hy_deriv s).mul ((hθ_deriv s).cos))
    exact (hnum.div (hr_deriv s) (hr_pos s).ne').congr_deriv (div_eq_zero_iff.mpr (Or.inl (by
      have hr_sq : r s ^ 2 = x s ^ 2 + y s ^ 2 := Real.sq_sqrt (hr2_pos s).le
      have hrn : r s ≠ 0 := (hr_pos s).ne'
      have hr2n : x s ^ 2 + y s ^ 2 ≠ 0 := (hr2_pos s).ne'
      have hω_eq : ω s = (y s * (V (γ s)).1 - x s * (V (γ s)).2) / (x s ^ 2 + y s ^ 2) := rfl
      change (((V (γ s)).1 * Real.sin (θ s) + x s * (Real.cos (θ s) * ω s)) +
          ((V (γ s)).2 * Real.cos (θ s) + y s * (-Real.sin (θ s) * ω s))) * r s -
          (x s * Real.sin (θ s) + y s * Real.cos (θ s)) *
          ((x s * (V (γ s)).1 + y s * (V (γ s)).2) / r s) = 0
      rw [hω_eq]
      field_simp [hrn, hr2n]
      rw [hr_sq]
      ring)))
  have hcos0 : Real.cos θ0 = x 0 / r 0 := by
    rw [← hz0_norm]; exact Complex.cos_arg hz0_ne
  have hsin0 : Real.sin θ0 = -y 0 / r 0 := by
    rw [← hz0_norm]; exact Complex.sin_arg z0
  have hθ_at_0 : θ 0 = θ0 := by simp [θ]
  have hu0 : u 0 = 1 := by
    dsimp only [u]
    rw [hθ_at_0, hcos0, hsin0]
    have hr_sq : r 0 ^ 2 = x 0 ^ 2 + y 0 ^ 2 := Real.sq_sqrt (hr2_pos 0).le
    field_simp [(hr_pos 0).ne']
    linarith
  have hv0 : v 0 = 0 := by
    dsimp only [v]
    rw [hθ_at_0, hcos0, hsin0]
    field_simp [(hr_pos 0).ne']
    ring
  have hu_one : ∀ s, u s = 1 := fun s => by
    rw [← hu0]
    exact is_const_of_deriv_eq_zero (fun t => (hu_deriv t).differentiableAt)
      (fun t => (hu_deriv t).deriv) s 0
  have hv_zero : ∀ s, v s = 0 := fun s => by
    rw [← hv0]
    exact is_const_of_deriv_eq_zero (fun t => (hv_deriv t).differentiableAt)
      (fun t => (hv_deriv t).deriv) s 0
  refine ⟨θ, hθ_deriv, fun s => ?_, fun s => ?_⟩
  · have h1 := hu_one s
    have h2 := hv_zero s
    dsimp only [u, v] at h1 h2
    have h1' : x s * Real.cos (θ s) - y s * Real.sin (θ s) = r s :=
      (div_eq_iff (hr_pos s).ne').mp h1 |> fun h => by linarith
    have h2' : x s * Real.sin (θ s) + y s * Real.cos (θ s) = 0 :=
      (div_eq_iff (hr_pos s).ne').mp h2 |> fun h => by linarith
    have hsc : Real.cos (θ s) ^ 2 + Real.sin (θ s) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ s)
    calc x s = x s * (Real.cos (θ s) ^ 2 + Real.sin (θ s) ^ 2) := by rw [hsc, mul_one]
      _ = (x s * Real.cos (θ s) - y s * Real.sin (θ s)) * Real.cos (θ s) +
          (x s * Real.sin (θ s) + y s * Real.cos (θ s)) * Real.sin (θ s) := by ring
      _ = r s * Real.cos (θ s) := by rw [h1', h2']; ring
  · have h1 := hu_one s
    have h2 := hv_zero s
    dsimp only [u, v] at h1 h2
    have h1' : x s * Real.cos (θ s) - y s * Real.sin (θ s) = r s :=
      (div_eq_iff (hr_pos s).ne').mp h1 |> fun h => by linarith
    have h2' : x s * Real.sin (θ s) + y s * Real.cos (θ s) = 0 :=
      (div_eq_iff (hr_pos s).ne').mp h2 |> fun h => by linarith
    have hsc : Real.cos (θ s) ^ 2 + Real.sin (θ s) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ s)
    calc y s = y s * (Real.cos (θ s) ^ 2 + Real.sin (θ s) ^ 2) := by rw [hsc, mul_one]
      _ = (x s * Real.sin (θ s) + y s * Real.cos (θ s)) * Real.cos (θ s) -
          (x s * Real.cos (θ s) - y s * Real.sin (θ s)) * Real.sin (θ s) := by ring
      _ = -r s * Real.sin (θ s) := by rw [h1', h2']; ring

private theorem isochronize (V : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (T : ℝ)
    (hγ : IsC1Orbit V γ) (hper : IsSimplePeriodic γ T)
    (hloc : ∀ s, (γ s).1 ^ 2 + (γ s).2 ^ 2 ≠ 0 ∧ cross V (γ s) ≠ 0) :
    ∃ β : ℝ → ℝ × ℝ,
      IsC1Orbit (rescale V) β ∧ IsSimplePeriodic β (2 * Real.pi) ∧
      Set.range β = Set.range γ := by
  obtain ⟨hTpos, hTper, hTinj⟩ := hper
  obtain ⟨θ, hθ_deriv, hxc, hyc⟩ := polar_angle_lift V γ hγ hloc
  let r : ℝ → ℝ := fun s => Real.sqrt ((γ s).1 ^ 2 + (γ s).2 ^ 2)
  have hγ_cont : Continuous γ := hγ.1.continuous
  have hV_cont : Continuous (fun s => V (γ s)) := by
    have : deriv γ = fun s => V (γ s) := funext fun s => (hγ.2 s).deriv
    rw [← this]; exact hγ.1.continuous_deriv le_rfl
  have hr_pos : ∀ s, 0 < r s := fun s =>
    Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm (hloc s).1))
  have hr_per : ∀ s, r (s + T) = r s := fun s => by simp [r, hTper s]
  have hω_cont : Continuous (fun s => angForm V (γ s)) := by
    have hnum : Continuous (fun s => cross V (γ s)) :=
      ((continuous_snd.comp hγ_cont).mul (continuous_fst.comp hV_cont)).sub
        ((continuous_fst.comp hγ_cont).mul (continuous_snd.comp hV_cont))
    have hden : Continuous (fun s => (γ s).1 ^ 2 + (γ s).2 ^ 2) :=
      ((continuous_fst.comp hγ_cont).pow 2).add ((continuous_snd.comp hγ_cont).pow 2)
    exact hnum.div hden (fun s => (hloc s).1)
  have hω_ne : ∀ s, angForm V (γ s) ≠ 0 := fun s =>
    div_ne_zero (hloc s).2 (hloc s).1
  have hω_per : ∀ s, angForm V (γ (s + T)) = angForm V (γ s) := fun s => by
    simp [angForm, cross, hTper s]
  have hθ_shift_deriv : ∀ s, HasDerivAt (fun t => θ (t + T) - θ t) 0 s := fun s => by
    have h1 : HasDerivAt (fun t => θ (t + T)) (angForm V (γ (s + T))) s :=
      ((hθ_deriv (s + T)).scomp s ((hasDerivAt_id s).add_const T)).congr_deriv (by simp)
    rw [hω_per s] at h1
    exact (h1.sub (hθ_deriv s)).congr_deriv (sub_self _)
  let Δ := θ T - θ 0
  have hθ_shift : ∀ s, θ (s + T) = θ s + Δ := fun s => by
    have hc := is_const_of_deriv_eq_zero (fun t => (hθ_shift_deriv t).differentiableAt)
      (fun t => (hθ_shift_deriv t).deriv) s 0
    simp only [zero_add] at hc
    linarith
  have hθ_shift_int : ∀ (k : ℤ) (s : ℝ), θ (s + k * T) = θ s + k * Δ := by
    intro k
    induction k using Int.induction_on with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      push_cast at ih ⊢
      rw [show s + ((n : ℝ) + 1) * T = (s + (n : ℝ) * T) + T by ring, hθ_shift, ih s]; ring
    | pred n ih =>
      intro s
      push_cast at ih ⊢
      have h1 := hθ_shift (s + (-(n : ℝ) - 1) * T)
      rw [show s + (-(n : ℝ) - 1) * T + T = s + -((n : ℝ) * T) by ring] at h1
      have hih : θ (s + -((n : ℝ) * T)) = θ s + -((n : ℝ) * Δ) := by
        simpa [neg_mul] using ih s
      rw [hih] at h1
      linarith
  have hγ_int_per : ∀ (q : ℤ) (s : ℝ), γ (s + q * T) = γ s := by
    intro q
    induction q using Int.induction_on with
    | zero => intro s; simp
    | succ k ih =>
      intro s; push_cast at ih ⊢
      rw [show s + ((k : ℝ) + 1) * T = (s + (k : ℝ) * T) + T by ring, hTper, ih s]
    | pred k ih =>
      intro s; push_cast at ih ⊢
      have := hTper (s + (-(k : ℝ) - 1) * T)
      rw [show s + (-(k : ℝ) - 1) * T + T = s + -((k : ℝ) * T) by ring] at this
      have hih : γ (s + -((k : ℝ) * T)) = γ s := by simpa [neg_mul] using ih s
      rw [hih] at this
      exact this.symm
  -- Δ is an integer multiple of 2π
  have hΔ_mult : ∃ k : ℤ, Δ = k * (2 * Real.pi) := by
    have hγT : γ T = γ 0 := by simpa using hTper 0
    have hcos_eq : Real.cos (θ T) = Real.cos (θ 0) := by
      have h1 := hxc T; rw [hγT] at h1
      have h0 := hxc 0
      have hr0 : r 0 ≠ 0 := (hr_pos 0).ne'
      dsimp only [r] at hr0
      exact mul_left_cancel₀ hr0 (by linarith)
    have hsin_eq : Real.sin (θ T) = Real.sin (θ 0) := by
      have h1 := hyc T; rw [hγT] at h1
      have h0 := hyc 0
      have hr0 : r 0 ≠ 0 := (hr_pos 0).ne'
      dsimp only [r] at hr0
      exact mul_left_cancel₀ (neg_ne_zero.mpr hr0) (by linarith)
    have hcosΔ : Real.cos Δ = 1 := by
      dsimp only [Δ]
      rw [Real.cos_sub, hcos_eq, hsin_eq]
      linarith [Real.cos_sq_add_sin_sq (θ 0)]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff Δ).mp hcosΔ
    exact ⟨k, hk.symm⟩
  -- ω has constant sign on ℝ
  have hω_sign : (∀ s, 0 < angForm V (γ s)) ∨ (∀ s, angForm V (γ s) < 0) := by
    by_cases h0 : 0 < angForm V (γ 0)
    · left; intro s; by_contra hle; push Not at hle
      have hlt : angForm V (γ s) < 0 := lt_of_le_of_ne hle (hω_ne s)
      have h0mem : (0 : ℝ) ∈ Set.Icc (min (angForm V (γ 0)) (angForm V (γ s)))
          (max (angForm V (γ 0)) (angForm V (γ s))) := by
        constructor <;> [exact le_trans (min_le_right _ _) hlt.le;
          exact le_trans h0.le (le_max_left _ _)]
      have ⟨u, _, hu⟩ := intermediate_value_uIcc hω_cont.continuousOn (show (0 : ℝ) ∈ uIcc _ _ from h0mem)
      exact hω_ne u hu
    · right; push Not at h0
      have hlt0 : angForm V (γ 0) < 0 := lt_of_le_of_ne h0 (hω_ne 0)
      intro s; by_contra hge; push Not at hge
      have hgt : 0 < angForm V (γ s) := lt_of_le_of_ne hge (hω_ne s).symm
      have h0mem : (0 : ℝ) ∈ uIcc (angForm V (γ 0)) (angForm V (γ s)) := by
        constructor <;> [exact le_trans (min_le_left _ _) hlt0.le;
          exact le_trans hgt.le (le_max_right _ _)]
      have ⟨u, _, hu⟩ := intermediate_value_uIcc hω_cont.continuousOn h0mem
      exact hω_ne u hu
  -- Define strictly increasing φ with φ(T) - φ(0) = |Δ|
  let sgn : ℝ := if 0 < angForm V (γ 0) then 1 else -1
  let φ : ℝ → ℝ := fun s => sgn * (θ s - θ 0)
  have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
  have hφ_deriv : ∀ s, HasDerivAt φ (sgn * angForm V (γ s)) s := fun s => by
    simpa [φ] using ((hθ_deriv s).sub_const (θ 0)).const_mul sgn
  have hφ_dpos : ∀ s, 0 < sgn * angForm V (γ s) := fun s => by
    rcases hω_sign with hp | hn
    · dsimp [sgn]; rw [if_pos (hp 0)]; simpa using hp s
    · dsimp [sgn]; rw [if_neg (not_lt.mpr (hn 0).le)]; linarith [hn s]
  have hφ_strict : StrictMono φ :=
    strictMono_of_deriv_pos (fun s => by rw [(hφ_deriv s).deriv]; exact hφ_dpos s)
  have hφ_cont : Continuous φ :=
    (show Differentiable ℝ φ from fun s => (hφ_deriv s).differentiableAt).continuous
  let D : ℝ := sgn * Δ
  have hD_pos : 0 < D := by
    have : φ 0 < φ T := hφ_strict hTpos
    dsimp [φ, D, Δ] at this ⊢; linarith
  have hφ_shift : ∀ s, φ (s + T) = φ s + D := fun s => by
    dsimp [φ, D]; rw [hθ_shift]; ring
  have hφ_shift_int : ∀ (k : ℤ) (s : ℝ), φ (s + k * T) = φ s + k * D := fun k s => by
    dsimp [φ, D]; rw [hθ_shift_int]; ring
  have hD_mult : ∃ m : ℕ, 1 ≤ m ∧ D = m * (2 * Real.pi) := by
    obtain ⟨k, hk⟩ := hΔ_mult
    have hD_eq : D = (sgn * k) * (2 * Real.pi) := by dsimp [D]; rw [hk]; ring
    have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
    have hsk_pos : 0 < sgn * k := by nlinarith
    have hnat : ∃ m : ℕ, sgn * k = (m : ℝ) := by
      dsimp [sgn] at hsk_pos ⊢
      split_ifs at hsk_pos ⊢
      · have hkpos : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
        exact ⟨k.toNat, by rw [one_mul]; exact_mod_cast (Int.toNat_of_nonneg hkpos.le).symm⟩
      · have hkneg : k < (0 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 0)
        exact ⟨(-k).toNat, by
          have := Int.toNat_of_nonneg (show 0 ≤ -k by omega)
          push_cast at this ⊢
          have : ((-k).toNat : ℝ) = -k := by exact_mod_cast this
          linarith⟩
    obtain ⟨m, hm⟩ := hnat
    have hm_pos : 1 ≤ m := by
      by_contra h0; push Not at h0
      have : m = 0 := by omega
      subst this; simp [hm] at hD_eq; linarith
    exact ⟨m, hm_pos, by rw [hD_eq, hm]⟩
  -- Build global inverse σ : ℝ → ℝ of φ
  have hφ_surj : Function.Surjective φ := fun t => by
    let n : ℤ := ⌊t / D⌋
    have hn1 : (n : ℝ) * D ≤ t := by
      have := Int.floor_le (t / D)
      exact (le_div_iff₀ hD_pos).mp this
    have hn2 : t ≤ ((n + 1 : ℤ) : ℝ) * D := by
      have := (Int.lt_floor_add_one (t / D)).le
      push_cast at this ⊢
      exact (div_le_iff₀ hD_pos).mp this
    have hlo : φ (n * T) ≤ t := by
      have := hφ_shift_int n 0; simp [φ] at this; linarith
    have hhi : t ≤ φ ((n + 1 : ℤ) * T) := by
      have := hφ_shift_int (n + 1) 0; simp [φ] at this; push_cast at this hn2 ⊢; linarith
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc
      (by push_cast; nlinarith : (n : ℝ) * T ≤ ((n + 1 : ℤ) : ℝ) * T)
      hφ_cont.continuousOn ⟨hlo, hhi⟩
    exact ⟨s, hs⟩
  let σ : ℝ → ℝ := fun t => Classical.choose (hφ_surj t)
  have hφσ : ∀ t, φ (σ t) = t := fun t => Classical.choose_spec (hφ_surj t)
  have hσφ : ∀ s, σ (φ s) = s := fun s => hφ_strict.injective (hφσ (φ s))
  have hσ_strict : StrictMono σ := fun t1 t2 ht => by
    by_contra hle; push Not at hle
    have := hφ_strict.monotone hle
    rw [hφσ, hφσ] at this; linarith
  have hσ_shift : ∀ t, σ (t + D) = σ t + T := fun t =>
    hφ_strict.injective (by rw [hφσ, hφ_shift, hφσ])
  have hσ_cont : Continuous σ := by
    rw [continuous_iff_continuousAt]
    intro t
    rw [Metric.continuousAt_iff]
    intro ε hε
    let s := σ t
    let δ := min (t - φ (s - ε)) (φ (s + ε) - t)
    have hδ : 0 < δ := lt_min
      (by have := hφ_strict (show s - ε < s by linarith); rw [← hφσ t]; linarith)
      (by have := hφ_strict (show s < s + ε by linarith); rw [← hφσ t]; linarith)
    refine ⟨δ, hδ, fun t' ht' => ?_⟩
    rw [Real.dist_eq] at ht' ⊢
    have hlo : φ (s - ε) < t' := by linarith [abs_lt.mp ht', min_le_left (t - φ (s - ε)) (φ (s + ε) - t)]
    have hhi : t' < φ (s + ε) := by linarith [abs_lt.mp ht', min_le_right (t - φ (s - ε)) (φ (s + ε) - t)]
    have h1 : s - ε < σ t' := by rw [← hσφ (s - ε)]; exact hσ_strict hlo
    have h2 : σ t' < s + ε := by rw [← hσφ (s + ε)]; exact hσ_strict hhi
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  -- Prove m = 1 via IVT on g(t) = r(σ(t + 2π)) - r(σ(t))
  obtain ⟨m, hm1, hD_eq⟩ := hD_mult
  have hm_eq_1 : m = 1 := by
    by_contra hne1
    have hm2 : 2 ≤ m := by omega
    let g : ℝ → ℝ := fun t => r (σ (t + 2 * Real.pi)) - r (σ t)
    have hg_cont : Continuous g :=
      ((Real.continuous_sqrt.comp (((continuous_fst.comp hγ_cont).pow 2).add
        ((continuous_snd.comp hγ_cont).pow 2))).comp (hσ_cont.comp (continuous_id.add continuous_const))).sub
      ((Real.continuous_sqrt.comp (((continuous_fst.comp hγ_cont).pow 2).add
        ((continuous_snd.comp hγ_cont).pow 2))).comp hσ_cont)
    have hsum : ∑ j ∈ Finset.range m, g (j * (2 * Real.pi)) = 0 := by
      have htel : ∀ k : ℕ, ∑ j ∈ Finset.range k, g (j * (2 * Real.pi)) =
          r (σ (k * (2 * Real.pi))) - r (σ 0) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp only [g]
          have : (k : ℝ) * (2 * Real.pi) + 2 * Real.pi = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
            push_cast; ring
          rw [this]; ring
      rw [htel m, ← hD_eq, show D = 0 + D by ring, hσ_shift, hr_per, sub_self]
    have hzero : ∃ t : ℝ, g t = 0 := by
      by_contra hno; push Not at hno
      have hpos_ex : ∃ j ∈ Finset.range m, 0 < g (j * (2 * Real.pi)) := by
        by_contra hnot; push Not at hnot
        have hneg : ∀ j ∈ Finset.range m, g (j * (2 * Real.pi)) < 0 := fun j hj =>
          lt_of_le_of_ne (hnot j hj) (hno _)
        have hlt : ∑ j ∈ Finset.range m, g (j * (2 * Real.pi)) < 0 :=
          Finset.sum_neg (fun j hj => hneg j hj) ⟨0, Finset.mem_range.mpr (by omega)⟩
        linarith
      have hneg_ex : ∃ j ∈ Finset.range m, g (j * (2 * Real.pi)) < 0 := by
        by_contra hnot; push Not at hnot
        have hpos : ∀ j ∈ Finset.range m, 0 < g (j * (2 * Real.pi)) := fun j hj =>
          lt_of_le_of_ne (hnot j hj) (hno _).symm
        have hgt : 0 < ∑ j ∈ Finset.range m, g (j * (2 * Real.pi)) :=
          Finset.sum_pos (fun j hj => hpos j hj) ⟨0, Finset.mem_range.mpr (by omega)⟩
        linarith
      obtain ⟨j1, _, hj1⟩ := hpos_ex
      obtain ⟨j2, _, hj2⟩ := hneg_ex
      have h0mem : (0 : ℝ) ∈ uIcc (g (j1 * (2 * Real.pi))) (g (j2 * (2 * Real.pi))) := by
        constructor <;> [exact le_trans (min_le_right _ _) hj2.le;
          exact le_trans hj1.le (le_max_left _ _)]
      obtain ⟨t, _, ht⟩ := intermediate_value_uIcc hg_cont.continuousOn h0mem
      exact hno t ht
    obtain ⟨t, ht⟩ := hzero
    have hreq : r (σ (t + 2 * Real.pi)) = r (σ t) := by dsimp [g] at ht; linarith
    have hθeq : θ (σ (t + 2 * Real.pi)) = θ (σ t) + sgn * (2 * Real.pi) := by
      have h1 := hφσ (t + 2 * Real.pi)
      have h2 := hφσ t
      dsimp [φ] at h1 h2
      have : sgn * (θ (σ (t + 2 * Real.pi)) - θ (σ t)) = 2 * Real.pi := by linarith
      have := congrArg (fun z => sgn * z) this
      change sgn * (sgn * (θ (σ (t + 2 * Real.pi)) - θ (σ t))) = sgn * (2 * Real.pi) at this
      rw [← mul_assoc, hsgn_sq, one_mul] at this
      linarith
    have hγeq : γ (σ (t + 2 * Real.pi)) = γ (σ t) := by
      have hcos : Real.cos (θ (σ (t + 2 * Real.pi))) = Real.cos (θ (σ t)) := by
        rw [hθeq]; dsimp [sgn]; split_ifs
        · simp [Real.cos_add_two_pi]
        · rw [show -1 * (2 * Real.pi) = -(2 * Real.pi) by ring, ← sub_eq_add_neg, Real.cos_sub_two_pi]
      have hsin : Real.sin (θ (σ (t + 2 * Real.pi))) = Real.sin (θ (σ t)) := by
        rw [hθeq]; dsimp [sgn]; split_ifs
        · simp [Real.sin_add_two_pi]
        · rw [show -1 * (2 * Real.pi) = -(2 * Real.pi) by ring, ← sub_eq_add_neg, Real.sin_sub_two_pi]
      refine Prod.ext ?_ ?_
      · conv_lhs => rw [hxc]
        conv_rhs => rw [hxc]
        rw [hcos]
        congr 1
      · conv_lhs => rw [hyc]
        conv_rhs => rw [hyc]
        rw [hsin]
        congr 1; congr 1
    -- Reduce to [0, T) using T-periodicity
    let s1 := σ t
    let s2 := σ (t + 2 * Real.pi)
    have hs1_lt_s2 : s1 < s2 := hσ_strict (by linarith [Real.two_pi_pos])
    have hs2_lt_s1T : s2 < s1 + T := by
      rw [← hσ_shift t]
      have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      exact hσ_strict (by rw [hD_eq]; nlinarith [Real.two_pi_pos])
    let n : ℤ := ⌊s1 / T⌋
    let u1 := s1 - n * T
    let u2 := s2 - n * T
    have hu1_mem : u1 ∈ Set.Ico 0 T := by
      constructor
      · have := Int.floor_le (s1 / T); have := (le_div_iff₀ hTpos).mp this; dsimp [u1]; linarith
      · have := Int.lt_floor_add_one (s1 / T); have := (div_lt_iff₀ hTpos).mp this; dsimp [u1]; linarith
    have hγ_u : γ u2 = γ u1 := by
      have h1 : γ u1 = γ s1 := by
        simpa [u1, sub_eq_add_neg] using hγ_int_per (-n) s1
      have h2 : γ u2 = γ s2 := by
        simpa [u2, sub_eq_add_neg] using hγ_int_per (-n) s2
      rw [h1, h2, hγeq]
    by_cases hu2_lt : u2 < T
    · have hu2_mem : u2 ∈ Set.Ico 0 T := ⟨by dsimp [u1, u2] at hu1_mem ⊢; linarith [hu1_mem.1], hu2_lt⟩
      have := hTinj hu2_mem hu1_mem hγ_u
      dsimp [u1, u2] at this; linarith
    · push Not at hu2_lt
      have hu2'_mem : u2 - T ∈ Set.Ico 0 T := ⟨by linarith, by dsimp [u1, u2] at hu1_mem ⊢; linarith [hu1_mem.2]⟩
      have hγ_u2' : γ (u2 - T) = γ u1 := by
        have := hTper (u2 - T); simp at this; rw [← this, hγ_u]
      have := hTinj hu2'_mem hu1_mem hγ_u2'
      dsimp [u1, u2] at this; linarith
  have hD_2pi : D = 2 * Real.pi := by rw [hD_eq, hm_eq_1]; norm_num
  have hσ_2pi : ∀ t, σ (t + 2 * Real.pi) = σ t + T := fun t => by
    rw [← hD_2pi]; exact hσ_shift t
  -- Differentiate σ using the direct inverse theorem
  have hσ_deriv : ∀ t, HasDerivAt σ (sgn * angForm V (γ (σ t)))⁻¹ t := by
    intro t
    have hfp : sgn * angForm V (γ (σ t)) ≠ 0 := (hφ_dpos (σ t)).ne'
    exact (hφ_deriv (σ t)).of_local_left_inverse
      hσ_cont.continuousAt hfp (Filter.Eventually.of_forall hφσ)
  -- Reparametrize with τ(t) = sgn * t so derivative is (angForm V)⁻¹ * V = rescale V
  let β : ℝ → ℝ × ℝ := fun t => γ (σ (sgn * t))
  have hβ_deriv : ∀ t, HasDerivAt β (rescale V (β t)) t := by
    intro t
    have hinner : HasDerivAt (fun u => σ (sgn * u))
        ((sgn * angForm V (γ (σ (sgn * t))))⁻¹ * sgn) t :=
      ((hσ_deriv (sgn * t)).scomp t ((hasDerivAt_id t).const_mul sgn)).congr_deriv (by simp [mul_comm])
    have hsimp : (sgn * angForm V (γ (σ (sgn * t))))⁻¹ * sgn =
        ((γ (σ (sgn * t))).1 ^ 2 + (γ (σ (sgn * t))).2 ^ 2) / cross V (γ (σ (sgn * t))) := by
      dsimp only [angForm]
      field_simp [hsgn_ne, (hloc _).1, (hloc _).2]
    rw [hsimp] at hinner
    exact ((hγ.2 (σ (sgn * t))).scomp t hinner).congr_deriv (by
      ext <;> simp [β, rescale, mul_comm])
  have hβ_c1 : ContDiff ℝ 1 β := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hβ_deriv t).differentiableAt, ?_⟩
    have hdeq : deriv β = fun t => rescale V (β t) := funext fun t => (hβ_deriv t).deriv
    rw [hdeq]
    have hβ_cont : Continuous β :=
      hγ_cont.comp (hσ_cont.comp (continuous_const.mul continuous_id))
    have hVβ_cont : Continuous (fun t => V (β t)) :=
      hV_cont.comp (hσ_cont.comp (continuous_const.mul continuous_id))
    have hc_cont : Continuous (fun t => ((β t).1 ^ 2 + (β t).2 ^ 2) / cross V (β t)) :=
      (((continuous_fst.comp hβ_cont).pow 2).add ((continuous_snd.comp hβ_cont).pow 2)).div
        (((continuous_snd.comp hβ_cont).mul (continuous_fst.comp hVβ_cont)).sub
          ((continuous_fst.comp hβ_cont).mul (continuous_snd.comp hVβ_cont)))
        (fun t => (hloc _).2)
    exact (hc_cont.mul (continuous_fst.comp hVβ_cont)).prodMk
      (hc_cont.mul (continuous_snd.comp hVβ_cont))
  have hβ_per : ∀ t, β (t + 2 * Real.pi) = β t := fun t => by
    dsimp [β]
    have hs : sgn * (t + 2 * Real.pi) = sgn * t + sgn * (2 * Real.pi) := by ring
    rw [hs]
    dsimp [sgn]
    split_ifs
    · simp [hσ_2pi, hTper]
    · have hm := hσ_2pi (sgn * t - 2 * Real.pi)
      have hm' : σ (sgn * t + -1 * (2 * Real.pi)) = σ (sgn * t) - T := by
        have : sgn * t - 2 * Real.pi + 2 * Real.pi = sgn * t := by ring
        rw [this] at hm
        have : sgn * t + -1 * (2 * Real.pi) = sgn * t - 2 * Real.pi := by ring
        rw [this]; linarith
      have : -1 * t + -1 * (2 * Real.pi) = sgn * t + -1 * (2 * Real.pi) := by
        dsimp [sgn]; rw [if_neg ‹_›]
      rw [this, hm']
      have hTp := hTper (σ (sgn * t) - T)
      simp at hTp
      simpa [sgn, ‹¬ 0 < angForm V (γ 0)›] using hTp.symm
  have hβ_inj : Set.InjOn β (Set.Ico 0 (2 * Real.pi)) := by
    intro t1 ht1 t2 ht2 heq
    have hθ_t : ∀ t, sgn * (θ (σ (sgn * t)) - θ 0) = sgn * t := fun t => hφσ (sgn * t)
    have hdiff_s : |σ (sgn * t1) - σ (sgn * t2)| < T := by
      have hlt : |sgn * t1 - sgn * t2| < 2 * Real.pi := by
        have h1 : |t1 - t2| < 2 * Real.pi :=
          abs_lt.mpr ⟨by linarith [ht1.1, ht2.2], by linarith [ht1.2, ht2.1]⟩
        rw [← mul_sub, abs_mul]
        have habs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
        rw [habs, one_mul]; exact h1
      have hbd := abs_lt.mp hlt
      exact abs_lt.mpr ⟨by
        have := hσ_strict (show sgn * t2 - 2 * Real.pi < sgn * t1 by linarith)
        have hsh := hσ_2pi (sgn * t2 - 2 * Real.pi); ring_nf at hsh this
        linarith, by
        have := hσ_strict (show sgn * t1 < sgn * t2 + 2 * Real.pi by linarith)
        rw [hσ_2pi] at this; linarith⟩
    -- Reduce σ(sgn * t1) and σ(sgn * t2) mod T
    have hs_eq : σ (sgn * t1) = σ (sgn * t2) := by
      by_contra hne
      let a := min (σ (sgn * t1)) (σ (sgn * t2))
      let b := max (σ (sgn * t1)) (σ (sgn * t2))
      have hab : a < b := lt_of_le_of_ne (min_le_max) (by
        intro h; rcases le_total (σ (sgn * t1)) (σ (sgn * t2)) with hle | hle
        · exact hne (by simpa [a, b, hle] using h)
        · exact hne (by simpa [a, b, hle] using h.symm))
      have hba : b < a + T := by
        rcases le_total (σ (sgn * t1)) (σ (sgn * t2)) with hle | hle
        · dsimp [a, b]; rw [min_eq_left hle, max_eq_right hle]; linarith [(abs_lt.mp hdiff_s).1]
        · dsimp [a, b]; rw [min_eq_right hle, max_eq_left hle]; linarith [(abs_lt.mp hdiff_s).2]
      have hγab : γ a = γ b := by
        rcases le_total (σ (sgn * t1)) (σ (sgn * t2)) with hle | hle
        · dsimp [a, b]; rw [min_eq_left hle, max_eq_right hle]; exact heq
        · dsimp [a, b]; rw [min_eq_right hle, max_eq_left hle]; exact heq.symm
      let n : ℤ := ⌊a / T⌋
      let u1 := a - n * T
      let u2 := b - n * T
      have hu1 : u1 ∈ Set.Ico 0 T := ⟨by
        have := (le_div_iff₀ hTpos).mp (Int.floor_le (a / T)); dsimp [u1]; linarith, by
        have := (div_lt_iff₀ hTpos).mp (Int.lt_floor_add_one (a / T)); dsimp [u1]; linarith⟩
      have hγu : γ u1 = γ u2 := by
        rw [show γ u1 = γ a by simpa [u1, sub_eq_add_neg] using hγ_int_per (-n) a,
            show γ u2 = γ b by simpa [u2, sub_eq_add_neg] using hγ_int_per (-n) b, hγab]
      by_cases hu2_lt : u2 < T
      · have := hTinj hu1 ⟨by dsimp [u1, u2] at hu1 ⊢; linarith [hu1.1], hu2_lt⟩ hγu
        dsimp [u1, u2] at this; linarith
      · push Not at hu2_lt
        have hu2' : u2 - T ∈ Set.Ico 0 T := ⟨by linarith, by dsimp [u1, u2] at hu1 ⊢; linarith [hu1.2]⟩
        have hγu' : γ u1 = γ (u2 - T) := by
          have := hTper (u2 - T); simp at this; rw [hγu, ← this]
        have := hTinj hu1 hu2' hγu'
        dsimp [u1, u2] at this; linarith
    have := congrArg φ hs_eq
    rw [hφσ, hφσ] at this
    exact mul_left_cancel₀ hsgn_ne this
  have hrange : Set.range β = Set.range γ := by
    ext p; constructor
    · rintro ⟨t, rfl⟩; exact ⟨σ (sgn * t), rfl⟩
    · rintro ⟨s, rfl⟩
      refine ⟨sgn * φ s, ?_⟩
      dsimp [β]; rw [← mul_assoc, hsgn_sq, one_mul, hσφ]
  exact ⟨β, ⟨hβ_c1, hβ_deriv⟩, ⟨Real.two_pi_pos, hβ_per, hβ_inj⟩, hrange⟩

private theorem linear_center_nonzero (V : ℝ × ℝ → ℝ × ℝ) (a b c d : ℝ)
    (hV0 : V (0, 0) = (0, 0))
    (hP : HasFDerivAt (fun p : ℝ × ℝ => (V p).1)
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0))
    (hQ : HasFDerivAt (fun p : ℝ × ℝ => (V p).2)
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0))
    (htr : a + d = 0) (hdet : 0 < a * d - b * c) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℝ × ℝ, 0 < p.1 ^ 2 + p.2 ^ 2 → p.1 ^ 2 + p.2 ^ 2 < δ ^ 2 → cross V p ≠ 0 := by
  let q : ℝ × ℝ → ℝ := fun p => p.2 * (a * p.1 + b * p.2) - p.1 * (c * p.1 + d * p.2)
  have hq_ne : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 1 → q p ≠ 0 := by
    intro p hp hq0
    have hd : d = -a := by linarith
    have hb_ne : b ≠ 0 := by
      intro hb0; rw [hb0, hd] at hdet; nlinarith [sq_nonneg a]
    have hsq : (b * p.2 + a * p.1) ^ 2 + (a * d - b * c) * p.1 ^ 2 = b * q p := by
      dsimp [q]; rw [hd]; ring
    rw [hq0, mul_zero] at hsq
    have hx0 : p.1 = 0 := by
      by_contra hxne
      have hpos : 0 < (a * d - b * c) * p.1 ^ 2 := mul_pos hdet (sq_pos_of_ne_zero hxne)
      nlinarith [sq_nonneg (b * p.2 + a * p.1)]
    have hy0 : p.2 = 0 := by
      rw [hx0] at hsq; simp at hsq
      rcases hsq with h | h; exact absurd h hb_ne; exact h
    rw [hx0, hy0] at hp; norm_num at hp
  let S1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1}
  have hS1_comp : IsCompact S1 := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall (0, 0)]
      refine ⟨1, fun p hp => ?_⟩
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [sub_zero, max_le_iff]
      dsimp [S1] at hp
      exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
  have hS1_ne : S1.Nonempty := ⟨(1, 0), by norm_num [S1]⟩
  have hq_cont : Continuous (fun p => |q p|) :=
    ((continuous_snd.mul ((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd))).sub
      (continuous_fst.mul ((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd)))).abs
  obtain ⟨p0, hp0, hmin⟩ := hS1_comp.exists_isMinOn hS1_ne hq_cont.continuousOn
  let m : ℝ := |q p0|
  have hm_pos : 0 < m := abs_pos.mpr (hq_ne p0 hp0)
  have hq_bound : ∀ p : ℝ × ℝ, m * (p.1 ^ 2 + p.2 ^ 2) ≤ |q p| := by
    intro p
    by_cases h0 : p.1 ^ 2 + p.2 ^ 2 = 0
    · have hx : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have hy : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      simp [hx, hy, q]
    · have hr2 : 0 < p.1 ^ 2 + p.2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      let r := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr hr2
      have hsq : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt hr2.le
      have hu : (p.1 / r, p.2 / r) ∈ S1 := by
        dsimp [S1]; field_simp [hr.ne']; linarith
      have h1 : m ≤ |q (p.1 / r, p.2 / r)| := hmin hu
      have hq_hom : q (p.1 / r, p.2 / r) = q p / (r ^ 2) := by
        dsimp [q]; field_simp [hr.ne']
      rw [hq_hom, abs_div, abs_of_pos (sq_pos_of_pos hr)] at h1
      rw [← hsq]
      exact (le_div_iff₀ (sq_pos_of_pos hr)).mp h1
  let ε : ℝ := m / 4
  have hε : 0 < ε := by positivity
  have hP_rem := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hP).bound hε
  have hQ_rem := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hQ).bound hε
  obtain ⟨δ1, hδ1, hb1⟩ := Metric.eventually_nhds_iff.mp hP_rem
  obtain ⟨δ2, hδ2, hb2⟩ := Metric.eventually_nhds_iff.mp hQ_rem
  let δ : ℝ := min δ1 δ2
  refine ⟨δ, lt_min hδ1 hδ2, fun p hp0 hpδ => ?_⟩
  have hnorm_lt : ‖p‖ < δ := by
    rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    have hδp : 0 < δ := lt_min hδ1 hδ2
    exact ⟨by nlinarith [sq_abs p.1, sq_nonneg p.2], by nlinarith [sq_abs p.2, sq_nonneg p.1]⟩
  have h1' : |(V p).1 - (a * p.1 + b * p.2)| ≤ ε * ‖p‖ := by
    have := hb1 (by rw [dist_zero_right]; exact lt_of_lt_of_le hnorm_lt (min_le_left _ _))
    rw [show (0, 0) + p = p from zero_add p] at this
    simpa only [hV0, sub_zero, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Real.norm_eq_abs] using this
  have h2' : |(V p).2 - (c * p.1 + d * p.2)| ≤ ε * ‖p‖ := by
    have := hb2 (by rw [dist_zero_right]; exact lt_of_lt_of_le hnorm_lt (min_le_right _ _))
    rw [show (0, 0) + p = p from zero_add p] at this
    simpa only [hV0, sub_zero, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Real.norm_eq_abs] using this
  have hnorm_sq : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases max_cases |p.1| |p.2| with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm, sq_abs]; nlinarith [sq_nonneg p.2]
    · rw [hm, sq_abs]; nlinarith [sq_nonneg p.1]
  have hdiff : |cross V p - q p| ≤ m / 2 * (p.1 ^ 2 + p.2 ^ 2) := by
    have heq : cross V p - q p =
        p.2 * ((V p).1 - (a * p.1 + b * p.2)) - p.1 * ((V p).2 - (c * p.1 + d * p.2)) := by
      dsimp [cross, q]; ring
    rw [heq]
    have htri := abs_sub (p.2 * ((V p).1 - (a * p.1 + b * p.2)))
      (p.1 * ((V p).2 - (c * p.1 + d * p.2)))
    rw [abs_mul, abs_mul] at htri
    have hx_le : |p.1| ≤ ‖p‖ := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
    have hy_le : |p.2| ≤ ‖p‖ := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
    have hm1 : |p.2| * |(V p).1 - (a * p.1 + b * p.2)| ≤ ε * ‖p‖ ^ 2 := by
      calc |p.2| * |(V p).1 - (a * p.1 + b * p.2)|
          ≤ ‖p‖ * (ε * ‖p‖) := mul_le_mul hy_le h1' (abs_nonneg _) (norm_nonneg _)
        _ = ε * ‖p‖ ^ 2 := by ring
    have hm2 : |p.1| * |(V p).2 - (c * p.1 + d * p.2)| ≤ ε * ‖p‖ ^ 2 := by
      calc |p.1| * |(V p).2 - (c * p.1 + d * p.2)|
          ≤ ‖p‖ * (ε * ‖p‖) := mul_le_mul hx_le h2' (abs_nonneg _) (norm_nonneg _)
        _ = ε * ‖p‖ ^ 2 := by ring
    have h2e : 2 * ε * ‖p‖ ^ 2 ≤ m / 2 * (p.1 ^ 2 + p.2 ^ 2) := by
      dsimp [ε]; nlinarith
    linarith
  have hqb := hq_bound p
  intro hc0
  rw [hc0, zero_sub, abs_neg] at hdiff
  nlinarith

private theorem adapted_metric_props (V : ℝ × ℝ → ℝ × ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hr : p.1 ^ 2 + p.2 ^ 2 ≠ 0) (hc : cross V p ≠ 0) (hf : 0 < f p) :
    (∀ u v, adaptedMetric V f p u v = adaptedMetric V f p v u) ∧
    (∀ u, u ≠ (0, 0) → 0 < adaptedMetric V f p u u) ∧
    adaptedMetric V f p (rescale V p) (rescale V p) = 1 ∧
    adaptedMetric V f p (f p * p.1, f p * p.2) (f p * p.1, f p * p.2) = 1 ∧
    adaptedMetric V f p (rescale V p) (f p * p.1, f p * p.2) = 0 ∧
    ∀ (β : ℝ → ℝ × ℝ),
      IsC1Orbit (rescale V) β →
      (∀ t, (β t).1 ^ 2 + (β t).2 ^ 2 ≠ 0 ∧ cross V (β t) ≠ 0 ∧ 0 < f (β t)) →
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.sqrt (adaptedMetric V f (β t) (deriv β t) (deriv β t))) = 2 * Real.pi := by
  have hdet_ne : (rescale V p).1 * (f p * p.2) - (rescale V p).2 * (f p * p.1) ≠ 0 := by
    dsimp [rescale, cross] at hc ⊢
    have : (p.1 ^ 2 + p.2 ^ 2) / (p.2 * (V p).1 - p.1 * (V p).2) * (V p).1 * (f p * p.2) -
        (p.1 ^ 2 + p.2 ^ 2) / (p.2 * (V p).1 - p.1 * (V p).2) * (V p).2 * (f p * p.1) =
        f p * (p.1 ^ 2 + p.2 ^ 2) := by
      field_simp [hc]
    rw [this]
    exact mul_ne_zero hf.ne' hr
  refine ⟨fun u v => by dsimp [adaptedMetric]; ring, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    dsimp [adaptedMetric]
    set a1 := (u.1 * (f p * p.2) - u.2 * (f p * p.1)) /
      ((rescale V p).1 * (f p * p.2) - (rescale V p).2 * (f p * p.1))
    set b1 := ((rescale V p).1 * u.2 - (rescale V p).2 * u.1) /
      ((rescale V p).1 * (f p * p.2) - (rescale V p).2 * (f p * p.1))
    have hnn : 0 ≤ a1 * a1 + b1 * b1 := by nlinarith
    refine lt_of_le_of_ne hnn fun h0 => hu ?_
    have ha0 : a1 = 0 := by nlinarith
    have hb0 : b1 = 0 := by nlinarith
    have he1 : u.1 * (f p * p.2) - u.2 * (f p * p.1) = 0 := (div_eq_zero_iff.mp ha0).resolve_right hdet_ne
    have he2 : (rescale V p).1 * u.2 - (rescale V p).2 * u.1 = 0 := (div_eq_zero_iff.mp hb0).resolve_right hdet_ne
    have hu1 : u.1 = 0 := by
      have : ((rescale V p).1 * (f p * p.2) - (rescale V p).2 * (f p * p.1)) * u.1 = 0 := by
        linear_combination (rescale V p).1 * he1 + (f p * p.1) * he2
      exact (mul_eq_zero.mp this).resolve_left hdet_ne
    have hu2 : u.2 = 0 := by
      have : ((rescale V p).1 * (f p * p.2) - (rescale V p).2 * (f p * p.1)) * u.2 = 0 := by
        linear_combination (rescale V p).2 * he1 + (f p * p.2) * he2
      exact (mul_eq_zero.mp this).resolve_left hdet_ne
    exact Prod.ext hu1 hu2
  · dsimp only [adaptedMetric]; simp only [div_self hdet_ne, show (rescale V p).1 * (rescale V p).2 - (rescale V p).2 * (rescale V p).1 = 0 by ring, zero_div]; norm_num
  · dsimp only [adaptedMetric]; simp only [div_self hdet_ne, show (f p * p.1) * (f p * p.2) - (f p * p.2) * (f p * p.1) = 0 by ring, zero_div]; norm_num
  · dsimp only [adaptedMetric]; simp only [div_self hdet_ne, show (rescale V p).1 * (rescale V p).2 - (rescale V p).2 * (rescale V p).1 = 0 by ring, show (f p * p.1) * (f p * p.2) - (f p * p.2) * (f p * p.1) = 0 by ring, zero_div]; norm_num
  · intro β hβ hβloc
    have heq : ∀ t, Real.sqrt (adaptedMetric V f (β t) (deriv β t) (deriv β t)) = 1 := fun t => by
      rw [(hβ.2 t).deriv]
      have hd_ne : (rescale V (β t)).1 * (f (β t) * (β t).2) -
          (rescale V (β t)).2 * (f (β t) * (β t).1) ≠ 0 := by
        have hrr := (hβloc t).1
        have hcr := (hβloc t).2.1
        have hfp := (hβloc t).2.2
        dsimp [rescale, cross] at hcr ⊢
        have : ((β t).1 ^ 2 + (β t).2 ^ 2) / ((β t).2 * (V (β t)).1 - (β t).1 * (V (β t)).2) *
            (V (β t)).1 * (f (β t) * (β t).2) -
            ((β t).1 ^ 2 + (β t).2 ^ 2) / ((β t).2 * (V (β t)).1 - (β t).1 * (V (β t)).2) *
            (V (β t)).2 * (f (β t) * (β t).1) =
            f (β t) * ((β t).1 ^ 2 + (β t).2 ^ 2) := by
          field_simp [hcr]
        rw [this]
        exact mul_ne_zero hfp.ne' hrr
      dsimp only [adaptedMetric]
      simp only [div_self hd_ne, show (rescale V (β t)).1 * (rescale V (β t)).2 -
        (rescale V (β t)).2 * (rescale V (β t)).1 = 0 by ring, zero_div]
      norm_num
    simp [heq]

private theorem quadEx_props :
    (∀ p : ℝ × ℝ,
      cross quadEx p = p.2 ^ 2 + p.1 ^ 2 * (1 + p.1) ∧
      HasFDerivAt quadExH
        ((p.1 + p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
      (p.1 + p.1 ^ 2) * (quadEx p).1 + p.2 * (quadEx p).2 = 0) ∧
    (∀ p ∈ quadExDomain, 0 < cross quadEx p) ∧
    (∀ c : ℝ, 0 < c → c < 1 / 6 →
      ∃ β : ℝ → ℝ × ℝ,
        IsC1Orbit (rescale quadEx) β ∧ IsSimplePeriodic β (2 * Real.pi) ∧
        (∀ t, β t ∈ quadExDomain ∧ quadExH (β t) = c ∧
          (β t).1 ^ 2 + (β t).2 ^ 2 ≤ 6 * c)) ∧
    (∀ p ∈ quadExDomain,
      ∃ β : ℝ → ℝ × ℝ,
        IsC1Orbit (rescale quadEx) β ∧ IsSimplePeriodic β (2 * Real.pi) ∧
        (∀ t, β t ∈ quadExDomain ∧ quadExH (β t) = quadExH p) ∧
        p ∈ Set.range β) := by
  have hH_fderiv : ∀ p : ℝ × ℝ, HasFDerivAt quadExH
      ((p.1 + p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := fun p => by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hy2 := (h2.pow 2).const_mul (1 / 2 : ℝ)
    have hx2 := (h1.pow 2).const_mul (1 / 2 : ℝ)
    have hx3 := (h1.pow 3).const_mul (1 / 3 : ℝ)
    exact ((hy2.add hx2).add hx3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by dsimp [quadExH]; ring)
      |>.congr_fderiv (ContinuousLinearMap.ext fun v => by simp; ring)
  have hcross_pos : ∀ p ∈ quadExDomain, 0 < cross quadEx p := by
    rintro p ⟨hx, _, hne⟩
    dsimp [cross, quadEx]
    have : p.2 * p.2 - p.1 * (-p.1 - p.1 ^ 2) = p.2 ^ 2 + p.1 ^ 2 * (1 + p.1) := by ring
    rw [this]
    by_cases hx0 : p.1 = 0
    · have hy0 : p.2 ≠ 0 := fun h => hne (Prod.ext hx0 h)
      rw [hx0]; positivity
    · have hx2 : 0 < p.1 ^ 2 := sq_pos_of_ne_zero hx0
      nlinarith
  have horbit_of_c : ∀ c : ℝ, 0 < c → c < 1 / 6 →
      ∃ β : ℝ → ℝ × ℝ,
        IsC1Orbit (rescale quadEx) β ∧ IsSimplePeriodic β (2 * Real.pi) ∧
        (∀ t, β t ∈ quadExDomain ∧ quadExH (β t) = c ∧
          (β t).1 ^ 2 + (β t).2 ^ 2 ≤ 6 * c) ∧
        (∀ p ∈ quadExDomain, quadExH p = c → p ∈ Set.range β) := by
    intro c hc0 hc16
    let g : ℝ → ℝ → ℝ := fun t r => r ^ 2 / 2 + r ^ 3 * Real.cos t ^ 3 / 3
    let R : ℝ → ℝ := fun t => if 0 ≤ Real.cos t then 1 else -1 / Real.cos t
    have hR_pos : ∀ t, 0 < R t := fun t => by
      dsimp [R]; split_ifs with h
      · norm_num
      · have hcn : Real.cos t < 0 := lt_of_not_ge h
        exact div_pos_of_neg_of_neg (by norm_num) hcn
    have hR_x : ∀ t r, 0 ≤ r → r < R t → -1 < r * Real.cos t := by
      intro t r hr hlt
      dsimp [R] at hlt; split_ifs at hlt with h
      · nlinarith
      · have hcn : Real.cos t < 0 := lt_of_not_ge h
        have := (lt_div_iff_of_neg hcn).mp hlt
        linarith
    have hg_mono : ∀ t, StrictMonoOn (g t) (Set.Ico 0 (R t)) := by
      intro t r1 hr1 r2 hr2 hlt
      have hfac : g t r2 - g t r1 =
          (r2 - r1) * ((r2 + r1) / 2 + (r2 ^ 2 + r2 * r1 + r1 ^ 2) / 3 * Real.cos t ^ 3) := by
        dsimp [g]; ring
      suffices 0 < g t r2 - g t r1 by linarith
      rw [hfac]
      refine mul_pos (by linarith) ?_
      have hx2 : -1 < r2 * Real.cos t := hR_x t r2 (by linarith [hr1.1]) hr2.2
      have hcos2 : Real.cos t ^ 2 ≤ 1 := Real.cos_sq_le_one t
      have hrc3 : -1 < r2 * Real.cos t ^ 3 := by
        by_cases hc : 0 ≤ Real.cos t
        · nlinarith [pow_nonneg hc 3, hr2.1]
        · push Not at hc
          have hneg : r2 * Real.cos t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hr1.1]) hc.le
          have hle : r2 * Real.cos t ≤ r2 * Real.cos t ^ 3 := by
            have : 0 ≤ -(r2 * Real.cos t) * (1 - Real.cos t ^ 2) :=
              mul_nonneg (by linarith) (by linarith)
            linarith
          linarith
      have hsum_le : r2 ^ 2 + r2 * r1 + r1 ^ 2 ≤ 3 * (r2 * (r2 + r1) / 2) := by
        nlinarith [hr1.1, hr2.1]
      by_cases hc : 0 ≤ Real.cos t
      · have : 0 ≤ (r2 ^ 2 + r2 * r1 + r1 ^ 2) / 3 * Real.cos t ^ 3 := by
          have : 0 ≤ r2 ^ 2 + r2 * r1 + r1 ^ 2 := by nlinarith [hr1.1, hr2.1]
          exact mul_nonneg (by linarith) (pow_nonneg hc 3)
        nlinarith [hr1.1, hr2.1]
      · push Not at hc
        have hc3 : Real.cos t ^ 3 ≤ 0 := by nlinarith [sq_nonneg (Real.cos t)]
        have h1 : r2 * (r2 + r1) / 2 * Real.cos t ^ 3 ≤ (r2 ^ 2 + r2 * r1 + r1 ^ 2) / 3 * Real.cos t ^ 3 :=
          mul_le_mul_of_nonpos_right (by linarith) hc3
        have h2 : 0 < (r2 + r1) / 2 * (1 + r2 * Real.cos t ^ 3) := mul_pos (by linarith [hr1.1, hr2.1]) (by linarith)
        linarith
    have hg_R : ∀ t, c < g t (R t) := by
      intro t; dsimp [R]; split_ifs with h
      · dsimp [g]; nlinarith [pow_nonneg h 3]
      · push Not at h
        dsimp [g]
        have heq : (-1 / Real.cos t) ^ 2 / 2 + (-1 / Real.cos t) ^ 3 * Real.cos t ^ 3 / 3 =
            (1 / (Real.cos t ^ 2)) / 2 - 1 / 3 := by
          field_simp [h.ne]; ring
        rw [heq]
        have hcs : Real.cos t ^ 2 ≤ 1 := Real.cos_sq_le_one t
        have hcpos : 0 < Real.cos t ^ 2 := sq_pos_of_ne_zero h.ne
        have : (1 : ℝ) ≤ 1 / Real.cos t ^ 2 := (le_div_iff₀ hcpos).mpr (by linarith)
        linarith
    have hex_r : ∀ t, ∃ r : ℝ, 0 < r ∧ r < R t ∧ g t r = c := by
      intro t
      have hg_cont : Continuous (g t) := by dsimp [g]; continuity
      obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc (hR_pos t).le hg_cont.continuousOn
        ⟨by simp [g, hc0.le], (hg_R t).le⟩
      have hr0 : 0 < r := lt_of_le_of_ne hr.1 (fun h => by subst h; simp [g] at hgr; linarith)
      have hrR : r < R t := lt_of_le_of_ne hr.2 (fun h => by subst h; linarith [hg_R t])
      exact ⟨r, hr0, hrR, hgr⟩
    obtain ⟨rc, hrc_pos, hrc_lt, hrc_eq⟩ : ∃ rc : ℝ → ℝ,
        (∀ t, 0 < rc t) ∧ (∀ t, rc t < R t) ∧ (∀ t, g t (rc t) = c) :=
      ⟨fun t => Classical.choose (hex_r t),
       fun t => (Classical.choose_spec (hex_r t)).1,
       fun t => (Classical.choose_spec (hex_r t)).2.1,
       fun t => (Classical.choose_spec (hex_r t)).2.2⟩
    have hrc_uniq : ∀ t r, 0 ≤ r → r < R t → g t r = c → r = rc t := fun t r hr0 hrR hgr =>
      (hg_mono t).injOn ⟨hr0, hrR⟩ ⟨(hrc_pos t).le, hrc_lt t⟩ (hgr.trans (hrc_eq t).symm)
    have hrc_x : ∀ t, -1 < rc t * Real.cos t := fun t => hR_x t (rc t) (hrc_pos t).le (hrc_lt t)
    have hrc_dpos : ∀ t, 0 < 1 + rc t * Real.cos t ^ 3 := fun t => by
      have hx := hrc_x t
      by_cases hc : 0 ≤ Real.cos t
      · nlinarith [pow_nonneg hc 3, hrc_pos t]
      · push Not at hc
        have hcs : Real.cos t ^ 2 ≤ 1 := Real.cos_sq_le_one t
        have hneg : rc t * Real.cos t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hrc_pos t).le hc.le
        have hle : rc t * Real.cos t ≤ rc t * Real.cos t ^ 3 := by
          have : 0 ≤ -(rc t * Real.cos t) * (1 - Real.cos t ^ 2) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
        linarith
    have hrc_cont : Continuous rc := by
      rw [continuous_iff_continuousAt]
      intro t0
      rw [Metric.continuousAt_iff]
      intro ε hε
      let r0 := rc t0
      let e := min (ε / 2) (min (r0 / 2) ((R t0 - r0) / 2))
      have he : 0 < e := lt_min (by linarith) (lt_min (by linarith [hrc_pos t0]) (by linarith [hrc_lt t0]))
      have hr_lo : 0 < r0 - e := by linarith [min_le_right (ε / 2) (min (r0 / 2) ((R t0 - r0) / 2)), min_le_left (r0 / 2) ((R t0 - r0) / 2), hrc_pos t0]
      have hr_hi : r0 + e < R t0 := by linarith [min_le_right (ε / 2) (min (r0 / 2) ((R t0 - r0) / 2)), min_le_right (r0 / 2) ((R t0 - r0) / 2), hrc_lt t0]
      have hg_lo : g t0 (r0 - e) < c := by
        rw [← hrc_eq t0]
        exact hg_mono t0 ⟨hr_lo.le, by linarith⟩ ⟨(hrc_pos t0).le, hrc_lt t0⟩ (by linarith)
      have hg_hi : c < g t0 (r0 + e) := by
        rw [← hrc_eq t0]
        exact hg_mono t0 ⟨(hrc_pos t0).le, hrc_lt t0⟩ ⟨by linarith, hr_hi⟩ (by linarith)
      have hcont_lo : Continuous (fun t => g t (r0 - e)) :=
        continuous_const.add ((continuous_const.mul (Real.continuous_cos.pow 3)).div_const 3)
      have hcont_hi : Continuous (fun t => g t (r0 + e)) :=
        continuous_const.add ((continuous_const.mul (Real.continuous_cos.pow 3)).div_const 3)
      have hcont_R_ev : ∀ᶠ t in nhds t0, r0 + e < R t := by
        by_cases hct0 : 0 < Real.cos t0
        · filter_upwards [(Real.continuous_cos.continuousAt).eventually (Ioi_mem_nhds hct0)] with t ht
          dsimp [R]; rw [if_pos (le_of_lt ht)]
          dsimp [R] at hr_hi; rw [if_pos hct0.le] at hr_hi; exact hr_hi
        · by_cases hct0' : Real.cos t0 < 0
          · have hhi' : (r0 + e) * (-Real.cos t0) < 1 := by
              dsimp [R] at hr_hi; rw [if_neg (not_le.mpr hct0')] at hr_hi
              have := (lt_div_iff_of_neg hct0').mp hr_hi; linarith
            have hev1 : ∀ᶠ t in nhds t0, Real.cos t < 0 :=
              Real.continuous_cos.continuousAt.eventually (Iio_mem_nhds hct0')
            have hev2 : ∀ᶠ t in nhds t0, (r0 + e) * (-Real.cos t) < 1 :=
              (continuous_const.mul Real.continuous_cos.neg).continuousAt.eventually (Iio_mem_nhds hhi')
            filter_upwards [hev1, hev2] with t ht1 ht2
            dsimp [R]; rw [if_neg (not_le.mpr ht1)]
            exact (lt_div_iff_of_neg ht1).mpr (by linarith)
          · have hcz : Real.cos t0 = 0 := by linarith
            have hr1 : r0 + e < 1 := by
              dsimp [R] at hr_hi; rw [if_pos hcz.ge] at hr_hi; exact hr_hi
            have hev : ∀ᶠ t in nhds t0, (r0 + e) * |Real.cos t| < 1 := by
              have h0 : (r0 + e) * |Real.cos t0| < 1 := by simp [hcz]
              exact (continuous_const.mul Real.continuous_cos.abs).continuousAt.eventually (Iio_mem_nhds h0)
            filter_upwards [hev] with t ht
            dsimp [R]; split_ifs with hpos
            · exact hr1
            · push Not at hpos
              have : |Real.cos t| = -Real.cos t := abs_of_neg hpos
              rw [this] at ht
              exact (lt_div_iff_of_neg hpos).mpr (by linarith)
      have hev_lo : ∀ᶠ t in nhds t0, g t (r0 - e) < c :=
        hcont_lo.continuousAt.eventually (Iio_mem_nhds hg_lo)
      have hev_hi : ∀ᶠ t in nhds t0, c < g t (r0 + e) :=
        hcont_hi.continuousAt.eventually (Ioi_mem_nhds hg_hi)
      obtain ⟨δ, hδ, hδprop⟩ := Metric.eventually_nhds_iff.mp (hcont_R_ev.and (hev_lo.and hev_hi))
      refine ⟨δ, hδ, fun t ht => ?_⟩
      obtain ⟨htR, htlo, hthi⟩ := hδprop ht
      have hgt1 : r0 - e < rc t := by
        by_contra hle; push Not at hle
        have := (hg_mono t).monotoneOn ⟨(hrc_pos t).le, hrc_lt t⟩ ⟨hr_lo.le, by linarith⟩ hle
        rw [hrc_eq t] at this; linarith
      have hgt2 : rc t < r0 + e := by
        by_contra hle; push Not at hle
        have := (hg_mono t).monotoneOn ⟨by linarith, htR⟩ ⟨(hrc_pos t).le, hrc_lt t⟩ hle
        rw [hrc_eq t] at this; linarith
      rw [Real.dist_eq, abs_lt]
      have he_le : e ≤ ε / 2 := min_le_left _ _
      exact ⟨by linarith, by linarith⟩
    let rcd : ℝ → ℝ := fun t => rc t ^ 2 * Real.cos t ^ 2 * Real.sin t / (1 + rc t * Real.cos t ^ 3)
    have hrc_deriv : ∀ t0, HasDerivAt rc (rcd t0) t0 := by
      intro t0
      let r0 := rc t0
      let num : ℝ → ℝ := fun t => -(g t r0 - g t0 r0)
      let den : ℝ → ℝ := fun t => (rc t + r0) / 2 + (rc t ^ 2 + rc t * r0 + r0 ^ 2) / 3 * Real.cos t ^ 3
      have hnum_deriv : HasDerivAt num (r0 ^ 3 * Real.cos t0 ^ 2 * Real.sin t0) t0 := by
        have h1 : HasDerivAt (fun t => Real.cos t ^ 3) (3 * Real.cos t0 ^ 2 * (-Real.sin t0)) t0 :=
          ((Real.hasDerivAt_cos t0).pow 3).congr_deriv (by ring)
        have h2 : HasDerivAt (fun t => -(g t r0 - g t0 r0))
            (-((r0 ^ 3 * (3 * Real.cos t0 ^ 2 * (-Real.sin t0))) / 3)) t0 := by
          dsimp [g]
          have := ((h1.const_mul (r0 ^ 3)).div_const 3).const_add (r0 ^ 2 / 2)
          exact (this.sub_const _).neg
        exact h2.congr_deriv (by ring)
      have hden_cont : Continuous den := by
        dsimp [den]
        exact ((hrc_cont.add continuous_const).div_const 2).add
          ((((hrc_cont.pow 2).add (hrc_cont.mul continuous_const)).add continuous_const).div_const 3
            |>.mul (Real.continuous_cos.pow 3))
      have hden0 : den t0 = r0 * (1 + r0 * Real.cos t0 ^ 3) := by dsimp [den, r0]; ring
      have hden0_pos : 0 < den t0 := by rw [hden0]; exact mul_pos (hrc_pos t0) (hrc_dpos t0)
      have hden_ne_ev : ∀ᶠ t in nhds t0, den t ≠ 0 :=
        hden_cont.continuousAt.eventually (Ioi_mem_nhds hden0_pos) |>.mono fun t ht => ht.ne'
      have hdiff_eq : ∀ᶠ t in nhds t0, rc t - r0 = num t / den t := by
        filter_upwards [hden_ne_ev] with t ht
        refine (eq_div_iff ht).mpr ?_
        have h0 : g t (rc t) - g t0 r0 = 0 := by rw [hrc_eq t, hrc_eq t0, sub_self]
        have hfac : g t (rc t) - g t r0 = (rc t - r0) * den t := by dsimp [g, den]; ring
        dsimp [num]; linarith
      have hquot : HasDerivAt (fun t => num t / den t) (rcd t0) t0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hnum_z : num t0 = 0 := by simp [num]
        have hslope_num : Filter.Tendsto (fun h : ℝ => h⁻¹ * (num (t0 + h) - num t0)) (nhdsWithin 0 {0}ᶜ)
            (nhds (r0 ^ 3 * Real.cos t0 ^ 2 * Real.sin t0)) := by
          have := hasDerivAt_iff_tendsto_slope_zero.mp hnum_deriv
          simpa [smul_eq_mul] using this
        have hden_tend : Filter.Tendsto (fun h : ℝ => (den (t0 + h))⁻¹) (nhdsWithin 0 {0}ᶜ)
            (nhds (den t0)⁻¹) := by
          have hcomp : ContinuousAt (fun h : ℝ => den (t0 + h)) 0 :=
            hden_cont.continuousAt.comp (continuousAt_const.add continuousAt_id)
          have hinv : ContinuousAt (fun h : ℝ => (den (t0 + h))⁻¹) 0 :=
            hcomp.inv₀ (by simpa using hden0_pos.ne')
          simpa using hinv.continuousWithinAt.tendsto (s := {0}ᶜ)
        have hlim := hslope_num.mul hden_tend
        have heq_val : r0 ^ 3 * Real.cos t0 ^ 2 * Real.sin t0 * (den t0)⁻¹ = rcd t0 := by
          rw [hden0]; dsimp [rcd, r0]
          field_simp [(hrc_pos t0).ne', (hrc_dpos t0).ne']
        rw [heq_val] at hlim
        refine hlim.congr ?_
        intro h
        simp [hnum_z, smul_eq_mul, div_eq_mul_inv, mul_assoc]
      exact (hquot.const_add r0).congr_of_eventuallyEq
        (hdiff_eq.mono fun t ht => by linarith)
    let β : ℝ → ℝ × ℝ := fun t => (rc t * Real.cos t, -rc t * Real.sin t)
    have hβ_H : ∀ t, quadExH (β t) = c := fun t => by
      have : quadExH (β t) = g t (rc t) := by
        dsimp [quadExH, β, g]
        have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
        linear_combination (rc t ^ 2 / 2) * hcs
      rw [this, hrc_eq t]
    have hβ_dom : ∀ t, β t ∈ quadExDomain := fun t =>
      ⟨hrc_x t, by rw [hβ_H t]; exact hc16, fun h0 => by
        have h1 : rc t * Real.cos t = 0 := congrArg Prod.fst h0
        have h2 : -rc t * Real.sin t = 0 := congrArg Prod.snd h0
        have hr0 : rc t ≠ 0 := (hrc_pos t).ne'
        have hc0' : Real.cos t = 0 := (mul_eq_zero.mp h1).resolve_left hr0
        have hs0' : Real.sin t = 0 := (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr hr0)
        have hcs := Real.cos_sq_add_sin_sq t
        rw [hc0', hs0'] at hcs; norm_num at hcs⟩
    have hβ_r2 : ∀ t, (β t).1 ^ 2 + (β t).2 ^ 2 ≤ 6 * c := fun t => by
      have hx := hrc_x t
      have hH := hβ_H t
      dsimp [quadExH] at hH
      have hx_sq : (β t).1 ^ 2 / 6 ≤ (β t).1 ^ 2 / 2 + (β t).1 ^ 3 / 3 := by nlinarith [sq_nonneg (β t).1]
      nlinarith [sq_nonneg (β t).2]
    have hβ_deriv : ∀ t, HasDerivAt β (rescale quadEx (β t)) t := by
      intro t
      have hx_d : HasDerivAt (fun s => (β s).1)
          (rcd t * Real.cos t - rc t * Real.sin t) t :=
        ((hrc_deriv t).mul (Real.hasDerivAt_cos t)).congr_deriv (by ring)
      have hy_d : HasDerivAt (fun s => (β s).2)
          (-(rcd t * Real.sin t + rc t * Real.cos t)) t :=
        ((((hrc_deriv t).mul (Real.hasDerivAt_sin t)).neg).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => by dsimp [β]; ring)).congr_deriv (by ring)
      have hden_eq : cross quadEx (β t) = rc t ^ 2 * (1 + rc t * Real.cos t ^ 3) := by
        dsimp [cross, quadEx, β]
        have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
        linear_combination (rc t ^ 2) * hcs
      have hr2_eq : (β t).1 ^ 2 + (β t).2 ^ 2 = rc t ^ 2 := by
        dsimp [β]
        linear_combination (rc t ^ 2) * Real.cos_sq_add_sin_sq t
      exact (hx_d.prodMk hy_d).congr_deriv (Prod.ext (by
        dsimp [rescale, quadEx, β]
        rw [hr2_eq, hden_eq]
        dsimp [rcd, β]
        field_simp [(hrc_pos t).ne', (hrc_dpos t).ne']
        ring) (by
        dsimp [rescale, quadEx, β]
        rw [hr2_eq, hden_eq]
        dsimp [rcd, β]
        field_simp [(hrc_pos t).ne', (hrc_dpos t).ne']
        have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
        rw [show Real.sin t ^ 2 = 1 - Real.cos t ^ 2 by linarith]
        ring))
    have hβ_c1 : ContDiff ℝ 1 β := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (hβ_deriv t).differentiableAt, ?_⟩
      have hdeq : deriv β = fun t => rescale quadEx (β t) := funext fun t => (hβ_deriv t).deriv
      rw [hdeq]
      have hβ_cont : Continuous β :=
        (hrc_cont.mul Real.continuous_cos).prodMk (hrc_cont.neg.mul Real.continuous_sin)
      have hc_cont : Continuous (fun t => ((β t).1 ^ 2 + (β t).2 ^ 2) / cross quadEx (β t)) := by
        refine (((continuous_fst.comp hβ_cont).pow 2).add ((continuous_snd.comp hβ_cont).pow 2)).div
          ?_ (fun t => (hcross_pos (β t) (hβ_dom t)).ne')
        have hceq : (fun t => cross quadEx (β t)) =
            fun t => (β t).2 ^ 2 + (β t).1 ^ 2 * (1 + (β t).1) :=
          funext fun t => by dsimp [cross, quadEx]; ring
        rw [hceq]
        exact ((continuous_snd.comp hβ_cont).pow 2).add
          (((continuous_fst.comp hβ_cont).pow 2).mul (continuous_const.add (continuous_fst.comp hβ_cont)))
      have hV_cont : Continuous (fun t => quadEx (β t)) :=
        (continuous_snd.comp hβ_cont).prodMk
          (((continuous_fst.comp hβ_cont).neg).sub ((continuous_fst.comp hβ_cont).pow 2))
      have heq_f : (fun t => rescale quadEx (β t)) = fun t =>
          (((β t).1 ^ 2 + (β t).2 ^ 2) / cross quadEx (β t) * (quadEx (β t)).1,
           ((β t).1 ^ 2 + (β t).2 ^ 2) / cross quadEx (β t) * (quadEx (β t)).2) := rfl
      rw [heq_f]
      exact (hc_cont.mul (continuous_fst.comp hV_cont)).prodMk
        (hc_cont.mul (continuous_snd.comp hV_cont))
    have hrc_per : ∀ t, rc (t + 2 * Real.pi) = rc t := fun t => by
      have hRt : R (t + 2 * Real.pi) = R t := by dsimp [R]; simp
      have hgt : g t (rc (t + 2 * Real.pi)) = c := by
        have := hrc_eq (t + 2 * Real.pi); dsimp [g] at this ⊢; simpa using this
      exact hrc_uniq t (rc (t + 2 * Real.pi)) (hrc_pos _).le (by rw [← hRt]; exact hrc_lt _) hgt
    have hβ_per : ∀ t, β (t + 2 * Real.pi) = β t := fun t => by
      ext <;> simp [β, hrc_per]
    have hβ_inj : Set.InjOn β (Set.Ico 0 (2 * Real.pi)) := by
      intro t1 ht1 t2 ht2 heq
      have h1 : rc t1 * Real.cos t1 = rc t2 * Real.cos t2 := congrArg Prod.fst heq
      have h2 : -rc t1 * Real.sin t1 = -rc t2 * Real.sin t2 := congrArg Prod.snd heq
      have hr_eq : rc t1 = rc t2 := by
        have hsq : rc t1 ^ 2 = rc t2 ^ 2 := by
          have hs1 : (rc t1 * Real.cos t1) ^ 2 + (-rc t1 * Real.sin t1) ^ 2 = rc t1 ^ 2 := by
            linear_combination rc t1 ^ 2 * Real.cos_sq_add_sin_sq t1
          have hs2 : (rc t2 * Real.cos t2) ^ 2 + (-rc t2 * Real.sin t2) ^ 2 = rc t2 ^ 2 := by
            linear_combination rc t2 ^ 2 * Real.cos_sq_add_sin_sq t2
          rw [← hs1, ← hs2, h1, h2]
        nlinarith [hrc_pos t1, hrc_pos t2]
      rw [hr_eq] at h1 h2
      have hcos : Real.cos t1 = Real.cos t2 := mul_left_cancel₀ (hrc_pos t2).ne' h1
      have hsin : Real.sin t1 = Real.sin t2 := mul_left_cancel₀ (neg_ne_zero.mpr (hrc_pos t2).ne') h2
      have hcos_sub : Real.cos (t1 - t2) = 1 := by
        rw [Real.cos_sub, hcos, hsin]; linarith [Real.cos_sq_add_sin_sq t2]
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (t1 - t2)).mp hcos_sub
      have : |t1 - t2| < 2 * Real.pi := abs_lt.mpr ⟨by linarith [ht1.1, ht2.2], by linarith [ht1.2, ht2.1]⟩
      rw [← hk, abs_mul, abs_of_pos Real.two_pi_pos] at this
      have hk0 : |(k : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
      have hk_int : k = 0 := by
        have : -1 < k ∧ k < 1 := ⟨by exact_mod_cast (abs_lt.mp hk0).1, by exact_mod_cast (abs_lt.mp hk0).2⟩
        omega
      rw [hk_int] at hk; simp at hk; linarith
    refine ⟨β, ⟨hβ_c1, hβ_deriv⟩, ⟨Real.two_pi_pos, hβ_per, hβ_inj⟩,
      fun t => ⟨hβ_dom t, hβ_H t, hβ_r2 t⟩, fun p hp hHp => ?_⟩
    let z : ℂ := ⟨p.1, -p.2⟩
    have hz_norm : ‖z‖ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [z]
    have hp_rpos : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
      refine Real.sqrt_pos.mpr ?_
      by_contra hle; push Not at hle
      have hx0 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have hy0 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      exact hp.2.2 (Prod.ext hx0 hy0)
    have hz_ne : z ≠ 0 := by
      intro h0
      have hz0 : ‖z‖ = 0 := by simp [h0]
      linarith [hp_rpos, hz_norm]
    let t := z.arg
    let r0 := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
    have hpx : p.1 = r0 * Real.cos t := by
      have hca : Real.cos t = p.1 / r0 := by
        simpa [z, t, r0, hz_norm] using Complex.cos_arg hz_ne
      rw [hca, mul_div_cancel₀ _ hp_rpos.ne']
    have hpy : p.2 = -r0 * Real.sin t := by
      have hsa : Real.sin t = -p.2 / r0 := by
        simpa [z, t, r0, hz_norm] using Complex.sin_arg z
      rw [hsa, neg_mul, mul_div_cancel₀ _ hp_rpos.ne', neg_neg]
    have hr0_lt : r0 < R t := by
      dsimp [R]; split_ifs with h
      · -- Wait: could r0 ≥ 1 if cos t ≥ 0 and H < 1/6?
        -- If cos t ≥ 0, then x ≥ 0, so x²/2 + x³/3 ≥ x²/2 and y²/2 + x²/2 ≤ H < 1/6, so r0² < 1/3 < 1!
        have hx_nn : 0 ≤ p.1 := by rw [hpx]; exact mul_nonneg hp_rpos.le h
        have hr2_lt : r0 ^ 2 < 1 := by
          rw [Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2)]
          dsimp [quadExH] at hHp
          nlinarith [pow_nonneg hx_nn 3]
        nlinarith
      · push Not at h
        have hx := hp.1
        rw [hpx] at hx
        exact (lt_div_iff_of_neg h).mpr (by linarith)
    have hgt : g t r0 = c := by
      have : quadExH p = g t r0 := by
        dsimp only [quadExH, g]; rw [hpx, hpy]
        linear_combination (r0 ^ 2 / 2) * Real.cos_sq_add_sin_sq t
      linarith
    have hreq : r0 = rc t := hrc_uniq t r0 hp_rpos.le hr0_lt hgt
    exact ⟨t, by ext <;> [simp [β, hpx, hreq]; simp [β, hpy, hreq]]⟩
  refine ⟨fun p => ⟨by dsimp [cross, quadEx]; ring, hH_fderiv p, by dsimp [quadEx]; ring⟩,
    hcross_pos,
    fun c hc0 hc16 => by
      obtain ⟨β, h1, h2, h3, _⟩ := horbit_of_c c hc0 hc16
      exact ⟨β, h1, h2, h3⟩,
    fun p hp => by
      have hpos : 0 < quadExH p := by
        dsimp [quadExH]
        have hx := hp.1
        by_cases hx0 : p.1 = 0
        · have hy0 : p.2 ≠ 0 := fun h => hp.2.2 (Prod.ext hx0 h)
          rw [hx0]; positivity
        · have : 0 < p.1 ^ 2 := sq_pos_of_ne_zero hx0
          nlinarith [sq_nonneg p.2]
      obtain ⟨β, h1, h2, h3, h4⟩ := horbit_of_c (quadExH p) hpos hp.2.1
      exact ⟨β, h1, h2, fun t => ⟨(h3 t).1, (h3 t).2.1⟩, h4 p hp rfl⟩⟩

end Mo279695Proof

theorem OMA.solution : type_of% @OMA.S_mo_279695_c2.main :=
  ⟨fun V p hr hc => Mo279695Proof.angForm_rescale V p hr hc,
   fun V γ T hγ hper hloc => Mo279695Proof.isochronize V γ T hγ hper hloc,
   fun V a b c d hV0 hP hQ htr hdet => by
     obtain ⟨δ, hδ, hne⟩ := Mo279695Proof.linear_center_nonzero V a b c d hV0 hP hQ htr hdet
     exact ⟨δ, hδ, hne, fun γ T hγ hper hball =>
       Mo279695Proof.isochronize V γ T hγ hper (fun s => ⟨(hball s).1.ne', hne _ (hball s).1 (hball s).2⟩)⟩,
   fun V f p hr hc hf => Mo279695Proof.adapted_metric_props V f p hr hc hf,
   Mo279695Proof.quadEx_props⟩
