import OMAStatements.S_mo_84154

/-!
# Half-plane non-vanishing and functional-equation order symmetry for Selberg L-functions

Source: https://mathoverflow.net/questions/84154

Splits `mo-84154` into two hypotheses:
* `H1`: for every primitive normalized `L : SelbergFunction` and every `s` with
  `s.re ≤ 0 ∨ s.re = 1`, `meromorphicOrderAt (L.gamma.complete L.F) s ≤ 1`
  (boundary non-vanishing on `Re(s) = 1` and global functional equation on `Re(s) ≤ 0`).
* `H2`: for every primitive normalized `L : SelbergFunction` and every `s ≠ 1/2` in the right
  half of the open critical strip (`1/2 ≤ s.re < 1`),
  `meromorphicOrderAt (L.gamma.complete L.F) s ≤ 1`.

Unconditionally proved here:
1. Analyticity of `L.F` on `ℂ \ {1}` from `L.continuation`, and analyticity of
   `L.gamma.complete L.F` on `{s | 0 < s.re ∧ s ≠ 1}` using `Complex.differentiableAt_Gamma`.
2. Non-vanishing of `L.gamma.complete L.F` on the half-plane `{s | 1 < s.re}` from
   `L.euler`, `Complex.Gamma_ne_zero_of_re_pos`, and `L.gamma.Q_pos`, yielding
   `meromorphicOrderAt (L.gamma.complete L.F) s = 0 ≤ 1` for all `1 < s.re`.
3. Analyticity of Schwarz reflection `z ↦ star (g (1 - star z))` and exact invariance
   `meromorphicOrderAt (L.gamma.complete L.F) s = meromorphicOrderAt (L.gamma.complete L.F) (1 - star s)`
   on the open critical strip `{s | 0 < s.re ∧ s.re < 1}`, reducing `0 < s.re < 1/2` to
   `1/2 < s.re < 1`.
-/

namespace OMA.R_mo_84154_R1

open OMA.S_mo_84154 Filter Topology

/-! ### 1. Analyticity of `L.gamma.complete L.F` on `{s | 0 < s.re ∧ s ≠ 1}` -/

private lemma gamma_arg_re_pos (D : GammaData) (j : Fin D.r) {s : ℂ} (hs : 0 < s.re) :
    0 < ((D.weight j : ℂ) * s + D.shift j).re := by
  have hw : 0 < D.weight j := D.weight_pos j
  have hsh : 0 ≤ (D.shift j).re := D.shift_re j
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  nlinarith

private lemma analyticAt_complete_of_re_pos_ne_one (L : SelbergFunction) {s : ℂ}
    (hre : 0 < s.re) (hne : s ≠ 1) :
    AnalyticAt ℂ (L.gamma.complete L.F) s := by
  rcases L.continuation with ⟨m, g, C, ρ, _, _, hgd, hg_eq, _⟩
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hsU : s ∈ U := ⟨hre, hne⟩
  have hdiff : DifferentiableOn ℂ (L.gamma.complete L.F) U := by
    intro z hz
    have hzre : 0 < z.re := hz.1
    have hzne : z ≠ 1 := hz.2
    have hF_eq : L.F =ᶠ[𝓝 z] fun w => g w / (w - 1) ^ m := by
      have hmem : {w : ℂ | w ≠ 1} ∈ 𝓝 z := isOpen_ne.mem_nhds hzne
      filter_upwards [hmem] with w hw
      have hgw := hg_eq w hw
      have hpow : (w - 1) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hw)
      rw [hgw, mul_div_cancel_left₀ _ hpow]
    have hF_diff : DifferentiableAt ℂ L.F z := by
      have hquot : DifferentiableAt ℂ (fun w => g w / (w - 1) ^ m) z :=
        (hgd z).div (((differentiableAt_id.sub (differentiableAt_const 1)).pow m))
          (pow_ne_zero m (sub_ne_zero.mpr hzne))
      exact hquot.congr_of_eventuallyEq hF_eq
    have hQ_ne : (L.gamma.Q : ℂ) ≠ 0 := by
      exact_mod_cast L.gamma.Q_pos.ne'
    have hQ_diff : DifferentiableAt ℂ (fun w : ℂ => (L.gamma.Q : ℂ) ^ w) z :=
      differentiableAt_id.const_cpow (Or.inl hQ_ne)
    have hG_diff : DifferentiableAt ℂ
        (fun w : ℂ => ∏ j : Fin L.gamma.r,
          Complex.Gamma ((L.gamma.weight j : ℂ) * w + L.gamma.shift j)) z := by
      have hterm : ∀ j : Fin L.gamma.r, DifferentiableAt ℂ
          (fun w : ℂ => Complex.Gamma ((L.gamma.weight j : ℂ) * w + L.gamma.shift j)) z := by
        intro j
        have harg_re : 0 < ((L.gamma.weight j : ℂ) * z + L.gamma.shift j).re :=
          gamma_arg_re_pos L.gamma j hzre
        have harg_ne : ∀ k : ℕ, (L.gamma.weight j : ℂ) * z + L.gamma.shift j ≠ -(k : ℂ) := by
          intro k heq
          have := congrArg Complex.re heq
          simp only [Complex.neg_re, Complex.natCast_re] at this
          have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith
        have hlin : DifferentiableAt ℂ
            (fun w : ℂ => (L.gamma.weight j : ℂ) * w + L.gamma.shift j) z :=
          (differentiableAt_const _ |>.mul differentiableAt_id).add (differentiableAt_const _)
        exact (Complex.differentiableAt_Gamma _ harg_ne).comp z hlin
      have hprod : ∀ s : Finset (Fin L.gamma.r), DifferentiableAt ℂ
          (fun w : ℂ => ∏ j ∈ s,
            Complex.Gamma ((L.gamma.weight j : ℂ) * w + L.gamma.shift j)) z := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [differentiableAt_const]
        | cons a s ha ih =>
          simpa only [Finset.prod_cons] using (hterm a).fun_mul ih
      exact hprod Finset.univ
    exact ((hQ_diff.mul hG_diff).mul hF_diff).differentiableWithinAt
  exact hdiff.analyticAt (hUopen.mem_nhds hsU)

/-! ### 2. Non-vanishing on `{s | 1 < s.re}` -/

private lemma complete_ne_zero_of_one_lt_re (L : SelbergFunction) {s : ℂ} (hs : 1 < s.re) :
    L.gamma.complete L.F s ≠ 0 := by
  unfold GammaData.complete
  have hQ_ne : (L.gamma.Q : ℂ) ≠ 0 := by
    exact_mod_cast L.gamma.Q_pos.ne'
  have hQpow : (L.gamma.Q : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hQ_ne]
    exact Complex.exp_ne_zero _
  have hGprod : (∏ j : Fin L.gamma.r,
      Complex.Gamma ((L.gamma.weight j : ℂ) * s + L.gamma.shift j)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact Complex.Gamma_ne_zero_of_re_pos (gamma_arg_re_pos L.gamma j (by linarith))
  have hFne : L.F s ≠ 0 := by
    rcases L.euler with ⟨b, C, θ, _, _, _, _, heul⟩
    rw [(heul s hs).2]
    exact Complex.exp_ne_zero _
  exact mul_ne_zero (mul_ne_zero hQpow hGprod) hFne

private lemma meromorphicOrderAt_complete_eq_zero_of_one_lt_re (L : SelbergFunction) {s : ℂ}
    (hs : 1 < s.re) : meromorphicOrderAt (L.gamma.complete L.F) s = 0 := by
  have hne : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have han : AnalyticAt ℂ (L.gamma.complete L.F) s :=
    analyticAt_complete_of_re_pos_ne_one L (by linarith) hne
  have hnz : L.gamma.complete L.F s ≠ 0 := complete_ne_zero_of_one_lt_re L hs
  rw [han.meromorphicOrderAt_eq]
  have ha0 : analyticOrderAt (L.gamma.complete L.F) s = 0 :=
    han.analyticOrderAt_eq_zero.mpr hnz
  rw [ha0]
  rfl

/-! ### 3. Schwarz reflection and order invariance on the open critical strip -/

private lemma hasDerivAt_conj_refl {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g (1 - star z)) :
    HasDerivAt (fun u : ℂ => star (g (1 - star u))) (-star (deriv g (1 - star z))) z := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hgd : HasDerivAt g (deriv g (1 - star z)) (1 - star z) := hg.hasDerivAt
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hgd
  have hmap : Tendsto (fun t : ℂ => -star t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℂ => -star t) := Complex.continuous_conj.neg
      have h0' : -star (0 : ℂ) = 0 := by simp
      simpa only [h0'] using (hcont.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
      intro h
      apply ht
      have h1 : star t = 0 := neg_eq_zero.mp h
      simpa using congrArg star h1
  have hcomp : Tendsto (fun t : ℂ => (-star t)⁻¹ • (g (1 - star z + (-star t)) - g (1 - star z)))
      (𝓝[≠] (0 : ℂ)) (𝓝 (deriv g (1 - star z))) := hslope.comp hmap
  have hstar_tend : Tendsto
      (fun t : ℂ => -star ((-star t)⁻¹ • (g (1 - star z + (-star t)) - g (1 - star z))))
      (𝓝[≠] (0 : ℂ)) (𝓝 (-star (deriv g (1 - star z)))) :=
    (Complex.continuous_conj.neg.continuousAt.tendsto).comp hcomp
  refine hstar_tend.congr fun t => ?_
  have harg : 1 - star (z + t) = 1 - star z + (-star t) := by
    simp only [star_add]
    ring
  rw [harg, smul_eq_mul, smul_eq_mul, star_mul, star_inv₀, star_neg, star_star, star_sub]
  ring

private lemma analyticAt_conj_refl {g : ℂ → ℂ} {s₀ : ℂ} (hg : AnalyticAt ℂ g (1 - star s₀)) :
    AnalyticAt ℂ (fun u : ℂ => star (g (1 - star u))) s₀ := by
  have hopen : ∀ᶠ w in 𝓝 (1 - star s₀), DifferentiableAt ℂ g w :=
    hg.eventually_analyticAt.mono fun _ hw => hw.differentiableAt
  rcases Metric.eventually_nhds_iff.mp hopen with ⟨r, hr, hball⟩
  have hdiff : DifferentiableOn ℂ (fun u : ℂ => star (g (1 - star u))) (Metric.ball s₀ r) := by
    intro z hz
    have hw : 1 - star z ∈ Metric.ball (1 - star s₀) r := by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have heq : (1 - star z) - (1 - star s₀) = -star (z - s₀) := by
        simp only [star_sub]
        ring
      rw [heq, norm_neg, Complex.star_def, Complex.norm_conj]
      exact hz
    exact (hasDerivAt_conj_refl (hball hw)).differentiableAt.differentiableWithinAt
  exact hdiff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))

private lemma meromorphicOrderAt_complete_refl (L : SelbergFunction) {s₀ : ℂ}
    (h0 : 0 < s₀.re) (h1 : s₀.re < 1) :
    meromorphicOrderAt (L.gamma.complete L.F) s₀ =
      meromorphicOrderAt (L.gamma.complete L.F) (1 - star s₀) := by
  let f : ℂ → ℂ := L.gamma.complete L.F
  let x₁ : ℂ := 1 - star s₀
  have hx₁0 : 0 < x₁.re := by
    simp only [x₁, Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
    linarith
  have hx₁1 : x₁.re < 1 := by
    simp only [x₁, Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
    linarith
  have hs₀_ne : s₀ ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hx₁_ne : x₁ ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hf₀ : AnalyticAt ℂ f s₀ := analyticAt_complete_of_re_pos_ne_one L h0 hs₀_ne
  have hf₁ : AnalyticAt ℂ f x₁ := analyticAt_complete_of_re_pos_ne_one L hx₁0 hx₁_ne
  rcases L.reflection with ⟨ω, hωnorm, hrefl⟩
  have hωne : ω ≠ 0 := by
    intro h
    rw [h, norm_zero] at hωnorm
    norm_num at hωnorm
  let S : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1}
  have hSopen : IsOpen S :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hSmem : S ∈ 𝓝[≠] s₀ := nhdsWithin_le_nhds (hSopen.mem_nhds ⟨h0, h1⟩)
  have hmap : Tendsto (fun z : ℂ => 1 - star z) (𝓝[≠] s₀) (𝓝[≠] x₁) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun z : ℂ => 1 - star z) :=
        continuous_const.sub Complex.continuous_conj
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
      intro heq
      apply hz
      have hst : star z = star s₀ := by
        have := congrArg (fun w : ℂ => 1 - w) heq
        simpa [x₁] using this
      simpa using congrArg star hst
  cases hord : meromorphicOrderAt f x₁ with
  | top =>
    rw [meromorphicOrderAt_eq_top_iff] at hord ⊢
    have hzero : ∀ᶠ z in 𝓝[≠] s₀, f (1 - star z) = 0 := hmap.eventually hord
    filter_upwards [hSmem, hzero] with z hzS hz0
    dsimp only [f] at hz0 ⊢
    rw [hrefl z hzS.1 hzS.2, hz0, star_zero, mul_zero]
  | coe n =>
    obtain ⟨g, hgan, hgnz, hgf⟩ := (meromorphicOrderAt_eq_int_iff hf₁.meromorphicAt).mp hord
    rw [meromorphicOrderAt_eq_int_iff hf₀.meromorphicAt]
    let h : ℂ → ℂ := fun z => (ω * (-1 : ℂ) ^ n) * star (g (1 - star z))
    refine ⟨h, analyticAt_const.mul (analyticAt_conj_refl hgan), ?_, ?_⟩
    · have hneg1 : (-1 : ℂ) ^ n ≠ 0 := zpow_ne_zero n (by norm_num)
      have hgst : star (g (1 - star s₀)) ≠ 0 := by
        intro h0'
        exact hgnz (by simpa [x₁] using congrArg star h0')
      exact mul_ne_zero (mul_ne_zero hωne hneg1) hgst
    · have hpull : ∀ᶠ z in 𝓝[≠] s₀, f (1 - star z) = ((1 - star z) - x₁) ^ n • g (1 - star z) :=
        hmap.eventually hgf
      filter_upwards [hSmem, hpull] with z hzS hfz
      dsimp only [f] at hfz ⊢
      rw [hrefl z hzS.1 hzS.2, hfz, smul_eq_mul, smul_eq_mul, star_mul]
      have hdiff : (1 - star z) - x₁ = -star (z - s₀) := by
        simp only [x₁, star_sub]
        ring
      rw [hdiff, star_zpow₀, star_neg, star_star]
      have hpow : (-(z - s₀)) ^ n = (-1 : ℂ) ^ n * (z - s₀) ^ n := by
        rw [← mul_zpow, neg_one_mul]
      rw [hpow]
      dsimp only [h]
      ring

/-! ### Hypotheses and main reduction -/

/-- Boundary and left half-plane non-vanishing: for every primitive normalized Selberg
L-function `L` and every `s` with `s.re ≤ 0 ∨ s.re = 1`, the completed L-function has
meromorphic order at most `1` at `s`. -/
def H1 : Prop :=
  ∀ L : SelbergFunction, Primitive L → (∑ j, (L.gamma.shift j).im) = 0 →
    ∀ s : ℂ, s.re ≤ 0 ∨ s.re = 1 → meromorphicOrderAt (L.gamma.complete L.F) s ≤ 1

/-- Right half of the open critical strip: for every primitive normalized Selberg L-function `L`
and every `s ≠ 1/2` with `1/2 ≤ s.re < 1`, the completed L-function has meromorphic order at
most `1` at `s`. -/
def H2 : Prop :=
  ∀ L : SelbergFunction, Primitive L → (∑ j, (L.gamma.shift j).im) = 0 →
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → s ≠ 1 / 2 →
      meromorphicOrderAt (L.gamma.complete L.F) s ≤ 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_84154.main := by
  intro h1 h2 L hprim hshift s hsne
  by_cases hgt1 : 1 < s.re
  · rw [meromorphicOrderAt_complete_eq_zero_of_one_lt_re L hgt1]
    exact zero_le_one
  · by_cases hle0 : s.re ≤ 0
    · exact h1 L hprim hshift s (Or.inl hle0)
    · by_cases heq1 : s.re = 1
      · exact h1 L hprim hshift s (Or.inr heq1)
      · have hpos : 0 < s.re := lt_of_not_ge hle0
        have hlt1 : s.re < 1 := lt_of_le_of_ne (not_lt.mp hgt1) heq1
        by_cases hge : 1 / 2 ≤ s.re
        · exact h2 L hprim hshift s hge hlt1 hsne
        · have hlt_half : s.re < 1 / 2 := lt_of_not_ge hge
          rw [meromorphicOrderAt_complete_refl L hpos hlt1]
          have hr_ge : 1 / 2 ≤ (1 - star s).re := by
            simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
            linarith
          have hr_lt : (1 - star s).re < 1 := by
            simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
            linarith
          have hr_ne : 1 - star s ≠ 1 / 2 := by
            intro heq
            have hre := congrArg Complex.re heq
            simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re,
              Complex.div_ofNat_re] at hre
            linarith
          exact h2 L hprim hshift (1 - star s) hr_ge hr_lt hr_ne

end OMA.R_mo_84154_R1
