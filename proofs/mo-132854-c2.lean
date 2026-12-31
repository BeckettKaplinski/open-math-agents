import OMAStatements.S_mo_132854_c2

open OMA.S_mo_132854_c2
open MeasureTheory intervalIntegral

namespace OMA.P_mo_132854_c2

lemma stdJ_apply {k : ℕ} (v : TorusVec k) : stdJ k v = (-v.2, v.1) := rfl

lemma wedgeCLM_apply {k : ℕ} (α β : TorusVec k →L[ℝ] ℝ) (v w : TorusVec k) :
    wedgeCLM α β v w = α v * β w - α w * β v := by
  simp only [wedgeCLM, sub_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul]
  ring

lemma dxCLM_apply {k : ℕ} (i : Fin k) (v : TorusVec k) : dxCLM i v = v.1 i := rfl

lemma dyCLM_apply {k : ℕ} (i : Fin k) (v : TorusVec k) : dyCLM i v = v.2 i := rfl

lemma proj₁_apply {m n : ℕ} (v : TorusVec (m + n)) :
    proj₁ m n v = (fun i => v.1 (Fin.castAdd n i), fun i => v.2 (Fin.castAdd n i)) := rfl

lemma proj₂_apply {m n : ℕ} (v : TorusVec (m + n)) :
    proj₂ m n v = (fun i => v.1 (Fin.natAdd m i), fun i => v.2 (Fin.natAdd m i)) := rfl

lemma extDerivOne_apply {k : ℕ} (α : OneForm k) (x v w : TorusVec k) :
    extDerivOne α x v w = fderiv ℝ α x v w - fderiv ℝ α x w v := rfl

lemma pullback_apply {k l : ℕ} (L : TorusVec k →L[ℝ] TorusVec l) (ω : TwoForm l)
    (x v w : TorusVec k) :
    pullback L ω x v w = ω (L x) (L v) (L w) := rfl

/-- Standard coordinate basis vectors on `TorusVec k`. -/
def eX {k : ℕ} (i : Fin k) : TorusVec k := (Pi.single i 1, 0)
def eY {k : ℕ} (i : Fin k) : TorusVec k := (0, Pi.single i 1)

lemma stdJ_eX {k : ℕ} (i : Fin k) : stdJ k (eX i) = eY i := by
  ext j <;> simp [stdJ, eX, eY]

lemma stdJ_eY {k : ℕ} (i : Fin k) : stdJ k (eY i) = -eX i := by
  ext j <;> simp [stdJ, eX, eY]

lemma isPeriodic_const {F : Type*} {k : ℕ} (c : F) : IsPeriodic k (fun _ => c) := by
  intro _ _ _; rfl

lemma isClosedTwoForm_const {k : ℕ} (B : TorusVec k →L[ℝ] TorusVec k →L[ℝ] ℝ) :
    IsClosedTwoForm (fun _ => B) := by
  intro x
  refine ⟨differentiableAt_const B, ?_⟩
  intro u v w
  simp [fderiv_const_apply]

lemma isTwoForm_wedge {k : ℕ} (α β : TorusVec k →L[ℝ] ℝ) :
    IsTwoForm (fun _ => wedgeCLM α β) := by
  intro _ v w
  simp [wedgeCLM_apply]

lemma isExactTwoForm_zero {k : ℕ} : IsExactTwoForm k (fun _ => 0) := by
  refine ⟨fun _ => 0, isPeriodic_const 0, contDiff_const, ?_⟩
  intro x v w
  simp [extDerivOne_apply, fderiv_const_apply]

/-- Derivative of `s ↦ β (x₀ + s • u + t • w) w`. -/
lemma hasDerivAt_form_s {k : ℕ} {β : OneForm k} (hβ : ContDiff ℝ 1 β)
    (u w : TorusVec k) (s t : ℝ) :
    HasDerivAt (fun s' => β (s' • u + t • w) w) (fderiv ℝ β (s • u + t • w) u w) s := by
  have hd : HasFDerivAt β (fderiv ℝ β (s • u + t • w)) (s • u + t • w) :=
    (hβ.differentiable one_ne_zero (s • u + t • w)).hasFDerivAt
  have hline : HasDerivAt (fun s' : ℝ => s' • u + t • w) u s := by
    simpa using ((hasDerivAt_id s).smul_const u).add_const (t • w)
  have hcomp : HasDerivAt (fun s' : ℝ => β (s' • u + t • w)) (fderiv ℝ β (s • u + t • w) u) s :=
    hd.comp_hasDerivAt s hline
  have heval : HasFDerivAt (ContinuousLinearMap.apply ℝ ℝ w)
      (ContinuousLinearMap.apply ℝ ℝ w) (β (s • u + t • w)) :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt
  exact heval.comp_hasDerivAt s hcomp

/-- Derivative of `t ↦ β (s • u + t • w) u`. -/
lemma hasDerivAt_form_t {k : ℕ} {β : OneForm k} (hβ : ContDiff ℝ 1 β)
    (u w : TorusVec k) (s t : ℝ) :
    HasDerivAt (fun t' => β (s • u + t' • w) u) (fderiv ℝ β (s • u + t • w) w u) t := by
  have hd : HasFDerivAt β (fderiv ℝ β (s • u + t • w)) (s • u + t • w) :=
    (hβ.differentiable one_ne_zero (s • u + t • w)).hasFDerivAt
  have hline : HasDerivAt (fun t' : ℝ => s • u + t' • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add (s • u)
  have hcomp : HasDerivAt (fun t' : ℝ => β (s • u + t' • w)) (fderiv ℝ β (s • u + t • w) w) t :=
    hd.comp_hasDerivAt t hline
  have heval : HasFDerivAt (ContinuousLinearMap.apply ℝ ℝ u)
      (ContinuousLinearMap.apply ℝ ℝ u) (β (s • u + t • w)) :=
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt
  exact heval.comp_hasDerivAt t hcomp

/-- `β (x + eX i) = β x` for a `ℤ^{2k}`-periodic function. -/
lemma periodic_add_eX {F : Type*} {k : ℕ} {β : TorusVec k → F} (hper : IsPeriodic k β)
    (x : TorusVec k) (i : Fin k) : β (x + eX i) = β x := by
  have h := hper x (Pi.single i 1) 0
  convert h using 2
  ext j
  · simp [eX, Pi.single_apply]
  · simp [eX]

/-- `β (x + eY i) = β x` for a `ℤ^{2k}`-periodic function. -/
lemma periodic_add_eY {F : Type*} {k : ℕ} {β : TorusVec k → F} (hper : IsPeriodic k β)
    (x : TorusVec k) (i : Fin k) : β (x + eY i) = β x := by
  have h := hper x 0 (Pi.single i 1)
  convert h using 2
  ext j
  · simp [eY]
  · simp [eY, Pi.single_apply]

/-- Integral of a `C¹` periodic exact 2-form over any coordinate 2-torus slice vanishes. -/
lemma sliceIntegral_exact_eq_zero {k : ℕ} {δ : TwoForm k} (hδ : IsExactTwoForm k δ)
    {u w : TorusVec k}
    (hu : ∃ i : Fin k, u = eX i ∨ u = eY i)
    (hw : ∃ j : Fin k, w = eX j ∨ w = eY j) :
    (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, δ (s • u + t • w) u w) = 0 := by
  rcases hδ with ⟨β, hper, hβ, heq⟩
  have hper_u : ∀ x, β (x + u) = β x := by
    rcases hu with ⟨i, rfl | rfl⟩
    · exact fun x => periodic_add_eX hper x i
    · exact fun x => periodic_add_eY hper x i
  have hper_w : ∀ x, β (x + w) = β x := by
    rcases hw with ⟨j, rfl | rfl⟩
    · exact fun x => periodic_add_eX hper x j
    · exact fun x => periodic_add_eY hper x j
  have hcont_fd : Continuous (fderiv ℝ β) := hβ.continuous_fderiv one_ne_zero
  have hcont_p : Continuous (fun p : ℝ × ℝ => fderiv ℝ β (p.1 • u + p.2 • w) u w) := by
    have h1 : Continuous (fun p : ℝ × ℝ => fderiv ℝ β (p.1 • u + p.2 • w)) :=
      hcont_fd.comp ((continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const))
    have h2 : Continuous (fun p : ℝ × ℝ => fderiv ℝ β (p.1 • u + p.2 • w) u) :=
      (ContinuousLinearMap.apply ℝ (TorusVec k →L[ℝ] ℝ) u).continuous.comp h1
    exact (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp h2
  have hcont_q : Continuous (fun p : ℝ × ℝ => fderiv ℝ β (p.1 • u + p.2 • w) w u) := by
    have h1 : Continuous (fun p : ℝ × ℝ => fderiv ℝ β (p.1 • u + p.2 • w)) :=
      hcont_fd.comp ((continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const))
    have h2 : Continuous (fun p : ℝ × ℝ => fderiv ℝ β (p.1 • u + p.2 • w) w) :=
      (ContinuousLinearMap.apply ℝ (TorusVec k →L[ℝ] ℝ) w).continuous.comp h1
    exact (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp h2
  have hrewrite :
      (fun t : ℝ => ∫ s in (0 : ℝ)..1, δ (s • u + t • w) u w) =
      (fun t : ℝ => (∫ s in (0 : ℝ)..1, fderiv ℝ β (s • u + t • w) u w) -
        (∫ s in (0 : ℝ)..1, fderiv ℝ β (s • u + t • w) w u)) := by
    funext t
    have hfun : (fun s : ℝ => δ (s • u + t • w) u w) =
        (fun s : ℝ => fderiv ℝ β (s • u + t • w) u w - fderiv ℝ β (s • u + t • w) w u) := by
      funext s; rw [heq, extDerivOne_apply]
    rw [hfun]
    have hip : IntervalIntegrable (fun s => fderiv ℝ β (s • u + t • w) u w) volume 0 1 :=
      (hcont_p.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
    have hiq : IntervalIntegrable (fun s => fderiv ℝ β (s • u + t • w) w u) volume 0 1 :=
      (hcont_q.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
    exact intervalIntegral.integral_sub hip hiq
  have hp_zero : ∀ t : ℝ, (∫ s in (0 : ℝ)..1, fderiv ℝ β (s • u + t • w) u w) = 0 := by
    intro t
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s' => β (s' • u + t • w) w) (fderiv ℝ β (s • u + t • w) u w) s :=
      fun s _ => hasDerivAt_form_s hβ u w s t
    have hi : IntervalIntegrable (fun s => fderiv ℝ β (s • u + t • w) u w) volume 0 1 :=
      (hcont_p.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    have h1 : β ((1 : ℝ) • u + t • w) = β ((0 : ℝ) • u + t • w) := by
      have : (1 : ℝ) • u + t • w = ((0 : ℝ) • u + t • w) + u := by simp [add_comm]
      rw [this, hper_u]
    rw [h1, sub_self]
  have hq_zero : ∀ s : ℝ, (∫ t in (0 : ℝ)..1, fderiv ℝ β (s • u + t • w) w u) = 0 := by
    intro s
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t' => β (s • u + t' • w) u) (fderiv ℝ β (s • u + t • w) w u) t :=
      fun t _ => hasDerivAt_form_t hβ u w s t
    have hi : IntervalIntegrable (fun t => fderiv ℝ β (s • u + t • w) w u) volume 0 1 :=
      (hcont_q.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    have h1 : β (s • u + (1 : ℝ) • w) = β (s • u + (0 : ℝ) • w) := by
      have : s • u + (1 : ℝ) • w = (s • u + (0 : ℝ) • w) + w := by simp
      rw [this, hper_w]
    rw [h1, sub_self]
  rw [hrewrite]
  simp_rw [hp_zero]
  simp only [zero_sub, intervalIntegral.integral_neg]
  have hswap :
      (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, fderiv ℝ β (s • u + t • w) w u) =
      (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, fderiv ℝ β (s • u + t • w) w u) := by
    symm
    have hcomp : IsCompact (Set.uIcc (0 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) 1) :=
      isCompact_uIcc.prod isCompact_uIcc
    have hint_prod : IntegrableOn (fun p : ℝ × ℝ => fderiv ℝ β (p.1 • u + p.2 • w) w u)
        (Set.uIcc (0 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) 1) (volume.prod volume) :=
      hcont_q.continuousOn.integrableOn_compact hcomp
    have hint_sub : IntegrableOn (fun p : ℝ × ℝ => fderiv ℝ β (p.1 • u + p.2 • w) w u)
        (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) (volume.prod volume) :=
      hint_prod.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
    have hint : Integrable (fun p : ℝ × ℝ => fderiv ℝ β (p.1 • u + p.2 • w) w u)
        ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod (volume.restrict (Set.uIoc (0 : ℝ) 1))) := by
      rwa [Measure.prod_restrict]
    have h1 := MeasureTheory.integral_integral_swap
      (f := fun (s t : ℝ) => fderiv ℝ β (s • u + t • w) w u) hint
    simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    have huIoc : Set.uIoc (0 : ℝ) 1 = Set.Ioc 0 1 := Set.uIoc_of_le (by norm_num)
    rw [huIoc] at h1
    exact h1
  rw [hswap]
  simp_rw [hq_zero]
  simp

/-- If a constant 2-form equals `π₁^* ω + π₂^* η + δ` with `δ` exact, its value on any mixed
coordinate pair `(u, w)` with `proj₂ u = 0` and `proj₁ w = 0` must be `0`. -/
lemma const_mixed_eq_zero_of_decomp {m n : ℕ} {B : TorusVec (m + n) →L[ℝ] TorusVec (m + n) →L[ℝ] ℝ}
    {u w : TorusVec (m + n)}
    (hu : ∃ i : Fin (m + n), u = eX i ∨ u = eY i)
    (hw : ∃ j : Fin (m + n), w = eX j ∨ w = eY j)
    (hpu : proj₂ m n u = 0) (hpw : proj₁ m n w = 0)
    (hdec : ∃ (ω : TwoForm m) (η : TwoForm n) (δ : TwoForm (m + n)),
      IsExactTwoForm (m + n) δ ∧
      ∀ x v₁ v₂, B v₁ v₂ =
        pullback (proj₁ m n) ω x v₁ v₂ + pullback (proj₂ m n) η x v₁ v₂ + δ x v₁ v₂) :
    B u w = 0 := by
  rcases hdec with ⟨ω, η, δ, hδ, heq⟩
  have hfun : ∀ s t : ℝ, B u w = δ (s • u + t • w) u w := by
    intro s t
    have h := heq (s • u + t • w) u w
    rw [pullback_apply, pullback_apply, hpu, hpw] at h
    simpa using h
  have hzero := sliceIntegral_exact_eq_zero hδ hu hw
  have hconst : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, δ (s • u + t • w) u w) = B u w := by
    simp_rw [← hfun]
    simp
  linarith

/-- Any form decomposable as `π₁^* ω + π₂^* η + δ` blocks membership of `crossKahler`. -/
lemma not_decomp_crossKahler {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {t : ℝ} (ht : 0 < |t|) :
    ¬ ∃ (ω : TwoForm m) (η : TwoForm n) (δ : TwoForm (m + n)),
        IsExactTwoForm (m + n) δ ∧
        ∀ x v w, crossKahler m n hm hn t x v w =
          pullback (proj₁ m n) ω x v w + pullback (proj₂ m n) η x v w + δ x v w := by
  intro hdec
  let i₀ : Fin (m + n) := ⟨0, by omega⟩
  let j₀ : Fin (m + n) := ⟨m, by omega⟩
  have hpu : proj₂ m n (eX i₀) = 0 := by
    ext k
    · simp only [proj₂_apply, eX, Pi.single_apply, Prod.fst_zero, Pi.zero_apply]
      have hne : Fin.natAdd m k ≠ i₀ := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_natAdd, i₀] at hv
        omega
      simp [hne]
    · simp [proj₂_apply, eX]
  have hpw : proj₁ m n (eX j₀) = 0 := by
    ext k
    · simp only [proj₁_apply, eX, Pi.single_apply, Prod.fst_zero, Pi.zero_apply]
      have hne : Fin.castAdd n k ≠ j₀ := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_castAdd, j₀] at hv
        omega
      simp [hne]
    · simp [proj₁_apply, eX]
  have hval : crossKahler m n hm hn t 0 (eX i₀) (eX j₀) = t := by
    simp [crossKahler, wedgeCLM_apply, dxCLM_apply, dyCLM_apply, eX, i₀, j₀]
    have hne : m ≠ 0 := by omega
    simp [hne]
  have hzero := const_mixed_eq_zero_of_decomp
    (B := crossKahler m n hm hn t 0)
    ⟨i₀, Or.inl rfl⟩ ⟨j₀, Or.inl rfl⟩ hpu hpw hdec
  rw [hval] at hzero
  exact (abs_pos.mp ht) hzero

/-- `InProductCone` implies the simpler linear decomposition `π₁^* ω + π₂^* η + δ`. -/
lemma decomp_of_inProductCone {m n : ℕ} {Ω : TwoForm (m + n)} (hc : InProductCone m n Ω) :
    ∃ (ω : TwoForm m) (η : TwoForm n) (δ : TwoForm (m + n)),
      IsExactTwoForm (m + n) δ ∧
      ∀ x v w, Ω x v w =
        pullback (proj₁ m n) ω x v w + pullback (proj₂ m n) η x v w + δ x v w := by
  rcases hc with ⟨r, c, ω, η, δ, _, _, _, hδ, heq⟩
  refine ⟨fun x => ∑ i : Fin r, c i • ω i x, fun x => ∑ i : Fin r, c i • η i x, δ, hδ, ?_⟩
  intro x v w
  rw [heq]
  simp only [pullback_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]

/-- `crossKahler m n hm hn t` is a smooth periodic Kähler form for `|t| < 2`. -/
lemma isKahlerForm_crossKahler (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) (ht : |t| < 2) :
    IsKahlerForm (m + n) (crossKahler m n hm hn t) := by
  let i₀ : Fin (m + n) := ⟨0, by omega⟩
  let j₀ : Fin (m + n) := ⟨m, by omega⟩
  have hij : i₀ ≠ j₀ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [i₀, j₀] at hv
    omega
  refine ⟨isPeriodic_const _, fun _ => contDiff_const, ?_, isClosedTwoForm_const _, ?_, ?_⟩
  · -- IsTwoForm
    intro x v w
    simp only [crossKahler, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_eq_mul, wedgeCLM_apply]
    have hsum : (∑ i : Fin (m + n), (dxCLM i v * dyCLM i w - dxCLM i w * dyCLM i v)) =
        -(∑ i : Fin (m + n), (dxCLM i w * dyCLM i v - dxCLM i v * dyCLM i w)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    ring
  · -- IsPositiveForm
    intro x v hv
    simp only [crossKahler, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_eq_mul, wedgeCLM_apply, dxCLM_apply, dyCLM_apply,
      stdJ_apply, Pi.neg_apply]
    have hsum : (∑ i : Fin (m + n), (v.1 i * v.1 i - (-v.2 i) * v.2 i)) =
        ∑ i : Fin (m + n), (v.1 i ^ 2 + v.2 i ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    set S := ∑ i : Fin (m + n), (v.1 i ^ 2 + v.2 i ^ 2)
    have hsub : v.1 i₀ ^ 2 + v.2 i₀ ^ 2 + (v.1 j₀ ^ 2 + v.2 j₀ ^ 2) ≤ S := by
      have hpair : ({i₀, j₀} : Finset (Fin (m + n))) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_univ_sum_of_nonneg (s := ({i₀, j₀} : Finset (Fin (m + n))))
        (f := fun i : Fin (m + n) => v.1 i ^ 2 + v.2 i ^ 2) (fun i => by positivity)
      rw [Finset.sum_pair hij] at hle
      exact hle
    have hSpos : 0 < S := by
      have hex : ∃ i : Fin (m + n), v.1 i ≠ 0 ∨ v.2 i ≠ 0 := by
        by_contra h
        push Not at h
        apply hv
        ext i
        · exact (h i).1
        · exact (h i).2
      rcases hex with ⟨i, hi⟩
      have hterm : 0 < v.1 i ^ 2 + v.2 i ^ 2 := by
        rcases hi with h1 | h2 <;> positivity
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := fun j : Fin (m + n) => v.1 j ^ 2 + v.2 j ^ 2)
          (fun j _ => by positivity) (Finset.mem_univ i))
    have hcross : v.1 i₀ * -v.2 j₀ - -v.2 i₀ * v.1 j₀ + (v.2 i₀ * v.1 j₀ - v.1 i₀ * v.2 j₀) =
        2 * (v.2 i₀ * v.1 j₀ - v.1 i₀ * v.2 j₀) := by ring
    rw [show v.1 ⟨0, by omega⟩ * -v.2 ⟨m, by omega⟩ - -v.2 ⟨0, by omega⟩ * v.1 ⟨m, by omega⟩ +
        (v.2 ⟨0, by omega⟩ * v.1 ⟨m, by omega⟩ - v.1 ⟨0, by omega⟩ * v.2 ⟨m, by omega⟩) =
        2 * (v.2 i₀ * v.1 j₀ - v.1 i₀ * v.2 j₀) from hcross]
    have hab : |t| * |2 * (v.2 i₀ * v.1 j₀ - v.1 i₀ * v.2 j₀)| ≤
        |t| * (v.1 i₀ ^ 2 + v.2 i₀ ^ 2 + (v.1 j₀ ^ 2 + v.2 j₀ ^ 2)) := by
      have h2 : |2 * (v.2 i₀ * v.1 j₀ - v.1 i₀ * v.2 j₀)| ≤
          v.1 i₀ ^ 2 + v.2 i₀ ^ 2 + (v.1 j₀ ^ 2 + v.2 j₀ ^ 2) := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (v.1 i₀ + v.2 j₀), sq_nonneg (v.1 i₀ - v.2 j₀),
          sq_nonneg (v.2 i₀ + v.1 j₀), sq_nonneg (v.2 i₀ - v.1 j₀)]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg t)
    have hneg : -(t * (2 * (v.2 i₀ * v.1 j₀ - v.1 i₀ * v.2 j₀))) ≤
        |t| * |2 * (v.2 i₀ * v.1 j₀ - v.1 i₀ * v.2 j₀)| := by
      calc -(t * (2 * (v.2 i₀ * v.1 j₀ - v.1 i₀ * v.2 j₀)))
          ≤ |t * (2 * (v.2 i₀ * v.1 j₀ - v.1 i₀ * v.2 j₀))| := neg_le_abs _
        _ = |t| * |2 * (v.2 i₀ * v.1 j₀ - v.1 i₀ * v.2 j₀)| := abs_mul _ _
    have hbound : -(t * (2 * (v.2 i₀ * v.1 j₀ - v.1 i₀ * v.2 j₀))) ≤ |t| * S :=
      le_trans hneg (le_trans hab (mul_le_mul_of_nonneg_left hsub (abs_nonneg t)))
    nlinarith
  · -- IsOneOneForm
    intro x v w
    simp only [crossKahler, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_eq_mul, wedgeCLM_apply, dxCLM_apply, dyCLM_apply,
      stdJ_apply, Pi.neg_apply]
    have hsum : (∑ i : Fin (m + n), ((-v.2 i) * w.1 i - (-w.2 i) * v.1 i)) =
        ∑ i : Fin (m + n), (v.1 i * w.2 i - w.1 i * v.2 i) := by
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    ring

/-- Expansion of any vector in `TorusVec 2` in the standard real basis. -/
lemma torusVec2_expand (v : TorusVec 2) :
    v = v.1 0 • eX 0 + v.1 1 • eX 1 + v.2 0 • eY 0 + v.2 1 • eY 1 := by
  ext i
  · fin_cases i <;> simp [eX, eY]
  · fin_cases i <;> simp [eX, eY]

lemma torus11Form_eval_eq (a b c d : ℝ) (x v w : TorusVec 2) :
    torus11Form a b c d x v w =
      a * (v.1 0 * w.2 0 - w.1 0 * v.2 0) +
      b * (v.1 1 * w.2 1 - w.1 1 * v.2 1) +
      c * ((v.1 0 * w.1 1 - w.1 0 * v.1 1) + (v.2 0 * w.2 1 - w.2 0 * v.2 1)) +
      d * ((v.1 0 * w.2 1 - w.1 0 * v.2 1) - (v.2 0 * w.1 1 - w.2 0 * v.1 1)) := by
  simp [torus11Form, wedgeCLM_apply, dxCLM_apply, dyCLM_apply]
  ring

lemma torus11Form_two_oneone (a b c d : ℝ) :
    IsTwoForm (torus11Form a b c d) ∧ IsOneOneForm (torus11Form a b c d) := by
  constructor
  · intro x v w
    rw [torus11Form_eval_eq, torus11Form_eval_eq]; ring
  · intro x v w
    rw [torus11Form_eval_eq, torus11Form_eval_eq]
    simp [stdJ_apply]; ring

lemma torus11Form_basis_eval (a b c d : ℝ) :
    torus11Form a b c d 0 (eX 0) (eY 0) = a ∧
    torus11Form a b c d 0 (eX 1) (eY 1) = b ∧
    torus11Form a b c d 0 (eX 0) (eX 1) = c ∧
    torus11Form a b c d 0 (eX 0) (eY 1) = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [torus11Form_eval_eq, eX, eY]

/-- Classification of constant real alternating `(1,1)`-forms on `T² × T²`. -/
lemma classify_constant_oneone (B : TorusVec 2 →L[ℝ] TorusVec 2 →L[ℝ] ℝ) :
    IsTwoForm (fun _ => B) ∧ IsOneOneForm (fun _ => B) ↔
      ∃! p : ℝ × ℝ × ℝ × ℝ, ∀ x, (fun _ => B) x = torus11Form p.1 p.2.1 p.2.2.1 p.2.2.2 x := by
  constructor
  · rintro ⟨htwo, hone⟩
    let a := B (eX 0) (eY 0)
    let b := B (eX 1) (eY 1)
    let c := B (eX 0) (eX 1)
    let d := B (eX 0) (eY 1)
    have hdiag : ∀ u : TorusVec 2, B u u = 0 := fun u => by
      have h := htwo 0 u u; linarith
    have hswap : ∀ u w : TorusVec 2, B w u = -B u w := fun u w => by
      have h := htwo 0 w u; exact h
    have hyy : B (eY 0) (eY 1) = c := by
      have h := hone 0 (eX 0) (eX 1)
      rw [stdJ_eX, stdJ_eX] at h
      exact h
    have hye : B (eY 0) (eX 1) = -d := by
      have h := hone 0 (eX 0) (eY 1)
      rw [stdJ_eX, stdJ_eY, map_neg] at h
      linarith
    have heq : ∀ x, B = torus11Form a b c d x := by
      intro x
      refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
      rw [torus11Form_eval_eq]
      conv_lhs => rw [torusVec2_expand v, torusVec2_expand w]
      simp only [map_add, map_smul, add_apply, smul_apply,
        smul_eq_mul, hdiag]
      rw [hswap (eX 0) (eX 1), hswap (eX 0) (eY 0), hswap (eX 0) (eY 1),
        hswap (eY 0) (eX 1), hswap (eX 1) (eY 1), hswap (eY 0) (eY 1), hyy, hye]
      ring
    refine ⟨(a, b, c, d), heq, ?_⟩
    rintro ⟨a', b', c', d'⟩ hp'
    have h0 := hp' 0
    have h1 := torus11Form_basis_eval a' b' c' d'
    have ha : a' = a := by
      have := congrArg (fun M : TorusVec 2 →L[ℝ] TorusVec 2 →L[ℝ] ℝ => M (eX 0) (eY 0)) h0
      linarith [h1.1]
    have hb : b' = b := by
      have := congrArg (fun M : TorusVec 2 →L[ℝ] TorusVec 2 →L[ℝ] ℝ => M (eX 1) (eY 1)) h0
      linarith [h1.2.1]
    have hc : c' = c := by
      have := congrArg (fun M : TorusVec 2 →L[ℝ] TorusVec 2 →L[ℝ] ℝ => M (eX 0) (eX 1)) h0
      linarith [h1.2.2.1]
    have hd : d' = d := by
      have := congrArg (fun M : TorusVec 2 →L[ℝ] TorusVec 2 →L[ℝ] ℝ => M (eX 0) (eY 1)) h0
      linarith [h1.2.2.2]
    subst ha; subst hb; subst hc; subst hd; rfl
  · rintro ⟨⟨a, b, c, d⟩, h, _⟩
    have hB : B = torus11Form a b c d 0 := h 0
    have ht11 := torus11Form_two_oneone a b c d
    constructor
    · intro x v w; rw [hB]; exact ht11.1 0 v w
    · intro x v w; rw [hB]; exact ht11.2 0 v w

/-- Lorentz-cone characterization of constant Kähler forms on `T² × T²`. -/
lemma isKahlerForm_torus11Form_iff (a b c d : ℝ) :
    IsKahlerForm 2 (torus11Form a b c d) ↔ 0 < a ∧ 0 < b ∧ c ^ 2 + d ^ 2 < a * b := by
  have hQ : ∀ v : TorusVec 2,
      torus11Form a b c d 0 v (stdJ 2 v) =
        a * (v.1 0 ^ 2 + v.2 0 ^ 2) + b * (v.1 1 ^ 2 + v.2 1 ^ 2) +
        2 * c * (v.2 0 * v.1 1 - v.1 0 * v.2 1) +
        2 * d * (v.1 0 * v.1 1 + v.2 0 * v.2 1) := by
    intro v
    rw [torus11Form_eval_eq]
    simp [stdJ_apply]
    ring
  constructor
  · rintro ⟨_, _, _, _, hpos, _⟩
    have ha : 0 < a := by
      have hv : (eX (0 : Fin 2)) ≠ 0 := by
        intro h; have := congrArg (fun p : TorusVec 2 => p.1 0) h; simp [eX] at this
      have h := hpos 0 (eX 0) hv
      rw [hQ] at h; simpa [eX] using h
    have hb : 0 < b := by
      have hv : (eX (1 : Fin 2)) ≠ 0 := by
        intro h; have := congrArg (fun p : TorusVec 2 => p.1 1) h; simp [eX] at this
      have h := hpos 0 (eX 1) hv
      rw [hQ] at h; simpa [eX] using h
    let v₀ : TorusVec 2 := (fun i => if i = 0 then -d else a, fun i => if i = 0 then -c else 0)
    have hv₀ : v₀ ≠ 0 := by
      intro h
      have := congrArg (fun p : TorusVec 2 => p.1 1) h
      simp [v₀] at this
      linarith
    have h0 := hpos 0 v₀ hv₀
    rw [hQ] at h0
    have hcalc :
        a * (v₀.1 0 ^ 2 + v₀.2 0 ^ 2) + b * (v₀.1 1 ^ 2 + v₀.2 1 ^ 2) +
        2 * c * (v₀.2 0 * v₀.1 1 - v₀.1 0 * v₀.2 1) +
        2 * d * (v₀.1 0 * v₀.1 1 + v₀.2 0 * v₀.2 1) = a * (a * b - c ^ 2 - d ^ 2) := by
      simp [v₀]; ring
    rw [hcalc] at h0
    exact ⟨ha, hb, by nlinarith⟩
  · rintro ⟨ha, hb, hdet⟩
    have ht11 := torus11Form_two_oneone a b c d
    refine ⟨isPeriodic_const _, fun _ => contDiff_const, ht11.1, isClosedTwoForm_const _, ?_, ht11.2⟩
    intro x v hv
    change 0 < torus11Form a b c d 0 v (stdJ 2 v)
    rw [hQ]
    have hsq :
        a * (a * (v.1 0 ^ 2 + v.2 0 ^ 2) + b * (v.1 1 ^ 2 + v.2 1 ^ 2) +
          2 * c * (v.2 0 * v.1 1 - v.1 0 * v.2 1) +
          2 * d * (v.1 0 * v.1 1 + v.2 0 * v.2 1)) =
        (a * v.1 0 + d * v.1 1 - c * v.2 1) ^ 2 +
        (a * v.2 0 + c * v.1 1 + d * v.2 1) ^ 2 +
        (a * b - c ^ 2 - d ^ 2) * (v.1 1 ^ 2 + v.2 1 ^ 2) := by ring
    by_cases h2 : v.1 1 = 0 ∧ v.2 1 = 0
    · have h1 : v.1 0 ≠ 0 ∨ v.2 0 ≠ 0 := by
        by_contra h
        push Not at h
        apply hv
        ext i
        · fin_cases i
          · exact h.1
          · exact h2.1
        · fin_cases i
          · exact h.2
          · exact h2.2
      have hpos1 : 0 < v.1 0 ^ 2 + v.2 0 ^ 2 := by rcases h1 with h' | h' <;> positivity
      rw [h2.1, h2.2]
      nlinarith
    · have hpos2 : 0 < v.1 1 ^ 2 + v.2 1 ^ 2 := by
        by_cases h11 : v.1 1 = 0
        · have h21 : v.2 1 ≠ 0 := fun h' => h2 ⟨h11, h'⟩
          positivity
        · positivity
      nlinarith [sq_nonneg (a * v.1 0 + d * v.1 1 - c * v.2 1),
        sq_nonneg (a * v.2 0 + c * v.1 1 + d * v.2 1)]

/-- Cohomological splitting characterization for constant `(1,1)`-forms on `T² × T²`. -/
lemma torus11Form_decomp_iff (a b c d : ℝ) :
    (∃ (ω : TwoForm 1) (η : TwoForm 1) (δ : TwoForm 2),
      IsExactTwoForm 2 δ ∧
      ∀ x v w, torus11Form a b c d x v w =
        pullback (proj₁ 1 1) ω x v w + pullback (proj₂ 1 1) η x v w + δ x v w) ↔
    c = 0 ∧ d = 0 := by
  constructor
  · intro hdec
    have hpu : proj₂ 1 1 (eX (0 : Fin 2)) = 0 := by
      ext k <;> fin_cases k <;> simp [proj₂, eX, Fin.natAdd]
    have hpwX : proj₁ 1 1 (eX (1 : Fin 2)) = 0 := by
      ext k <;> fin_cases k <;> simp [proj₁, eX, Fin.castAdd]
    have hpwY : proj₁ 1 1 (eY (1 : Fin 2)) = 0 := by
      ext k <;> fin_cases k <;> simp [proj₁, eY, Fin.castAdd]
    have hc := const_mixed_eq_zero_of_decomp
      (B := torus11Form a b c d 0)
      ⟨0, Or.inl rfl⟩ ⟨1, Or.inl rfl⟩ hpu hpwX hdec
    have hd := const_mixed_eq_zero_of_decomp
      (B := torus11Form a b c d 0)
      ⟨0, Or.inl rfl⟩ ⟨1, Or.inr rfl⟩ hpu hpwY hdec
    have hb := torus11Form_basis_eval a b c d
    exact ⟨by linarith [hb.2.2.1], by linarith [hb.2.2.2]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun _ => a • wedgeCLM (dxCLM 0) (dyCLM 0),
      fun _ => b • wedgeCLM (dxCLM 0) (dyCLM 0), fun _ => 0, isExactTwoForm_zero, ?_⟩
    intro x v w
    rw [torus11Form_eval_eq]
    simp [pullback_apply, proj₁, proj₂, wedgeCLM_apply, dxCLM_apply, dyCLM_apply,
      Fin.castAdd, Fin.natAdd]

end OMA.P_mo_132854_c2

theorem OMA.solution : type_of% @OMA.S_mo_132854_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E F _ _ _ _ J K ω η hω hη hJ hK
    refine ⟨?_, ?_⟩
    · intro e f hef
      rcases hef with he | hf
      · have h1 := hω e he
        have h2 : 0 ≤ η f (K f) := by
          by_cases hf0 : f = 0
          · simp [hf0]
          · exact le_of_lt (hη f hf0)
        linarith
      · have h2 := hη f hf
        have h1 : 0 ≤ ω e (J e) := by
          by_cases he0 : e = 0
          · simp [he0]
          · exact le_of_lt (hω e he0)
        linarith
    · intro e₁ e₂ f₁ f₂
      rw [hJ, hK]
  · intro m n hm hn t htpos htlt
    refine ⟨OMA.P_mo_132854_c2.isKahlerForm_crossKahler m n hm hn t htlt, ?_, ?_⟩
    · intro hc
      exact OMA.P_mo_132854_c2.not_decomp_crossKahler hm hn htpos
        (OMA.P_mo_132854_c2.decomp_of_inProductCone hc)
    · exact OMA.P_mo_132854_c2.not_decomp_crossKahler hm hn htpos
  · exact OMA.P_mo_132854_c2.classify_constant_oneone
  · exact OMA.P_mo_132854_c2.isKahlerForm_torus11Form_iff
  · exact OMA.P_mo_132854_c2.torus11Form_decomp_iff
