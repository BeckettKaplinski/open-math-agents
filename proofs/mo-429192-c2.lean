import OMAStatements.S_mo_429192_c2

open Complex Filter Set MeasureTheory HurwitzZeta
open scoped Topology Real
noncomputable section
namespace OMA.S_mo_429192_c2

/- 先从两个正系数级数出发。后面只用 Jacobi theta 的变量反演，
不调用任何 zeta 或 L 函数的函数方程。 -/

private def a (n : ℕ) : ℂ := (n : ℂ) / (n + 1)
private def D := LSeries a

private lemma a_bound (n : ℕ) (_ : n ≠ 0) : ‖a n‖ ≤ 1 := by
  have h : a n = ((n : ℝ) / (n + 1) : ℝ) := by simp [a]
  rw [h, norm_real, Real.norm_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).2 (by linarith)

private lemma D_an {s : ℂ} (h : 1 < s.re) : AnalyticAt ℂ D s := by
  have hd : DifferentiableOn ℂ D {z : ℂ | 1 < z.re} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    refine (LSeries_hasDerivAt ?_).differentiableAt
    refine (LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, a_bound⟩).trans_lt ?_
    exact_mod_cast (show 1 < z.re from hz)
  exact hd.analyticOnNhd (isOpen_lt continuous_const continuous_re) s h

private lemma D_sum {s : ℂ} (h : 1 < s.re) :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s - 1))) (D s) := by
  have hs : HasSum (LSeries.term a s) (D s) :=
    (LSeriesSummable_of_bounded_of_one_lt_re a_bound h).LSeriesHasSum
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, LSeries.term_zero, sub_zero] at hs
  refine hs.congr_fun fun n ↦ ?_
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), a, Nat.cast_succ,
    cpow_sub _ _ hn, cpow_one, add_assoc, one_add_one_eq_two]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

private lemma D_shift {s : ℂ} (h : 0 < s.re) :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ s)) (D (s + 1)) := by
  simpa only [add_sub_cancel_right] using D_sum (s := s + 1) (by simp [h])

private def T (x : ℝ) : ℝ := (cosKernel 0 x - 1) / 2

private lemma gauss_sum {x : ℝ} (hx : 0 < x) : HasSum (gaussian x) (T x) := by
  unfold gaussian
  simpa [T, mul_assoc] using (hasSum_nat_cosKernel₀ 0 hx).div_const 2

private lemma Q_sum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) * gaussian x n) (Q x) := by
  refine Summable.hasSum (Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    (gauss_sum hx).summable)
  · unfold gaussian
    positivity
  · apply mul_le_of_le_one_left (Real.exp_pos _).le
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma A_eq {x : ℝ} (hx : 0 < x) : A x = T x - Q x := by
  unfold A
  refine (HasSum.congr_fun ((gauss_sum hx).sub (Q_sum hx)) fun n ↦ ?_).tsum_eq
  field_simp
  ring

private lemma Q_nonneg (x : ℝ) : 0 ≤ Q x :=
  tsum_nonneg fun n ↦ by unfold gaussian; positivity

private lemma theta_mellin {s : ℂ} (hs : 0 < s.re) (b : ℕ → ℝ) (u : ℝ → ℝ) (z : ℂ)
    (hu : ∀ x : ℝ, 0 < x → HasSum (fun n ↦ b n * gaussian x n) (u x))
    (hz : HasSum (fun n : ℕ ↦ (b n : ℂ) / ((n : ℂ) + 1) ^ s) z) :
    mellin (fun x ↦ (u x : ℂ)) (s / 2) = Gammaℝ s * z := by
  have hsum : Summable (fun n : ℕ ↦ ‖(b n : ℂ)‖ / |(n : ℝ) + 1| ^ s.re) := by
    refine hz.summable.norm.congr fun n ↦ ?_
    have hn : 0 < (n : ℝ) + 1 := by positivity
    rw [norm_div, abs_of_pos hn, ← norm_cpow_eq_rpow_re_of_pos hn, ofReal_add,
      ofReal_one, ofReal_natCast]
  have hm := hasSum_mellin_pi_mul_sq (r := fun n : ℕ ↦ (n : ℝ) + 1)
    (a := fun n ↦ (b n : ℂ)) (F := fun x ↦ (u x : ℂ)) hs (by
      intro x hx
      refine (hasSum_ofReal.mpr (hu x hx)).congr_fun fun n ↦ ?_
      rw [if_neg (by positivity : (n : ℝ) + 1 ≠ 0), ofReal_mul]
      rfl) hsum
  refine hm.unique ((hz.mul_left (Gammaℝ s)).congr_fun fun n ↦ ?_)
  rw [abs_of_pos (by positivity : 0 < (n : ℝ) + 1), ofReal_add, ofReal_one,
    ofReal_natCast, mul_div_assoc]

private lemma Q_mellin {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x ↦ (Q x : ℂ)) (s / 2) = Gammaℝ s * D (s + 1) := by
  refine theta_mellin hs (fun n ↦ 1 / ((n : ℝ) + 2)) Q _
    (fun _ hx ↦ Q_sum hx) ((D_shift hs).congr_fun fun n ↦ ?_)
  push_cast
  rw [div_div]

private def P : WeakFEPair ℂ := hurwitzEvenFEPair 0
private def M (s : ℂ) := P.Λ (s / 2) / 2
private def step (s : ℂ) := M s * (Gammaℝ s)⁻¹

private lemma M_expand (s : ℂ) :
    M s = P.Λ₀ (s / 2) / 2 - 1 / s - 1 / (1 - s) := by
  unfold M WeakFEPair.Λ
  rw [show P.f₀ = 1 by simp [P, hurwitzEvenFEPair], show P.g₀ = 1 by rfl,
    show P.ε = 1 by rfl, show P.k = 1 / 2 by rfl, ofReal_div, ofReal_one,
    ofReal_ofNat, smul_eq_mul, smul_eq_mul, mul_one, mul_one, sub_div, sub_div,
    show (1 : ℂ)/2 - s/2 = (1-s)/2 by ring, div_div, div_mul_cancel₀ _ two_ne_zero, div_div, div_mul_cancel₀ _ two_ne_zero]

private lemma step_right {s : ℂ} (h : 1 < s.re) : step s = D s + D (s + 1) := by
  have h0 : 0 < s.re := lt_trans zero_lt_one h
  have hm : mellin (fun x ↦ (T x : ℂ)) (s / 2) = M s := by
    have hp := (P.hasMellin (s := s / 2) (by
      change 1 / 2 < (s / 2).re
      rwa [div_ofNat_re, div_lt_div_iff_of_pos_right two_pos])).2
    unfold M
    rw [← hp, ← mellin_div_const]
    simp [P, T, hurwitzEvenFEPair, evenKernel_eq_cosKernel_of_zero]
  have he := theta_mellin h0 (fun _ ↦ 1) T (D s + D (s + 1))
    (fun _ hx ↦ by simpa using gauss_sum hx)
    (((D_sum h).add (D_shift h0)).congr_fun (fun n ↦ by
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
      have hk : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
      rw [cpow_sub _ _ hn, cpow_one, ofReal_one]
      have hp : ((n : ℂ) + 1) ^ s ≠ 0 := natCast_add_one_cpow_ne_zero n s
      field_simp
      ring))
  rw [hm] at he
  rw [step, he, mul_comm _ (Gammaℝ s)⁻¹, inv_mul_cancel_left₀ (Gammaℝ_ne_zero_of_re_pos h0)]


private lemma entire_part (s : ℂ) :
    AnalyticAt ℂ (fun z ↦ P.Λ₀ (z / 2) / 2) s :=
  ((P.differentiable_Λ₀.analyticAt (s / 2)).comp (f := fun z : ℂ ↦ z / 2)
    (show AnalyticAt ℂ (fun z : ℂ ↦ z / 2) s from analyticAt_id.div_const)).div_const

private lemma step_mer (s : ℂ) : MeromorphicAt step s := by
  unfold step
  simp only [M_expand]
  have h : MeromorphicAt (fun _ : ℂ ↦ (1 : ℂ)) s := .const _ _
  have i : MeromorphicAt (fun z : ℂ ↦ z) s := .id _
  exact (((entire_part s).meromorphicAt.fun_sub (h.fun_div i)).fun_sub
    (h.fun_div (h.fun_sub i))).fun_mul (differentiable_Gammaℝ_inv.analyticAt s).meromorphicAt

private lemma step_an {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) : AnalyticAt ℂ step s := by
  unfold step
  simp only [M_expand]
  have h : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) s := analyticAt_const
  have i : AnalyticAt ℂ (fun z : ℂ ↦ z) s := analyticAt_id
  exact (((entire_part s).fun_sub (h.fun_div i h0)).fun_sub
    (h.fun_div (h.fun_sub i) (sub_ne_zero.mpr h1.symm))).fun_mul
    (differentiable_Gammaℝ_inv.analyticAt s)

/- 在 Re s > 1-n 上逐次构造延拓，并验证相邻定义相容。 -/
private def branch : ℕ → ℂ → ℂ
  | 0 => D
  | n+1 => fun z ↦ step z - branch n (z + 1)

private lemma overlap (n : ℕ) (s : ℂ) (h : 1 < s.re + n) :
    branch (n+1) s = branch n s := by
  induction n generalizing s with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at h
    simp [branch, step_right h]
  | succ n ih =>
    rw [Nat.cast_succ] at h
    change step s - branch (n+1) (s+1) = step s - branch n (s+1)
    rw [ih (s + 1) (by rw [add_re, one_re]; linarith)]

private lemma stable (s : ℂ) {n m : ℕ} (h : 1 < s.re + n) (le : n ≤ m) :
    branch m s = branch n s := by
  induction m, le using Nat.le_induction with
  | base => rfl
  | succ m le ih =>
    rw [overlap m s (by linarith [show (n : ℝ) ≤ m by exact_mod_cast le]), ih]

private lemma domain (s : ℂ) : ∃ n : ℕ, 1 < s.re + n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 - s.re)
  exact ⟨n, by linarith⟩

private def F (s : ℂ) := branch (domain s).choose s

private lemma F_eq {n : ℕ} {s : ℂ} (h : 1 < s.re + n) : F s = branch n s := by
  unfold F
  rcases le_total n (domain s).choose with hle | hle
  · exact stable s h hle
  · exact (stable s (domain s).choose_spec hle).symm

private lemma local_branch {n : ℕ} {s : ℂ} (h : 1 < s.re + n) :
    branch n =ᶠ[𝓝 s] F := by
  filter_upwards [((continuous_re.add continuous_const).continuousAt :
    ContinuousAt (fun z : ℂ ↦ z.re + n) s).eventually (lt_mem_nhds h)] with z hz
  exact (F_eq hz).symm

private lemma F_mer : Meromorphic F := by
  have hm (n : ℕ) (s : ℂ) (h : 1 < s.re + n) : MeromorphicAt (branch n) s := by
    induction n generalizing s with
    | zero => exact (D_an (by simpa using h)).meromorphicAt
    | succ n ih =>
      rw [Nat.cast_succ] at h
      have ha : AnalyticAt ℂ (fun z : ℂ ↦ z + 1) s := by fun_prop
      exact (step_mer s).fun_sub ((ih (s+1) (by rw [add_re, one_re]; linarith)).comp_analyticAt (g := fun z : ℂ ↦ z+1) ha)
  intro s
  obtain ⟨n, hn⟩ := domain s
  exact (hm n s hn).congr ((local_branch hn).filter_mono nhdsWithin_le_nhds)

private lemma F_an (s : ℂ) (hs : ∀ n : ℕ, s ≠ 1 - (n : ℂ)) : AnalyticAt ℂ F s := by
  obtain ⟨n, hn⟩ := domain s
  refine AnalyticAt.congr ?_ (local_branch hn)
  induction n generalizing s with
  | zero => exact D_an (by simpa using hn)
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have ha : AnalyticAt ℂ (fun z : ℂ ↦ z + 1) s := by fun_prop
    have hb := ih (s+1) (fun k hk ↦ hs (k+1) (by push_cast; linear_combination hk))
      (by rw [add_re, one_re]; linarith)
    exact (step_an (by simpa using hs 1) (by simpa using hs 0)).fun_sub (hb.comp (f := fun z : ℂ ↦ z+1) ha)

private lemma F_right {s : ℂ} (hs : 1 < s.re) : F s = D s :=
  F_eq (n := 0) (by simpa using hs)

private lemma F_strip {s : ℂ} (hs : 0 < s.re) :
    Gammaℝ s * F s = M s - Gammaℝ s * D (s+1) := by
  rw [F_eq (n := 1) (by simpa using hs)]
  change Gammaℝ s * (step s - D (s + 1)) = _
  rw [step, mul_sub, mul_comm (M s),
    mul_inv_cancel_left₀ (Gammaℝ_ne_zero_of_re_pos hs)]


/- Q 的 Mellin 积分绝对收敛。先在实轴由正的级数值排除积分未定义，
再比较复指数和其实部对应的被积函数的模。 -/
private lemma D_shift_ne {t : ℝ} (ht : 0 < t) : D ((t : ℂ) + 1) ≠ 0 := by
  let f (n : ℕ) := 1 / (((n : ℝ) + 2) * ((n : ℝ) + 1) ^ t)
  have h : HasSum (fun n ↦ (f n : ℂ)) (D ((t : ℂ) + 1)) := by
    refine (D_shift (s := t) (by simpa)).congr_fun fun n ↦ ?_
    dsimp [f]
    rw [ofReal_div, ofReal_mul, ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [← h.tsum_eq, ← ofReal_tsum, ofReal_ne_zero]
  exact ((Complex.summable_ofReal.mp h.summable).tsum_pos
    (fun n ↦ by unfold f; positivity) 0 (by unfold f; positivity)).ne'

private lemma Q_conv {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun x ↦ (Q x : ℂ)) (s / 2) := by
  have hr : MellinConvergent (fun x ↦ (Q x : ℂ)) ((s.re : ℂ) / 2) := by
    by_contra he
    have hz := Q_mellin (s := s.re) (by simpa)
    rw [mellin, integral_undef he] at hz
    exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos (by simpa)) (D_shift_ne hs) hz.symm
  have hm : Measurable Q := by
    unfold Q gaussian
    apply Measurable.tsum
    intro n
    fun_prop
  have hu := (continuous_ofReal.measurable.comp hm).aestronglyMeasurable
    (μ := volume.restrict (Ioi (0 : ℝ)))
  change AEStronglyMeasurable (fun x : ℝ ↦ (Q x : ℂ)) _ at hu
  unfold MellinConvergent at hr ⊢
  rw [mellin_convergent_iff_norm (Subset.refl _) measurableSet_Ioi hu] at hr ⊢
  simpa only [div_ofNat_re, ofReal_re] using hr

private def R (f : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-(1 / 2 : ℂ)) • f x⁻¹

private lemma mellin_R {f : ℝ → ℂ} {s z : ℂ} (h : HasMellin f ((1-s)/2) z) :
    HasMellin (R f) (s/2) z := by
  have e : -(s / 2 + -(1 / 2)) = (1 - s) / 2 := by ring
  constructor
  · unfold R
    rw [MellinConvergent.cpow_smul]
    have hh := MellinConvergent.comp_rpow (f := f) (s := s / 2 + -(1 / 2))
      (show (-1 : ℝ) ≠ 0 by norm_num)
    simp only [Real.rpow_neg_one, ofReal_neg, ofReal_one, div_neg, div_one, e] at hh
    exact hh.mpr h.1
  · unfold R
    rw [mellin_cpow_smul, mellin_comp_inv, e, h.2]

private lemma mellin_sub {f g : ℝ → ℂ} {s a b : ℂ} (hf : HasMellin f s a)
    (hg : HasMellin g s b) : HasMellin (fun x ↦ f x - g x) s (a - b) := by
  rw [← hf.2, ← hg.2]
  exact hasMellin_sub hf.1 hg.1

private def cut := (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))
private lemma cut_transform {s : ℂ} (h : 0 < s.re) :
    HasMellin (fun x ↦ cut x / 2) (s/2) (1/s) := by
  have hc := hasMellin_one_Ioc (s := s/2) (by rw [div_ofNat_re]; positivity)
  refine ⟨hc.1.div_const 2, ?_⟩
  unfold cut
  rw [mellin_div_const, hc.2, div_div, div_mul_cancel₀ _ two_ne_zero]

private lemma mellin_congr {f g : ℝ → ℂ} {s z : ℂ} (hf : HasMellin f s z)
    (h : ∀ x : ℝ, 0 < x → x ≠ 1 → f x = g x) : HasMellin g s z := by
  have he : (fun x : ℝ ↦ (x : ℂ) ^ (s-1) • f x) =ᵐ[volume.restrict (Ioi 0)]
      (fun x : ℝ ↦ (x : ℂ) ^ (s-1) • g x) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) (1 : ℝ))]
      with x hx hx' using by rw [h x hx' hx]
  exact ⟨Integrable.congr hf.1 he, (integral_congr_ae he.symm).trans hf.2⟩


/- 把 theta 在零点的主项移出。两个截断项的 Mellin 积分
分别给出 1/s 与 1/(1-s)。 -/
private def w (x : ℝ) := x ^ (-(1/2 : ℝ))
private def B (x : ℝ) := T x - w x / 2
private def L (x : ℝ) := A x - w x / 2

private lemma w_pos {x : ℝ} (hx : 0 < x) : 0 < w x := Real.rpow_pos_of_pos hx _

private lemma w_inv {x : ℝ} (hx : 0 < x) : w x * w x⁻¹ = 1 := by
  have h := w_pos hx
  unfold w at *
  rw [Real.inv_rpow hx.le, mul_inv_cancel₀ h.ne']

private lemma R_eval (f : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    R f x = (w x : ℂ) * f x⁻¹ := by
  unfold R w
  rw [ofReal_cpow hx.le, smul_eq_mul, ofReal_neg, ofReal_div, ofReal_one, ofReal_ofNat]

private lemma B_symm {x : ℝ} (hx : 0 < x) : B x = w x * B x⁻¹ := by
  have h := evenKernel_functional_equation 0 x
  rw [evenKernel_eq_cosKernel_of_zero, one_div, one_div x, ← Real.rpow_neg hx.le] at h
  change cosKernel 0 x = w x * cosKernel 0 x⁻¹ at h
  unfold B T
  rw [h]
  linear_combination (w_inv hx) / 2

private lemma K_form {x : ℝ} (hx : 0 < x) :
    K x = B x - Q x - w x * Q x⁻¹ := by
  unfold K B w
  rw [A_eq hx]
  ring

private lemma K_symm (x : ℝ) (hx : 0 < x) : K x = w x * K x⁻¹ := by
  rw [K_form hx, K_form (inv_pos.mpr hx), inv_inv, B_symm hx,
    mul_sub, ← mul_assoc (w x) (w x⁻¹), w_inv hx, one_mul]
  ring

private lemma B_decomp (x : ℝ) (hx : 0 < x) (hne : x ≠ 1) :
    P.f_modif x / 2 - cut x / 2 - R (fun y ↦ cut y / 2) x = (B x : ℂ) := by
  rw [R_eval _ hx]
  have he : P.f x = (cosKernel 0 x : ℂ) := by
    change (evenKernel 0 x : ℂ) = _
    rw [evenKernel_eq_cosKernel_of_zero]
  rw [WeakFEPair.f_modif, Pi.add_apply, show P.f₀ = 1 by simp [P, hurwitzEvenFEPair],
    show P.g₀ = 1 by rfl, show P.ε = 1 by rfl, show P.k = 1 / 2 by rfl]
  rcases lt_or_gt_of_ne hne with h | h
  · have hinv : 1 < x⁻¹ := one_lt_inv₀ hx |>.mpr h
    rw [indicator_of_notMem (notMem_Ioi.mpr h.le),
      indicator_of_mem (mem_Ioo.mpr ⟨hx,h⟩), he, cut, indicator_of_mem (mem_Ioc.mpr ⟨hx,h.le⟩),
      indicator_of_notMem (show x⁻¹ ∉ Ioc 0 1 from fun hc ↦ hinv.not_ge hc.2)]
    unfold B T w
    push_cast
    simp only [smul_eq_mul]
    ring
  · have hinv : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
    rw [indicator_of_mem (mem_Ioi.mpr h), indicator_of_notMem (notMem_Ioo_of_ge h.le),
      he, cut, indicator_of_notMem (show x ∉ Ioc 0 1 from fun hc ↦ h.not_ge hc.2),
      indicator_of_mem (mem_Ioc.mpr ⟨inv_pos.mpr hx,hinv.le⟩)]
    unfold B T
    push_cast
    ring

private lemma B_transform {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    HasMellin (fun x ↦ (B x : ℂ)) (s / 2) (M s) := by
  have h' : 0 < (1 - s).re := by simpa
  have hp : HasMellin (fun x ↦ P.f_modif x / 2) (s/2) (P.Λ₀ (s/2) / 2) := by
    have hc : MellinConvergent P.f_modif (s/2) :=
      (P.isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1
    exact ⟨hc.div_const 2, mellin_div_const _ _ _⟩
  rw [M_expand]
  exact mellin_congr (mellin_sub (mellin_sub hp (cut_transform hs))
    (mellin_R (s := s) (cut_transform h'))) B_decomp

private lemma L_transform {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    HasMellin (fun x ↦ (L x : ℂ)) (s/2) (Gammaℝ s * F s) := by
  rw [F_strip hs]
  refine mellin_congr (mellin_sub (B_transform hs hs') ⟨Q_conv hs, Q_mellin hs⟩) ?_
  intro x hx _
  unfold L B
  rw [A_eq hx, ← ofReal_sub, sub_right_comm]

private lemma K_transform (s : ℂ) (hs : 0 < s.re) (hs' : s.re < 1) :
    HasMellin (fun x ↦ (K x : ℂ)) (s / 2) (H F s) := by
  have h' : 0 < (1 - s).re := by simpa
  rw [H, F_right (s := 2-s) (by simp; linarith), show (2 : ℂ) - s = 1 - s + 1 by ring]
  refine mellin_congr (mellin_sub (L_transform hs hs')
    (mellin_R (s := s) ⟨Q_conv h', Q_mellin h'⟩)) ?_
  intro x hx _
  rw [R_eval _ hx]
  unfold L K w
  push_cast
  ring

private lemma H_strip (s : ℂ) (hs : 0 < s.re) (hs' : s.re < 1) :
    H F (1-s) = H F s := by
  have h := mellin_R (s := s) (K_transform (1 - s) (by simpa) (by simpa))
  have he : HasMellin (fun x ↦ (K x : ℂ)) (s / 2) (H F (1-s)) := by
    refine mellin_congr h ?_
    intro x hx _
    rw [R_eval _ hx, ← ofReal_mul, ← K_symm x hx]
  exact he.2.symm.trans (K_transform s hs hs').2


/- 从开带上的直接积分证明延拓到所有非整数点。 -/
private def U : Set ℂ := (range ((↑) : ℤ → ℂ))ᶜ

private lemma U_sub {s : ℂ} (hs : s ∈ U) (k : ℤ) : (k : ℂ) - s ∈ U := by
  rintro ⟨m, hm⟩
  apply hs
  exact ⟨k-m, by push_cast; linear_combination -hm⟩

private lemma gamma_mer (s : ℂ) : MeromorphicAt Gammaℝ s := by
  simpa only [inv_inv] using (differentiable_Gammaℝ_inv.analyticAt s).meromorphicAt.fun_inv

private lemma gamma_an {s : ℂ} (hs : s ∈ U) : AnalyticAt ℂ Gammaℝ s := by
  have hn : Gammaℝ s ≠ 0 := by
    rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    exact hs ⟨-(2 * (n : ℤ)), by push_cast; exact hn.symm⟩
  simpa only [inv_inv] using
    (differentiable_Gammaℝ_inv.analyticAt s).fun_inv (inv_ne_zero hn)

private lemma F_an_U {s : ℂ} (hs : s ∈ U) : AnalyticAt ℂ F s :=
  F_an s fun n hn ↦ hs ⟨1 - (n : ℤ), by push_cast; exact hn.symm⟩

private lemma H_mer : Meromorphic (H F) := by
  intro s
  have a1 : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z) s := by fun_prop
  have a2 : AnalyticAt ℂ (fun z : ℂ ↦ 2 - z) s := by fun_prop
  exact ((gamma_mer s).fun_mul (F_mer s)).fun_sub
    (((gamma_mer (1 - s)).comp_analyticAt (g := fun z : ℂ ↦ 1 - z) a1).fun_mul
      ((F_mer (2 - s)).comp_analyticAt (g := fun z : ℂ ↦ 2 - z) a2))

private lemma H_an : AnalyticOnNhd ℂ (H F) U := by
  intro s hs
  have a1 : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z) s := by fun_prop
  have a2 : AnalyticAt ℂ (fun z : ℂ ↦ 2 - z) s := by fun_prop
  have h1 : 1 - s ∈ U := by simpa using U_sub hs 1
  have h2 : 2 - s ∈ U := by simpa using U_sub hs 2
  exact ((gamma_an hs).fun_mul (F_an_U hs)).fun_sub
    (((gamma_an h1).comp (f := fun z : ℂ ↦ 1 - z) a1).fun_mul
      ((F_an_U h2).comp (f := fun z : ℂ ↦ 2 - z) a2))

private lemma H_eq (s : ℂ) (hs : ∀ m : ℤ, s ≠ (m : ℂ)) : H F (1-s) = H F s := by
  have ha : AnalyticOnNhd ℂ (fun z ↦ H F (1-z)) U := by
    intro z hz
    exact (H_an (1 - z) (by simpa using U_sub hz 1)).comp (f := fun t : ℂ ↦ 1-t) (by fun_prop)
  have hc : IsPreconnected U :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) (countable_range _)).2
  let c : ℂ := 1/2 + I
  have hm : c ∈ U := by
    rintro ⟨m, he⟩
    have hi := congrArg Complex.im he
    norm_num [c] at hi
  have he : (fun z ↦ H F (1-z)) =ᶠ[𝓝 c] H F := by
    have hr : c.re ∈ Ioo (0 : ℝ) 1 := by norm_num [c]
    filter_upwards [continuous_re.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hr)]
      with z hz using H_strip z hz.1 hz.2
  exact ha.eqOn_of_preconnected_of_eventuallyEq H_an hc hm he
    (show s ∈ U from fun ⟨m, e⟩ ↦ hs m e.symm)


/- 对 x ≥ 1 作几何级数估计，再利用倒数变换处理 x < 1。 -/
private lemma gauss_bound {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    gaussian x n ≤ 1 / (4 * x) * (1 / 4 : ℝ) ^ n := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have e : (4 : ℝ) ≤ Real.exp π := by linarith [Real.pi_gt_three, Real.add_one_le_exp π]
  have e' : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
  have h₁ : π * (n : ℝ) + (x - 1) + π ≤ π * ((n : ℝ) + 1) ^ 2 * x := by
    have hv : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hu : 1 ≤ π * ((n : ℝ) + 1) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three])
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    nlinarith [mul_le_mul_of_nonneg_left hv Real.pi_pos.le,
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hx)]
  have h₂ : 4 * x * 4 ^ n ≤ Real.exp (π * ((n : ℝ) + 1) ^ 2 * x) := by
    calc
      _ ≤ Real.exp π * Real.exp (x - 1) * Real.exp π ^ n := by gcongr
      _ = Real.exp (π * (n : ℝ) + (x - 1) + π) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr h₁
  rw [gaussian, neg_mul, neg_mul, Real.exp_neg, one_div, one_div, inv_pow, ← mul_inv]
  exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr h₂

private lemma B_neg_large {x : ℝ} (hx : 1 ≤ x) : B x < 0 := by
  have hx0 := zero_lt_one.trans_le hx
  have h := hasSum_le (gauss_bound hx) (gauss_sum hx0)
    ((hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left
      (1 / (4*x)))
  have hw : x⁻¹ ≤ w x := by
    rw [w, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  unfold B
  apply sub_neg.mpr
  calc
    T x ≤ _ := h
    _ < x⁻¹ / 2 := by
      field_simp
      norm_num
    _ ≤ _ := by gcongr

private lemma B_neg {x : ℝ} (hx : 0 < x) : B x < 0 := by
  rcases le_or_gt 1 x with h|h
  · exact B_neg_large h
  · rw [B_symm hx]
    exact mul_neg_of_pos_of_neg (w_pos hx) (B_neg_large ((one_lt_inv₀ hx).mpr h).le)

private lemma L_neg (x : ℝ) (hx : 0 < x) : L x < 0 := by
  unfold L
  rw [A_eq hx, sub_right_comm]
  exact sub_neg.mpr ((B_neg hx).trans_le (Q_nonneg x))

private lemma K_neg (x : ℝ) (hx : 0 < x) : K x < 0 := by
  rw [K_form hx]
  linarith [B_neg hx, Q_nonneg x, mul_nonneg (w_pos hx).le (Q_nonneg x⁻¹)]

private lemma transform_neg {f : ℝ → ℝ} {t : ℝ} {z : ℂ}
    (hf : ∀ x : ℝ, 0 < x → f x < 0)
    (hm : HasMellin (fun x ↦ (f x : ℂ)) ((t : ℂ)/2) z) : z.re < 0 := by
  let g (x : ℝ) : ℂ := (x : ℂ) ^ ((t : ℂ)/2 - 1) • (f x : ℂ)
  have hi : IntegrableOn g (Ioi 0) := hm.1
  have hg (x : ℝ) (hx : 0 < x) : 0 < -RCLike.re (g x) := by
    dsimp only [g]
    rw [smul_eq_mul, show (t : ℂ)/2 - 1 = ((t/2-1 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cpow hx.le, ← ofReal_mul, RCLike.re_to_complex, ofReal_re]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx _) (hf x hx))
  have hp : 0 < ∫ x in Ioi (0 : ℝ), -RCLike.re (g x) := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi.re.neg).mpr
    · rw [inter_eq_self_of_subset_right (show Ioi (0 : ℝ) ⊆
        Function.support (-(fun x ↦ RCLike.re (g x))) from fun x hx ↦ (hg x hx).ne'),
        Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ (hg x hx).le)
  rw [integral_neg, integral_re hi, RCLike.re_to_complex] at hp
  rw [← hm.2]
  exact neg_pos.mp hp

private lemma real_neg (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    (F t).re < 0 ∧ (H F t).re < 0 := by
  refine ⟨?_, transform_neg K_neg (K_transform t ht ht')⟩
  have h := transform_neg L_neg (L_transform (s := t) ht ht')
  have he : Gammaℝ t = ((π ^ (-t/2) * Real.Gamma (t/2) : ℝ) : ℂ) := by
    rw [Gammaℝ_def, ofReal_mul, ← Gamma_ofReal, ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  rw [he, re_ofReal_mul] at h
  exact neg_of_mul_neg_right h (mul_nonneg (Real.rpow_pos_of_pos Real.pi_pos _).le
    (Real.Gamma_pos_of_pos (by positivity)).le)

end OMA.S_mo_429192_c2

open OMA.S_mo_429192_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_429192_c2.main := by
  refine ⟨F, F_mer, F_an, ?_, H_mer, K_symm, K_transform, H_eq, real_neg⟩
  intro s hs
  rw [F_right hs]
  exact D_sum hs

end
