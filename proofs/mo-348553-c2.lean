import OMAStatements.S_mo_348553_c2

open OMA.S_mo_348553_c2
open scoped ContDiff

namespace PoissonPartitions

noncomputable section

private def mass (m : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-m) * m ^ j / (j.factorial : ℝ)

private def row {n : ℕ} (m : ℝ) (x : Fin n → ℕ) : ℝ :=
  ∏ j, mass m (x j)

private lemma mass_sum {m : ℝ} (hm : 0 < m) : HasSum (mass m) 1 :=
  ProbabilityTheory.hasSum_one_poissonMeasure ⟨m, hm.le⟩

private lemma mass_first {m : ℝ} (hm : 0 < m) :
    HasSum (fun j : ℕ => (j : ℝ) * mass m j) m := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have h := (mass_sum hm).mul_left m
  rw [mul_one] at h
  refine h.congr_fun fun j => ?_
  simp only [mass, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hj : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
  field_simp

private lemma tensor {A B : Type} {f : A → ℝ} {g : B → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun x : A × B => f x.1 * g x.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm
    (summable_norm_iff.mpr hf.summable) (summable_norm_iff.mpr hg.summable))

private lemma product_sum {A : Type} {k : ℕ} (f : Fin k → A → ℝ)
    (h : ∀ i, HasSum (f i) 1) :
    HasSum (fun x : Fin k → A => ∏ i, f i (x i)) 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => A)).hasSum_iff]
    have ht := tensor (h 0) (ih (fun i => f i.succ) (fun i => h i.succ))
    rw [one_mul] at ht
    refine ht.congr_fun fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

private lemma row_sum (n : ℕ) {m : ℝ} (hm : 0 < m) :
    HasSum (fun x : Fin n → ℕ => row m x) 1 :=
  product_sum (fun _ => mass m) (fun _ => mass_sum hm)

private lemma row_first (n : ℕ) {m : ℝ} (hm : 0 < m) :
    HasSum (fun x : Fin n → ℕ => ((∑ i, x i : ℕ) : ℝ) * row m x) (n * m) := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).hasSum_iff]
    have ht := (tensor (mass_first hm) (row_sum n hm)).add (tensor (mass_sum hm) ih)
    rw [mul_one, one_mul] at ht
    rw [Nat.cast_succ, add_mul, one_mul, add_comm ((n : ℝ) * m)]
    refine ht.congr_fun fun p => ?_
    simp only [Function.comp_apply, Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ,
      row, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.cast_add]
    ring

private lemma row_formula {n : ℕ} (m : ℝ) (x : Fin n → ℕ) :
    row m x = Real.exp (-(n * m)) * m ^ (∑ i, x i) / ∏ i, ((x i).factorial : ℝ) := by
  simp only [row, mass, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul,
    mul_neg, Finset.prod_pow_eq_pow_sum]

/- 正总计数 K 时，似然中依赖均值的因子在 K / n 处严格取最大值。 -/
private lemma peak {n K : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    (hK : 0 < K) (hyK : (K : ℝ) = n * y) :
    Real.exp (-(n * x)) * x ^ K < Real.exp (-(n * y)) * y ^ K := by
  have hl := Real.log_lt_sub_one_of_pos (div_pos hx hy) (mt (div_eq_one_iff_eq hy.ne').mp hne)
  rw [Real.log_div hx.ne' hy.ne'] at hl
  have h : (K : ℝ) * (Real.log x - Real.log y) < n * (x - y) := by
    calc
      _ < (K : ℝ) * (x / y - 1) := mul_lt_mul_of_pos_left hl (by positivity)
      _ = _ := by rw [hyK]; field_simp
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_exp, Real.log_pow, Real.log_pow]
  linarith

/- d 是首段内已知背景强度的积分。 -/
private def estimate {n : ℕ} (d : ℝ) (x : Fin n → ℕ) : ℝ :=
  if x = 0 then 0 else ((∑ i, x i : ℕ) : ℝ) / n - d

private lemma row_mle {n : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 < d) (hnd : n * d ≤ 1)
    (x : Fin n → ℕ) :
    0 ≤ estimate d x ∧ ∀ c : ℝ, 0 ≤ c → c ≠ estimate d x →
      row (c + d) x < row (estimate d x + d) x := by
  have hn' : (0 : ℝ) < n := by positivity
  have hfac : 0 < ∏ i, ((x i).factorial : ℝ) :=
    Finset.prod_pos fun i _ => by positivity
  by_cases hz : x = 0
  · rw [estimate, if_pos hz]
    refine ⟨le_rfl, fun c hc hne => ?_⟩
    rw [row_formula, row_formula]
    apply div_lt_div_of_pos_right _ hfac
    have hzero : ∑ i, x i = 0 := by simp [hz]
    rw [hzero, pow_zero, pow_zero, mul_one, mul_one, Real.exp_lt_exp, neg_lt_neg_iff]
    exact mul_lt_mul_of_pos_left (by linarith [lt_of_le_of_ne hc (Ne.symm hne)]) hn'
  · have hK : 0 < ∑ i, x i := by
      by_contra! he
      apply hz
      exact funext fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (x j))).mp
        (Nat.eq_zero_of_le_zero he) i (Finset.mem_univ i)
    have h1 : (1 : ℝ) ≤ ((∑ i, x i : ℕ) : ℝ) := by exact_mod_cast hK
    have hnon : 0 ≤ estimate d x := by
      rw [estimate, if_neg hz, sub_nonneg, le_div_iff₀ hn', mul_comm d]
      exact hnd.trans h1
    refine ⟨hnon, fun c hc hne => ?_⟩
    rw [row_formula, row_formula]
    apply div_lt_div_of_pos_right _ hfac
    refine peak (by positivity) (by positivity) (by simpa using hne) hK ?_
    rw [estimate, if_neg hz, sub_add_cancel, mul_div_cancel₀ _ hn'.ne']

private def mean (n : ℕ) (b d : ℝ) : ℝ :=
  b + d * Real.exp (-(n * (b + d)))

private lemma row_mean {n : ℕ} (hn : 0 < n) {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b) :
    HasSum (fun x : Fin n → ℕ => estimate d x * row (b + d) x) (mean n b d) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hm : 0 < b + d := by positivity
  have h := (((row_first n hm).div_const (n : ℝ)).sub ((row_sum n hm).mul_left d)).add
    (hasSum_ite_eq (0 : Fin n → ℕ) (d * Real.exp (-(n * (b + d)))))
  rw [mul_div_cancel_left₀ _ hn'.ne', mul_one, add_sub_cancel_right] at h
  refine h.congr_fun fun x => ?_
  by_cases hx : x = 0
  · subst x
    simp [estimate, row_formula]
  · simp only [estimate, if_neg hx]
    ring

private lemma mean_strict (n : ℕ) (b : ℝ) {d e : ℝ} (hd : 0 < d)
    (hde : d < e) (he : n * e ≤ 1) : mean n b d < mean n b e := by
  have he' := hd.trans hde
  have hl := Real.log_lt_sub_one_of_pos (div_pos hd he')
    (mt (div_eq_one_iff_eq he'.ne').mp hde.ne)
  rw [Real.log_div hd.ne' he'.ne'] at hl
  have hr : d / e - 1 ≤ (n : ℝ) * (d - e) := by
    rw [sub_le_iff_le_add, div_le_iff₀ he']
    nlinarith [mul_le_mul_of_nonpos_right he (sub_nonpos.mpr hde.le)]
  rw [mean, mean, add_lt_add_iff_left, ← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_exp]
  linarith

/- 已知常数背景 r 加上支撑在观测起始段 [0,s] 内、总量为 b 的三角形信号。 -/
private def rate (r s z b : ℝ) : ℝ := r + (2 * b / s ^ 2) * max (s - z) 0

private lemma rate_cont (r s b : ℝ) : Continuous (fun z => rate r s z b) := by
  unfold rate
  fun_prop

private lemma rate_later (r s b : ℝ) {u v : ℝ} (hu : s ≤ u) (hv : u ≤ v) :
    (∫ z in u..v, rate r s z b) = (v - u) * r := by
  calc
    _ = (∫ _ : ℝ in u..v, r) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [Set.uIcc_of_le hv] at hz
      simp [rate, max_eq_right (sub_nonpos.mpr (hu.trans hz.1))]
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]

private lemma rate_first (r b : ℝ) {s u : ℝ} (hs : 0 < s) (hu : s ≤ u) :
    (∫ z in (0 : ℝ)..u, rate r s z b) = b + u * r := by
  have hc := rate_cont r s b
  have htri : (∫ z in (0 : ℝ)..s, rate r s z b) = s * r + b := by
    calc
      _ = (∫ z in (0 : ℝ)..s, r + (2 * b / s ^ 2) * (s - z)) := by
        apply intervalIntegral.integral_congr
        intro z hz
        rw [Set.uIcc_of_le hs.le] at hz
        simp [rate, max_eq_left (sub_nonneg.mpr hz.2)]
      _ = _ := by
        rw [intervalIntegral.integral_add intervalIntegrable_const
            ((show Continuous (fun z : ℝ => (2 * b / s ^ 2) * (s - z)) by fun_prop).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub intervalIntegrable_const
            ((show Continuous (fun z : ℝ => z) from continuous_id).intervalIntegrable 0 s),
          intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id,
          smul_eq_mul, smul_eq_mul]
        field_simp
        ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
    (hc.intervalIntegrable s u), htri, rate_later r s b le_rfl hu]
  ring

/- 任意多个后续区间都只贡献与参数无关的正因子。 -/
private lemma factor {s : ℝ} (r : ℝ) (hs : 0 < s) {k n : ℕ}
    (t : Fin (k+2) → ℝ) (ht : StrictMono t) (h0 : t 0 = 0) (hu : s ≤ t (Fin.succ 0))
    (x : Fin (k+1) → Fin n → ℕ) (b : ℝ) :
    likelihood (rate r s) t x b =
      row (b + t (Fin.succ 0) * r) (x 0) *
        ∏ i : Fin k, row ((t i.succ.succ - t i.succ.castSucc) * r) (x i.succ) := by
  unfold likelihood
  rw [Fin.prod_univ_succ, Fin.castSucc_zero, h0, rate_first r b hs hu]
  apply congrArg (fun a : ℝ => row (b + t (Fin.succ 0) * r) (x 0) * a)
  apply Finset.prod_congr rfl
  intro i _
  have hi : s ≤ t i.succ.castSucc :=
    hu.trans (ht.monotone (Fin.succ_le_castSucc_iff.mpr (Fin.succ_pos i)))
  rw [rate_later r s b hi (ht (Fin.castSucc_lt_succ_iff.mpr le_rfl)).le]
  rfl

private lemma partition_result {n k : ℕ} (hn : 0 < n) {s r : ℝ} (hr : 0 < r)
    (hs : 0 < s) (t : Fin (k+2) → ℝ) (ht : StrictMono t) (h0 : t 0 = 0)
    (hu : s ≤ t (Fin.succ 0)) (hnd : n * (t (Fin.succ 0) * r) ≤ 1) :
    ∃ est : (Fin (k+1) → Fin n → ℕ) → ℝ,
      (∀ x, 0 ≤ est x ∧ ∀ c : ℝ, 0 ≤ c → c ≠ est x →
        likelihood (rate r s) t x c < likelihood (rate r s) t x (est x)) ∧
      ∀ b : ℝ, 0 ≤ b →
        HasSum (fun x : Fin (k+1) → Fin n → ℕ => likelihood (rate r s) t x b) 1 ∧
        HasSum (fun x => est x * likelihood (rate r s) t x b)
          (mean n b (t (Fin.succ 0) * r)) := by
  let d := t (Fin.succ 0) * r
  have hd : 0 < d := mul_pos (hs.trans_le hu) hr
  let w := fun i : Fin k => (t i.succ.succ - t i.succ.castSucc) * r
  have hw : ∀ i, 0 < w i := fun i =>
    mul_pos (sub_pos.mpr (ht (Fin.castSucc_lt_succ_iff.mpr le_rfl))) hr
  refine ⟨fun x => estimate d (x 0), ?_, ?_⟩
  · intro x
    obtain ⟨hnon, hmax⟩ := row_mle hn hd hnd (x 0)
    refine ⟨hnon, fun c hc hne => ?_⟩
    rw [factor r hs t ht h0 hu, factor r hs t ht h0 hu]
    apply mul_lt_mul_of_pos_right (hmax c hc hne)
    apply Finset.prod_pos
    intro i _
    rw [row_formula]
    have hi : 0 < (t i.succ.succ - t i.succ.castSucc) * r := hw i
    positivity
  · intro b hb
    have htail := product_sum (fun i : Fin k => fun y : Fin n → ℕ => row (w i) y)
      (fun i => row_sum n (hw i))
    let e := Fin.consEquiv (fun _ : Fin (k+1) => Fin n → ℕ)
    constructor
    · rw [← e.hasSum_iff]
      have h := tensor (row_sum n (show 0 < b + d by positivity)) htail
      rw [mul_one] at h
      refine h.congr_fun fun p => ?_
      rw [Function.comp_apply, factor r hs t ht h0 hu]
      simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, w, d]
    · rw [← e.hasSum_iff]
      have h := tensor (row_mean hn hd hb) htail
      rw [mul_one] at h
      refine h.congr_fun fun p => ?_
      rw [Function.comp_apply, factor r hs t ht h0 hu]
      simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, w, d,
        mul_assoc]

end
end PoissonPartitions

open PoissonPartitions

theorem OMA.solution : type_of% @OMA.S_mo_348553_c2.main := by
  intro n hn s T hs hsT
  have hT := hs.trans hsT
  have hn' : (0 : ℝ) < n := by positivity
  let r : ℝ := 1 / (n * T)
  have hr : 0 < r := by unfold r; positivity
  have hbound : ∀ u : ℝ, u ≤ T → n * (u * r) ≤ 1 := by
    intro u hu
    calc
      _ ≤ (n : ℝ) * (T * r) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hu hr.le) hn'.le
      _ = 1 := by unfold r; field_simp
  refine ⟨rate r s, fun b u => mean n b (u * r), ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    refine ⟨rate_cont r s b, fun z => ?_⟩
    unfold rate
    positivity
  · intro z
    unfold rate
    fun_prop
  · intro b hb
    simp only [rate, sub_self, max_self, mul_zero, add_zero, sub_zero, max_eq_left hs.le]
    exact lt_add_of_pos_right _ (by positivity)
  · intro b _ u hu v hv huv
    exact mean_strict n b (mul_pos (hs.trans_le hu.1) hr)
      (mul_lt_mul_of_pos_right huv hr) (hbound v hv.2)
  · intro k t ht h0 hlast hu
    exact partition_result hn hr hs t ht h0 hu
      (hbound _ ((ht.monotone (Fin.le_last _)).trans_eq hlast))
