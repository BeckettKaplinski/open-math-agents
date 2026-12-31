import OMAStatements.S_mo_96170_c2

open OMA.S_mo_96170_c2 MvPolynomial Metric
variable {m n : ℕ} {G : MvPolynomial (Fin m) ℂ}

private lemma scaleEval (hg : G.IsHomogeneous n) (s : Fin m → ℂ) (t : ℝ) :
    eval (t • s) G = (t : ℂ)^n * eval s G := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, map_add, hp, hq, mul_add]
  | monomial d r hr =>
    have hd : d.degree = n := by rw [Finsupp.degree_eq_weight_one, ← Pi.one_def, hr]
    rw [eval_monomial, eval_monomial, ← hd, Finsupp.degree_apply]
    simp only [Finsupp.prod, Pi.smul_apply, Complex.real_smul, mul_pow,
      Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
    ring

private lemma contU (n : ℕ) (G : MvPolynomial (Fin m) ℂ) (e r : ℝ) (σ : ℂ) :
    Continuous (U n G e r σ) := by
  have h (g : MvPolynomial (Fin m) ℂ) : Continuous fun x : Fields m => eval x.1 g :=
    (MvPolynomial.continuous_eval g).comp continuous_fst
  unfold U F S P
  fun_prop


private lemma nonnegS (x : Fields m) : 0 ≤ S x := by unfold S; positivity
private lemma nonnegP (n : ℕ) (x : Fields m) : 0 ≤ P n x := by unfold P; positivity
private lemma nonnegF (G : MvPolynomial (Fin m) ℂ) (x : Fields m) :
    0 ≤ F G x := by unfold F; positivity

private lemma positiveU (hn : 0 < n)
    (ht : ∀ s : Fin m → ℂ, eval s G = 0 → (∀ i, eval s (pderiv i G) = 0) → s = 0)
    {e : ℝ} {σ : ℂ}
    (hc : e ≠ 0 ∨ σ ≠ 0 ∨ (∀ s, eval s G = 0 → s = 0) ∧ ∃ i, eval (0 : Fin m → ℂ) (pderiv i G) ≠ 0)
    (x : Fields m) (hx : x ≠ 0) : 0 < U n G e 0 σ x := by
  have hs := nonnegS x
  have hp := nonnegP n x
  have hf := nonnegF G x
  unfold U
  rw [sub_zero]
  by_contra! h
  have hd : 0 ≤ e^2 / 2 * (S x - P n x)^2 := by positivity
  have ha : 0 ≤ 2 * ‖σ‖^2 * (S x + P n x) := by positivity
  have hz : F G x = 0 := by linarith
  unfold F at hz
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
      sq_eq_zero_iff, norm_eq_zero] at hz
  by_cases h2 : x.2 = 0
  · have h1 : x.1 ≠ 0 := fun he => hx (Prod.ext he h2)
    have sp : 0 < S x := by
      apply hs.lt_of_ne
      intro he
      have he' := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => sq_nonneg ‖x.1 i‖)).mp (show S x = 0 from he.symm)
      exact h1 (funext fun i => norm_eq_zero.mp (sq_eq_zero_iff.mp (he' i (Finset.mem_univ i))))
    have pz : P n x = 0 := by simp [P, h2]
    rw [pz, sub_zero, add_zero] at h
    rcases hc with he | hσ | ⟨hroot, _⟩
    · have : 0 < e^2 / 2 * (S x)^2 := by positivity
      have : 0 ≤ 2 * ‖σ‖^2 * S x := by positivity
      linarith
    · have : 0 < 2 * ‖σ‖^2 * S x := by positivity
      have : 0 ≤ e^2 / 2 * (S x)^2 := by positivity
      linarith
    · exact h1 (hroot _ hz.1)
  · have z := (mul_eq_zero.mp hz.2).resolve_left (by positivity)
    have hgrad : ∀ i, eval x.1 (pderiv i G) = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg ‖eval x.1 (pderiv j G)‖)).mp z i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    have h1 := ht _ hz.1 hgrad
    have sz : S x = 0 := by simp [S, h1]
    have pp : 0 < P n x := by unfold P; positivity
    rw [sz, zero_sub, neg_sq, zero_add] at h
    rcases hc with he | hσ | ⟨_, i, hi⟩
    · have : 0 < e^2 / 2 * (P n x)^2 := by positivity
      have : 0 ≤ 2 * ‖σ‖^2 * P n x := by positivity
      linarith
    · have : 0 < 2 * ‖σ‖^2 * P n x := by positivity
      have : 0 ≤ e^2 / 2 * (P n x)^2 := by positivity
      linarith
    · rw [h1] at hgrad
      exact hi (hgrad i)

private lemma scaleF (hn : 0 < n) (hg : G.IsHomogeneous n)
    (x : Fields m) {t : ℝ} (ht : 1 ≤ t) :
    F G (t • x) = (t^n)^2 * F G x := by
  have ht0 : 0 ≤ t := by linarith
  have hpow : t * t^(n-1) = t^n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  unfold F
  simp only [Prod.smul_fst, Prod.smul_snd, scaleEval hg, scaleEval hg.pderiv,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0,
    norm_smul, mul_pow, ← Finset.mul_sum]
  rw [← hpow]
  ring

private lemma growth (hn : 0 < n) (hg : G.IsHomogeneous n)
    (e : ℝ) (σ : ℂ) (x : Fields m) {t : ℝ} (ht : 1 ≤ t) :
    t * U n G e 0 σ x ≤ U n G e 0 σ (t • x) := by
  have ht0 : 0 ≤ t := by linarith
  have hs : S (t • x) = t^2 * S x := by
    simp [S, Real.norm_eq_abs, mul_pow, Finset.mul_sum]
  have hp : P n (t • x) = t^2 * P n x := by
    simp [P, Real.norm_eq_abs, mul_pow]
    ring
  have h2 : t ≤ t^2 := by nlinarith
  have h4 : t ≤ (t^2)^2 := by nlinarith
  have hN : t ≤ (t^n)^2 := by
    rw [← pow_mul]
    simpa using (pow_le_pow_right₀ ht (show 1 ≤ n * 2 by omega))
  unfold U
  rw [hs, hp, scaleF hn hg x ht, sub_zero, sub_zero, ← mul_sub, ← mul_add,
    mul_pow, mul_add, mul_add]
  have hs0 := nonnegS x
  have hp0 := nonnegP n x
  apply add_le_add (add_le_add (mul_le_mul_of_nonneg_right hN (nonnegF G x)) ?_) ?_
  · exact (mul_le_mul_of_nonneg_right h4 (show 0 ≤ e^2 / 2 * (S x - P n x)^2 by
      positivity)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 * ‖σ‖^2 * (S x + P n x) by
      positivity)).trans_eq (by ring)

private lemma shiftU (n : ℕ) (G : MvPolynomial (Fin m) ℂ)
    (e r : ℝ) (σ : ℂ) (x : Fields m) :
    U n G e 0 σ x ≤ 2 * U n G e r σ x + e^2 * r^2 := by
  have hs := nonnegS x
  have hp := nonnegP n x
  have ha : 0 ≤ 2 * ‖σ‖^2 * (S x + P n x) := by positivity
  unfold U
  linarith only [ha, nonnegF G x, sq_nonneg (e * (S x - P n x - 2 * r))]

theorem OMA.solution : type_of% @OMA.S_mo_96170_c2.main := by
  intro m n _ hn G _ hg ht e r σ
  constructor
  · intro h
    by_cases he : e ≠ 0
    · exact Or.inl he
    by_cases hσ : σ ≠ 0
    · exact Or.inr (Or.inl hσ)
    simp only [ne_eq, not_not] at he hσ
    subst e σ
    obtain ⟨C, hC⟩ := (h 0).exists_bound_of_continuousOn
      (f := fun x => x) continuous_id.continuousOn
    have bound (x : Fields m) (hx : F G x = 0) : ‖x‖ ≤ C :=
      hC x (by change U n G 0 r 0 x ≤ 0; simp [U, hx])
    right
    right
    constructor
    · intro s hs
      by_contra hne
      have hpos := norm_pos_iff.mpr hne
      let t := (|C| + 1) / ‖s‖
      have htpos : 0 < t := by unfold t; positivity
      have hb := bound (t • s, 0) (by simp [F, scaleEval hg, hs])
      have hl : ‖t • s‖ ≤ C := le_trans (le_max_left _ _) hb
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos, show t = (|C| + 1) / ‖s‖ from rfl,
        div_mul_cancel₀ _ hpos.ne'] at hl
      linarith [le_abs_self C]
    · by_contra! hz
      have hzero : eval (0 : Fin m → ℂ) G = 0 := by
        simpa [zero_pow hn.ne'] using scaleEval hg 0 0
      have hb := bound (0, ((|C| + 1 : ℝ) : ℂ)) (by simp only [F, hz, hzero]; simp)
      have hl : ‖((|C| + 1 : ℝ) : ℂ)‖ ≤ C := le_trans (le_max_right _ _) hb
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hl
      linarith [le_abs_self C]
  · intro hc E
    obtain ⟨z, hz, hmin⟩ := (isCompact_sphere (0 : Fields m) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) (contU n G e 0 σ).continuousOn
    have hz0 : z ≠ 0 := by
      intro h
      simp [h] at hz
    have hpos := positiveU hn ht hc z hz0
    apply (isCompact_closedBall (0 : Fields m)
      (max 1 ((2 * E + e^2 * r^2) / U n G e 0 σ z))).of_isClosed_subset
      (isClosed_le (contU n G e r σ) continuous_const)
    intro x hx
    change U n G e r σ x ≤ E at hx
    rw [mem_closedBall, dist_zero_right]
    rcases le_total ‖x‖ 1 with h | h
    · exact le_max_of_le_left h
    apply le_max_of_le_right
    rw [le_div_iff₀ hpos]
    have hne : ‖x‖ ≠ 0 := by linarith
    let y := ‖x‖⁻¹ • x
    have hy : y ∈ sphere (0 : Fields m) 1 := by
      rw [mem_sphere, dist_zero_right]
      simp [y, norm_smul, hne]
    have hxy : ‖x‖ • y = x := smul_inv_smul₀ hne x
    calc
      _ ≤ ‖x‖ * U n G e 0 σ y := mul_le_mul_of_nonneg_left (hmin hy) (norm_nonneg _)
      _ ≤ U n G e 0 σ (‖x‖ • y) := growth hn hg e σ y h
      _ ≤ _ := by rw [hxy]; linarith [shiftU n G e r σ x]
