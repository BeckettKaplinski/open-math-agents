import OMAStatements.S_mo_238554_c2

open MeasureTheory Set OMA.S_mo_238554_c2
namespace OMA.S_mo_238554_c2

private lemma ev_cons (a : Term) (p : Poly) (x : ℝ) :
    ev (a :: p) x = a.c * x ^ a.i * Real.exp (-x) ^ a.j + ev p x := by
  simp [ev]

private lemma ev_mul (p q : Poly) (x : ℝ) :
    ev (mul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [mul, ev]
  | cons a p ih =>
    rw [ev_cons, add_mul, ← ih]
    have aux : ev (q.map fun b => ⟨a.c * b.c, a.i + b.i, a.j + b.j⟩) x =
        a.c * x ^ a.i * Real.exp (-x) ^ a.j * ev q x := by
      clear ih
      induction q with
      | nil => simp [ev]
      | cons b q h =>
        rw [List.map_cons, ev_cons, h, ev_cons]
        simp only [pow_add]
        ring
    rw [← aux]
    simp only [mul, List.flatMap_cons, ev, List.map_append, List.sum_append]

private lemma control (q : Poly) (x : ℝ) (hx : 0 ≤ x) :
    |ev q x * Real.exp (-x)| < bound q := by
  induction q with
  | nil => simp [ev, bound]
  | cons a q ih =>
    have he := Real.exp_pos x
    have hf : 0 < (a.i.factorial : ℝ) := by positivity
    have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp x hx a.i)
    have h₁ : x ^ a.i * Real.exp (-x) ≤ (a.i.factorial : ℝ) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ he, mul_comm]
      exact h
    have h₂ : Real.exp (-x) ^ a.j ≤ 1 :=
      pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
    rw [ev_cons, add_mul]
    apply lt_of_le_of_lt (abs_add_le _ _)
    have h₃ : |a.c * x ^ a.i * Real.exp (-x) ^ a.j * Real.exp (-x)| ≤
        |a.c| * (a.i.factorial : ℝ) := by
      simp only [abs_mul, abs_of_nonneg hx, abs_pow, abs_of_pos (Real.exp_pos _)]
      calc
        _ = |a.c| * ((x ^ a.i * Real.exp (-x)) * Real.exp (-x) ^ a.j) := by ring
        _ ≤ |a.c| * ((a.i.factorial : ℝ) * 1) := by gcongr
        _ = _ := by ring
    unfold bound at *
    simp only [List.map_cons, List.sum_cons]
    linarith

private lemma mono (a : Term) :
    IntegrableOn (fun x : ℝ => a.c * x ^ a.i * Real.exp (-x) ^ a.j * Real.exp (-x)) (Ioi 0) ∧
    (∫ x : ℝ in Ioi 0, a.c * x ^ a.i * Real.exp (-x) ^ a.j * Real.exp (-x)) =
      a.c * (a.i.factorial : ℝ) / ((a.j : ℝ) + 1) ^ (a.i + 1) := by
  have eq : (fun x : ℝ => a.c * x ^ a.i * Real.exp (-x) ^ a.j * Real.exp (-x)) =
      (fun x : ℝ => a.c * (x ^ a.i * Real.exp (-(((a.j : ℝ) + 1) * x)))) := by
    funext x
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    rw [mul_assoc]
    congr 3
    ring_nf
  rw [eq]
  constructor
  · have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (a.i : ℝ))
      (p := 1) (b := (a.j : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) a.i])
      one_pos (by positivity)
    simp only [Real.rpow_natCast, Real.rpow_one, neg_mul] at h
    exact h.const_mul _
  · rw [integral_const_mul]
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (a.i : ℝ) + 1)
      (r := (a.j : ℝ) + 1) (by positivity) (by positivity)
    rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one a.i] at h
    simp only [Real.rpow_natCast] at h
    rw [h, div_pow, one_pow]
    ring

private lemma evaluate (r : Poly) :
    IntegrableOn (fun x => ev r x * Real.exp (-x)) (Ioi 0) ∧
    (∫ x in Ioi 0, ev r x * Real.exp (-x)) = moment r := by
  induction r with
  | nil => simp [ev, moment]
  | cons a p ih =>
    simp only [ev_cons, add_mul]
    exact ⟨(mono a).1.add ih.1, by
      rw [integral_add (mono a).1 ih.1, (mono a).2, ih.2]
      simp [moment]⟩

private lemma ratio (q : Poly) (x : ℝ) (hx : 0 ≤ x) (hne : ev q x ≠ 0) :
    0 ≤ ev (step q) x ∧ ev (step q) x < 1 := by
  have h := control q x hx
  have hb := lt_of_le_of_lt (abs_nonneg _) h
  have hd : ev (damp q) x = ev q x * Real.exp (-x) / bound q := by
    rw [damp, ev_mul]
    simp only [ev_cons, pow_zero, pow_one, show ev [] x = 0 by rfl]
    ring
  have hs : ev (step q) x = 1 - ev (damp q) x ^ 2 := by
    rw [step, ev_cons, ev_mul, ev_mul]
    simp only [ev_cons, pow_zero, show ev [] x = 0 by rfl]
    ring
  have ha : |ev (damp q) x| < 1 := by
    rw [hd, abs_div, abs_of_pos hb, div_lt_one hb]
    exact h
  have hn : ev (damp q) x ≠ 0 := by
    rw [hd]
    exact div_ne_zero (mul_ne_zero hne (Real.exp_pos _).ne') hb.ne'
  rw [hs]
  have hu := pow_le_one₀ (abs_nonneg _) ha.le (n := 2)
  rw [sq_abs] at hu
  exact ⟨sub_nonneg.mpr hu, sub_lt_self _ (sq_pos_of_ne_zero hn)⟩

private lemma expand (p q : Poly) (x : ℝ) (hne : ev q x ≠ 0) (n : ℕ) :
    ev (terms p q n) x * Real.exp (-x) =
      ev p x / ev q x * (1 - ev (step q) x) * ev (step q) x ^ n := by
  induction n with
  | zero =>
    simp only [terms, step, damp, ev_mul, ev_cons, show ev [] x = 0 by rfl, pow_zero, pow_one]
    field_simp
    ring
  | succ n ih =>
    rw [terms, ev_mul, pow_succ, ← mul_assoc, ← ih]
    ring

end OMA.S_mo_238554_c2

theorem OMA.solution : type_of% @OMA.S_mo_238554_c2.main := by
  intro p q hq hi
  let μ := volume.restrict (Ioi (0 : ℝ))
  let f := fun x => ev p x / ev q x
  let F := fun n x => ev (terms p q n) x * Real.exp (-x)
  have hs : ∀ᵐ x ∂μ, HasSum (fun n => F n x) (f x) ∧
      HasSum (fun n => ‖F n x‖) ‖f x‖ := by
    filter_upwards [hq, ae_restrict_mem measurableSet_Ioi] with x hn hx
    obtain ⟨hr,hu⟩ := ratio q x (le_of_lt hx) hn
    have hg := hasSum_geometric_of_lt_one hr hu
    have ht := (sub_pos.mpr hu).ne'
    have aux (z : ℝ) : HasSum (fun n => z * (1 - ev (step q) x) * ev (step q) x ^ n) z := by
      simpa only [mul_assoc, mul_inv_cancel₀ ht, mul_one] using
        hg.mul_left (z * (1 - ev (step q) x))
    dsimp only [F, f]
    simp only [expand p q x hn, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg hr, abs_of_pos (sub_pos.mpr hu)]
    exact ⟨aux _, aux _⟩
  have hb : Integrable (fun x => ∑' n, ‖F n x‖) μ :=
    hi.norm.congr (hs.mono fun _ h => h.2.tsum_eq.symm)
  have hm (n : ℕ) : Integrable (F n) μ := (evaluate (terms p q n)).1
  have H : HasSum (fun n => ∫ x, F n x ∂μ) (∫ x, f x ∂μ) :=
    hasSum_integral_of_dominated_convergence (fun n x => ‖F n x‖)
      (fun n => (hm n).aestronglyMeasurable) (fun n => Filter.Eventually.of_forall fun _ => le_rfl)
      (hs.mono fun _ h => h.2.summable) hb (hs.mono fun _ h => h.1)
  simpa only [F, μ, f, (evaluate _).2] using H
