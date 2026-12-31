import OMAStatements.S_mo_263127_c2

open Polynomial OMA.S_mo_263127_c2

private lemma algMap_eq_ofReal (r : ℝ) : algebraMap ℝ ℂ r = (r : ℂ) := rfl

private lemma eval_map_ofReal (P : ℝ[X]) (r : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (r : ℂ) = ((P.eval r : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, eval_add, hp, hq, Complex.ofReal_add]
  | monomial n a =>
    simp only [Polynomial.map_monomial, eval_monomial, algMap_eq_ofReal,
               Complex.ofReal_mul, Complex.ofReal_pow]

private lemma eval_map_conj_end (P : ℝ[X]) (z : ℂ) :
    (P.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ ((P.map (algebraMap ℝ ℂ)).eval z) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, eval_add, hp, hq, map_add]
  | monomial n a =>
    simp only [Polynomial.map_monomial, eval_monomial, algMap_eq_ofReal,
               map_mul, map_pow, Complex.conj_ofReal]

private lemma eval_map_conj (P : ℝ[X]) (z : ℂ) :
    (P.map (algebraMap ℝ ℂ)).eval (star z) = star ((P.map (algebraMap ℝ ℂ)).eval z) :=
  eval_map_conj_end P z

private lemma prod_sign_pos {α : Type*} (S : Finset α) (f : α → ℝ) (P : α → Prop) [DecidablePred P]
    (hs : ∀ x ∈ S, if P x then 0 < f x else f x < 0) :
    0 < (-1 : ℝ) ^ (S.filter (fun x => ¬P x)).card * ∏ x ∈ S, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.filter_insert]
    have hTa := ih (fun x hx => hs x (by simp [hx]))
    have ha_s := hs a (by simp)
    by_cases hPa : P a
    · simp only [hPa, ↓reduceIte] at ha_s ⊢
      rw [mul_left_comm]
      exact mul_pos ha_s hTa
    · simp only [hPa, ↓reduceIte, not_false_eq_true, Finset.card_insert_of_notMem
        (fun h => ha (Finset.mem_filter.mp h).1), pow_succ] at ha_s ⊢
      have : (-1 : ℝ) ^ (T.filter (fun x => ¬P x)).card * (-1) * (f a * ∏ x ∈ T, f x) =
          (-f a) * ((-1 : ℝ) ^ (T.filter (fun x => ¬P x)).card * ∏ x ∈ T, f x) := by ring
      rw [this]
      exact mul_pos (neg_pos.mpr ha_s) hTa

private lemma part1 : ∀ t z : ℂ, t.im = 0 → z ^ 2 - t ^ 2 = 0 → z.im = 0 := by
  intro t z ht hz
  have hfac : (z - t) * (z + t) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp hfac with h | h
  · have := congrArg Complex.im (sub_eq_zero.mp h)
    simpa [ht] using this
  · have := congrArg Complex.im (eq_neg_of_add_eq_zero_left h)
    simpa [ht] using this

private lemma hb_lower_to_real (P₁ P₂ : ℝ[X])
    (hL : AllRootsOn {z : ℂ | z.im ≤ 0} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ)))
    (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    AllRootsOn {z : ℂ | z.im = 0} ((C a * P₁ + C b * P₂).map (algebraMap ℝ ℂ)) := by
  intro hPne z hz
  change z.im = 0
  set Q₁ : ℂ[X] := P₁.map (algebraMap ℝ ℂ)
  set Q₂ : ℂ[X] := P₂.map (algebraMap ℝ ℂ)
  set H : ℂ[X] := Q₁ + C Complex.I * Q₂
  have hHne : H ≠ 0 := by
    intro h0
    have hP1 : P₁ = 0 := by
      ext k
      have hk := congrArg (fun p : ℂ[X] => (p.coeff k).re) h0
      simp [H, Q₁, Q₂, algMap_eq_ofReal] at hk
      exact hk
    have hP2 : P₂ = 0 := by
      ext k
      have hk := congrArg (fun p : ℂ[X] => (p.coeff k).im) h0
      simp [H, Q₁, Q₂, algMap_eq_ofReal] at hk
      exact hk
    exact hPne (by simp [hP1, hP2])
  have hpos_imp : ∀ w : ℂ, 0 < w.im → ((C a * P₁ + C b * P₂).map (algebraMap ℝ ℂ)).eval w ≠ 0 := by
    intro w hw hzw
    have hzw0 := hzw
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
               eval_add, eval_mul, eval_C] at hzw
    have hlin : (a - Complex.I * b : ℂ) * H.eval w +
        (a + Complex.I * b : ℂ) * (Q₁.eval w - Complex.I * Q₂.eval w) = 0 := by
      simp only [H, eval_add, eval_mul, eval_C]
      have : (a - Complex.I * b : ℂ) * (Q₁.eval w + Complex.I * Q₂.eval w) +
          (a + Complex.I * b : ℂ) * (Q₁.eval w - Complex.I * Q₂.eval w) =
          2 * ((a : ℂ) * Q₁.eval w + (b : ℂ) * Q₂.eval w) := by
        linear_combination -(2 * (b : ℂ) * Q₂.eval w) * Complex.I_sq
      rw [this]
      change 2 * ((algebraMap ℝ ℂ a) * Q₁.eval w + (algebraMap ℝ ℂ b) * Q₂.eval w) = 0
      rw [hzw, mul_zero]
    have hstar : H.eval (star w) = star (Q₁.eval w - Complex.I * Q₂.eval w) := by
      simp only [H, Q₁, Q₂, eval_add, eval_mul, eval_C, star_sub, star_mul',
                 Complex.star_def, Complex.conj_I, eval_map_conj_end]
      ring
    have hnorm_eq : ‖H.eval w‖ = ‖H.eval (star w)‖ := by
      have h1 : (a - Complex.I * b : ℂ) * H.eval w =
          -((a + Complex.I * b : ℂ) * (Q₁.eval w - Complex.I * Q₂.eval w)) :=
        eq_neg_of_add_eq_zero_left hlin
      have h2 := congrArg norm h1
      simp only [norm_neg, norm_mul] at h2
      have hnab : ‖(a - Complex.I * b : ℂ)‖ = ‖(a + Complex.I * b : ℂ)‖ := by
        have : star (a + Complex.I * b : ℂ) = a - Complex.I * b := by
          simp [Complex.conj_I, Complex.conj_ofReal]; ring
        rw [← this, norm_star]
      have hnab_ne : ‖(a - Complex.I * b : ℂ)‖ ≠ 0 := by
        rw [norm_ne_zero_iff]
        intro h0
        have hr := congrArg Complex.re h0
        have hi := congrArg Complex.im h0
        simp at hr hi
        rcases hab with ha | hb
        · exact ha hr
        · exact hb hi
      rw [hnab] at h2
      have := mul_left_cancel₀ (hnab ▸ hnab_ne) h2
      rwa [hstar, norm_star]
    have hfac := (IsAlgClosed.splits H).eq_prod_roots
    have hlc_ne : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hHne
    have hev_norm : ∀ u : ℂ, ‖H.eval u‖ = ‖H.leadingCoeff‖ * (H.roots.map (fun r => ‖u - r‖)).prod := by
      intro u
      have := congrArg (fun p : ℂ[X] => ‖p.eval u‖) hfac
      simp only [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, norm_mul] at this
      rw [this]
      congr 1
      have hnorm_prod : ∀ s : Multiset ℂ,
          ‖(s.map (fun x => (X - C x).eval u)).prod‖ = (s.map (fun x => ‖u - x‖)).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons r s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
              norm_mul, ih, eval_sub, eval_X, eval_C]
      exact hnorm_prod H.roots
    rw [hev_norm w, hev_norm (star w)] at hnorm_eq
    have hprod_eq := mul_left_cancel₀ (norm_ne_zero_iff.mpr hlc_ne) hnorm_eq
    have hle_fac : ∀ r ∈ H.roots, ‖star w - r‖ ≤ ‖w - r‖ := by
      intro r hr
      have hrim : r.im ≤ 0 := hL hHne r ((Polynomial.mem_roots hHne).mp hr)
      have hsq : ‖star w - r‖ ^ 2 ≤ ‖w - r‖ ^ 2 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
                   Complex.sub_re, Complex.sub_im, Complex.star_def,
                   Complex.conj_re, Complex.conj_im]
        nlinarith
      nlinarith [norm_nonneg (star w - r), norm_nonneg (w - r)]
    have hpos_fac : ∀ r ∈ H.roots, 0 < ‖w - r‖ := by
      intro r hr
      have hrim : r.im ≤ 0 := hL hHne r ((Polynomial.mem_roots hHne).mp hr)
      rw [norm_pos_iff]
      intro h0
      have := congrArg Complex.im (sub_eq_zero.mp h0)
      linarith
    have hall_real : ∀ r ∈ H.roots, r.im = 0 := by
      intro r hr
      have hrim : r.im ≤ 0 := hL hHne r ((Polynomial.mem_roots hHne).mp hr)
      by_contra hne0
      have hlt_r : ‖star w - r‖ < ‖w - r‖ := by
        have hsq : ‖star w - r‖ ^ 2 < ‖w - r‖ ^ 2 := by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
                     Complex.sub_re, Complex.sub_im, Complex.star_def,
                     Complex.conj_re, Complex.conj_im]
          have : r.im < 0 := lt_of_le_of_ne hrim hne0
          nlinarith
        nlinarith [norm_nonneg (star w - r), norm_nonneg (w - r)]
      have hprod_lt : ∀ s : Multiset ℂ,
          (∀ x ∈ s, ‖star w - x‖ ≤ ‖w - x‖) →
          (∀ x ∈ s, 0 < ‖w - x‖) →
          (∃ x ∈ s, ‖star w - x‖ < ‖w - x‖) →
          (s.map (fun x => ‖star w - x‖)).prod < (s.map (fun x => ‖w - x‖)).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _ _ ⟨_, hx, _⟩; simp at hx
        | cons x t ih =>
          intro hle hpos ⟨y, hy, hylt⟩
          simp only [Multiset.map_cons, Multiset.prod_cons]
          have hle_t : (t.map (fun u => ‖star w - u‖)).prod ≤ (t.map (fun u => ‖w - u‖)).prod := by
            have hle_aux : ∀ m : Multiset ℂ,
                (∀ q ∈ m, ‖star w - q‖ ≤ ‖w - q‖) →
                (∀ q ∈ m, 0 < ‖w - q‖) →
                (m.map (fun u => ‖star w - u‖)).prod ≤ (m.map (fun u => ‖w - u‖)).prod := by
              intro m
              induction m using Multiset.induction_on with
              | empty => intro _ _; simp
              | cons u v ihv =>
                intro hmle hmpos
                simp only [Multiset.map_cons, Multiset.prod_cons]
                have hv_nn : 0 ≤ (v.map (fun q => ‖star w - q‖)).prod :=
                  Multiset.prod_nonneg fun q hq => by
                    obtain ⟨q', _, rfl⟩ := Multiset.mem_map.mp hq; exact norm_nonneg _
                exact mul_le_mul (hmle u (by simp))
                  (ihv (fun q hq => hmle q (by simp [hq])) (fun q hq => hmpos q (by simp [hq])))
                  hv_nn (le_of_lt (hmpos u (by simp)))
            exact hle_aux t (fun q hq => hle q (by simp [hq])) (fun q hq => hpos q (by simp [hq]))
          have hpos_t : 0 < (t.map (fun u => ‖w - u‖)).prod :=
            Multiset.prod_pos fun q hq => by
              obtain ⟨q', hq', rfl⟩ := Multiset.mem_map.mp hq; exact hpos q' (by simp [hq'])
          have hx_nn : 0 ≤ ‖star w - x‖ := norm_nonneg _
          have ht_nn : 0 ≤ (t.map (fun u => ‖star w - u‖)).prod :=
            Multiset.prod_nonneg fun q hq => by
              obtain ⟨q', _, rfl⟩ := Multiset.mem_map.mp hq; exact norm_nonneg _
          rcases Multiset.mem_cons.mp hy with rfl | hyt
          · calc ‖star w - y‖ * (t.map (fun u => ‖star w - u‖)).prod
                ≤ ‖star w - y‖ * (t.map (fun u => ‖w - u‖)).prod :=
                  mul_le_mul_of_nonneg_left hle_t hx_nn
              _ < ‖w - y‖ * (t.map (fun u => ‖w - u‖)).prod :=
                  mul_lt_mul_of_pos_right hylt hpos_t
          · calc ‖star w - x‖ * (t.map (fun u => ‖star w - u‖)).prod
                ≤ ‖w - x‖ * (t.map (fun u => ‖star w - u‖)).prod :=
                  mul_le_mul_of_nonneg_right (hle x (by simp)) ht_nn
              _ < ‖w - x‖ * (t.map (fun u => ‖w - u‖)).prod :=
                  mul_lt_mul_of_pos_left
                    (ih (fun q hq => hle q (by simp [hq])) (fun q hq => hpos q (by simp [hq]))
                      ⟨y, hyt, hylt⟩)
                    (hpos x (by simp))
      exact (ne_of_lt (hprod_lt H.roots hle_fac hpos_fac ⟨r, hr, hlt_r⟩)) hprod_eq.symm
    let R : ℝ[X] := (H.roots.map (fun r => X - C r.re)).prod
    have hR_map : R.map (algebraMap ℝ ℂ) = (H.roots.map (fun r => X - C r)).prod := by
      have haux : ∀ s : Multiset ℂ, (∀ r ∈ s, r.im = 0) →
          (s.map (fun r : ℂ => (X - C r.re : ℝ[X]))).prod.map (algebraMap ℝ ℂ) =
            (s.map (fun r : ℂ => (X - C r : ℂ[X]))).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons r s ih =>
          intro hs
          have hr_eq : (r.re : ℂ) = r := by
            apply Complex.ext <;> simp [hs r (by simp)]
          simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, Polynomial.map_sub,
                     Polynomial.map_X, Polynomial.map_C, algMap_eq_ofReal, hr_eq]
          rw [ih (fun q hq => hs q (by simp [hq]))]
      exact haux H.roots hall_real
    have hH_eq : H = C H.leadingCoeff * R.map (algebraMap ℝ ℂ) := by
      rw [hR_map]; exact hfac
    have hP1_eq : P₁ = C H.leadingCoeff.re * R := by
      ext k
      have hk := congrArg (fun p : ℂ[X] => (p.coeff k).re) hH_eq
      simp only [H, Q₁, Q₂, coeff_add, coeff_C_mul, coeff_map, algMap_eq_ofReal,
                 Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
                 Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, add_zero,
                 sub_self] at hk
      simpa using hk
    have hP2_eq : P₂ = C H.leadingCoeff.im * R := by
      ext k
      have hk := congrArg (fun p : ℂ[X] => (p.coeff k).im) hH_eq
      simp only [H, Q₁, Q₂, coeff_add, coeff_C_mul, coeff_map, algMap_eq_ofReal,
                 Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
                 Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add] at hk
      simpa using hk
    have hP_eq : C a * P₁ + C b * P₂ = C (a * H.leadingCoeff.re + b * H.leadingCoeff.im) * R := by
      rw [hP1_eq, hP2_eq]; simp only [map_add, map_mul]; ring
    have hc_ne : a * H.leadingCoeff.re + b * H.leadingCoeff.im ≠ 0 := by
      intro h0; exact hPne (by rw [hP_eq, h0, map_zero, zero_mul, Polynomial.map_zero])
    have hRw : (R.map (algebraMap ℝ ℂ)).eval w = 0 := by
      rw [hP_eq, Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C] at hzw0
      have hzw := hzw0
      exact (mul_eq_zero.mp hzw).resolve_left (by
        intro h0; exact hc_ne (Complex.ofReal_eq_zero.mp h0))
    rw [hR_map, eval_multiset_prod, Multiset.map_map] at hRw
    obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hRw)
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C] at hr0
    have hwr : w = r := sub_eq_zero.mp hr0
    rw [hwr] at hw
    linarith [hall_real r hr]
  by_contra hzim
  rcases lt_or_gt_of_ne hzim with hlt | hgt
  · have hsw : ((C a * P₁ + C b * P₂).map (algebraMap ℝ ℂ)).eval (star z) = 0 := by
      rw [eval_map_conj, hz, star_zero]
    exact hpos_imp (star z) (by simp [hlt]) hsw
  · exact hpos_imp z hgt hz

private lemma hb_upper_to_real (P₁ P₂ : ℝ[X])
    (hU : AllRootsOn {z : ℂ | 0 ≤ z.im} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ)))
    (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    AllRootsOn {z : ℂ | z.im = 0} ((C a * P₁ + C b * P₂).map (algebraMap ℝ ℂ)) := by
  have hL : AllRootsOn {z : ℂ | z.im ≤ 0}
      (P₁.map (algebraMap ℝ ℂ) + C Complex.I * (-P₂).map (algebraMap ℝ ℂ)) := by
    intro hne z hz
    have hne' : P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ) ≠ 0 := by
      intro h0
      apply hne
      rw [Polynomial.map_neg]
      have hP1 : P₁ = 0 := by
        ext k
        have hk := congrArg (fun p : ℂ[X] => (p.coeff k).re) h0
        simpa [algMap_eq_ofReal] using hk
      have hP2 : P₂ = 0 := by
        ext k
        have hk := congrArg (fun p : ℂ[X] => (p.coeff k).im) h0
        simpa [algMap_eq_ofReal] using hk
      simp [hP1, hP2]
    have hsz : (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ)).eval (star z) = 0 := by
      have : star ((P₁.map (algebraMap ℝ ℂ) + C Complex.I * (-P₂).map (algebraMap ℝ ℂ)).eval z) = 0 := by
        rw [hz, star_zero]
      rw [← this]
      simp only [Polynomial.map_neg, eval_add, eval_mul, eval_C, eval_neg,
                 star_add, star_mul', star_neg, Complex.star_def, Complex.conj_I,
                 eval_map_conj_end]
      ring
    have := hU hne' (star z) hsz
    simp at this
    exact this
  have hab' : a ≠ 0 ∨ -b ≠ 0 := by rcases hab with ha | hb; exact Or.inl ha; exact Or.inr (neg_ne_zero.mpr hb)
  have hres := hb_lower_to_real P₁ (-P₂) hL a (-b) hab'
  have heq : C a * P₁ + C (-b) * (-P₂) = C a * P₁ + C b * P₂ := by
    simp only [map_neg, neg_mul_neg]
  rwa [heq] at hres

private lemma part2 (P₁ P₂ : ℝ[X]) :
    (∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      AllRootsOn {z : ℂ | z.im = 0} ((C a * P₁ + C b * P₂).map (algebraMap ℝ ℂ))) ↔
    (AllRootsOn {z : ℂ | z.im ≤ 0} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ)) ∨
      AllRootsOn {z : ℂ | 0 ≤ z.im} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ))) := by
  constructor
  · intro hall
    set Q₁ : ℂ[X] := P₁.map (algebraMap ℝ ℂ)
    set Q₂ : ℂ[X] := P₂.map (algebraMap ℝ ℂ)
    set H : ℂ[X] := Q₁ + C Complex.I * Q₂
    by_contra hnot
    push Not at hnot
    obtain ⟨hnoL, hnoU⟩ := hnot
    unfold AllRootsOn at hnoL hnoU
    push Not at hnoL hnoU
    obtain ⟨hHne, u, hu_root, hu_pos⟩ := hnoL
    obtain ⟨_, v, hv_root, hv_neg⟩ := hnoU
    simp only [Set.mem_ofPred_eq, not_le] at hu_pos hv_neg
    have hP1_ne : Q₁ ≠ 0 := by
      intro h0
      have hP2_ne : Q₂ ≠ 0 := fun h2 => hHne (by simp [H, h0, h2])
      have h2 := hall 0 1 (Or.inr one_ne_zero)
      have hu2 : Q₂.eval u = 0 := by
        simp only [H, h0, zero_add, eval_mul, eval_C] at hu_root
        exact (mul_eq_zero.mp hu_root).resolve_left Complex.I_ne_zero
      have hru : u.im = 0 := h2 (by simpa [Q₂] using hP2_ne) u (by simpa [Q₂] using hu2)
      linarith
    have hP1_nz : ∀ w : ℂ, 0 < w.im → Q₁.eval w ≠ 0 := by
      intro w hw h0
      have hrw := hall 1 0 (Or.inl one_ne_zero) (by simpa [Q₁] using hP1_ne) w (by simpa [Q₁] using h0)
      change w.im = 0 at hrw
      linarith
    let γ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * star v
    let g : ℝ → ℝ := fun t => (Q₂.eval (γ t) * star (Q₁.eval (γ t))).im
    have hcont : Continuous g := by
      have hγ : Continuous γ := by continuity
      have hcont_eval : ∀ P : ℂ[X], Continuous (fun z : ℂ => P.eval z) := fun P => by
        induction P using Polynomial.induction_on' with
        | add p q hp hq =>
          have heq : (fun z => (p + q).eval z) = fun z => p.eval z + q.eval z := by
            funext z; exact eval_add
          rw [heq]; exact hp.add hq
        | monomial n a =>
          have heq : (fun z => (monomial n a).eval z) = fun z => a * z ^ n := by
            funext z; exact eval_monomial
          rw [heq]; exact continuous_const.mul (continuous_pow n)
      have h1 : Continuous (fun t => Q₁.eval (γ t)) := (hcont_eval Q₁).comp hγ
      have h2 : Continuous (fun t => Q₂.eval (γ t)) := (hcont_eval Q₂).comp hγ
      exact Complex.continuous_im.comp (h2.mul (continuous_star.comp h1))
    have hg0 : 0 < g 0 := by
      simp only [g, γ, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
      have hrel : Q₂.eval u = Complex.I * Q₁.eval u := by
        simp only [H, eval_add, eval_mul, eval_C] at hu_root
        have h1 : Complex.I * Q₂.eval u = -Q₁.eval u := eq_neg_of_add_eq_zero_right hu_root
        have h2 := congrArg (Complex.I * ·) h1
        rw [← mul_assoc, Complex.I_mul_I] at h2
        linear_combination -h2
      rw [hrel, mul_assoc, Complex.star_def, Complex.mul_conj]
      simp [Complex.normSq_pos.mpr (hP1_nz u hu_pos)]
    have hg1 : g 1 < 0 := by
      simp only [g, γ, sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add]
      have hv_conj : Q₁.eval (star v) - Complex.I * Q₂.eval (star v) = 0 := by
        have h := congrArg star hv_root
        simp only [H, Q₁, Q₂, eval_add, eval_mul, eval_C, star_add, star_mul',
                   star_zero, Complex.star_def, Complex.conj_I] at h ⊢
        rw [eval_map_conj_end, eval_map_conj_end]
        linear_combination h
      have hrel : Q₂.eval (star v) = -(Complex.I * Q₁.eval (star v)) := by
        have h1 : Complex.I * Q₂.eval (star v) = Q₁.eval (star v) := (sub_eq_zero.mp hv_conj).symm
        have h2 := congrArg (Complex.I * ·) h1
        rw [← mul_assoc, Complex.I_mul_I] at h2
        linear_combination -h2
      have hsv_pos : 0 < (star v).im := by simp [hv_neg]
      have hns_sv : 0 < Complex.normSq (Q₁.eval (star v)) :=
        Complex.normSq_pos.mpr (hP1_nz (star v) hsv_pos)
      rw [hrel, neg_mul, mul_assoc, Complex.star_def, Complex.mul_conj]
      rw [Complex.star_def] at hns_sv
      simp [hns_sv]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨hg1.le, hg0.le⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn h0_mem
    let w : ℂ := γ t
    have hw_pos : 0 < w.im := by
      simp only [w, γ, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                 zero_mul, add_zero, Complex.star_def, Complex.conj_im]
      rcases ht with ⟨ht0, ht1⟩
      by_cases ht' : t = 0
      · subst ht'; linarith
      · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht')
        nlinarith
    have hQ1w : Q₁.eval w ≠ 0 := hP1_nz w hw_pos
    have hns_pos : (0 : ℝ) < Complex.normSq (Q₁.eval w) := Complex.normSq_pos.mpr hQ1w
    let r : ℝ := (Q₂.eval w * star (Q₁.eval w)).re / Complex.normSq (Q₁.eval w)
    have hprod_real : Q₂.eval w * star (Q₁.eval w) = (r : ℂ) * (Complex.normSq (Q₁.eval w) : ℂ) := by
      apply Complex.ext
      · simp [r, div_mul_cancel₀ _ hns_pos.ne']
      · simpa [g, w] using hgt
    have hQ2w : Q₂.eval w = (r : ℂ) * Q₁.eval w := by
      have hmul : Q₂.eval w * star (Q₁.eval w) = (r : ℂ) * Q₁.eval w * star (Q₁.eval w) := by
        rw [hprod_real, mul_assoc, Complex.star_def, ← Complex.mul_conj]
      exact mul_right_cancel₀ (star_ne_zero.mpr hQ1w) hmul
    have hPne : (C (-r) * P₁ + C 1 * P₂).map (algebraMap ℝ ℂ) ≠ 0 := by
      intro h0
      have hw0 := congrArg (fun p : ℂ[X] => p.eval w) h0
      exact (show (C (-r) * P₁ + C 1 * P₂) ≠ 0 by
        intro h1
        have hP2_eq : P₂ = C r * P₁ := by
          ext k; have := congrArg (fun p : ℝ[X] => p.coeff k) h1; simp [coeff_C_mul] at this ⊢; linarith
        have hH_eq : H = C (1 + Complex.I * r) * Q₁ := by
          simp only [H, Q₁, Q₂, hP2_eq, Polynomial.map_mul, Polynomial.map_C,
                     algMap_eq_ofReal, map_add, map_mul, map_one]
          ring
        have h1ir : (1 + Complex.I * r : ℂ) ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this
        have hu1 : Q₁.eval u = 0 := by
          rw [hH_eq, eval_mul, eval_C] at hu_root
          exact (mul_eq_zero.mp hu_root).resolve_left h1ir
        exact hP1_nz u hu_pos hu1) (Polynomial.map_injective _ (algebraMap ℝ ℂ).injective (by simpa using h0))
    have hroot : ((C (-r) * P₁ + C 1 * P₂).map (algebraMap ℝ ℂ)).eval w = 0 := by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
                 eval_add, eval_mul, eval_C, algMap_eq_ofReal, Complex.ofReal_neg,
                 Complex.ofReal_one, one_mul]
      rw [show Q₂.eval w = (r : ℂ) * Q₁.eval w from hQ2w]
      ring
    have hrw := hall (-r) 1 (Or.inr one_ne_zero) hPne w hroot
    change w.im = 0 at hrw
    linarith
  · rintro (hL | hU) a b hab
    · exact hb_lower_to_real P₁ P₂ hL a b hab
    · exact hb_upper_to_real P₁ P₂ hU a b hab

private lemma part3 (P₁ P₂ : ℝ[X])
    (hHB : AllRootsOn {z : ℂ | z.im ≤ 0} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ)) ∨
      AllRootsOn {z : ℂ | 0 ≤ z.im} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ))) :
    IsLocus {z : ℂ | z.im = 0} (P₁.map (algebraMap ℝ ℂ)) (P₂.map (algebraMap ℝ ℂ)) := by
  have hall := (part2 P₁ P₂).mpr hHB
  refine ⟨by simpa using hall 1 0 (Or.inl one_ne_zero),
          by simpa using hall 0 1 (Or.inr one_ne_zero), ?_⟩
  intro t ht
  change t.im = 0 at ht
  have ht_eq : (t.re : ℂ) = t := by apply Complex.ext <;> simp [ht]
  have hQ1t : (P₁.map (algebraMap ℝ ℂ)).eval t = ((P₁.eval t.re : ℝ) : ℂ) := by
    conv_lhs => rw [← ht_eq]
    exact eval_map_ofReal P₁ t.re
  have hQ2t : (P₂.map (algebraMap ℝ ℂ)).eval t = ((P₂.eval t.re : ℝ) : ℂ) := by
    conv_lhs => rw [← ht_eq]
    exact eval_map_ofReal P₂ t.re
  by_cases h0 : P₂.eval t.re = 0 ∧ P₁.eval t.re = 0
  · intro hne
    exfalso; apply hne
    simp [pencil, hQ1t, hQ2t, h0.1, h0.2]
  · have hab : P₂.eval t.re ≠ 0 ∨ -(P₁.eval t.re) ≠ 0 := by
      by_contra! hh; exact h0 ⟨hh.1, by linarith⟩
    have hpen : pencil (P₁.map (algebraMap ℝ ℂ)) (P₂.map (algebraMap ℝ ℂ)) t =
        (C (P₂.eval t.re) * P₁ + C (-(P₁.eval t.re)) * P₂).map (algebraMap ℝ ℂ) := by
      simp only [pencil, hQ1t, hQ2t, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
                 Polynomial.map_neg, algMap_eq_ofReal, map_neg]
      ring
    rw [hpen]
    exact hall (P₂.eval t.re) (-(P₁.eval t.re)) hab

private lemma lagrange_interlace_eval {n : ℕ} (r : Fin (n + 1) → ℝ) (s : Fin n → ℝ)
    (hinj : Function.Injective r) (z : ℂ) :
    (∏ j : Fin n, (z - (s j : ℂ))) =
      ∑ i : Fin (n + 1),
        (((∏ j : Fin n, (r i - s j)) / (∏ k ∈ Finset.univ.erase i, (r i - r k)) : ℝ) : ℂ) *
          ∏ k ∈ Finset.univ.erase i, (z - (r k : ℂ)) := by
  let Q : ℂ[X] := ∏ j : Fin n, (X - C (s j : ℂ))
  let L : ℂ[X] :=
    ∑ i : Fin (n + 1),
      C (((∏ j : Fin n, (r i - s j)) / (∏ k ∈ Finset.univ.erase i, (r i - r k)) : ℝ) : ℂ) *
        ∏ k ∈ Finset.univ.erase i, (X - C (r k : ℂ))
  have hQdeg : Q.natDegree < n + 1 := by
    have : Q.natDegree ≤ n := by
      calc Q.natDegree ≤ ∑ j : Fin n, (X - C (s j : ℂ)).natDegree := natDegree_prod_le _ _
        _ = ∑ _j : Fin n, 1 := Finset.sum_congr rfl fun j _ => natDegree_X_sub_C _
        _ = n := by simp
    omega
  have hLdeg : L.natDegree < n + 1 := by
    have hle : L.natDegree ≤ n := by
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (natDegree_C_mul_le _ _).trans ?_
      calc (∏ k ∈ Finset.univ.erase i, (X - C (r k : ℂ))).natDegree
          ≤ ∑ k ∈ Finset.univ.erase i, (X - C (r k : ℂ)).natDegree := natDegree_prod_le _ _
        _ = ∑ _k ∈ Finset.univ.erase i, 1 := Finset.sum_congr rfl fun k _ => natDegree_X_sub_C _
        _ = n := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    omega
  have heq : Q = L := by
    refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq Q L
      (f := fun i : Fin (n + 1) => (r i : ℂ))
      (fun i j h => hinj (Complex.ofReal_injective h)) ?_ ?_
    · intro i
      simp only [Q, L, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      rw [Finset.sum_eq_single i]
      · have hden_ne : (∏ k ∈ Finset.univ.erase i, (r i - r k)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k hk =>
            sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hk).1 (hinj h.symm))
        rw [Complex.ofReal_div, show (∏ x ∈ Finset.univ.erase i, ((r i : ℂ) - (r x : ℂ))) =
              ((∏ k ∈ Finset.univ.erase i, (r i - r k) : ℝ) : ℂ) by push_cast; rfl,
            div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hden_ne)]
        push_cast; rfl
      · intro m _ hmi
        have him : i ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hmi.symm, Finset.mem_univ i⟩
        have hzero : (∏ k ∈ Finset.univ.erase m, ((r i : ℂ) - (r k : ℂ))) = 0 :=
          Finset.prod_eq_zero him (sub_self _)
        rw [hzero, mul_zero]
      · intro h; simp at h
    · rw [Fintype.card_fin]
      exact max_lt hQdeg hLdeg
  have := congrArg (fun p : ℂ[X] => p.eval z) heq
  simpa [Q, L, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X] using this

private lemma part4 (n : ℕ) (c₁ c₂ : ℝ) (r : Fin (n + 1) → ℝ) (s : Fin n → ℝ)
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hint : ∀ i : Fin n, r i.castSucc < s i ∧ s i < r i.succ) :
    let P₁ : ℝ[X] := C c₁ * ∏ i : Fin (n + 1), (X - C (r i))
    let P₂ : ℝ[X] := C c₂ * ∏ j : Fin n, (X - C (s j))
    (∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      AllRootsOn {z : ℂ | z.im = 0} ((C a * P₁ + C b * P₂).map (algebraMap ℝ ℂ))) ∧
    IsLocus {z : ℂ | z.im = 0} (P₁.map (algebraMap ℝ ℂ)) (P₂.map (algebraMap ℝ ℂ)) := by
  intro P₁ P₂
  have hr_mono : StrictMono r := by
    intro a b hab
    have hstep : ∀ i : Fin n, r i.castSucc < r i.succ := fun i => (hint i).1.trans (hint i).2
    induction hn : b.val - a.val generalizing a b with
    | zero => omega
    | succ d ih =>
      let a' : Fin (n + 1) := ⟨a.val + 1, by omega⟩
      have h1 : r a < r a' := hstep ⟨a.val, by omega⟩
      by_cases hd : d = 0
      · have : a' = b := Fin.ext (by change a.val + 1 = b.val; omega); rwa [this] at h1
      · have hlt' : a' < b := by change a.val + 1 < b.val; omega
        exact h1.trans (ih hlt' (by change b.val - (a.val + 1) = d; omega))
  have hr_inj : Function.Injective r := hr_mono.injective
  have hw_pos : ∀ i : Fin (n + 1),
      0 < (∏ j : Fin n, (r i - s j)) / (∏ k ∈ Finset.univ.erase i, (r i - r k)) := by
    intro i
    have hnum_sign : ∀ j : Fin n, (if j.val < i.val then (0 : ℝ) < r i - s j else r i - s j < 0) := by
      intro j
      split_ifs with hlt
      · have hle : j.succ ≤ i := by change j.val + 1 ≤ i.val; omega
        exact sub_pos.mpr (lt_of_lt_of_le (hint j).2 (hr_mono.monotone hle))
      · have hle : i ≤ j.castSucc := by change i.val ≤ j.val; omega
        exact sub_neg.mpr (lt_of_le_of_lt (hr_mono.monotone hle) (hint j).1)
    have hden_sign : ∀ k ∈ Finset.univ.erase i,
        (if k.val < i.val then (0 : ℝ) < r i - r k else r i - r k < 0) := by
      intro k hk
      have hne : k ≠ i := (Finset.mem_erase.mp hk).1
      split_ifs with hlt
      · exact sub_pos.mpr (hr_mono (show k < i from hlt))
      · exact sub_neg.mpr (hr_mono (lt_of_le_of_ne (not_lt.mp hlt) hne.symm))
    have h1 := prod_sign_pos Finset.univ (fun j : Fin n => r i - s j) (fun j => j.val < i.val)
      (fun j _ => hnum_sign j)
    have h2 := prod_sign_pos (Finset.univ.erase i) (fun k : Fin (n + 1) => r i - r k) (fun k => k.val < i.val)
      hden_sign
    have hcard_eq : (Finset.univ.filter (fun j : Fin n => ¬j.val < i.val)).card =
        ((Finset.univ.erase i).filter (fun k : Fin (n + 1) => ¬k.val < i.val)).card := by
      refine Finset.card_bij (fun j _ => j.succ) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro h; have := congrArg Fin.val h; change j.val + 1 = i.val at this; omega
        · simp only [not_lt]; change i.val ≤ j.val + 1; omega
      · intro j1 _ j2 _ h; exact Fin.succ_injective _ h
      · intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
        have hle : i.val ≤ k.val := not_lt.mp (Finset.mem_filter.mp hk).2
        have hgt : i.val < k.val := lt_of_le_of_ne hle (fun h => hki (Fin.ext h.symm))
        refine ⟨⟨k.val - 1, by omega⟩, ?_, Fin.ext (by change k.val - 1 + 1 = k.val; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        omega
    have hq := div_pos h1 h2
    rw [hcard_eq, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))] at hq
    exact hq
  have him_neg : ∀ z : ℂ, 0 < z.im →
      ((P₂.map (algebraMap ℝ ℂ)).eval z / (P₁.map (algebraMap ℝ ℂ)).eval z).im * (c₁ / c₂) < 0 := by
    intro z hz
    have hP1z_ne : (∏ k : Fin (n + 1), (z - (r k : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => by
        intro h0; have := congrArg Complex.im (sub_eq_zero.mp h0); simp at this; linarith
    have hratio :
        (P₂.map (algebraMap ℝ ℂ)).eval z / (P₁.map (algebraMap ℝ ℂ)).eval z =
        ((c₂ / c₁ : ℝ) : ℂ) *
          ∑ i : Fin (n + 1),
            (((∏ j : Fin n, (r i - s j)) / (∏ k ∈ Finset.univ.erase i, (r i - r k)) : ℝ) : ℂ) *
              (z - (r i : ℂ))⁻¹ := by
      simp only [P₁, P₂, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
                 Polynomial.map_sub, Polynomial.map_X, eval_mul, eval_C, eval_prod,
                 eval_sub, eval_X, algMap_eq_ofReal, Complex.ofReal_div]
      rw [lagrange_interlace_eval r s hr_inj z]
      have hc1C : (c₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc1
      rw [show ((c₂ : ℂ) * ∑ i : Fin (n + 1),
              (((∏ j : Fin n, (r i - s j)) / (∏ k ∈ Finset.univ.erase i, (r i - r k)) : ℝ) : ℂ) *
                ∏ k ∈ Finset.univ.erase i, (z - (r k : ℂ))) /
              ((c₁ : ℂ) * ∏ k : Fin (n + 1), (z - (r k : ℂ))) =
            ((c₂ : ℂ) / (c₁ : ℂ)) *
              ((∑ i : Fin (n + 1),
                (((∏ j : Fin n, (r i - s j)) / (∏ k ∈ Finset.univ.erase i, (r i - r k)) : ℝ) : ℂ) *
                  ∏ k ∈ Finset.univ.erase i, (z - (r k : ℂ))) /
                ∏ k : Fin (n + 1), (z - (r k : ℂ))) by ring,
          Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsp : (∏ k : Fin (n + 1), (z - (r k : ℂ))) =
          (z - (r i : ℂ)) * ∏ k ∈ Finset.univ.erase i, (z - (r k : ℂ)) :=
        (Finset.mul_prod_erase Finset.univ (fun k => z - (r k : ℂ)) (Finset.mem_univ i)).symm
      have her_ne : (∏ k ∈ Finset.univ.erase i, (z - (r k : ℂ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ => by
          intro h0; have := congrArg Complex.im (sub_eq_zero.mp h0); simp at this; linarith
      rw [hsp, mul_div_mul_right _ _ her_ne, div_eq_mul_inv, Complex.ofReal_div]
    set S : ℂ := ∑ i : Fin (n + 1),
      (((∏ j : Fin n, (r i - s j)) / (∏ k ∈ Finset.univ.erase i, (r i - r k)) : ℝ) : ℂ) *
        (z - (r i : ℂ))⁻¹
    rw [hratio, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [show (c₂ / c₁) * S.im * (c₁ / c₂) = S.im by field_simp [hc1, hc2]]
    simp only [S]
    rw [Complex.im_sum]
    refine Finset.sum_neg ?_ Finset.univ_nonempty
    intro i _
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hinv_im : (z - (r i : ℂ))⁻¹.im < 0 := by
      rw [Complex.inv_im]
      have hns : 0 < Complex.normSq (z - (r i : ℂ)) := Complex.normSq_pos.mpr (by
        intro h0; have := congrArg Complex.im (sub_eq_zero.mp h0); simp at this; linarith)
      have hzim : (z - (r i : ℂ)).im = z.im := by simp
      rw [hzim]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hz) hns
    exact mul_neg_of_pos_of_neg (hw_pos i) hinv_im
  have hHB :
      AllRootsOn {z : ℂ | z.im ≤ 0} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ)) ∨
        AllRootsOn {z : ℂ | 0 ≤ z.im} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ)) := by
    have hP1_nz : ∀ z : ℂ, z.im ≠ 0 → (P₁.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
      intro z hz h0
      simp only [P₁, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
                 Polynomial.map_sub, Polynomial.map_X, eval_mul, eval_C, eval_prod,
                 eval_sub, eval_X, algMap_eq_ofReal] at h0
      have hp0 := (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hc1)
      obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hp0
      have := congrArg Complex.im (sub_eq_zero.mp hk)
      simp at this; exact hz this
    rcases lt_or_gt_of_ne (div_ne_zero hc1 hc2) with hneg | hpos
    · right
      intro _ z hz
      by_contra hlt
      simp only [Set.mem_ofPred_eq, not_le] at hlt
      have hsv : 0 < (star z).im := by simp [hlt]
      have hne := hP1_nz (star z) hsv.ne'
      simp only [eval_add, eval_mul, eval_C] at hz
      have hrat : (P₂.map (algebraMap ℝ ℂ)).eval (star z) / (P₁.map (algebraMap ℝ ℂ)).eval (star z) =
          -Complex.I := by
        have hconj := congrArg star hz
        simp only [star_add, star_mul', star_zero, Complex.star_def, Complex.conj_I] at hconj
        rw [← eval_map_conj_end, ← eval_map_conj_end] at hconj
        rw [div_eq_iff hne]
        have h1 : Complex.I * (P₂.map (algebraMap ℝ ℂ)).eval (star z) =
            (P₁.map (algebraMap ℝ ℂ)).eval (star z) := by
          rw [Complex.star_def]
          linear_combination -hconj
        have h2 := congrArg (Complex.I * ·) h1
        rw [← mul_assoc, Complex.I_mul_I] at h2
        linear_combination -h2
      have hlt0 := him_neg (star z) hsv
      rw [hrat] at hlt0
      simp at hlt0
      linarith
    · left
      intro _ z hz
      by_contra hgt
      simp only [Set.mem_ofPred_eq, not_le] at hgt
      have hne := hP1_nz z hgt.ne'
      simp only [eval_add, eval_mul, eval_C] at hz
      have hrat : (P₂.map (algebraMap ℝ ℂ)).eval z / (P₁.map (algebraMap ℝ ℂ)).eval z = Complex.I := by
        rw [div_eq_iff hne]
        have h1 : Complex.I * (P₂.map (algebraMap ℝ ℂ)).eval z = -(P₁.map (algebraMap ℝ ℂ)).eval z :=
          eq_neg_of_add_eq_zero_right hz
        have h2 := congrArg (Complex.I * ·) h1
        rw [← mul_assoc, Complex.I_mul_I] at h2
        linear_combination -h2
      have hlt0 := him_neg z hgt
      rw [hrat] at hlt0
      simp at hlt0
      linarith
  exact ⟨(part2 P₁ P₂).mpr hHB, part3 P₁ P₂ hHB⟩

private lemma part5 (P₁ P₂ : ℝ[X]) (a b : ℂ) (hb : b ≠ 0)
    (hHB : AllRootsOn {z : ℂ | z.im ≤ 0} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ)) ∨
      AllRootsOn {z : ℂ | 0 ≤ z.im} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ))) :
    let L : Set ℂ := {z : ℂ | ∃ t : ℝ, z = a + b * (t : ℂ)}
    IsLocus L
      ((P₁.map (algebraMap ℝ ℂ)).comp (C b⁻¹ * (X - C a)))
      ((P₂.map (algebraMap ℝ ℂ)).comp (C b⁻¹ * (X - C a))) := by
  intro L
  have hloc := part3 P₁ P₂ hHB
  have hcomp_ne : ∀ P : ℂ[X], P.comp (C b⁻¹ * (X - C a)) ≠ 0 → P ≠ 0 :=
    fun P hne h0 => hne (by simp [h0])
  have hmem : ∀ z : ℂ, (b⁻¹ * (z - a)).im = 0 → z ∈ L := by
    intro z hz
    refine ⟨(b⁻¹ * (z - a)).re, ?_⟩
    have heq : ((b⁻¹ * (z - a)).re : ℂ) = b⁻¹ * (z - a) := by apply Complex.ext <;> simp [hz]
    rw [heq, ← mul_assoc, mul_inv_cancel₀ hb, one_mul, add_sub_cancel]
  refine ⟨?_, ?_, ?_⟩
  · intro hne z hz
    rw [eval_comp, eval_mul, eval_C, eval_sub, eval_X, eval_C] at hz
    exact hmem z (hloc.1 (hcomp_ne _ hne) _ hz)
  · intro hne z hz
    rw [eval_comp, eval_mul, eval_C, eval_sub, eval_X, eval_C] at hz
    exact hmem z (hloc.2.1 (hcomp_ne _ hne) _ hz)
  · intro t ht hne z hz
    obtain ⟨s, rfl⟩ := ht
    have hts : b⁻¹ * (a + b * (s : ℂ) - a) = (s : ℂ) := by
      rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
    have hpen_eq : pencil ((P₁.map (algebraMap ℝ ℂ)).comp (C b⁻¹ * (X - C a)))
        ((P₂.map (algebraMap ℝ ℂ)).comp (C b⁻¹ * (X - C a))) (a + b * (s : ℂ)) =
        (pencil (P₁.map (algebraMap ℝ ℂ)) (P₂.map (algebraMap ℝ ℂ)) (s : ℂ)).comp
          (C b⁻¹ * (X - C a)) := by
      simp only [pencil, sub_comp, mul_comp, C_comp]
      congr 2 <;> simp [eval_comp] <;> rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
    rw [hpen_eq] at hne hz
    rw [eval_comp, eval_mul, eval_C, eval_sub, eval_X, eval_C] at hz
    exact hmem z (hloc.2.2 (s : ℂ) (by simp) (hcomp_ne _ hne) _ hz)

private lemma part6 (n : ℕ) (c₁ c₂ : ℂ) (hn : 1 ≤ n) (hc1 : ‖c₁‖ = 1) (hc2 : ‖c₂‖ = 1) :
    IsLocus {z : ℂ | ‖z‖ = 1} (X ^ n - C c₁) (X ^ n - C c₂) := by
  have hnorm_root : ∀ c z : ℂ, ‖c‖ = 1 → z ^ n = c → ‖z‖ = 1 := by
    intro c z hc hz
    have h1 : ‖z‖ ^ n = 1 := by rw [← norm_pow, hz, hc]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖z‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg z) hlt (by omega)
      linarith
    · have : 1 < ‖z‖ ^ n := one_lt_pow₀ hgt (by omega)
      linarith
  refine ⟨?_, ?_, ?_⟩
  · intro _ z hz
    simp only [eval_sub, eval_pow, eval_X, eval_C] at hz
    exact hnorm_root c₁ z hc1 (sub_eq_zero.mp hz)
  · intro _ z hz
    simp only [eval_sub, eval_pow, eval_X, eval_C] at hz
    exact hnorm_root c₂ z hc2 (sub_eq_zero.mp hz)
  · intro t ht hne z hz
    change ‖t‖ = 1 at ht
    have hcdiff : c₁ - c₂ ≠ 0 := by
      intro h0
      apply hne
      simp only [pencil, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero.mp h0]
      ring
    simp only [pencil, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hz
    have hfac : (c₁ - c₂) * (z ^ n - t ^ n) = 0 := by linear_combination hz
    have hzn : z ^ n = t ^ n := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hcdiff)
    exact hnorm_root (t ^ n) z (by rw [norm_pow, ht, one_pow]) hzn

private lemma cayleyLift_eval (d : ℕ) (P : ℝ[X]) (hdeg : P.natDegree ≤ d)
    (w : ℂ) (hw : w ≠ 1) :
    (cayleyLift d P).eval w =
      (1 - w) ^ d * (P.map (algebraMap ℝ ℂ)).eval (Complex.I * (1 + w) / (1 - w)) := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  unfold cayleyLift
  rw [eval_finsetSum]
  have hPeq : (P.map (algebraMap ℝ ℂ)).eval (Complex.I * (1 + w) / (1 - w)) =
      ∑ k ∈ Finset.range (d + 1), (P.coeff k : ℂ) * (Complex.I * (1 + w) / (1 - w)) ^ k := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le ((Polynomial.natDegree_map_le).trans hdeg))]
    refine Finset.sum_congr rfl fun k _ => by simp [algMap_eq_ofReal]
  rw [hPeq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_sub, eval_one, eval_X]
  rw [div_pow, show (1 - w) ^ d = (1 - w) ^ k * (1 - w) ^ (d - k) by
        rw [← pow_add, Nat.add_sub_of_le hkd]]
  field_simp [pow_ne_zero k h1w]

private lemma cayley_im_eq_zero_iff (w : ℂ) (hw : w ≠ 1) :
    (Complex.I * (1 + w) / (1 - w)).im = 0 ↔ ‖w‖ = 1 := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hns : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr h1w
  have him : (Complex.I * (1 + w) / (1 - w)).im =
      (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
    rw [div_eq_mul_inv, Complex.mul_im]
    simp only [Complex.inv_re, Complex.inv_im, Complex.mul_re, Complex.mul_im,
               Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
               Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
               Complex.normSq_apply]
    ring
  rw [him, div_eq_zero_iff]
  simp only [hns.ne', or_false, sub_eq_zero]
  constructor
  · intro h
    have : ‖w‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, ← h]
    nlinarith [norm_nonneg w]
  · intro h
    rw [Complex.normSq_eq_norm_sq, h, one_pow]

private lemma cayleyLift_linear (d : ℕ) (a b : ℝ) (P₁ P₂ : ℝ[X]) :
    cayleyLift d (C a * P₁ + C b * P₂) =
      C (a : ℂ) * cayleyLift d P₁ + C (b : ℂ) * cayleyLift d P₂ := by
  unfold cayleyLift
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [coeff_add, coeff_C_mul, Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul]
  ring

private lemma part7 (P₁ P₂ : ℝ[X]) (d : ℕ) (c : ℂ) (r : ℝ)
    (hd1 : P₁.natDegree ≤ d) (hd2 : P₂.natDegree ≤ d) (hr : 0 < r)
    (hHB : AllRootsOn {z : ℂ | z.im ≤ 0} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ)) ∨
      AllRootsOn {z : ℂ | 0 ≤ z.im} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ))) :
    IsLocus {z : ℂ | ‖z‖ = 1} (cayleyLift d P₁) (cayleyLift d P₂) ∧
    IsLocus {z : ℂ | ‖z - c‖ = r}
      ((cayleyLift d P₁).comp (C ((r : ℂ)⁻¹) * (X - C c)))
      ((cayleyLift d P₂).comp (C ((r : ℂ)⁻¹) * (X - C c))) := by
  have hall := (part2 P₁ P₂).mpr hHB
  have hunit_comb : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      AllRootsOn {z : ℂ | ‖z‖ = 1} (cayleyLift d (C a * P₁ + C b * P₂)) := by
    intro a b hab hne w hw
    change ‖w‖ = 1
    by_cases hw1 : w = 1
    · rw [hw1, norm_one]
    · have hdeg : (C a * P₁ + C b * P₂).natDegree ≤ d :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hd1)
          ((natDegree_C_mul_le _ _).trans hd2))
      rw [cayleyLift_eval d _ hdeg w hw1] at hw
      have hPne : (C a * P₁ + C b * P₂).map (algebraMap ℝ ℂ) ≠ 0 := by
        intro h0
        have : C a * P₁ + C b * P₂ = 0 :=
          Polynomial.map_injective _ (algebraMap ℝ ℂ).injective (by simpa using h0)
        exact hne (by simp [cayleyLift, this])
      have hev := (mul_eq_zero.mp hw).resolve_left (pow_ne_zero d (sub_ne_zero.mpr (Ne.symm hw1)))
      exact (cayley_im_eq_zero_iff w hw1).mp (hall a b hab hPne _ hev)
  have hS1 : IsLocus {z : ℂ | ‖z‖ = 1} (cayleyLift d P₁) (cayleyLift d P₂) := by
    refine ⟨by simpa using hunit_comb 1 0 (Or.inl one_ne_zero),
            by simpa using hunit_comb 0 1 (Or.inr one_ne_zero), ?_⟩
    intro t ht hne w hw
    change ‖t‖ = 1 at ht
    by_cases ht1 : t = 1
    · have hev1 : ∀ P : ℝ[X], (cayleyLift d P).eval 1 =
          ((2 * Complex.I) ^ d) * (P.coeff d : ℂ) := by
        intro P
        unfold cayleyLift
        rw [eval_finsetSum, Finset.sum_eq_single d]
        · simp only [Nat.sub_self, pow_zero, mul_one, eval_mul, eval_C, eval_pow, eval_add,
                     eval_one, eval_X]
          rw [show (1 + 1 : ℂ) = 2 by norm_num]; ring
        · intro k hk hkd
          have hlt : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
          simp [zero_pow (by omega : d - k ≠ 0)]
        · intro h; simp at h
      have hpen : pencil (cayleyLift d P₁) (cayleyLift d P₂) 1 =
          C ((2 * Complex.I) ^ d) * cayleyLift d (C (P₂.coeff d) * P₁ + C (-(P₁.coeff d)) * P₂) := by
        rw [cayleyLift_linear]
        simp only [pencil, hev1, Complex.ofReal_neg, map_neg, map_mul]
        ring
      rw [ht1, hpen] at hne hw
      by_cases h0 : P₂.coeff d = 0 ∧ P₁.coeff d = 0
      · exact (hne (by simp [h0.1, h0.2, cayleyLift])).elim
      · have hab : P₂.coeff d ≠ 0 ∨ -(P₁.coeff d) ≠ 0 := by
          by_contra! hh; exact h0 ⟨hh.1, by linarith⟩
        have hce : (C ((2 * Complex.I) ^ d) : ℂ[X]) ≠ 0 :=
          C_ne_zero.mpr (pow_ne_zero d (mul_ne_zero (by norm_num) Complex.I_ne_zero))
        rw [eval_mul, eval_C] at hw
        exact hunit_comb (P₂.coeff d) (-(P₁.coeff d)) hab
          (right_ne_zero_of_mul hne) w
          ((mul_eq_zero.mp hw).resolve_left (pow_ne_zero d (mul_ne_zero (by norm_num) Complex.I_ne_zero)))
    · let s : ℂ := Complex.I * (1 + t) / (1 - t)
      have hsim : s.im = 0 := (cayley_im_eq_zero_iff t ht1).mpr ht
      have hseq : (s.re : ℂ) = s := by apply Complex.ext <;> simp [hsim]
      have hpen : pencil (cayleyLift d P₁) (cayleyLift d P₂) t =
          C ((1 - t) ^ d) * cayleyLift d (C (P₂.eval s.re) * P₁ + C (-(P₁.eval s.re)) * P₂) := by
        rw [cayleyLift_linear]
        simp only [pencil, cayleyLift_eval d P₁ hd1 t ht1, cayleyLift_eval d P₂ hd2 t ht1]
        have h1 : (P₁.map (algebraMap ℝ ℂ)).eval s = ((P₁.eval s.re : ℝ) : ℂ) := by
          conv_lhs => rw [← hseq]
          exact eval_map_ofReal P₁ s.re
        have h2 : (P₂.map (algebraMap ℝ ℂ)).eval s = ((P₂.eval s.re : ℝ) : ℂ) := by
          conv_lhs => rw [← hseq]
          exact eval_map_ofReal P₂ s.re
        change cayleyLift d P₁ * C ((1 - t) ^ d * (P₂.map (algebraMap ℝ ℂ)).eval s) -
            C ((1 - t) ^ d * (P₁.map (algebraMap ℝ ℂ)).eval s) * cayleyLift d P₂ = _
        rw [h1, h2]
        simp only [Complex.ofReal_neg, map_neg, map_mul]
        ring
      rw [hpen] at hne hw
      by_cases h0 : P₂.eval s.re = 0 ∧ P₁.eval s.re = 0
      · exact (hne (by simp [h0.1, h0.2, cayleyLift])).elim
      · have hab : P₂.eval s.re ≠ 0 ∨ -(P₁.eval s.re) ≠ 0 := by
          by_contra! hh; exact h0 ⟨hh.1, by linarith⟩
        rw [eval_mul, eval_C] at hw
        exact hunit_comb (P₂.eval s.re) (-(P₁.eval s.re)) hab
          (right_ne_zero_of_mul hne) w
          ((mul_eq_zero.mp hw).resolve_left (pow_ne_zero d (sub_ne_zero.mpr (Ne.symm ht1))))
  have hmem_c : ∀ z : ℂ, ‖(r : ℂ)⁻¹ * (z - c)‖ = 1 → ‖z - c‖ = r := by
    intro z hz
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le] at hz
    have h := congrArg (r * ·) hz
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_one] at h
    exact h
  have hcomp_ne : ∀ P : ℂ[X], P.comp (C (r : ℂ)⁻¹ * (X - C c)) ≠ 0 → P ≠ 0 :=
    fun P hne h0 => hne (by simp [h0])
  have hCr : IsLocus {z : ℂ | ‖z - c‖ = r}
      ((cayleyLift d P₁).comp (C ((r : ℂ)⁻¹) * (X - C c)))
      ((cayleyLift d P₂).comp (C ((r : ℂ)⁻¹) * (X - C c))) := by
    refine ⟨?_, ?_, ?_⟩
    · intro hne z hz
      rw [eval_comp, eval_mul, eval_C, eval_sub, eval_X, eval_C] at hz
      exact hmem_c z (hS1.1 (hcomp_ne _ hne) _ hz)
    · intro hne z hz
      rw [eval_comp, eval_mul, eval_C, eval_sub, eval_X, eval_C] at hz
      exact hmem_c z (hS1.2.1 (hcomp_ne _ hne) _ hz)
    · intro t ht hne z hz
      change ‖t - c‖ = r at ht
      have ht_unit : ‖(r : ℂ)⁻¹ * (t - c)‖ = 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, ht,
            inv_mul_cancel₀ hr.ne']
      have hpen_eq : pencil ((cayleyLift d P₁).comp (C (r : ℂ)⁻¹ * (X - C c)))
          ((cayleyLift d P₂).comp (C (r : ℂ)⁻¹ * (X - C c))) t =
          (pencil (cayleyLift d P₁) (cayleyLift d P₂) ((r : ℂ)⁻¹ * (t - c))).comp
            (C (r : ℂ)⁻¹ * (X - C c)) := by
        simp [pencil, sub_comp, mul_comp, C_comp, eval_comp]
      rw [hpen_eq] at hne hz
      rw [eval_comp, eval_mul, eval_C, eval_sub, eval_X, eval_C] at hz
      exact hmem_c z (hS1.2.2 _ ht_unit (hcomp_ne _ hne) _ hz)
  exact ⟨hS1, hCr⟩

private lemma part8 (Q₁ Q₂ : ℂ[X]) (t : ℂ) :
    (pencil Q₁ Q₂ t).derivative.eval t =
      Q₁.derivative.eval t * Q₂.eval t - Q₁.eval t * Q₂.derivative.eval t := by
  simp [pencil, derivative_sub, derivative_mul, derivative_C]

theorem OMA.solution : type_of% @OMA.S_mo_263127_c2.main :=
  ⟨part1, part2, part3, part4, part5, part6, part7, part8⟩
