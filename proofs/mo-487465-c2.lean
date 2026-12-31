import OMAStatements.S_mo_487465_c2

/-! Proof of `mo-487465-c2`: zeros, symmetries, and factorization of the Hadamard binomial
polynomial `P d₁ d₂ y₁ y₂`. -/

section Helpers

open Polynomial

open OMA.S_mo_487465_c2 (P)

/-! ### Section 1: Coefficients, degree, and monicity -/

private lemma coeff_P_eq {R : Type} [CommRing R] (d₁ d₂ : ℕ) (y₁ y₂ : R) (k : ℕ) :
    (P d₁ d₂ y₁ y₂).coeff k =
      ((d₁ + d₂).choose k : R) * ((X + C y₁) ^ d₁ * (X + C y₂) ^ d₂).coeff k := by
  rw [P, finsetSum_coeff, coeff_mul]
  have h1 : ∀ i₁ ∈ Finset.range (d₁ + 1),
      (∑ i₂ ∈ Finset.range (d₂ + 1),
        C (((d₁ + d₂).choose (i₁ + i₂) * d₁.choose i₁ * d₂.choose i₂ : ℕ) *
          y₁ ^ (d₁ - i₁) * y₂ ^ (d₂ - i₂)) * X ^ (i₁ + i₂)).coeff k =
      ((d₁ + d₂).choose k : R) *
        ∑ i₂ ∈ Finset.range (d₂ + 1),
          if i₁ + i₂ = k then
            ((d₁.choose i₁ : R) * y₁ ^ (d₁ - i₁)) * ((d₂.choose i₂ : R) * y₂ ^ (d₂ - i₂))
          else 0 := by
    intro i₁ _
    rw [finsetSum_coeff, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i₂ _
    rw [coeff_C_mul, coeff_X_pow]
    by_cases heq : i₁ + i₂ = k
    · rw [if_pos heq.symm, if_pos heq, heq]
      push_cast; ring
    · rw [if_neg (Ne.symm heq), if_neg heq]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  simp_rw [Polynomial.coeff_X_add_C_pow]
  calc ∑ i₁ ∈ Finset.range (d₁ + 1), ∑ i₂ ∈ Finset.range (d₂ + 1),
          (if i₁ + i₂ = k then
            ((d₁.choose i₁ : R) * y₁ ^ (d₁ - i₁)) * ((d₂.choose i₂ : R) * y₂ ^ (d₂ - i₂))
          else 0)
      = ∑ p ∈ (Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)).filter (fun p => p.1 + p.2 = k),
          (y₁ ^ (d₁ - p.1) * (d₁.choose p.1 : R)) * (y₂ ^ (d₂ - p.2) * (d₂.choose p.2 : R)) := by
        rw [← Finset.sum_product', Finset.sum_filter]
        apply Finset.sum_congr rfl; intro p _; split_ifs <;> ring
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          (y₁ ^ (d₁ - p.1) * (d₁.choose p.1 : R)) * (y₂ ^ (d₂ - p.2) * (d₂.choose p.2 : R)) := by
        apply Finset.sum_subset
        · intro p hp
          exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2
        · intro p hp hnot
          have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            hsum, and_true, not_and, not_lt] at hnot
          by_cases hle : p.1 < d₁ + 1
          · have h2 : d₂ < p.2 := by have := hnot hle; omega
            rw [Nat.choose_eq_zero_of_lt h2]; simp
          · have h1 : d₁ < p.1 := by omega
            rw [Nat.choose_eq_zero_of_lt h1]; simp

private lemma part1_deg_monic :
    ∀ (R : Type) [CommRing R] [Nontrivial R] (d₁ d₂ : ℕ) (y₁ y₂ : R),
      (P d₁ d₂ y₁ y₂).natDegree = d₁ + d₂ ∧
      (P d₁ d₂ y₁ y₂).Monic ∧
      ∀ k : ℕ, (P d₁ d₂ y₁ y₂).coeff k =
        ((d₁ + d₂).choose k : R) * ((X + C y₁) ^ d₁ * (X + C y₂) ^ d₂).coeff k := by
  intro R _ _ d₁ d₂ y₁ y₂
  have hc : ∀ k, (P d₁ d₂ y₁ y₂).coeff k =
      ((d₁ + d₂).choose k : R) * ((X + C y₁) ^ d₁ * (X + C y₂) ^ d₂).coeff k :=
    coeff_P_eq d₁ d₂ y₁ y₂
  have hle : (P d₁ d₂ y₁ y₂).natDegree ≤ d₁ + d₂ := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [hc k, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul]
  have hB_monic : ((X + C y₁ : R[X]) ^ d₁ * (X + C y₂) ^ d₂).Monic :=
    ((monic_X_add_C y₁).pow d₁).mul ((monic_X_add_C y₂).pow d₂)
  have hB_deg : ((X + C y₁ : R[X]) ^ d₁ * (X + C y₂) ^ d₂).natDegree = d₁ + d₂ := by
    rw [((monic_X_add_C y₁).pow d₁).natDegree_mul ((monic_X_add_C y₂).pow d₂),
      (monic_X_add_C y₁).natDegree_pow, (monic_X_add_C y₂).natDegree_pow,
      natDegree_X_add_C, natDegree_X_add_C]
    simp
  have htop : (P d₁ d₂ y₁ y₂).coeff (d₁ + d₂) = 1 := by
    rw [hc (d₁ + d₂), Nat.choose_self, Nat.cast_one, one_mul]
    rw [← hB_deg]
    exact hB_monic.leadingCoeff
  have hdeg : (P d₁ d₂ y₁ y₂).natDegree = d₁ + d₂ :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))
  have hmonic : (P d₁ d₂ y₁ y₂).Monic := by
    rw [Monic, leadingCoeff, hdeg, htop]
  exact ⟨hdeg, hmonic, hc⟩

/-! ### Section 2: Differential operator `p(d/dx)` and Rolle's theorem -/

private noncomputable def applyOp (p f : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k) * derivative^[k] f

private lemma applyOp_sum_of_le (p f : ℝ[X]) {N : ℕ} (hN : p.natDegree < N) :
    applyOp p f = ∑ k ∈ Finset.range N, C (p.coeff k) * derivative^[k] f := by
  unfold applyOp
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ hk
  have : p.natDegree < k := by
    simp only [Finset.mem_range, not_lt] at hk; omega
  rw [coeff_eq_zero_of_natDegree_lt this]; simp

private lemma derivative_iter_add_poly (k : ℕ) (f g : ℝ[X]) :
    derivative^[k] (f + g) = derivative^[k] f + derivative^[k] g := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, derivative_add]

private lemma derivative_iter_C_mul (k : ℕ) (a : ℝ) (f : ℝ[X]) :
    derivative^[k] (C a * f) = C a * derivative^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih]

private lemma derivative_iter_finsetSum {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → ℝ[X]) :
    derivative^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, derivative^[k] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    induction k with
    | zero => simp
    | succ k ih => simp [Function.iterate_succ_apply']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, derivative_iter_add_poly, ih, Finset.sum_insert ha]

private lemma applyOp_add (p q f : ℝ[X]) : applyOp (p + q) f = applyOp p f + applyOp q f := by
  let N := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < N := by omega
  have hq : q.natDegree < N := by omega
  have hpq : (p + q).natDegree < N := lt_of_le_of_lt (natDegree_add_le p q) (by omega)
  rw [applyOp_sum_of_le (p + q) f hpq, applyOp_sum_of_le p f hp, applyOp_sum_of_le q f hq,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [coeff_add, map_add, add_mul]

private lemma applyOp_C_mul (a : ℝ) (p f : ℝ[X]) :
    applyOp (C a * p) f = C a * applyOp p f := by
  let N := p.natDegree + 1
  have hp : p.natDegree < N := by omega
  have hcp : (C a * p).natDegree < N := lt_of_le_of_lt (natDegree_C_mul_le a p) hp
  rw [applyOp_sum_of_le (C a * p) f hcp, applyOp_sum_of_le p f hp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [coeff_C_mul, map_mul, mul_assoc]

private lemma applyOp_X_pow (k : ℕ) (f : ℝ[X]) : applyOp (X ^ k) f = derivative^[k] f := by
  rw [applyOp_sum_of_le (X ^ k) f (N := k + 1) (by rw [natDegree_X_pow]; omega)]
  rw [Finset.sum_eq_single k]
  · simp [coeff_X_pow]
  · intro j _ hjk
    simp [coeff_X_pow, hjk]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma applyOp_X_pow_mul (k : ℕ) (q f : ℝ[X]) :
    applyOp (X ^ k * q) f = derivative^[k] (applyOp q f) := by
  let N := k + q.natDegree + 1
  have hle : (X ^ k * q).natDegree < N := by
    by_cases hq : q = 0
    · simp [hq, N]
    · rw [natDegree_mul (pow_ne_zero k X_ne_zero) hq, natDegree_X_pow]; dsimp [N]; omega
  rw [applyOp_sum_of_le (X ^ k * q) f hle]
  conv_rhs => unfold applyOp; rw [derivative_iter_finsetSum]
  rw [show N = k + (q.natDegree + 1) by dsimp [N]; omega, Finset.sum_range_add]
  have hlow : ∑ j ∈ Finset.range k, C ((X ^ k * q).coeff j) * derivative^[j] f = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hlt : j < k := Finset.mem_range.mp hj
    rw [coeff_X_pow_mul', if_neg (by omega : ¬ k ≤ j)]; simp
  rw [hlow, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_X_pow_mul', if_pos (Nat.le_add_right k j), Nat.add_sub_cancel_left,
    derivative_iter_C_mul, ← Function.iterate_add_apply]

private lemma applyOp_mul (p q f : ℝ[X]) : applyOp (p * q) f = applyOp p (applyOp q f) := by
  have hp : p = ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k) * X ^ k :=
    p.as_sum_range_C_mul_X_pow
  conv_lhs => rw [hp, Finset.sum_mul]
  have hsum_lhs : ∀ s : Finset ℕ,
      applyOp (∑ k ∈ s, C (p.coeff k) * X ^ k * q) f =
        ∑ k ∈ s, applyOp (C (p.coeff k) * X ^ k * q) f := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [applyOp]
    | insert a s ha ih => rw [Finset.sum_insert ha, applyOp_add, ih, Finset.sum_insert ha]
  rw [hsum_lhs]
  conv_rhs => unfold applyOp
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc, applyOp_C_mul, applyOp_X_pow_mul]; rfl

private lemma applyOp_X_add_C (α : ℝ) (f : ℝ[X]) :
    applyOp (X + C α) f = f.derivative + C α * f := by
  rw [applyOp_add, show (X : ℝ[X]) = X ^ 1 by simp, applyOp_X_pow,
    show C α = C α * X ^ 0 by simp, applyOp_C_mul, applyOp_X_pow]
  simp

private lemma applyOp_one (f : ℝ[X]) : applyOp 1 f = f := by
  rw [show (1 : ℝ[X]) = X ^ 0 by simp, applyOp_X_pow]; rfl

private lemma derivative_iter_X_pow (k d : ℕ) :
    derivative^[k] (X ^ d : ℝ[X]) = C ((d.descFactorial k : ℕ) : ℝ) * X ^ (d - k) := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, derivative_X_pow, derivative_iter_C_mul]
    cases d with
    | zero => simp
    | succ d =>
      rw [Nat.add_sub_cancel, ih d, ← mul_assoc, ← map_mul]
      have h1 : ((d + 1 : ℕ) : ℝ) * ((d.descFactorial k : ℕ) : ℝ) =
          (((d + 1).descFactorial (k + 1) : ℕ) : ℝ) := by
        norm_cast
        exact (Nat.succ_descFactorial_succ d k).symm
      rw [h1, Nat.succ_sub_succ]

private lemma poly_eq_mul_prod_of_roots {k : ℕ} {q : ℝ[X]} {c : ℝ} (_hc : c ≠ 0)
    (hdeg : q.natDegree = k) (hlc : q.coeff k = c)
    {s : Fin k → ℝ} (hs : StrictMono s) (hroots : ∀ i, q.eval (s i) = 0) :
    q = C c * ∏ i : Fin k, (X - C (s i)) := by
  let R : ℝ[X] := C c * ∏ i : Fin k, (X - C (s i))
  have hmonic : (∏ i : Fin k, (X - C (s i))).Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hRdeg : (∏ i : Fin k, (X - C (s i))).natDegree = k := by
    rw [natDegree_prod _ _ fun i _ => X_sub_C_ne_zero _]
    simp
  have hRcoeff : R.coeff k = c := by
    dsimp only [R]
    have hk1 : (∏ i : Fin k, (X - C (s i))).coeff k = 1 := by
      have := hmonic.coeff_natDegree; rwa [hRdeg] at this
    rw [coeff_C_mul, hk1, mul_one]
  have hRdeg_le : R.natDegree ≤ k :=
    le_trans (natDegree_C_mul_le _ _) (le_of_eq hRdeg)
  let D : ℝ[X] := q - R
  have hDzero : D = 0 := by
    by_contra hne
    have hDdeg : D.natDegree < k := by
      have hle : D.natDegree ≤ k := le_trans (natDegree_sub_le _ _) (max_le (le_of_eq hdeg) hRdeg_le)
      have hck : D.coeff k = 0 := by dsimp only [D]; rw [coeff_sub, hlc, hRcoeff, sub_self]
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        exact hne (by
          have : D.leadingCoeff = 0 := by rw [leadingCoeff, heq, hck]
          exact leadingCoeff_eq_zero.mp this)
    have hsub : Finset.univ.image s ⊆ D.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hne]
      simp only [D, R, IsRoot.def, eval_sub, eval_mul, eval_prod, eval_C, eval_X, hroots i]
      have hz : ∏ j : Fin k, (s i - s j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
      rw [hz, mul_zero, sub_self]
    have hcard : k ≤ D.natDegree := by
      calc k = (Finset.univ.image s).card := by
            rw [Finset.card_image_of_injective _ hs.injective, Finset.card_fin]
        _ ≤ D.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ D.roots.card := Multiset.toFinset_card_le _
        _ ≤ D.natDegree := card_roots' D
    omega
  exact sub_eq_zero.mp hDzero

private lemma tendsto_exp_mul_poly_atBot (α : ℝ) (hα : 0 < α) (f : ℝ[X]) :
    Filter.Tendsto (fun x : ℝ => Real.exp (α * x) * f.eval x) Filter.atBot (nhds 0) := by
  have hmon : ∀ j : ℕ, Filter.Tendsto (fun x : ℝ => Real.exp (α * x) * x ^ j) Filter.atBot (nhds 0) := by
    intro j
    have ht : Filter.Tendsto (fun x : ℝ => -α * x) Filter.atBot Filter.atTop := by
      exact Filter.tendsto_id.const_mul_atBot_of_neg (by linarith)
    have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp ht
    have hmul := hlim.const_mul ((-α)⁻¹ ^ j)
    rw [mul_zero] at hmul
    refine hmul.congr fun x => ?_
    change (-α)⁻¹ ^ j * ((-α * x) ^ j * Real.exp (-(-α * x))) = Real.exp (α * x) * x ^ j
    rw [neg_mul, neg_neg, ← mul_assoc, ← mul_pow, show (-α)⁻¹ * -(α * x) = x by field_simp, mul_comm]
  have heq : (fun x : ℝ => Real.exp (α * x) * f.eval x) =
      fun x : ℝ => ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff j * (Real.exp (α * x) * x ^ j) := by
    ext x
    rw [eval_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; ring
  rw [heq]
  have hsum : Filter.Tendsto
      (fun x : ℝ => ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff j * (Real.exp (α * x) * x ^ j))
      Filter.atBot (nhds (∑ _j ∈ Finset.range (f.natDegree + 1), (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro j _
    simpa using (hmon j).const_mul (f.coeff j)
  simpa using hsum

private lemma step_neg_roots {d k : ℕ} (hk : k < d) {c α : ℝ} (hc : c ≠ 0) (hα : 0 < α)
    {r : Fin k → ℝ} (hr_mono : StrictMono r) (hr_neg : ∀ i, r i < 0) :
    ∃ s : Fin (k + 1) → ℝ, StrictMono s ∧ (∀ i, s i < 0) ∧
      (C c * X ^ (d - k) * ∏ i : Fin k, (X - C (r i))).derivative +
        C α * (C c * X ^ (d - k) * ∏ i : Fin k, (X - C (r i))) =
      C (α * c) * X ^ (d - (k + 1)) * ∏ i : Fin (k + 1), (X - C (s i)) := by
  let m := d - k
  have hm : 1 ≤ m := by omega
  have hm1 : d - (k + 1) = m - 1 := by omega
  let g : ℝ[X] := C c * ∏ i : Fin k, (X - C (r i))
  let f : ℝ[X] := X ^ m * g
  have hf_eq : C c * X ^ (d - k) * ∏ i : Fin k, (X - C (r i)) = f := by
    dsimp only [f, g, m]; ring
  let q : ℝ[X] := C (m : ℝ) * g + X * (g.derivative + C α * g)
  have hderiv_eq : f.derivative + C α * f = X ^ (m - 1) * q := by
    dsimp only [f, q]
    rw [derivative_mul, derivative_X_pow]
    have hpow : (X : ℝ[X]) ^ m = X ^ (m - 1) * X := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    rw [hpow, C_eq_natCast]
    ring
  have hg_monic : (∏ i : Fin k, (X - C (r i))).Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hg_deg : g.natDegree = k := by
    have hprod_deg : (∏ i : Fin k, (X - C (r i))).natDegree = k := by
      rw [natDegree_prod _ _ fun i _ => X_sub_C_ne_zero _]; simp
    rw [natDegree_C_mul hc, hprod_deg]
  have hg_lc : g.coeff k = c := by
    dsimp only [g]
    have hprod_deg : (∏ i : Fin k, (X - C (r i))).natDegree = k := by
      rw [natDegree_prod _ _ fun i _ => X_sub_C_ne_zero _]; simp
    have hk1 : (∏ i : Fin k, (X - C (r i))).coeff k = 1 := by
      have := hg_monic.coeff_natDegree; rwa [hprod_deg] at this
    rw [coeff_C_mul, hk1, mul_one]
  have hq_deg_le : q.natDegree ≤ k + 1 := by
    dsimp only [q]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (natDegree_C_mul_le _ _) (by omega)
    · refine le_trans natDegree_mul_le ?_
      have hdg : (g.derivative + C α * g).natDegree ≤ k :=
        le_trans (natDegree_add_le _ _) (max_le (le_trans (natDegree_derivative_le g) (by omega))
          (le_trans (natDegree_C_mul_le _ _) (by omega)))
      have : (X : ℝ[X]).natDegree = 1 := natDegree_X; omega
  have hq_coeff : q.coeff (k + 1) = α * c := by
    dsimp only [q]
    rw [coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < k + 1),
      mul_zero, zero_add, coeff_X_mul, coeff_add, coeff_C_mul]
    have hgd0 : g.derivative.coeff k = 0 := by
      by_cases hk : k = 0
      · subst hk
        rw [derivative_of_natDegree_zero hg_deg, coeff_zero]
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_derivative_le g) (by omega))
    rw [hgd0, zero_add, hg_lc]
  have hq_deg : q.natDegree = k + 1 :=
    le_antisymm hq_deg_le (le_natDegree_of_ne_zero (by rw [hq_coeff]; exact mul_ne_zero hα.ne' hc))
  let φ : ℝ → ℝ := fun x => Real.exp (α * x) * f.eval x
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (Real.exp (α * x) * x ^ (m - 1) * q.eval x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (α * t)) (Real.exp (α * x) * α) x := by
      simpa using (hasDerivAt_id x |>.const_mul α).exp
    have h2 : HasDerivAt (fun t : ℝ => f.eval t) (f.derivative.eval x) x := f.hasDerivAt x
    refine (h1.mul h2).congr_deriv ?_
    have := congrArg (fun p : ℝ[X] => p.eval x) hderiv_eq
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at this
    have hfac : Real.exp (α * x) * x ^ (m - 1) * q.eval x =
        Real.exp (α * x) * (x ^ (m - 1) * q.eval x) := by ring
    rw [hfac, ← this]; ring
  have hφ_diff : Differentiable ℝ φ := fun x => (hφ_deriv x).differentiableAt
  have hφ_zero_of_eval : ∀ x : ℝ, f.eval x = 0 → φ x = 0 := fun x hx => by
    dsimp only [φ]; rw [hx, mul_zero]
  have hf_eval_r : ∀ i : Fin k, f.eval (r i) = 0 := fun i => by
    dsimp only [f, g]
    simp only [eval_mul, eval_pow, eval_X, eval_C, eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]; ring
  have hf_eval_0 : f.eval 0 = 0 := by
    dsimp only [f]
    simp [eval_mul, eval_pow, eval_X, zero_pow (by omega : m ≠ 0)]
  have hq_zero_of_deriv : ∀ x : ℝ, x < 0 → deriv φ x = 0 → q.eval x = 0 := by
    intro x hx hd
    rw [(hφ_deriv x).deriv] at hd
    have hne : Real.exp (α * x) * x ^ (m - 1) ≠ 0 :=
      mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero _ (ne_of_lt hx))
    exact (mul_eq_zero.mp hd).resolve_left hne
  -- Leftmost root s0 < bound
  let bound : ℝ := if h : 0 < k then r ⟨0, h⟩ else 0
  have hbound_le : bound ≤ 0 := by
    by_cases h : 0 < k
    · simp only [bound, dif_pos h]; exact le_of_lt (hr_neg ⟨0, h⟩)
    · simp [bound, h]
  have hφ_bound : φ bound = 0 := by
    by_cases h : 0 < k
    · simp only [bound, dif_pos h]; exact hφ_zero_of_eval _ (hf_eval_r _)
    · simp only [bound, dif_neg h]; exact hφ_zero_of_eval 0 hf_eval_0
  have hleft_root : ∃ s0 : ℝ, s0 < bound ∧ q.eval s0 = 0 := by
    let x0 : ℝ := bound - 1
    have hx0_lt : x0 < bound := by linarith
    have hx0_neg : x0 < 0 := lt_of_lt_of_le hx0_lt hbound_le
    have hφx0_ne : φ x0 ≠ 0 := by
      dsimp only [φ, f, g]
      simp only [eval_mul, eval_pow, eval_X, eval_C, eval_prod]
      refine mul_ne_zero (Real.exp_pos _).ne' (mul_ne_zero (pow_ne_zero _ hx0_neg.ne)
        (mul_ne_zero hc ?_))
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      simp only [eval_sub, eval_X, eval_C]
      have hkpos : 0 < k := Nat.pos_of_ne_zero (by intro hz; subst hz; exact Fin.elim0 i)
      have hle : r ⟨0, hkpos⟩ ≤ r i := hr_mono.monotone (by simp [Fin.le_def])
      have hb : bound = r ⟨0, hkpos⟩ := by simp [bound, hkpos]
      linarith
    have htend := tendsto_exp_mul_poly_atBot α hα f
    have hε_pos : 0 < |φ x0| := abs_pos.mpr hφx0_ne
    rcases Filter.eventually_atBot.mp (htend.eventually (Metric.ball_mem_nhds 0 hε_pos)) with ⟨M, hM⟩
    let L : ℝ := min M (x0 - 1)
    have hL_lt : L < x0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hφL_lt : |φ L| < |φ x0| := by
      have := hM L (min_le_left _ _)
      simpa [Metric.mem_ball, Real.dist_eq, φ, abs_mul, abs_of_pos (Real.exp_pos _)] using this
    by_cases hpos : 0 < φ x0
    · have hmax := isCompact_Icc.exists_isMaxOn (s := Set.Icc L bound) ⟨x0, ⟨hL_lt.le, hx0_lt.le⟩⟩
        hφ_diff.continuous.continuousOn
      rcases hmax with ⟨s0, hs0_mem, hs0_max⟩
      have hge : φ x0 ≤ φ s0 := hs0_max ⟨hL_lt.le, hx0_lt.le⟩
      have hs0_gt_L : L < s0 := by
        rcases eq_or_lt_of_le hs0_mem.1 with heq | hlt
        · exfalso; rw [← heq] at hge
          have h1 : φ L ≤ |φ L| := le_abs_self _
          rw [abs_of_pos hpos] at hφL_lt; linarith
        · exact hlt
      have hs0_lt_b : s0 < bound := by
        rcases eq_or_lt_of_le hs0_mem.2 with heq | hlt
        · exfalso; rw [heq, hφ_bound] at hge; linarith
        · exact hlt
      have hloc : IsLocalMax φ s0 := hs0_max.isLocalMax (Icc_mem_nhds hs0_gt_L hs0_lt_b)
      exact ⟨s0, hs0_lt_b, hq_zero_of_deriv s0 (lt_of_lt_of_le hs0_lt_b hbound_le) hloc.deriv_eq_zero⟩
    · have hneg : φ x0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hφx0_ne
      have hmin := isCompact_Icc.exists_isMinOn (s := Set.Icc L bound) ⟨x0, ⟨hL_lt.le, hx0_lt.le⟩⟩
        hφ_diff.continuous.continuousOn
      rcases hmin with ⟨s0, hs0_mem, hs0_min⟩
      have hle : φ s0 ≤ φ x0 := hs0_min ⟨hL_lt.le, hx0_lt.le⟩
      have hs0_gt_L : L < s0 := by
        rcases eq_or_lt_of_le hs0_mem.1 with heq | hlt
        · exfalso; rw [← heq] at hle
          have h1 : -|φ L| ≤ φ L := neg_abs_le _
          rw [abs_of_neg hneg] at hφL_lt; linarith
        · exact hlt
      have hs0_lt_b : s0 < bound := by
        rcases eq_or_lt_of_le hs0_mem.2 with heq | hlt
        · exfalso; rw [heq, hφ_bound] at hle; linarith
        · exact hlt
      have hloc : IsLocalMin φ s0 := hs0_min.isLocalMin (Icc_mem_nhds hs0_gt_L hs0_lt_b)
      exact ⟨s0, hs0_lt_b, hq_zero_of_deriv s0 (lt_of_lt_of_le hs0_lt_b hbound_le) hloc.deriv_eq_zero⟩
  -- Rolle roots in each (r i, r (i+1)) and (r (k-1), 0)
  have hmid_root : ∀ i : Fin k,
      ∃ si : ℝ, r i < si ∧
        si < (if h : i.val + 1 < k then r ⟨i.val + 1, h⟩ else 0) ∧
        q.eval si = 0 := by
    intro i
    let hi := if h : i.val + 1 < k then r ⟨i.val + 1, h⟩ else 0
    have hlt : r i < hi := by
      by_cases h : i.val + 1 < k
      · simp only [hi, dif_pos h]; exact hr_mono (by simp [Fin.lt_def])
      · simp only [hi, dif_neg h]; exact hr_neg i
    have hhi_le : hi ≤ 0 := by
      by_cases h : i.val + 1 < k
      · simp only [hi, dif_pos h]; exact le_of_lt (hr_neg _)
      · simp [hi, h]
    have hφ_hi : φ hi = 0 := by
      by_cases h : i.val + 1 < k
      · simp only [hi, dif_pos h]; exact hφ_zero_of_eval _ (hf_eval_r _)
      · simp only [hi, dif_neg h]; exact hφ_zero_of_eval 0 hf_eval_0
    rcases exists_deriv_eq_zero hlt hφ_diff.continuous.continuousOn
      ((hφ_zero_of_eval _ (hf_eval_r i)).trans hφ_hi.symm) with ⟨si, ⟨h1, h2⟩, hd⟩
    exact ⟨si, h1, h2, hq_zero_of_deriv si (lt_of_lt_of_le h2 hhi_le) hd⟩
  rcases hleft_root with ⟨s0, hs0_lt, hs0_root⟩
  choose smid hsmid_gt hsmid_lt hsmid_root using hmid_root
  let s : Fin (k + 1) → ℝ := fun i =>
    if h : i.val = 0 then s0 else smid ⟨i.val - 1, by omega⟩
  have hs_mono : StrictMono s := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    by_cases hi : i.val = 0
    · have hkpos : 0 < k := by omega
      have hs_i : s i.castSucc = s0 := by simp only [s, Fin.val_castSucc, dif_pos hi]
      have hs_succ : s i.succ = smid ⟨0, hkpos⟩ := by
        simp only [s, Fin.val_succ, dif_neg (by omega : i.val + 1 ≠ 0)]
        congr 1; apply Fin.ext; dsimp; omega
      rw [hs_i, hs_succ]
      have hb : bound = r ⟨0, hkpos⟩ := by simp [bound, hkpos]
      exact lt_trans (hb ▸ hs0_lt) (hsmid_gt ⟨0, hkpos⟩)
    · have hprev : i.val - 1 + 1 < k := by omega
      have hs_i : s i.castSucc = smid ⟨i.val - 1, by omega⟩ := by
        simp only [s, Fin.val_castSucc, dif_neg hi]
      have hs_succ : s i.succ = smid ⟨i.val, by omega⟩ := by
        simp only [s, Fin.val_succ, dif_neg (by omega : i.val + 1 ≠ 0)]
        congr 1
      rw [hs_i, hs_succ]
      have h1 := hsmid_lt ⟨i.val - 1, by omega⟩
      simp only [dif_pos hprev] at h1
      have hidx : (⟨i.val - 1 + 1, hprev⟩ : Fin k) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      exact lt_trans h1 (hsmid_gt ⟨i.val, by omega⟩)
  have hs_neg : ∀ i : Fin (k + 1), s i < 0 := by
    intro i
    by_cases hi : i.val = 0
    · simp only [s, dif_pos hi]; exact lt_of_lt_of_le hs0_lt hbound_le
    · simp only [s, dif_neg hi]
      have hlt := hsmid_lt ⟨i.val - 1, by omega⟩
      by_cases hn : i.val - 1 + 1 < k
      · simp only [dif_pos hn] at hlt; exact lt_trans hlt (hr_neg _)
      · simp only [dif_neg hn] at hlt; exact hlt
  have hs_roots : ∀ i : Fin (k + 1), q.eval (s i) = 0 := by
    intro i
    by_cases hi : i.val = 0
    · simp only [s, dif_pos hi]; exact hs0_root
    · simp only [s, dif_neg hi]; exact hsmid_root _
  have hq_fac := poly_eq_mul_prod_of_roots (mul_ne_zero hα.ne' hc) hq_deg hq_coeff hs_mono hs_roots
  refine ⟨s, hs_mono, hs_neg, ?_⟩
  rw [hf_eq, hderiv_eq, hq_fac, hm1]
  ring

private lemma applyOp_linear_factors (d : ℕ) (a : Fin d → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ r : Fin d → ℝ, StrictMono r ∧ (∀ i, r i < 0) ∧
      applyOp (∏ i : Fin d, (X + C (a i))) (X ^ d) =
        C (∏ i : Fin d, a i) * ∏ i : Fin d, (X - C (r i)) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ d) (b : Fin k → ℝ) (_hb : ∀ i, 0 < b i),
      ∃ r : Fin k → ℝ, StrictMono r ∧ (∀ i, r i < 0) ∧
        applyOp (∏ i : Fin k, (X + C (b i))) (X ^ d) =
          C (∏ i : Fin k, b i) * X ^ (d - k) * ∏ i : Fin k, (X - C (r i)) := by
    intro k hk b hb
    induction k with
    | zero =>
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
      simp [applyOp_one]
    | succ k ih =>
      rcases ih (by omega) (fun i => b i.castSucc) (fun i => hb _) with ⟨r, hr_mono, hr_neg, hrec⟩
      have hprod_pos : 0 < ∏ i : Fin k, b i.castSucc := Finset.prod_pos fun i _ => hb _
      have hlast_pos : 0 < b (Fin.last k) := hb _
      rw [Fin.prod_univ_castSucc, mul_comm, applyOp_mul, hrec, applyOp_X_add_C]
      rcases step_neg_roots (d := d) (k := k) (by omega) hprod_pos.ne' hlast_pos hr_mono hr_neg with
        ⟨s, hs_mono, hs_neg, hs_eq⟩
      refine ⟨s, hs_mono, hs_neg, ?_⟩
      rw [hs_eq]
      congr 2
      rw [Fin.prod_univ_castSucc, mul_comm]
  rcases hgen d (le_refl d) a ha with ⟨r, hr_mono, hr_neg, heq⟩
  exact ⟨r, hr_mono, hr_neg, by simpa using heq⟩

private lemma double_applyOp_eq_P (d₁ d₂ : ℕ) (y₁ y₂ : ℝ) :
    let d := d₁ + d₂
    let B : ℝ[X] := (X + C y₁) ^ d₁ * (X + C y₂) ^ d₂
    let F : ℝ[X] := applyOp B (X ^ d)
    applyOp F (X ^ d) = C ((d.factorial : ℕ) : ℝ) * P d₁ d₂ y₁ y₂ := by
  intro d B F
  have hB_deg : B.natDegree = d := by
    dsimp only [B, d]
    rw [((monic_X_add_C y₁).pow d₁).natDegree_mul ((monic_X_add_C y₂).pow d₂),
      (monic_X_add_C y₁).natDegree_pow, (monic_X_add_C y₂).natDegree_pow,
      natDegree_X_add_C, natDegree_X_add_C]
    simp
  have hF_expr : F = ∑ k ∈ Finset.range (d + 1),
      C (B.coeff k * ((d.descFactorial k : ℕ) : ℝ)) * X ^ (d - k) := by
    dsimp only [F]
    rw [applyOp, hB_deg]
    apply Finset.sum_congr rfl
    intro k _
    rw [derivative_iter_X_pow, ← mul_assoc, ← map_mul]
  have hF_deg : F.natDegree ≤ d := by
    rw [hF_expr]
    apply natDegree_sum_le_of_forall_le
    intro k _
    exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow]; omega)
  have hF_coeff : ∀ j : ℕ, j ≤ d →
      F.coeff j = B.coeff (d - j) * ((d.descFactorial (d - j) : ℕ) : ℝ) := by
    intro j hj
    rw [hF_expr, finsetSum_coeff]
    rw [Finset.sum_eq_single (d - j)]
    · rw [coeff_C_mul, coeff_X_pow, if_pos (by omega : j = d - (d - j)), mul_one]
    · intro k hk hne
      have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [coeff_C_mul, coeff_X_pow, if_neg (by omega : j ≠ d - k), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [applyOp_sum_of_le F (X ^ d) (by omega : F.natDegree < d + 1)]
  ext m
  rw [finsetSum_coeff, coeff_C_mul, (part1_deg_monic ℝ d₁ d₂ y₁ y₂).2.2 m]
  by_cases hm : m ≤ d
  · rw [Finset.sum_eq_single (d - m)]
    · rw [derivative_iter_X_pow, coeff_C_mul, coeff_C_mul, coeff_X_pow,
        if_pos (by omega : m = d - (d - m)), mul_one, hF_coeff (d - m) (by omega)]
      rw [show d - (d - m) = m by omega]
      have hdesc : d.descFactorial m * d.descFactorial (d - m) = d.factorial * d.choose m := by
        have h3 := Nat.choose_mul_factorial_mul_factorial hm
        have hmul1 : d.descFactorial m * (d - m).factorial = d.factorial := by
          rw [mul_comm]; exact Nat.factorial_mul_descFactorial hm
        have hmul2 : d.descFactorial (d - m) * m.factorial = d.factorial := by
          have := Nat.factorial_mul_descFactorial (Nat.sub_le d m)
          rw [show d - (d - m) = m by omega] at this
          rw [mul_comm]; exact this
        have hpos : 0 < m.factorial * (d - m).factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        apply Nat.eq_of_mul_eq_mul_right hpos
        calc d.descFactorial m * d.descFactorial (d - m) * (m.factorial * (d - m).factorial)
            = (d.descFactorial m * (d - m).factorial) * (d.descFactorial (d - m) * m.factorial) := by ring
          _ = d.factorial * d.factorial := by rw [hmul1, hmul2]
          _ = d.factorial * (d.choose m * m.factorial * (d - m).factorial) := by rw [h3]
          _ = d.factorial * d.choose m * (m.factorial * (d - m).factorial) := by ring
      have hdesc_r : ((d.descFactorial m : ℕ) : ℝ) * ((d.descFactorial (d - m) : ℕ) : ℝ) =
          ((d.factorial : ℕ) : ℝ) * ((d.choose m : ℕ) : ℝ) := by exact_mod_cast hdesc
      calc B.coeff m * ((d.descFactorial m : ℕ) : ℝ) * ((d.descFactorial (d - m) : ℕ) : ℝ)
          = B.coeff m * (((d.descFactorial m : ℕ) : ℝ) * ((d.descFactorial (d - m) : ℕ) : ℝ)) := by ring
        _ = B.coeff m * (((d.factorial : ℕ) : ℝ) * ((d.choose m : ℕ) : ℝ)) := by rw [hdesc_r]
        _ = ((d.factorial : ℕ) : ℝ) * (((d.choose m : ℕ) : ℝ) * B.coeff m) := by ring
    · intro j hj hne
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [derivative_iter_X_pow, coeff_C_mul, coeff_C_mul, coeff_X_pow,
        if_neg (by omega : m ≠ d - j)]
      ring
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Nat.choose_eq_zero_of_lt (by omega : d < m), Nat.cast_zero, zero_mul, mul_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [derivative_iter_X_pow, coeff_C_mul, coeff_C_mul, coeff_X_pow,
      if_neg (by omega : m ≠ d - j)]
    ring

/-! ### Section 3: Vieta formulas for monic linear products -/

private lemma prod_X_sub_C_coeff_sub_one {d : ℕ} (r : Fin d → ℝ) :
    (∏ i : Fin d, (X - C (r i))).coeff (d - 1) = if d = 0 then 1 else -(∑ i : Fin d, r i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_castSucc, Nat.add_sub_cancel, Fin.sum_univ_castSucc]
    cases d with
    | zero => simp
    | succ d =>
      have hmonic : (∏ i : Fin (d + 1), (X - C (r i.castSucc))).Monic :=
        monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
      have hdeg : (∏ i : Fin (d + 1), (X - C (r i.castSucc))).natDegree = d + 1 := by
        rw [natDegree_prod _ _ fun i _ => X_sub_C_ne_zero _]; simp
      have htop : (∏ i : Fin (d + 1), (X - C (r i.castSucc))).coeff (d + 1) = 1 := by
        have := hmonic.coeff_natDegree; rwa [hdeg] at this
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ih ⊢
      rw [Nat.add_sub_cancel] at ih
      rw [mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C, htop, one_mul, ih (fun i => r i.castSucc)]
      ring

/-! ### Section 4: Proof of all 7 parts -/

private lemma part2_real_roots :
    ∀ (d₁ d₂ : ℕ) (y₁ y₂ : ℝ), 0 < y₁ → 0 < y₂ →
      ∃ r : Fin (d₁ + d₂) → ℝ,
        StrictMono r ∧ (∀ i, r i < 0) ∧
        P d₁ d₂ y₁ y₂ = ∏ i : Fin (d₁ + d₂), (X - C (r i)) ∧
        ∑ i, r i = -(((d₁ + d₂ : ℕ) : ℝ) * (d₁ * y₁ + d₂ * y₂)) ∧
        ∏ i, (-r i) = y₁ ^ d₁ * y₂ ^ d₂ ∧
        ∀ i, -(((d₁ + d₂ : ℕ) : ℝ) * (d₁ * y₁ + d₂ * y₂)) ≤ r i := by
  intro d₁ d₂ y₁ y₂ hy₁ hy₂
  let d := d₁ + d₂
  let y : Fin d → ℝ := fun i => if i.val < d₁ then y₁ else y₂
  have hy_pos : ∀ i : Fin d, 0 < y i := fun i => by
    dsimp only [y]; split_ifs <;> assumption
  let B : ℝ[X] := (X + C y₁) ^ d₁ * (X + C y₂) ^ d₂
  have hB_prod : B = ∏ i : Fin d, (X + C (y i)) := by
    dsimp only [B, y]
    have h1 : (Finset.univ.filter (fun i : Fin d => i.val < d₁)).card = d₁ := by
      let emb : Fin d₁ ↪ Fin d := ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have heq : Finset.univ.filter (fun i : Fin d => i.val < d₁) = Finset.univ.map emb := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
        · rintro ⟨j, rfl⟩; exact j.isLt
      rw [heq, Finset.card_map, Finset.card_fin]
    have h2 : (Finset.univ.filter (fun i : Fin d => ¬ i.val < d₁)).card = d₂ := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
        (p := fun i : Fin d => i.val < d₁)
      rw [h1, Finset.card_fin] at this; omega
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d => i.val < d₁)]
    congr 1
    · trans ∏ _i ∈ Finset.univ.filter (fun i : Fin d => i.val < d₁), (X + C y₁)
      · rw [Finset.prod_const, h1]
      · apply Finset.prod_congr rfl; intro i hi; simp [(Finset.mem_filter.mp hi).2]
    · trans ∏ _i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.val < d₁), (X + C y₂)
      · rw [Finset.prod_const, h2]
      · apply Finset.prod_congr rfl; intro i hi; simp [(Finset.mem_filter.mp hi).2]
  have hy_prod : ∏ i : Fin d, y i = y₁ ^ d₁ * y₂ ^ d₂ := by
    have h0 := congrArg (eval 0) hB_prod
    simpa [B, eval_prod] using h0.symm
  let F : ℝ[X] := applyOp B (X ^ d)
  rcases applyOp_linear_factors d y hy_pos with ⟨α, hα_mono, hα_neg, hF_eq⟩
  have hF_fac : F = C (∏ i : Fin d, y i) * ∏ i : Fin d, (X + C (-α i)) := by
    dsimp only [F]; rw [hB_prod, hF_eq]
    congr 1; apply Finset.prod_congr rfl; intro i _; simp [sub_eq_add_neg]
  have hneg_pos : ∀ i : Fin d, 0 < -α i := fun i => by linarith [hα_neg i]
  rcases applyOp_linear_factors d (fun i => -α i) hneg_pos with ⟨r, hr_mono, hr_neg, hG_eq⟩
  have hdouble := double_applyOp_eq_P d₁ d₂ y₁ y₂
  have hBdeg : B.natDegree = d := by
    dsimp only [B, d]
    rw [((monic_X_add_C y₁).pow d₁).natDegree_mul ((monic_X_add_C y₂).pow d₂),
      (monic_X_add_C y₁).natDegree_pow, (monic_X_add_C y₂).natDegree_pow,
      natDegree_X_add_C, natDegree_X_add_C]; simp
  have hF_eval0 : F.eval 0 = ((d.factorial : ℕ) : ℝ) := by
    dsimp only [F]
    rw [applyOp_sum_of_le B (X ^ d) (N := d + 1) (by rw [hBdeg]; omega)]
    rw [eval_finsetSum, Finset.sum_eq_single d]
    · rw [derivative_iter_X_pow, eval_mul, eval_C, eval_mul, eval_C, eval_pow, eval_X,
        Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
      have hB_monic : B.Monic := ((monic_X_add_C y₁).pow d₁).mul ((monic_X_add_C y₂).pow d₂)
      have hBd : B.coeff d = 1 := by rw [← hBdeg]; exact hB_monic.leadingCoeff
      rw [hBd, one_mul]
    · intro k hk hne
      have hk_lt : k < d := by have := Finset.mem_range.mp hk; omega
      rw [derivative_iter_X_pow, eval_mul, eval_C, eval_mul, eval_C, eval_pow, eval_X,
        zero_pow (by omega : d - k ≠ 0), mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hprod_const : (∏ i : Fin d, y i) * (∏ i : Fin d, (-α i)) = ((d.factorial : ℕ) : ℝ) := by
    have := congrArg (eval 0) hF_fac
    rw [hF_eval0, eval_mul, eval_C, eval_prod] at this
    simpa using this.symm
  have hP_fac : P d₁ d₂ y₁ y₂ = ∏ i : Fin d, (X - C (r i)) := by
    have hfac_ne : ((d.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero d)
    have h1 : C ((d.factorial : ℕ) : ℝ) * P d₁ d₂ y₁ y₂ =
        C ((d.factorial : ℕ) : ℝ) * ∏ i : Fin d, (X - C (r i)) := by
      rw [← hdouble]
      change applyOp F (X ^ d) = _
      rw [hF_fac, applyOp_C_mul, hG_eq, ← mul_assoc, ← map_mul, hprod_const]
    exact mul_left_cancel₀ (C_ne_zero.mpr hfac_ne) h1
  have hvieta_prod : ∏ i : Fin d, (-r i) = y₁ ^ d₁ * y₂ ^ d₂ := by
    have h0 := congrArg (eval 0) hP_fac
    rw [eval_prod] at h0
    have hlhs : (P d₁ d₂ y₁ y₂).eval 0 = y₁ ^ d₁ * y₂ ^ d₂ := by
      rw [← coeff_zero_eq_eval_zero, (part1_deg_monic ℝ d₁ d₂ y₁ y₂).2.2 0,
        Nat.choose_zero_right, Nat.cast_one, one_mul, coeff_zero_eq_eval_zero]
      simp
    rw [hlhs] at h0
    simpa using h0.symm
  have hvieta_sum : ∑ i : Fin d, r i = -(((d : ℕ) : ℝ) * (d₁ * y₁ + d₂ * y₂)) := by
    by_cases hd0 : d = 0
    · have h1 : d₁ = 0 := by omega
      have h2 : d₂ = 0 := by omega
      have heq0 : d = 0 := hd0
      calc ∑ i : Fin d, r i = 0 := Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
        _ = -(((d : ℕ) : ℝ) * (d₁ * y₁ + d₂ * y₂)) := by simp [heq0]
    · have hcoeff := congrArg (fun p : ℝ[X] => p.coeff (d - 1)) hP_fac
      rw [prod_X_sub_C_coeff_sub_one, if_neg hd0] at hcoeff
      have hlhs : (P d₁ d₂ y₁ y₂).coeff (d - 1) = ((d : ℕ) : ℝ) * (d₁ * y₁ + d₂ * y₂) := by
        rw [(part1_deg_monic ℝ d₁ d₂ y₁ y₂).2.2 (d - 1)]
        have hch : d.choose (d - 1) = d := by
          rw [← Nat.choose_symm (Nat.sub_le d 1), show d - (d - 1) = 1 by omega, Nat.choose_one_right]
        rw [hch]
        congr 1
        rw [show (X + C y₁ : ℝ[X]) ^ d₁ * (X + C y₂) ^ d₂ = B from rfl, hB_prod]
        have hprod_eq : ∏ i : Fin d, (X + C (y i)) = ∏ i : Fin d, (X - C (-y i)) := by
          apply Finset.prod_congr rfl; intro i _; simp [sub_eq_add_neg]
        rw [hprod_eq, prod_X_sub_C_coeff_sub_one, if_neg hd0]
        simp only [Finset.sum_neg_distrib, neg_neg]
        have h1 : (Finset.univ.filter (fun i : Fin d => i.val < d₁)).card = d₁ := by
          let emb : Fin d₁ ↪ Fin d := ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
          have heq : Finset.univ.filter (fun i : Fin d => i.val < d₁) = Finset.univ.map emb := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
            constructor
            · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
            · rintro ⟨j, rfl⟩; exact j.isLt
          rw [heq, Finset.card_map, Finset.card_fin]
        have h2 : (Finset.univ.filter (fun i : Fin d => ¬ i.val < d₁)).card = d₂ := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
            (p := fun i : Fin d => i.val < d₁)
          rw [h1, Finset.card_fin] at this; omega
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => i.val < d₁)]
        have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < d₁), y i = d₁ * y₁ := by
          trans ∑ _i ∈ Finset.univ.filter (fun i : Fin d => i.val < d₁), y₁
          · apply Finset.sum_congr rfl; intro i hi; simp [y, (Finset.mem_filter.mp hi).2]
          · simp [h1]
        have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.val < d₁), y i = d₂ * y₂ := by
          trans ∑ _i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.val < d₁), y₂
          · apply Finset.sum_congr rfl; intro i hi; simp [y, (Finset.mem_filter.mp hi).2]
          · rw [Finset.sum_const, nsmul_eq_mul, h2]
        rw [hs1, hs2]
      rw [hlhs] at hcoeff
      linarith
  have hbound : ∀ i : Fin d, -(((d : ℕ) : ℝ) * (d₁ * y₁ + d₂ * y₂)) ≤ r i := by
    intro i
    have hle : -r i ≤ ∑ j : Fin d, (-r j) :=
      Finset.single_le_sum (f := fun j => -r j) (fun j _ => by linarith [hr_neg j]) (Finset.mem_univ i)
    rw [Finset.sum_neg_distrib, hvieta_sum, neg_neg] at hle
    linarith
  exact ⟨r, hr_mono, hr_neg, hP_fac, hvieta_sum, hvieta_prod, hbound⟩

private lemma part3_neg_params :
    ∀ (d₁ d₂ : ℕ) (y₁ y₂ : ℝ), y₁ < 0 → y₂ < 0 →
      ∃ r : Fin (d₁ + d₂) → ℝ,
        StrictMono r ∧ (∀ i, 0 < r i) ∧
        P d₁ d₂ y₁ y₂ = ∏ i : Fin (d₁ + d₂), (X - C (r i)) := by
  intro d₁ d₂ y₁ y₂ hy₁ hy₂
  rcases part2_real_roots d₁ d₂ (-y₁) (-y₂) (by linarith) (by linarith) with
    ⟨s, hs_mono, hs_neg, hs_fac, _, _, _⟩
  let r : Fin (d₁ + d₂) → ℝ := fun i => -s (Fin.rev i)
  have hr_mono : StrictMono r := fun i j hij => by
    dsimp only [r]
    linarith [hs_mono (Fin.rev_lt_rev.mpr hij)]
  have hr_pos : ∀ i, 0 < r i := fun i => by dsimp only [r]; linarith [hs_neg i.rev]
  have hrel : P d₁ d₂ y₁ y₂ = C ((-1 : ℝ) ^ (d₁ + d₂)) * (P d₁ d₂ (-y₁) (-y₂)).comp (-X) := by
    ext k
    rw [coeff_C_mul, (part1_deg_monic ℝ d₁ d₂ y₁ y₂).2.2 k]
    have hcomp_coeff : ∀ q : ℝ[X], (q.comp (-X)).coeff k = (-1 : ℝ) ^ k * q.coeff k := by
      intro q
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
      rw [sum_comp, finsetSum_coeff]
      by_cases hk : k ≤ q.natDegree
      · rw [Finset.sum_eq_single k]
        · rw [mul_comp, C_comp, pow_comp, X_comp, neg_eq_neg_one_mul, mul_pow,
            ← map_one C, ← map_neg, ← map_pow, ← mul_assoc, ← map_mul,
            coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, mul_comm]
        · intro j _ hjk
          rw [mul_comp, C_comp, pow_comp, X_comp, neg_eq_neg_one_mul, mul_pow,
            ← map_one C, ← map_neg, ← map_pow, ← mul_assoc, ← map_mul,
            coeff_C_mul, coeff_X_pow, if_neg hjk.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k), mul_zero]
        apply Finset.sum_eq_zero
        intro j hj
        have hlt : j < k := by have := Finset.mem_range.mp hj; omega
        rw [mul_comp, C_comp, pow_comp, X_comp, neg_eq_neg_one_mul, mul_pow,
          ← map_one C, ← map_neg, ← map_pow, ← mul_assoc, ← map_mul,
          coeff_C_mul, coeff_X_pow, if_neg (ne_of_gt hlt), mul_zero]
    rw [hcomp_coeff, (part1_deg_monic ℝ d₁ d₂ (-y₁) (-y₂)).2.2 k]
    by_cases hk : k ≤ d₁ + d₂
    · have hsign : (-1 : ℝ) ^ (d₁ + d₂) * (-1 : ℝ) ^ k * ((X + C (-y₁) : ℝ[X]) ^ d₁ * (X + C (-y₂)) ^ d₂).coeff k =
          ((X + C y₁ : ℝ[X]) ^ d₁ * (X + C y₂) ^ d₂).coeff k := by
        have hcompB : ((X + C y₁ : ℝ[X]) ^ d₁ * (X + C y₂) ^ d₂) =
            C ((-1 : ℝ) ^ (d₁ + d₂)) * (((X + C (-y₁) : ℝ[X]) ^ d₁ * (X + C (-y₂)) ^ d₂).comp (-X)) := by
          have hC : C ((-1 : ℝ) ^ (d₁ + d₂)) = (-1 : ℝ[X]) ^ (d₁ + d₂) := by
            rw [map_pow, map_neg, map_one]
          rw [hC]
          simp only [mul_comp, pow_comp, add_comp, X_comp, C_comp]
          rw [show (-X + C (-y₁) : ℝ[X]) = (-1 : ℝ[X]) * (X + C y₁) by rw [map_neg]; ring,
            show (-X + C (-y₂) : ℝ[X]) = (-1 : ℝ[X]) * (X + C y₂) by rw [map_neg]; ring,
            mul_pow, mul_pow]
          have hsq : (-1 : ℝ[X]) ^ (d₁ + d₂) * (-1 : ℝ[X]) ^ (d₁ + d₂) = 1 := by
            rw [← mul_pow]; norm_num
          have h1 : (-1 : ℝ[X]) ^ d₁ * (-1 : ℝ[X]) ^ d₂ = (-1 : ℝ[X]) ^ (d₁ + d₂) := (pow_add _ _ _).symm
          calc (X + C y₁ : ℝ[X]) ^ d₁ * (X + C y₂) ^ d₂
              = 1 * ((X + C y₁ : ℝ[X]) ^ d₁ * (X + C y₂) ^ d₂) := by ring
            _ = ((-1 : ℝ[X]) ^ (d₁ + d₂) * (-1 : ℝ[X]) ^ (d₁ + d₂)) * ((X + C y₁ : ℝ[X]) ^ d₁ * (X + C y₂) ^ d₂) := by rw [hsq]
            _ = (-1 : ℝ[X]) ^ (d₁ + d₂) * (((-1 : ℝ[X]) ^ d₁ * (-1 : ℝ[X]) ^ d₂) * ((X + C y₁ : ℝ[X]) ^ d₁ * (X + C y₂) ^ d₂)) := by rw [h1]; ring
            _ = _ := by ring
        conv_rhs => rw [hcompB, coeff_C_mul, hcomp_coeff]
        ring
      rw [← hsign]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : d₁ + d₂ < k)]; simp
  refine ⟨r, hr_mono, hr_pos, ?_⟩
  rw [hrel, hs_fac, prod_comp]
  have hprod : ∏ i : Fin (d₁ + d₂), ((X - C (s i)).comp (-X)) =
      C ((-1 : ℝ) ^ (d₁ + d₂)) * ∏ i : Fin (d₁ + d₂), (X - C (-s i)) := by
    calc ∏ i : Fin (d₁ + d₂), ((X - C (s i)).comp (-X))
        = ∏ i : Fin (d₁ + d₂), (C (-1 : ℝ) * (X - C (-s i))) := by
          apply Finset.prod_congr rfl
          intro i _; simp only [sub_comp, X_comp, C_comp, map_neg, map_one]; ring
      _ = (∏ _i : Fin (d₁ + d₂), C (-1 : ℝ)) * ∏ i : Fin (d₁ + d₂), (X - C (-s i)) :=
          Finset.prod_mul_distrib
      _ = C ((-1 : ℝ) ^ (d₁ + d₂)) * ∏ i : Fin (d₁ + d₂), (X - C (-s i)) := by
          congr 1
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_pow]
  rw [hprod, ← mul_assoc, ← map_mul, show (-1 : ℝ) ^ (d₁ + d₂) * (-1 : ℝ) ^ (d₁ + d₂) = 1 by
    rw [← mul_pow]; norm_num, map_one, one_mul]
  exact (Equiv.prod_comp Fin.revPerm (fun i => X - C (-s i))).symm

private lemma part4_reversal :
    ∀ (K : Type) [Field K] (d₁ d₂ : ℕ) (x y₁ y₂ : K), x ≠ 0 → y₁ ≠ 0 → y₂ ≠ 0 →
      x ^ (d₁ + d₂) * (P d₁ d₂ y₁⁻¹ y₂⁻¹).eval x⁻¹ =
        (y₁ ^ d₁ * y₂ ^ d₂)⁻¹ * (P d₁ d₂ y₁ y₂).eval x := by
  intro K _ d₁ d₂ x y₁ y₂ hx hy₁ hy₂
  simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
  conv_lhs => rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i₁ hi₁
  have h1 : i₁ ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
  conv_lhs => rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i₂ hi₂
  have h2 : i₂ ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₂)
  simp only [Nat.add_sub_cancel]
  rw [show d₁ - (d₁ - i₁) = i₁ by omega, show d₂ - (d₂ - i₂) = i₂ by omega,
    show (d₁ - i₁) + (d₂ - i₂) = (d₁ + d₂) - (i₁ + i₂) by omega,
    Nat.choose_symm (by omega : i₁ + i₂ ≤ d₁ + d₂),
    Nat.choose_symm h1, Nat.choose_symm h2]
  have hx_eq : x ^ (d₁ + d₂) * x⁻¹ ^ (d₁ + d₂ - (i₁ + i₂)) = x ^ (i₁ + i₂) := by
    have : d₁ + d₂ = (i₁ + i₂) + (d₁ + d₂ - (i₁ + i₂)) := by omega
    nth_rw 1 [this, pow_add]
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
  have hy1_eq : y₁⁻¹ ^ i₁ = (y₁ ^ d₁)⁻¹ * y₁ ^ (d₁ - i₁) := by
    have : d₁ = i₁ + (d₁ - i₁) := by omega
    nth_rw 1 [this, pow_add, mul_inv]
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hy₁), mul_one, inv_pow]
  have hy2_eq : y₂⁻¹ ^ i₂ = (y₂ ^ d₂)⁻¹ * y₂ ^ (d₂ - i₂) := by
    have : d₂ = i₂ + (d₂ - i₂) := by omega
    nth_rw 1 [this, pow_add, mul_inv]
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hy₂), mul_one, inv_pow]
  calc x ^ (d₁ + d₂) *
        ((((d₁ + d₂).choose (i₁ + i₂) * d₁.choose i₁ * d₂.choose i₂ : ℕ) : K) *
          y₁⁻¹ ^ i₁ * y₂⁻¹ ^ i₂ * x⁻¹ ^ (d₁ + d₂ - (i₁ + i₂)))
      = (((d₁ + d₂).choose (i₁ + i₂) * d₁.choose i₁ * d₂.choose i₂ : ℕ) : K) *
          y₁⁻¹ ^ i₁ * y₂⁻¹ ^ i₂ * (x ^ (d₁ + d₂) * x⁻¹ ^ (d₁ + d₂ - (i₁ + i₂))) := by ring
    _ = (((d₁ + d₂).choose (i₁ + i₂) * d₁.choose i₁ * d₂.choose i₂ : ℕ) : K) *
          ((y₁ ^ d₁)⁻¹ * y₁ ^ (d₁ - i₁)) * ((y₂ ^ d₂)⁻¹ * y₂ ^ (d₂ - i₂)) * x ^ (i₁ + i₂) := by
        rw [hx_eq, hy1_eq, hy2_eq]
    _ = (y₁ ^ d₁ * y₂ ^ d₂)⁻¹ *
          ((((d₁ + d₂).choose (i₁ + i₂) * d₁.choose i₁ * d₂.choose i₂ : ℕ) : K) *
            y₁ ^ (d₁ - i₁) * y₂ ^ (d₂ - i₂) * x ^ (i₁ + i₂)) := by
        rw [mul_inv]; ring

private lemma alt_sum_choose_sq_eq_zero {d : ℕ} (hd : Odd d) :
    ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * ((d.choose k : ℤ) ^ 2) = 0 := by
  let S : ℤ := ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * ((d.choose k : ℤ) ^ 2)
  have href : S = -S := by
    dsimp only [S]
    conv_lhs => rw [← Finset.sum_range_reflect]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.add_sub_cancel]
    rw [Nat.choose_symm hle]
    have hpow : (-1 : ℤ) ^ (d - k) = -((-1 : ℤ) ^ k) := by
      have hsum : (-1 : ℤ) ^ d = (-1 : ℤ) ^ (d - k) * (-1 : ℤ) ^ k := by
        rw [← pow_add, show d - k + k = d by omega]
      rw [hd.neg_one_pow] at hsum
      have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by rw [← mul_pow]; norm_num
      calc (-1 : ℤ) ^ (d - k)
          = (-1 : ℤ) ^ (d - k) * ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) := by rw [hsq, mul_one]
        _ = ((-1 : ℤ) ^ (d - k) * (-1 : ℤ) ^ k) * (-1 : ℤ) ^ k := by ring
        _ = -((-1 : ℤ) ^ k) := by rw [← hsum]; ring
    rw [hpow]; ring
  omega

private lemma part6_odd_sum_dvd :
    ∀ (R : Type) [CommRing R] (d₁ d₂ : ℕ) (y : R), Odd (d₁ + d₂) →
      X + C y ∣ P d₁ d₂ y y := by
  intro R _ d₁ d₂ y hd
  rw [show X + C y = X - C (-y) by rw [map_neg]; ring, dvd_iff_isRoot, IsRoot]
  let d := d₁ + d₂
  have hB : ((X + C y : R[X]) ^ d₁ * (X + C y) ^ d₂) = (X + C y) ^ d := (pow_add _ _ _).symm
  have heval : (P d₁ d₂ y y).eval (-y) =
      ∑ k ∈ Finset.range (d + 1), (P d₁ d₂ y y).coeff k * (-y) ^ k := by
    rw [eval_eq_sum_range' (n := d + 1) (by
      have : ∀ k, d < k → (P d₁ d₂ y y).coeff k = 0 := fun k hk => by
        rw [coeff_P_eq, Nat.choose_eq_zero_of_lt hk]; simp
      exact lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr this) (by omega))]
  rw [heval]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      (P d₁ d₂ y y).coeff k * (-y) ^ k =
        y ^ d * (((-1 : ℤ) ^ k * ((d.choose k : ℤ) ^ 2) : ℤ) : R) := by
    intro k hk
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_P_eq, hB, Polynomial.coeff_X_add_C_pow, neg_eq_neg_one_mul, mul_pow]
    have hypow : y ^ (d - k) * y ^ k = y ^ d := by rw [← pow_add, show d - k + k = d by omega]
    push_cast
    calc (d.choose k : R) * (y ^ (d - k) * (d.choose k : R)) * ((-1 : R) ^ k * y ^ k)
        = (y ^ (d - k) * y ^ k) * ((-1 : R) ^ k * (d.choose k : R) ^ 2) := by ring
      _ = y ^ d * ((-1 : R) ^ k * (d.choose k : R) ^ 2) := by rw [hypow]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Int.cast_sum,
    alt_sum_choose_sq_eq_zero hd, Int.cast_zero, mul_zero]

private lemma part5_parent :
    ∀ (R : Type) [CommRing R] (y₁ y₂ : R) (d : ℕ), Odd d →
      (X + C y₂ ∣ P 0 d y₁ y₂) ∧ (X + C y₁ ∣ P d 0 y₁ y₂) := by
  intro R _ y₁ y₂ d hd
  have h1 : P 0 d y₁ y₂ = P 0 d y₂ y₂ := by simp [P]
  have h2 : P d 0 y₁ y₂ = P d 0 y₁ y₁ := by simp [P]
  rw [h1, h2]
  exact ⟨part6_odd_sum_dvd R 0 d y₂ (by simpa using hd),
         part6_odd_sum_dvd R d 0 y₁ (by simpa using hd)⟩

private lemma part7_irred_11 : ∀ y : ℚ, y ≠ 0 → Irreducible (P 1 1 y y) := by
  intro y hy
  have hP : P 1 1 y y = X ^ 2 + C (4 * y) * X + C (y ^ 2) := by
    ext k
    rw [(part1_deg_monic ℚ 1 1 y y).2.2 k]
    have hB : ((X + C y : ℚ[X]) ^ 1 * (X + C y) ^ 1) = (X + C y) ^ 2 := by ring
    rw [hB, Polynomial.coeff_X_add_C_pow]
    match k with
    | 0 => simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; norm_num
    | 1 => simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; norm_num; ring
    | 2 => simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; norm_num; right; rw [coeff_X_of_ne_one (by decide)]
    | k + 3 =>
      rw [Nat.choose_eq_zero_of_lt (by omega : 2 < k + 3)]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
      simp [coeff_X_of_ne_one (by omega : k + 3 ≠ 1)]
  have hdeg : (P 1 1 y y).natDegree = 2 := (part1_deg_monic ℚ 1 1 y y).1
  have hmon : (P 1 1 y y).Monic := (part1_deg_monic ℚ 1 1 y y).2.1
  have hnot_root : ∀ q : ℚ, (P 1 1 y y).eval q ≠ 0 := by
    intro q hq
    rw [hP] at hq
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C] at hq
    have hsq : (q / y + 2) ^ 2 = 3 := by
      have : (q + 2 * y) ^ 2 = 3 * y ^ 2 := by linarith
      field_simp; linarith
    have hirr := Nat.Prime.irrational_sqrt (by decide : Nat.Prime 3)
    apply hirr
    refine ⟨|q / y + 2|, ?_⟩
    have hcast : ((|q / y + 2| : ℚ) : ℝ) ^ 2 = 3 := by
      exact_mod_cast (by rw [sq_abs]; exact hsq : |q / y + 2| ^ 2 = 3)
    have hnn : (0 : ℝ) ≤ (|q / y + 2| : ℚ) := by exact_mod_cast abs_nonneg (q / y + 2)
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, ← hcast, Real.sqrt_sq hnn]
  refine ⟨?_, ?_⟩
  · intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => hmon.ne_zero (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hmon.ne_zero (by rw [hab, h, mul_zero])
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · left
      rw [eq_C_of_natDegree_eq_zero ha]
      exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro h0; exact ha0 (by rw [eq_C_of_natDegree_eq_zero ha, h0, map_zero]))))
    · by_cases hb : b.natDegree = 0
      · right
        rw [eq_C_of_natDegree_eq_zero hb]
        exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro h0; exact hb0 (by rw [eq_C_of_natDegree_eq_zero hb, h0, map_zero]))))
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        let r : ℚ := -a.coeff 0 / a.coeff 1
        have ha_eval : a.eval r = 0 := by
          have ha_lin : a = C (a.coeff 1) * X + C (a.coeff 0) := by
            ext k
            match k with
            | 0 => simp
            | 1 => simp
            | k + 2 =>
              rw [coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < k + 2)]
              simp
          have hc1 : a.coeff 1 ≠ 0 := by
            intro h0; exact ha0 (by rw [← leadingCoeff_eq_zero, leadingCoeff, ha1, h0])
          rw [ha_lin]; dsimp only [r]
          simp only [eval_add, eval_mul, eval_C, eval_X]; field_simp; ring
        exact hnot_root r (by rw [hab, eval_mul, ha_eval, zero_mul])

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_487465_c2.main :=
  ⟨part1_deg_monic, part2_real_roots, part3_neg_params, part4_reversal,
   part5_parent, part6_odd_sum_dvd, part7_irred_11⟩
