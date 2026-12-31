import OMAStatements.S_mo_135036_c2

open OMA.S_mo_135036_c2 Set

private theorem timeBound {g : ℝ → ℝ} {t C M : ℝ} (ht : 0 < t)
    (hc : ContinuousOn g (Icc 0 t)) (hm : 1 ≤ M) (hi : 1 + g 0 ≤ M)
    (hC : 0 ≤ C)
    (hd : ∀ s ∈ Ioc 0 t, 0 ≤ g s → ∃ d, HasDerivAt g d s ∧ d < C * (1 + g s)) :
    1 + g t ≤ M / Real.exp (-C * t) := by
  let w := fun s => Real.exp (-C * s) * (1 + g s)
  have hw : ContinuousOn w (Icc 0 t) :=
    (by fun_prop : Continuous (fun s => Real.exp (-C * s))).continuousOn.mul
      (continuousOn_const.add hc)
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le) hw
  rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
  apply le_trans (show w t ≤ w s from hmax (right_mem_Icc.mpr ht.le))
  by_contra! h
  have hs0 : 0 < s := hs.1.lt_of_ne (by
    rintro rfl
    simp [w] at h
    linarith)
  have hg : 0 ≤ g s := by
    have he : Real.exp (-C * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    unfold w at h
    nlinarith [Real.exp_pos (-C * s)]
  obtain ⟨d, hd', hlt⟩ := hd s ⟨hs0, hs.2⟩ hg
  have dw := ((hasDerivAt_id' s).const_mul (-C)).exp.mul (hd'.const_add 1)
  have hdir := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc (0 : ℝ) t).segment_subset hs (left_mem_Icc.mpr ht.le))
  have hn := hmax.localize.hasFDerivWithinAt_nonpos dw.hasFDerivAt.hasFDerivWithinAt hdir
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_one] at hn
  have hneg : Real.exp (-C * s) * -C * (1 + g s) + Real.exp (-C * s) * d < 0 := by
    nlinarith [mul_lt_mul_of_pos_left hlt (Real.exp_pos (-C * s))]
  exact (mul_pos_of_neg_of_neg (sub_neg.mpr hs0) hneg).not_ge hn

private theorem convexMono {n : ℕ} {g : Space n → ℝ} (hc : ConvexOn ℝ univ g)
    (hb : ∀ y, ∃ M : ℝ, ∀ z ≤ y, g z ≤ M) : Monotone g := by
  intro x y hxy
  by_contra! h
  obtain ⟨M, hM⟩ := hb x
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ∧ M - g x < r * (g x - g y) := by
    obtain ⟨r, hr⟩ := exists_gt (max 0 ((M - g x) / (g x - g y)))
    exact ⟨r, (le_max_left _ _).trans_lt hr,
      (div_lt_iff₀ (sub_pos.mpr h)).mp ((le_max_right _ _).trans_lt hr)⟩
  let z := x + r • (x - y)
  have hz : z ≤ x := by
    intro i
    simp only [z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    nlinarith [hxy i]
  have hp : 0 < 1 + r := by positivity
  have he : (1 / (1 + r)) • z + (r / (1 + r)) • y = x := by
    ext i
    simp only [z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  have hh := hc.2 (mem_univ z) (mem_univ y)
    (show 0 ≤ 1 / (1 + r) by positivity) (show 0 ≤ r / (1 + r) by positivity)
    (by field_simp)
  rw [he, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div, le_div_iff₀ hp] at hh
  nlinarith [hM z hz]

private theorem opBound {n : ℕ} {a : Fin n → Fin n → ℝ} {b : Fin n → ℝ}
    {c B : ℝ} (ha : ∀ i j, |a i j| ≤ B) (hb : ∀ i, |b i| ≤ B) (hc : |c| ≤ B)
    (g : Space n → ℝ) (x : Space n) (hx : 0 ≤ g x) :
    spatialOp a b c g x ≤ B * spatialSize g x + B * g x := by
  have aux (p q : ℝ) (h : |p| ≤ B) : p * q ≤ B * |q| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  unfold spatialOp spatialSize
  rw [Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_)
    (mul_le_mul_of_nonneg_right ((le_abs_self c).trans hc) hx)
  rw [mul_add, Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun j _ => aux _ _ (ha i j)) (aux _ _ (hb i))

theorem OMA.solution : type_of% @OMA.S_mo_135036_c2.main := by
  intro n _ T _ a b c u f _ hB _ hcont hpde _ hinit hf hconv hgrowth t ht
  obtain ⟨B, hB0, hB⟩ := hB
  apply convexMono (hconv t ht)
  intro y
  obtain ⟨K, hK, hsize⟩ := hgrowth y
  have hsub : Icc 0 t ⊆ Ico 0 T := fun _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  obtain ⟨L, hL⟩ := isCompact_Icc.bddBelow_image ((hcont y).2.mono hsub)
  let C := B * K + B + |L| + 1
  let M := max 1 (1 + u 0 y)
  refine ⟨M / Real.exp (-C * t) - 1, ?_⟩
  intro x hxy
  rw [le_sub_iff_add_le, add_comm]
  refine timeBound (g := fun s => u s x) ht.1 ((hcont x).1.mono hsub)
    (le_max_left _ _) ((add_le_add_right (hinit hxy) 1).trans (le_max_right _ _))
    (by unfold C; positivity) ?_
  intro s hs hx
  have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
  obtain ⟨ha, hb, hc⟩ := hB s hsT x
  refine ⟨_, (hpde s hsT).2 x, ?_⟩
  have hlo : L ≤ f s y := hL ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩
  have hf' := hlo.trans (hf s hsT hxy)
  have hsp := mul_le_mul_of_nonneg_left (hsize s hsT x hxy hx) hB0.le
  have hop := opBound ha hb hc (u s) x hx
  change 0 ≤ u s x at hx
  change _ < C * (1 + u s x)
  unfold C
  linarith only [hop, hsp, hf', neg_le_abs L, hB0, hx, mul_nonneg (abs_nonneg L) hx]
