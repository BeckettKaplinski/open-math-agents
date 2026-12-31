import OMAStatements.S_mo_161087_c2

open OMA.S_mo_161087_c2 Set

private theorem supporting {m : ℕ} {S : Set (Space m)} {φ : Space m → ℝ}
    {y : Space m} {g : Space m →L[ℝ] ℝ} (h : ConvexOn ℝ S φ) (hy : y ∈ S)
    (hg : HasFDerivWithinAt φ g S y) (x : Space m) (hx : x ∈ S) :
    0 ≤ φ x - φ y - g (x - y) := by
  let p := fun t : ℝ => t • (x - y) + y
  have hp : MapsTo p (Icc 0 1) S := by
    intro t ht
    have eq : p t = (1-t) • y + t • x := by unfold p; module
    rw [eq]
    exact h.1 hy hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hc : ConvexOn ℝ (Icc 0 1) (φ ∘ p) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro u hu v hv a b ha hb hab
    have eq : p (a • u + b • v) = a • p u + b • p v := by
      simp only [p, smul_eq_mul]
      nth_rw 2 [show y = (a+b) • y by rw [hab, one_smul]]
      module
    simp only [Function.comp_apply, eq]
    exact h.2 (hp hu) (hp hv) ha hb hab
  have hd : HasDerivWithinAt p (x-y) (Icc 0 1) 0 := by
    simpa [p] using (((hasDerivAt_id' (0 : ℝ)).smul_const (x-y)).add_const y).hasDerivWithinAt
      (s := Icc 0 1)
  have hd' := hg.comp_hasDerivWithinAt_of_eq 0 hd hp (by simp [p])
  have hs := hc.le_slope_of_hasDerivWithinAt (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hd'
  apply sub_nonneg.mpr
  simpa [slope_def_field, p] using hs

/- 网格向上取整及 Jensen 估计改编自 mo-161087 的证明。 -/
theorem OMA.solution : type_of% @OMA.S_mo_161087_c2.main := by
  classical
  intro m n S φ v y g hn0 hφ hv hy hg
  let D := fun x => φ x - φ y - g (x - y)
  have pos : ∀ x ∈ S, 0 ≤ D x := supporting hφ.convexOn hy hg
  have inside (a : Fin n → ℝ) (ha : a ∈ stdSimplex ℝ (Fin n)) : point v a ∈ S :=
    hφ.1.sum_mem (fun i _ => ha.1 i) ha.2 (fun i _ => hv i)
  have hD : StrictConvexOn ℝ S D := by
    refine ⟨hφ.1, ?_⟩
    intro x hx z hz hne a b ha hb hab
    have h := hφ.2 hx hz hne ha hb hab
    simp only [D, map_sub, map_add, map_smul, smul_eq_mul] at *
    nlinarith [congrArg (fun t : ℝ => t * (φ y - g y)) hab]
  have valid (N : ℕ) (c : Fin n → Fin (N+1)) (h : 0 < count c) :
      weights c ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => by unfold weights; positivity, ?_⟩
    simp only [weights, ← Finset.sum_div, count, Nat.cast_sum]
    exact div_self (by exact_mod_cast h.ne')
  have approx (a : Fin n → ℝ) (ha : a ∈ stdSimplex ℝ (Fin n)) (N : ℕ) (hN : 0 < N) :
      ∃ c : Fin n → Fin (N+1), 0 < count c ∧
        D (point v (weights c)) ≤ D (point v a) +
          (∑ i, D (v i)) / N := by
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    have ha1 (i : Fin n) : a i ≤ 1 :=
      ha.2 ▸ Finset.single_le_sum (fun j _ => ha.1 j) (Finset.mem_univ i)
    let c : Fin n → Fin (N+1) := fun i =>
      ⟨⌈(N:ℝ) * a i⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.mpr (by nlinarith [ha1 i]))⟩
    let e := fun i => ((c i : ℕ) : ℝ) - (N:ℝ) * a i
    have he (i : Fin n) : 0 ≤ e i := sub_nonneg.mpr (Nat.le_ceil _)
    have he1 (i : Fin n) : e i ≤ 1 :=
      sub_le_iff_le_add.mpr (by simpa [c, add_comm] using (Nat.ceil_lt_add_one (mul_nonneg hn.le (ha.1 i))).le)
    let s : ℝ := count c
    have hsum : ∑ i, e i = s - N := by
      simp [e, s, count, Finset.sum_sub_distrib, ← Finset.mul_sum, ha.2]
    have hNs : (N:ℝ) ≤ s := by linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => he i)]
    have hs : 0 < s := hn.trans_le hNs
    have hcp : 0 < count c := by
      change (0 : ℝ) < (count c : ℝ) at hs
      exact_mod_cast hs
    refine ⟨c, hcp, ?_⟩
    have hx : point v a ∈ S := hφ.1.sum_mem (fun i _ => ha.1 i) ha.2 (fun i _ => hv i)
    have sumw : (N:ℝ)/s + ∑ i, e i / s = 1 := by
      rw [← Finset.sum_div, ← add_div, hsum]
      field_simp
      ring
    have hj := hD.convexOn.map_add_sum_le (t := Finset.univ) (p := v) (q := point v a)
      (fun i _ => div_nonneg (he i) hs.le) sumw (fun i _ => hv i) (div_nonneg hn.le hs.le) hx
    have hpt : ((N:ℝ)/s) • point v a + ∑ i, (e i/s) • v i = point v (weights c) := by
      simp only [point, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← add_smul]
      congr 1
      unfold e weights
      change _ = _ / s
      ring
    rw [hpt] at hj
    simp only [smul_eq_mul] at hj
    have hsumD : (∑ i, e i * D (v i)) ≤ ∑ i, D (v i) :=
      Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (pos _ (hv i)) (he1 i)
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← add_div] at hj
    refine hj.trans (le_trans ?_ (add_le_add_right
      (div_le_div_of_nonneg_left (Finset.sum_nonneg (fun i _ => pos _ (hv i))) hn hNs)
      (D (point v a))))
    apply (div_le_iff₀ hs).2
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hNs (pos _ hx)]
  let i : Fin n := ⟨0, hn0⟩
  have simplex : (stdSimplex ℝ (Fin n)).Nonempty := by
    refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
    · by_cases h : j = i <;> simp [h]
    · simp
  dsimp only
  have run : ∀ N : ℕ, 0 < N → ∃ c, search v D N = some c ∧
      weights c ∈ stdSimplex ℝ (Fin n) ∧
      0 ≤ D (point v (weights c)) ∧
      ∀ a ∈ stdSimplex ℝ (Fin n),
        D (point v (weights c)) ≤ D (point v a) + (∑ i, D (v i)) / N := by
    intro N hN
    have mem (c : Fin n → Fin (N+1)) : c ∈ grid n N ↔ 0 < count c := by simp [grid]
    obtain ⟨a, ha⟩ := simplex
    obtain ⟨c, hc, _⟩ := approx a ha N hN
    cases hs : search v D N with
    | none =>
      have empty : grid n N = [] := List.argmin_eq_none.mp hs
      have hc' := (mem c).mpr hc
      simp [empty] at hc'
    | some b =>
      have hb : b ∈ (grid n N).argmin (fun d => D (point v (weights d))) := hs
      have hw := valid N b ((mem b).mp (List.argmin_mem hb))
      refine ⟨b, rfl, hw, pos _ (inside _ hw), ?_⟩
      intro z hz
      obtain ⟨d, hd, err⟩ := approx z hz N hN
      exact (List.le_of_mem_argmin ((mem d).mpr hd) hb).trans err
  refine ⟨run, ?_⟩
  · intro hcont
    have hp : Continuous (point v) := by unfold point; fun_prop
    have hd : ContinuousOn D S :=
      (hcont.sub continuousOn_const).sub (g.continuous.comp (continuous_id.sub
        (continuous_const (y := y)))).continuousOn
    have hc : ContinuousOn (D ∘ point v) (stdSimplex ℝ (Fin n)) :=
      hd.comp hp.continuousOn (fun a ha => inside a ha)
    obtain ⟨a, ha, hmin⟩ := (isCompact_stdSimplex ℝ (Fin n)).exists_isMinOn simplex hc
    have strict (b) (hb : b ∈ stdSimplex ℝ (Fin n)) (hne : point v b ≠ point v a) :
        D (point v a) < D (point v b) := by
      let r : ℝ := 1/2
      have hr : 0 < r := by norm_num [r]
      have hrr : r + r = 1 := by norm_num [r]
      have hm := hmin ((convex_stdSimplex ℝ (Fin n)) ha hb hr.le hr.le hrr)
      change D (point v a) ≤ D (point v (r • a + r • b)) at hm
      have eq : point v (r • a + r • b) = r • point v a + r • point v b := by
        simp only [point, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
          Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      rw [eq] at hm
      have hlt := hm.trans_lt (hD.2 (inside a ha) (inside b hb) (Ne.symm hne) hr hr hrr)
      simp only [smul_eq_mul, r] at hlt
      linarith
    refine ⟨a, ha, fun b hb => hmin hb, strict, ?_⟩
    intro ε hε
    let T := stdSimplex ℝ (Fin n) ∩ {b | ε ≤ dist (point v b) (point v a)}
    have compact : IsCompact T := (isCompact_stdSimplex ℝ (Fin n)).inter_right
      (isClosed_le continuous_const (hp.dist continuous_const))
    by_cases ht : T.Nonempty
    · obtain ⟨b, hb, hbest⟩ := compact.exists_isMinOn ht (hc.mono inter_subset_left)
      have gap := strict b hb.1 (by
        intro he
        have hh : ε ≤ dist (point v b) (point v a) := hb.2
        rw [he, dist_self] at hh
        exact hε.not_ge hh)
      let B := ∑ i, D (v i)
      obtain ⟨k, hk⟩ := exists_nat_gt (B / (D (point v b) - D (point v a)))
      refine ⟨k+1, ?_⟩
      intro N hN c hs
      obtain ⟨d, hd', hw, _, err⟩ := run N (by omega)
      have eq := Option.some.inj (hs.symm.trans hd')
      subst c
      by_contra! hfar
      have lo : D (point v b) ≤ D (point v (weights d)) := hbest (show weights d ∈ T from ⟨hw, hfar⟩)
      have hnk : (k : ℝ) < N := by exact_mod_cast (show k < N by omega)
      have small : B / N < D (point v b) - D (point v a) := by
        rw [div_lt_iff₀ (by exact_mod_cast (show 0 < N by omega) : (0:ℝ) < N), mul_comm]
        exact (div_lt_iff₀ (sub_pos.mpr gap)).mp (hk.trans hnk)
      have hi : D (point v (weights d)) ≤ D (point v a) + B / N := err a ha
      linarith
    · refine ⟨1, ?_⟩
      intro N hN c hs
      obtain ⟨d, hd', hw, _⟩ := run N hN
      have eq := Option.some.inj (hs.symm.trans hd')
      subst c
      exact lt_of_not_ge fun h => ht ⟨weights d, hw, h⟩
