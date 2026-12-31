import OMAStatements.S_mo_129392_c2

open OMA.S_mo_129392_c2
open scoped BigOperators


noncomputable section

private abbrev Func := C(UnitAddCircle, ℂ)
private abbrev Dual := Func →L[ℂ] ℂ

local instance : NormedAddCommGroup Dual :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℂ)

local instance : NormedSpace ℂ Dual :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℂ)

local instance : IsTopologicalAddGroup Dual :=
  ContinuousLinearMap.topologicalAddGroup (σ := RingHom.id ℂ)

local instance : CompleteSpace Dual :=
  ContinuousLinearMap.instCompleteSpace (σ := RingHom.id ℂ)


private def orbit (a : ℝ) (n : ℤ) : UnitAddCircle := n • (a : UnitAddCircle)

private def ev (t : UnitAddCircle) : C(UnitAddCircle, ℂ) →L[ℂ] ℂ :=
  ContinuousMap.evalCLM ℂ t

private theorem ev_bound (t : UnitAddCircle) : ‖ev t‖ ≤ 1 :=
  (ev t).opNorm_le_bound zero_le_one fun f => by
    simpa [ev] using f.norm_coe_le_norm t

private theorem orbit_inj {a : ℝ} (ha : Irrational a) : Function.Injective (orbit a) := by
  intro m n h
  have hz : ((m - n) • (a : UnitAddCircle)) = 0 := by
    rw [sub_zsmul]
    exact sub_eq_zero.mpr h
  rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at hz
  obtain ⟨k, hk⟩ := hz
  by_contra hne
  apply ha
  refine ⟨(k : ℚ) / (m - n : ℤ), ?_⟩
  push_cast
  simp only [zsmul_eq_mul, mul_one] at hk
  apply (div_eq_iff (by exact_mod_cast sub_ne_zero.mpr hne)).2
  push_cast at hk
  simpa [mul_comm] using hk

set_option maxHeartbeats 3000000 in
private theorem finite_norm (a : ℝ) (ha : Irrational a) (s : Finset ℤ) (x : ℤ → ℂ) :
    ‖∑ n ∈ s, x n • ev (orbit a n)‖ = ∑ n ∈ s, ‖x n‖ := by
  classical
  apply le_antisymm
  · calc
      _ ≤ ∑ n ∈ s, ‖x n • ev (orbit a n)‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun n _ => by
        rw [norm_smul]
        simpa using mul_le_mul_of_nonneg_left (ev_bound (orbit a n)) (norm_nonneg (x n))
  · let phase (n : ℤ) : ℂ := star (x n) / ‖x n‖
    have hp (n : ℤ) : ‖phase n‖ ≤ 1 := by
      by_cases h : x n = 0
      · simp [phase, h]
      · simp [phase, norm_div, h]
    have hm (n : ℤ) : x n * phase n = (‖x n‖ : ℂ) := by
      by_cases h : x n = 0
      · simp [phase, h]
      · dsimp [phase]
        rw [← mul_div_assoc]
        change x n * (star (x n)) / (‖x n‖ : ℂ) = _
        rw [Complex.star_def, Complex.mul_conj', sq]
        exact mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr h)
    let w (n : ℤ) (t : UnitAddCircle) : ℝ :=
      ∏ j ∈ s.erase n, dist t (orbit a j)
    have hw (n : ℤ) (t : UnitAddCircle) : 0 ≤ w n t :=
      Finset.prod_nonneg fun _ _ => dist_nonneg
    have hc (n : ℤ) : Continuous (w n) := by fun_prop
    by_cases hs : s.Nonempty
    · have hpos (t : UnitAddCircle) : 0 < ∑ n ∈ s, w n t := by
        have hex : ∃ n ∈ s, 0 < w n t := by
          by_cases ht : ∃ n ∈ s, t = orbit a n
          · obtain ⟨n, hn, rfl⟩ := ht
            exact ⟨n, hn, Finset.prod_pos fun j hj =>
              dist_pos.mpr (fun h => (Finset.mem_erase.mp hj).1 ((orbit_inj ha h).symm))⟩
          · obtain ⟨n, hn⟩ := hs
            exact ⟨n, hn, Finset.prod_pos fun j hj =>
              dist_pos.mpr (fun h => ht ⟨j, (Finset.mem_erase.mp hj).2, h⟩)⟩
        obtain ⟨n, hn, h⟩ := hex
        exact Finset.sum_pos' (fun j _ => hw j t) ⟨n, hn, h⟩
      let f : C(UnitAddCircle, ℂ) :=
        ⟨fun t => (∑ n ∈ s, (w n t : ℂ) * phase n) / (↑(∑ n ∈ s, w n t) : ℂ),
          (continuous_finset_sum _ fun n _ => (Complex.continuous_ofReal.comp (hc n)).mul continuous_const).div
            (Complex.continuous_ofReal.comp (continuous_finset_sum _ fun n _ => hc n))
            (fun t => by exact_mod_cast (hpos t).ne')⟩
      have hf (n : ℤ) (hn : n ∈ s) : f (orbit a n) = phase n := by
        have hz (j : ℤ) (hj : j ∈ s) (hjn : j ≠ n) : w j (orbit a n) = 0 := by
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hjn, hn⟩) (dist_self _)
        change (∑ j ∈ s, (w j (orbit a n) : ℂ) * phase j) / _ = _
        rw [Finset.sum_eq_single_of_mem n hn, Finset.sum_eq_single_of_mem n hn]
        · apply (div_eq_iff _).2
          · ring
          · have h := hpos (orbit a n)
            rw [Finset.sum_eq_single_of_mem n hn (fun j hj hjn => hz j hj hjn)] at h
            exact_mod_cast h.ne'
        · exact fun j hj hjn => hz j hj hjn
        · intro j hj hjn
          simp [hz j hj hjn]
      have hfn : ‖f‖ ≤ 1 := by
        apply (ContinuousMap.norm_le (f := f) zero_le_one).2
        intro t
        change ‖(∑ n ∈ s, (w n t : ℂ) * phase n) / (↑(∑ n ∈ s, w n t) : ℂ)‖ ≤ 1
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hpos t).le, div_le_iff₀ (hpos t), one_mul]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw n t)]
          simpa using mul_le_mul_of_nonneg_left (hp n) (hw n t))
      have he : (∑ n ∈ s, x n • ev (orbit a n)) f = ↑(∑ n ∈ s, ‖x n‖) := by
        rw [ContinuousLinearMap.sum_apply, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun n hn => by simp [ev, hf n hn, hm]
      have hb := (∑ n ∈ s, x n • ev (orbit a n)).le_opNorm f
      rw [he, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hb
      exact hb.trans (by simpa using mul_le_mul_of_nonneg_left hfn (norm_nonneg _))
    · simpa only [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty] using (norm_nonneg (0 : Dual))

set_option maxHeartbeats 3000000 in
private theorem sum_norm (a : ℝ) (ha : Irrational a) (x : lp (fun _ : ℤ => ℂ) 1) :
    Summable (fun n => x n • ev (orbit a n)) ∧ ‖∑' n, x n • ev (orbit a n)‖ = ‖x‖ := by
  have hx : HasSum (fun n => ‖x n‖) ‖x‖ := by
    simpa using lp.hasSum_norm (by simp : 0 < (1 : ENNReal).toReal) x
  have hs : Summable (fun n => x n • ev (orbit a n)) := by
    apply Summable.of_norm_bounded hx.summable
    intro n
    rw [norm_smul]
    simpa using mul_le_mul_of_nonneg_left (ev_bound (orbit a n)) (norm_nonneg (x n))
  refine ⟨hs, tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hs.hasSum) ?_⟩
  change Filter.Tendsto (fun s : Finset ℤ => ‖∑ n ∈ s, x n • ev (orbit a n)‖) _ _
  simpa only [HasSum, finite_norm a ha] using hx

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_129392_c2.main := by
  intro a ha
  constructor
  · let J : lp (fun _ : ℤ => ℂ) 1 →ₗᵢ[ℂ] (C(UnitAddCircle, ℂ) →L[ℂ] ℂ) :=
      { toFun := fun x => ∑' n, x n • ev (orbit a n)
        map_add' := fun x y => by
          simpa only [lp.coeFn_add, Pi.add_apply, add_smul] using
            ((sum_norm a ha x).1.tsum_add (sum_norm a ha y).1)
        map_smul' := fun c x => by
          simpa only [lp.coeFn_smul, Pi.smul_apply, smul_assoc, RingHom.id_apply] using
            (sum_norm a ha x).1.tsum_const_smul c
        norm_map' := fun x => (sum_norm a ha x).2 }
    refine ⟨J, ?_, ?_⟩
    · intro n f
      change (∑' j, lp.single (E := fun _ : ℤ => ℂ) 1 n 1 j • ev (orbit a j)) f = _
      rw [tsum_eq_single n]
      · simp [ev, orbit]
      · intro j hj
        rw [lp.single_apply_ne _ _ _ hj, zero_smul]
    · intro x y h f
      change (∑' n, y n • ev (orbit a n)) f = (∑' n, x n • ev (orbit a n)) _
      have eval_sum (g : Func) (u : ℤ → Dual) (hu : Summable u) :
          (∑' n, u n) g = ∑' n, u n g :=
        (ContinuousLinearMap.apply ℂ ℂ g).map_tsum hu
      rw [eval_sum _ _ (sum_norm a ha y).1, eval_sum _ _ (sum_norm a ha x).1]
      rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n => (y n • ev (orbit a n)) f)]
      congr 1
      ext n
      simp [ev, orbit, add_zsmul, h]
  · intro J hcont hshift
    ext x k
    let L : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] ℂ :=
      ⟨(LinearMap.proj k).comp J, hcont k⟩
    let z : ℂ := Complex.exp (-(2 * Real.pi * k * a) * Complex.I)
    have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp]
    have hnext (n : ℤ) : L (lp.single 2 (n + 1) 1) = z * L (lp.single 2 n 1) := by
      apply hshift
      intro j
      simp only [lp.single_apply, Pi.single_apply]
      split_ifs <;> first | rfl | omega
    have hconst (n : ℤ) : ‖L (lp.single 2 n 1)‖ = ‖L (lp.single 2 0 1)‖ := by
      have hh (i : ℤ) : ‖L (lp.single 2 (i + 1) 1)‖ = ‖L (lp.single 2 i 1)‖ := by rw [hnext, norm_mul, hz, one_mul]
      induction n using Int.induction_on with
      | zero => rfl
      | succ i ih => exact (hh i).trans ih
      | pred i ih => exact (hh (-(i : ℤ) - 1)).symm.trans (by simpa using ih)
    obtain ⟨v, hv⟩ := (InnerProductSpace.toDual ℂ (lp (fun _ : ℤ => ℂ) 2)).surjective L
    have hvn (n : ℤ) : ‖v n‖ = ‖L (lp.single 2 n 1)‖ := by
      rw [← hv, InnerProductSpace.toDual_apply_apply, lp.inner_single_right, RCLike.inner_apply]
      simp
    have hs := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) v
    have ht := hs.summable.tendsto_cofinite_zero
    simp only [hvn, hconst, tendsto_const_nhds_iff] at ht
    have h0 : ‖L (lp.single 2 0 1)‖ = 0 := by
      norm_num [Real.rpow_two] at ht
      exact norm_eq_zero.mpr ht
    have hv0 : v = 0 := by
      ext n
      simpa [lp.coeFn_zero, Pi.zero_apply] using norm_eq_zero.mp ((hvn n).trans ((hconst n).trans h0))
    change L x = 0
    simp [← hv, hv0]
