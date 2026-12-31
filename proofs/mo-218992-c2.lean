import OMAStatements.S_mo_218992_c2

open Filter Set
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_218992_c2.main := by
  intro 𝕜 _ X _ _ _ p hp htop
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let Y : Type _ := lp (fun _ : ℕ => 𝕜) p
  have hpr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' htop
  constructor
  · intro hc f hf
    -- Pointwise summability gives a bounded analysis map by the closed graph theorem.
    let L : X →ₗ[𝕜] Y :=
      { toFun := fun x => ⟨fun i => f i x, memℓp_gen (hf x)⟩
        map_add' := fun x y => by ext i; exact (f i).map_add x y
        map_smul' := fun a x => by ext i; exact (f i).map_smul a x }
    have hL : Continuous L := by
      apply L.continuous_of_seq_closed_graph
      intro u x y hx hy
      ext i
      exact tendsto_nhds_unique
        (((lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) p i).continuous.tendsto y).comp hy)
        (((f i).continuous.tendsto x).comp hx)
    let T : X →L[𝕜] Y := ⟨L, hL⟩
    obtain ⟨K, hK, himg⟩ := (hc T).image_closedBall_subset_compact 1
    let F (s : ℕ) (y : Y) := ∑ i ∈ Finset.range s, ‖y i‖ ^ p.toReal
    have cF (s : ℕ) : Continuous (F s) := by
      apply continuous_finsetSum
      intro i _
      exact ((lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) p i).continuous.norm).rpow_const
        (fun _ => Or.inr hpr.le)
    have hu : TendstoUniformlyOn F (fun y : Y => ‖y‖ ^ p.toReal) atTop K := by
      apply Monotone.tendstoUniformlyOn_of_forall_tendsto hK (fun i => (cF i).continuousOn)
      · intro y _ i j hij
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) (by intros; positivity)
      · exact (continuous_norm.rpow_const (fun _ => Or.inr hpr.le)).continuousOn
      · intro y _
        exact (lp.hasSum_norm hpr y).tendsto_sum_nat
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he := half_pos hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ((ε / 2) ^ p.toReal)
      (Real.rpow_pos_of_pos he _)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm he.le ?_) (half_lt_self hε)
    intro x hx
    have h := hn (T x) (himg ⟨x, by simp [Metric.mem_closedBall, hx], rfl⟩)
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) he.le hpr).mp
    have hs := lp.sum_rpow_le_norm_rpow hpr (T x) (Finset.range (n+1))
    rw [Finset.sum_range_succ] at hs
    change F n (T x) + ‖f n x‖ ^ p.toReal ≤ _ at hs
    rw [Real.dist_eq] at h
    exact (le_sub_iff_add_le'.mpr hs).trans ((le_abs_self _).trans h.le)
  · intro crit T
    let f (i : ℕ) := (lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) p i).comp T
    let S (i : ℕ) := (lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ => 𝕜) p i).comp (f i)
    let P (n : ℕ) := ∑ i ∈ Finset.range n, S i
    have hval (n) (x : X) : P n x = ∑ i ∈ Finset.range n, lp.single p i (T x i) := by
      simp only [P, ContinuousLinearMap.sum_apply]
      rfl
    suffices hC : CauchySeq P by
      obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hC
      have eq : A = T := by
        ext x : 1
        apply tendsto_nhds_unique (((show Continuous (fun U : X →L[𝕜] Y => U x) by fun_prop).tendsto A).comp hA)
        change Tendsto (fun n => P n x) atTop (𝓝 (T x))
        simp_rw [hval]
        exact (lp.hasSum_single htop (T x)).tendsto_sum_nat
      subst A
      apply isCompactOperator_of_tendsto hA
      apply Eventually.of_forall
      intro n
      change P n ∈ compactOperator (RingHom.id 𝕜) X Y
      apply (compactOperator (RingHom.id 𝕜) X Y).sum_mem
      intro i _
      exact (isCompactOperator_of_locallyCompactSpace_dom (f i)).clm_comp
        (lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ => 𝕜) p i)
    by_contra h
    rw [Metric.cauchySeq_iff'] at h
    push Not at h
    obtain ⟨ε, he, h⟩ := h
    choose m hm hlarge using h
    let a : ℕ → ℕ := Nat.rec 0 (fun _ n => m n)
    let B (i : ℕ) := P (a (i+1)) - P (a i)
    have big (i : ℕ) : ε ≤ ‖B i‖ := by
      simpa only [dist_eq_norm] using hlarge (a i)
    -- Norm each block at a nearly maximizing vector.
    have norming (i : ℕ) : ∃ g : X →L[𝕜] 𝕜,
        ε / 2 < ‖g‖ ∧ ∀ x, ‖g x‖ ≤ ‖B i x‖ := by
      have ex : ∃ x : X, ‖x‖ = 1 ∧ ε / 2 < ‖B i x‖ := by
        by_contra! hn
        exact (half_lt_self he).not_ge ((big i).trans
          (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos he).le hn))
      obtain ⟨x, hx, hbx⟩ := ex
      obtain ⟨d, hd, hdx⟩ := exists_dual_vector'' 𝕜 (B i x)
      refine ⟨d.comp (B i), ?_, fun y => (d.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hd)⟩
      have hb := (d.comp (B i)).le_opNorm x
      rw [ContinuousLinearMap.comp_apply, hdx, RCLike.norm_ofReal, abs_norm, hx, mul_one] at hb
      exact hbx.trans_le hb
    choose g hg hdom using norming
    have summ (x : X) : Summable (fun i => ‖g i x‖ ^ p.toReal) := by
      let F (n : ℕ) := ∑ j ∈ Finset.range n, ‖T x j‖ ^ p.toReal
      have block (i : ℕ) : ‖B i x‖ ^ p.toReal = F (a (i+1)) - F (a i) := by
        have sub : Finset.range (a i) ⊆ Finset.range (a (i+1)) :=
          Finset.range_mono (hm (a i))
        dsimp only [B, F]
        rw [ContinuousLinearMap.sub_apply, hval, hval, ← Finset.sum_sdiff_eq_sub sub,
          lp.norm_sum_single hpr, Finset.sum_sdiff_eq_sub sub]
      apply summable_of_sum_range_le (c := ‖T x‖ ^ p.toReal) (fun i => by positivity)
      intro n
      calc
        _ ≤ ∑ i ∈ Finset.range n, (F (a (i+1)) - F (a i)) := by
          apply Finset.sum_le_sum
          intro i _
          rw [← block]
          exact Real.rpow_le_rpow (norm_nonneg _) (hdom i x) hpr.le
        _ = F (a n) - F (a 0) := Finset.sum_range_sub (fun i => F (a i)) n
        _ ≤ F (a n) := sub_le_self _ (Finset.sum_nonneg (fun _ _ => by positivity))
        _ ≤ _ := lp.sum_rpow_le_norm_rpow hpr (T x) _
    obtain ⟨i, hi⟩ := ((crit g summ).eventually (gt_mem_nhds (half_pos he))).exists
    exact (hg i).not_ge hi.le
