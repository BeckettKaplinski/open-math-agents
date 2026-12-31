import OMAStatements.S_mo_52732_c2

open BoxIntegral BoxIntegral.IntegrationParams MeasureTheory Set Filter
open scoped ENNReal Topology
namespace OMA.S_mo_52732_c2
noncomputable section

variable {f : (Fin 2 → ℝ) → ℝ} {y : ℝ}

private def hits (r : (Fin 2 → ℝ) → Ioi (0 : ℝ)) (A : Set (Fin 2 → ℝ)) (J : Box (Fin 2)) :=
  ∃ x ∈ Box.Icc J, Box.Icc J ⊆ Metric.closedBall x (r x) ∧ x ∈ A

private lemma chooseTags {r : (Fin 2 → ℝ) → Ioi (0 : ℝ)} {A : Set (Fin 2 → ℝ)}
    (p : Prepartition unitSquare) (hp : ∀ J ∈ p, hits r A J) :
    ∃ t : TaggedPrepartition unitSquare, t.toPrepartition = p ∧ Henstock.MemBaseSet unitSquare 0 r t ∧
      ∀ J ∈ p, t.tag J ∈ A := by
  classical
  have H : ∀ J, ∃ x ∈ Box.Icc unitSquare, J ∈ p →
      x ∈ Box.Icc J ∧ Box.Icc J ⊆ Metric.closedBall x (r x) ∧ x ∈ A := by
    intro J
    by_cases h : J ∈ p
    · obtain ⟨x,hx,hs,ha⟩ := hp J h
      exact ⟨x, Box.Icc.monotone (p.le_of_mem h) hx, fun _ => ⟨hx,hs,ha⟩⟩
    · exact ⟨unitSquare.lower, left_mem_Icc.mpr unitSquare.lower_le_upper, fun hj => (h hj).elim⟩
  choose t ht ht' using H
  exact ⟨⟨p,t,ht⟩, rfl, ⟨fun J h => (ht' J h).2.1, fun _ J h => (ht' J h).1,
    by simp [Henstock], by simp [Henstock]⟩, fun J h => (ht' J h).2.2⟩

/- 在同一组矩形上分别选低值和高值标签。两次应用 Saks–Henstock 估计，
消去共同的子矩形积分和。 -/
private lemma oscillation (hf : HasIntegral unitSquare Henstock f (BoxAdditiveMap.volume (ι := Fin 2) (E := ℝ)) y)
    {a b ε : ℝ} (hab : a < b) (he : 0 < ε) (p : Prepartition unitSquare)
    (hp : ∀ J ∈ p, hits (hf.integrable.convergenceR ε 0) {x | f x ≤ a} J ∧
      hits (hf.integrable.convergenceR ε 0) {x | b ≤ f x} J) :
    volume p.iUnion ≤ ENNReal.ofReal ((ε + ε) / (b - a)) := by
  obtain ⟨u,hu,hu',lu⟩ := chooseTags p (fun J h => (hp J h).1)
  obtain ⟨v,hv,hv',lv⟩ := chooseTags p (fun J h => (hp J h).2)
  have U := hf.integrable.dist_integralSum_sum_integral_le_of_memBaseSet he hu'
  have W := hf.integrable.dist_integralSum_sum_integral_le_of_memBaseSet he hv'
  rw [hu, Real.dist_eq] at U
  rw [hv, Real.dist_eq] at W
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_lt_top_of_subset p.iUnion_subset
    (unitSquare.measure_coe_lt_top volume).ne).ne (by positivity)).2
  apply (le_div_iff₀ (sub_pos.mpr hab)).2
  calc
    _ ≤ integralSum f (BoxAdditiveMap.volume (ι := Fin 2) (E := ℝ)) v - integralSum f (BoxAdditiveMap.volume (ι := Fin 2) (E := ℝ)) u := by
      change volume.real p.iUnion * (b - a) ≤ _
      rw [p.measure_iUnion_toReal, Finset.sum_mul, integralSum, integralSum, hu, hv,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun J hj => ?_
      change volume.real (J : Set (Fin 2 → ℝ)) * (b - a) ≤ volume.real (J : Set (Fin 2 → ℝ)) * f (v.tag J) - volume.real (J : Set (Fin 2 → ℝ)) * f (u.tag J)
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (sub_le_sub (lv J hj) (lu J hj)) measureReal_nonneg
    _ ≤ _ := by linarith [(abs_le.mp U).1, (abs_le.mp W).2]

private def grid (n : ℕ) : Prepartition unitSquare :=
  (unitPartition.prepartition (n+1) unitSquare).toPrepartition

private lemma gridHit (r : (Fin 2 → ℝ) → Ioi (0 : ℝ)) {A : Set (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hx : x ∈ unitSquare) (ha : x ∈ A) :
    ∀ᶠ n in atTop, x ∈ ((grid n).filter (hits r A)).iUnion := by
  have hS : hasIntegralVertices unitSquare :=
    ⟨fun _ => 0, fun _ => 1, fun _ => (Int.cast_zero).symm, fun _ => (Int.cast_one).symm⟩
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (ge_mem_nhds (r x).property)] with n hn
  have hcov : (grid n).iUnion = ↑unitSquare :=
    (unitPartition.prepartition_isPartition (n+1) hS).iUnion_eq
  obtain ⟨J,hj,hxj⟩ := (grid n).mem_iUnion.mp (hcov.symm ▸ hx : x ∈ (grid n).iUnion)
  refine (Prepartition.mem_iUnion _).mpr ⟨J, (Prepartition.mem_filter _).mpr ⟨hj, ?_⟩, hxj⟩
  obtain ⟨ν,_,rfl⟩ := unitPartition.mem_prepartition_iff.mp hj
  refine ⟨x, Box.coe_subset_Icc hxj, fun z hz => ?_, ha⟩
  apply Metric.mem_closedBall.mpr
  refine (Metric.dist_le_diam_of_mem (Box.isBounded_Icc _) hz
    (Box.coe_subset_Icc hxj)).trans ((unitPartition.diam_boxIcc (n+1) ν).trans ?_)
  simpa only [Nat.cast_add, Nat.cast_one] using hn

private def tailSet (u : ℕ → Set (Fin 2 → ℝ)) (k : ℕ) := ⋂ n ≥ k, u n

private lemma inTails {u : ℕ → Set (Fin 2 → ℝ)} {x : Fin 2 → ℝ} :
    x ∈ ⋃ k, tailSet u k ↔ ∀ᶠ n in atTop, x ∈ u n := by
  simp only [tailSet, mem_iUnion, mem_iInter, eventually_atTop]

/- 每个高值点最终都落在可选高值标签的网格中。若低值点也属于这些集合的下极限，
则它最终落在同时容许两种标签的网格中。 -/
private lemma separate (hf : HasIntegral unitSquare Henstock f (BoxAdditiveMap.volume (ι := Fin 2) (E := ℝ)) y)
    {a b : ℝ} (hab : a < b) {d : ℝ} (hd : 0 < d) :
    ∃ T : Set (Fin 2 → ℝ), MeasurableSet T ∧ (∀ x ∈ unitSquare, b ≤ f x → x ∈ T) ∧
      volume {x | x ∈ unitSquare ∧ x ∈ T ∧ f x ≤ a} ≤ ENNReal.ofReal d := by
  let ε := d * (b-a) / 2
  have he : 0 < ε := by unfold ε; positivity
  let r := hf.integrable.convergenceR ε 0
  let L := hits r {x | f x ≤ a}
  let H := hits r {x | b ≤ f x}
  let u := fun n => ((grid n).filter H).iUnion
  let w := fun n => ((grid n).filter (fun J => L J ∧ H J)).iUnion
  refine ⟨⋃ k, tailSet u k, ?_, fun x hx hb => inTails.mpr (gridHit r hx hb), ?_⟩
  · refine MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => ?_
    unfold u
    rw [Prepartition.iUnion_def']
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun J _ => J.measurableSet_coe
  apply le_trans (b := volume (⋃ k, tailSet w k))
  · apply measure_mono
    rintro x ⟨hx,ht,hl⟩
    apply inTails.mpr
    filter_upwards [inTails.mp ht, gridHit r (A := {x | f x ≤ a}) hx hl] with n h1 h2
    obtain ⟨J,hj,hxj⟩ := (Prepartition.mem_iUnion _).mp h1
    obtain ⟨K,hk,hxk⟩ := (Prepartition.mem_iUnion _).mp h2
    obtain ⟨j,h⟩ := (grid n).mem_filter.mp hj
    obtain ⟨k,l⟩ := (grid n).mem_filter.mp hk
    have eq := (grid n).eq_of_mem_of_mem j k hxj hxk
    subst K
    exact (Prepartition.mem_iUnion _).mpr ⟨J, (grid n).mem_filter.mpr ⟨j,l,h⟩, hxj⟩
  · have hm : Monotone (tailSet w) := by
      intro i j hij x hx
      exact mem_iInter₂.mpr fun n hn => mem_iInter₂.mp hx n (hij.trans hn)
    rw [hm.measure_iUnion]
    apply iSup_le
    intro n
    apply le_trans (measure_mono (show tailSet w n ⊆ w n from
      fun x hx => mem_iInter₂.mp hx n le_rfl))
    have eq : (ε + ε) / (b - a) = d := by
      rw [div_eq_iff (sub_ne_zero.mpr hab.ne')]
      unfold ε
      ring
    exact (oscillation hf hab he ((grid n).filter (fun J => L J ∧ H J))
      (fun _ h => ((grid n).mem_filter.mp h).2)).trans (le_of_eq (congrArg _ eq))

private lemma separator (hf : HasIntegral unitSquare Henstock f (BoxAdditiveMap.volume (ι := Fin 2) (E := ℝ)) y)
    {a b : ℝ} (hab : a < b) :
    ∃ T : Set (Fin 2 → ℝ), MeasurableSet T ∧ (∀ x ∈ unitSquare, b ≤ f x → x ∈ T) ∧
      ∀ᵐ x ∂(volume.restrict (unitSquare : Set (Fin 2 → ℝ))), x ∈ T → a < f x := by
  choose T hm hi he using fun n : ℕ => separate hf hab
    (show 0 < (1 : ℝ) / (n + 1) by positivity)
  refine ⟨⋂ n, T n, MeasurableSet.iInter hm,
    fun x hx hb => mem_iInter.mpr fun n => hi n x hx hb, ?_⟩
  have hz : volume {x | x ∈ unitSquare ∧ x ∈ ⋂ n, T n ∧ f x ≤ a} = 0 := by
    apply le_antisymm _ bot_le
    have ht := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [ENNReal.ofReal_zero] at ht
    refine ge_of_tendsto' ht fun n => le_trans (measure_mono ?_) (he n)
    rintro x ⟨hx,h,hf'⟩
    exact ⟨hx,mem_iInter.mp h n,hf'⟩
  rw [ae_restrict_iff' unitSquare.measurableSet_coe, ae_iff]
  refine measure_mono_null ?_ hz
  intro x hx
  simp only [mem_ofPred_eq, not_forall, exists_prop, not_lt] at hx
  exact hx

private lemma gaugeMeasurable (hf : HasIntegral unitSquare Henstock f (BoxAdditiveMap.volume (ι := Fin 2) (E := ℝ)) y) : AEMeasurable f (volume.restrict (unitSquare : Set (Fin 2 → ℝ))) := by
  apply NullMeasurable.aemeasurable
  change @Measurable (NullMeasurableSpace (Fin 2 → ℝ) (volume.restrict (unitSquare : Set (Fin 2 → ℝ)))) ℝ _ _ f
  apply measurable_of_Ioi
  intro a
  choose T hm hi he using fun n : ℕ => separator hf
    (show a < a + 1 / (n + 1 : ℝ) by exact lt_add_of_pos_right _ (by positivity))
  change NullMeasurableSet (f ⁻¹' Ioi a) (volume.restrict (unitSquare : Set (Fin 2 → ℝ)))
  apply (MeasurableSet.iUnion hm).nullMeasurableSet.congr
  filter_upwards [ae_all_iff.mpr he, ae_restrict_mem unitSquare.measurableSet_coe] with x hx hs
  apply propext
  constructor
  · intro h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact hx n hn
  · intro h
    change a < f x at h
    obtain ⟨n,hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (ge_mem_nhds (sub_pos.mpr h))).exists
    exact mem_iUnion.mpr ⟨n, hi n x hs (by linarith)⟩

/- 非负截断的积分受原 Henstock 积分控制，单调收敛给出有限性。 -/
private lemma forward (hf : HasIntegral unitSquare Henstock f (BoxAdditiveMap.volume (ι := Fin 2) (E := ℝ)) y)
    (hn : ∀ x ∈ Box.Icc unitSquare, 0 ≤ f x) : IntegrableOn f unitSquare volume := by
  have hm := gaugeMeasurable hf
  have hp : 0 ≤ᵐ[(volume.restrict (unitSquare : Set (Fin 2 → ℝ)))] f := by
    filter_upwards [ae_restrict_mem unitSquare.measurableSet_coe] with x hx
    exact hn x (Box.coe_subset_Icc hx)
  let g := fun (n : ℕ) (x : Fin 2 → ℝ) => min (f x) (n : ℝ)
  have gm (n : ℕ) : AEMeasurable (g n) (volume.restrict (unitSquare : Set (Fin 2 → ℝ))) := hm.min aemeasurable_const
  have gp (n : ℕ) : 0 ≤ᵐ[(volume.restrict (unitSquare : Set (Fin 2 → ℝ)))] g n := by
    filter_upwards [hp] with x hx
    exact le_min hx (Nat.cast_nonneg n)
  have : IsFiniteMeasure (volume.restrict (unitSquare : Set (Fin 2 → ℝ))) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact unitSquare.measure_coe_lt_top volume⟩
  have gi (n : ℕ) : IntegrableOn (g n) unitSquare volume := by
    apply (integrable_const (μ := (volume.restrict (unitSquare : Set (Fin 2 → ℝ)))) (n : ℝ)).mono' (gm n).aestronglyMeasurable
    filter_upwards [gp n] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    exact min_le_right _ _
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).2 ?_⟩
  have eq (x : Fin 2 → ℝ) : ENNReal.ofReal (f x) = ⨆ n, ENNReal.ofReal (g n x) := by
    apply le_antisymm
    · obtain ⟨n,hn'⟩ := exists_nat_gt (f x)
      exact le_iSup_of_le n (by simp [g, min_eq_left hn'.le])
    · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  simp_rw [eq]
  rw [lintegral_iSup' (f := fun n x => ENNReal.ofReal (g n x))
    (fun n => (gm n).ennreal_ofReal) (Eventually.of_forall fun x i j hij =>
      ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hij)))]
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := y))
  rw [← ofReal_integral_eq_lintegral_ofReal (gi n) (gp n)]
  apply ENNReal.ofReal_le_ofReal
  have hle : ∀ x ∈ Box.Icc unitSquare, ‖g n x‖ ≤ f x := by
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g n x from
      le_min (hn x hx) (Nat.cast_nonneg n))]
    exact min_le_left _ _
  have bound := BoxIntegral.norm_integral_le_of_norm_le hle volume hf.integrable
  rw [((gi n).hasBoxIntegral Henstock rfl).integral_eq, Real.norm_eq_abs] at bound
  exact (le_abs_self _).trans (bound.trans_eq hf.integral_eq)

end
end OMA.S_mo_52732_c2

open OMA.S_mo_52732_c2

theorem OMA.solution : type_of% @OMA.S_mo_52732_c2.main := by
  intro f hn y
  have e : (unitSquare : Set (Fin 2 → ℝ)) =ᵐ[volume] Icc (0 : Fin 2 → ℝ) 1 :=
    unitSquare.coe_ae_eq_Icc
  rw [IntegrableOn, ← Measure.restrict_congr_set e]
  constructor
  · intro hf
    have hi := forward hf hn
    exact ⟨hi, hf.unique (hi.hasBoxIntegral Henstock rfl)⟩
  · rintro ⟨hi,rfl⟩
    exact IntegrableOn.hasBoxIntegral (I := unitSquare) hi Henstock rfl
