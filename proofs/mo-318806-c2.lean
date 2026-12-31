import OMAStatements.S_mo_318806_c2

open MeasureTheory ProbabilityTheory Set Filter Topology OMA.S_mo_318806_c2

theorem OMA.solution : type_of% @OMA.S_mo_318806_c2.main := by
  intro p hp hq d hd
  let μ := geometricMeasure p
  have hpend : pending d = ({0} : Set ℕ)ᶜ := by
    ext n
    simp only [pending, mem_ofPred_eq, frameAck, decide_eq_false_iff_not, not_le,
      mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro h rfl
      simp at h
    · intro h
      have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
      exact lt_mul_of_one_lt_left hd (by linarith)
  have hmass : μ.real (pending d) = 1 - (p : ℝ) := by
    rw [hpend, probReal_compl_eq_one_sub (measurableSet_singleton _),
      show μ.real {0} = _ from geometricMeasure_real_singleton hp 0]
    simp
  have hpos : 0 < μ.real (pending d) := by
    rw [hmass]
    exact sub_pos.mpr (lt_of_le_of_ne p.2.2 (fun h => hq (Subtype.ext h)))
  refine ⟨inferInstance, fun _ => measurable_of_countable _, ?_, hmass, hpos, ?_⟩
  · intro n
    simp only [frameAck, decide_eq_false_iff_not, not_le]
    positivity
  intro n hn hc
  let a := ((n : ℝ) + 1) * d
  have hda : d < a := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
    exact lt_mul_of_one_lt_left hd (by linarith)
  let E := fun t => pending d ∩ {m | frameAck d t m = true}
  have hlim : Tendsto (transition μ d) (𝓝[<] a) (𝓝 (transition μ d a)) :=
    (hc.continuousAt (Ici_mem_nhds hda)).tendsto.mono_left nhdsWithin_le_nhds
  have hbound : transition μ d a ≤ (μ.real (E a) - μ.real {n}) / μ.real (pending d) := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t < a at ht
    change μ.real (E t) / _ ≤ _
    apply div_le_div_of_nonneg_right _ hpos.le
    apply le_sub_iff_add_le.mpr
    have hdis : Disjoint (E t) {n} := by
      rw [Set.disjoint_singleton_right]
      exact fun h => ht.not_ge (of_decide_eq_true h.2)
    rw [← measureReal_union hdis (measurableSet_singleton n)]
    refine measureReal_mono ?_ (measure_ne_top μ _)
    rintro m (hm | hm)
    · exact ⟨hm.1, decide_eq_true ((of_decide_eq_true hm.2).trans ht.le)⟩
    · obtain rfl : m = n := hm
      exact ⟨by rw [hpend]; exact Nat.ne_of_gt hn, decide_eq_true le_rfl⟩
  exact (not_lt_of_ge hbound) (div_lt_div_of_pos_right
    (sub_lt_self _ (geometricMeasure_real_singleton_pos hp hq n)) hpos)
