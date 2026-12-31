import OMAStatements.S_mo_111865_c2

open MeasureTheory Metric TopologicalSpace Finset Filter
open scoped Topology ENNReal

namespace OMA.S_mo_111865_c2

section Matching

variable {n : ℕ} (u v : Fin n → ℕ) (E : Fin n → Fin n → Bool)

private def nbr (s : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun j => ∃ i ∈ s, E i j = true

private lemma mem_nbr {s : Finset (Fin n)} {j : Fin n} :
    j ∈ nbr E s ↔ ∃ i ∈ s, E i j = true := by simp [nbr]

private def copies (s : Finset (Fin n)) : Finset (UnitsAt u) :=
  s.sigma fun i => (univ : Finset (Fin (u i)))

private lemma mem_copies {s : Finset (Fin n)} {x : UnitsAt u} :
    x ∈ copies u s ↔ x.1 ∈ s := by simp [copies]

private lemma card_copies (s : Finset (Fin n)) :
    (copies u s).card = ∑ i ∈ s, u i := by simp [copies, card_sigma]

/- Hall 条件在单位顶点上检验。对于同一单元的多个拷贝，邻居完全相同。-/
private theorem match_iff (k : ℕ) :
    CanMatch u v E k ↔ ∀ s : Finset (Fin n), ∑ i ∈ s, u i ≤ (∑ j ∈ nbr E s, v j) + k := by
  let D := fun s => (copies v (nbr E s)).disjSum (univ : Finset (Fin k))
  have hD (s) : (D s).card = (∑ j ∈ nbr E s, v j) + k := by
    simp [D, card_disjSum, card_copies]
  constructor
  · rintro ⟨f, hf, he⟩ s
    rw [← card_copies, ← hD, ← card_image_of_injective _ hf]
    apply card_le_card
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    cases h : f x with
    | inl y =>
      exact inl_mem_disjSum.mpr ((mem_copies v).mpr
        ((mem_nbr E).mpr ⟨x.1, (mem_copies u).mp hx, he x y h⟩))
    | inr l => exact inr_mem_disjSum.mpr (mem_univ _)
  · intro hs
    let adj := fun x : UnitsAt u => D {x.1}
    have hall : ∀ a : Finset (UnitsAt u), a.card ≤ (a.biUnion adj).card := by
      intro a
      by_cases ha : a.Nonempty
      · let s := a.image fun x => x.1
        have sub : a ⊆ copies u s := fun x hx =>
          (mem_copies u).mpr (mem_image_of_mem _ hx)
        calc
          a.card ≤ (copies u s).card := card_le_card sub
          _ ≤ (D s).card := by rw [card_copies, hD]; exact hs s
          _ ≤ (a.biUnion adj).card := by
            apply card_le_card
            rintro (y | l) hy
            · obtain ⟨i, hi, hij⟩ := (mem_nbr E).mp ((mem_copies v).mp
                (inl_mem_disjSum.mp hy))
              obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
              exact mem_biUnion.mpr ⟨x, hx, inl_mem_disjSum.mpr ((mem_copies v).mpr
                ((mem_nbr E).mpr ⟨x.1, mem_singleton_self _, hij⟩))⟩
            · obtain ⟨x, hx⟩ := ha
              exact mem_biUnion.mpr ⟨x, hx, inr_mem_disjSum.mpr (mem_univ _)⟩
      · simp [not_nonempty_iff_eq_empty.mp ha]
    obtain ⟨f, hf, he⟩ := (all_card_le_biUnion_card_iff_existsInjective' adj).mp hall
    refine ⟨f, hf, ?_⟩
    intro x y hxy
    have h := he x
    rw [hxy] at h
    obtain ⟨i, hi, hij⟩ := (mem_nbr E).mp ((mem_copies v).mp (inl_mem_disjSum.mp h))
    rwa [← mem_singleton.mp hi]

private theorem solver_exists : ∃ m : Solver, IsSolver m := by
  refine ⟨fun _ a b e => sInf {k | CanMatch a b e k}, ?_⟩
  intro n a b e
  refine ⟨Nat.sInf_mem ?_, fun k hk => Nat.sInf_le hk⟩
  refine ⟨∑ i, a i, (match_iff a b e _).mpr ?_⟩
  intro s
  exact le_add_left (sum_le_sum_of_subset (subset_univ s))

end Matching

variable {X : Type}

section Cells

variable {n : ℕ} {C : Fin n → Set X} {w : Fin n → ℕ} {h : ℚ} {ε : ℝ}

private def region (C : Fin n → Set X) (s : Finset (Fin n)) := ⋃ i ∈ s, C i

private lemma mem_region {x : X} {s : Finset (Fin n)} :
    x ∈ region C s ↔ ∃ i ∈ s, x ∈ C i := by simp [region]

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private lemma region_meas (hc : ∀ i, MeasurableSet (C i)) (s : Finset (Fin n)) :
    MeasurableSet (region C s) :=
  MeasurableSet.biUnion s.countable_toSet (fun i _ => hc i)

private lemma lower_mass (hc : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) (hw : Fits μ C w h ε)
    (s : Finset (Fin n)) :
    (h : ℝ) * (∑ i ∈ s, w i : ℕ) ≤ μ.real (region C s) := by
  unfold region
  rw [measureReal_biUnion_finset (fun i _ j _ hij => hd hij) (fun i _ => hc i),
      Nat.cast_sum, mul_sum]
  exact sum_le_sum (fun i _ => hw.1 i)

private lemma upper_mass (hc : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) (hw : Fits μ C w h ε)
    {A : Set X} (ha : MeasurableSet A) (s : Finset (Fin n))
    (hs : ∀ i, ∀ x ∈ C i, x ∈ A → i ∈ s) :
    μ.real A ≤ (h : ℝ) * (∑ i ∈ s, w i : ℕ) + ε := by
  have sub : region C sᶜ ⊆ Aᶜ := by
    intro x hx hxa
    obtain ⟨i, hi, hxi⟩ := mem_region.mp hx
    exact mem_compl.mp hi (hs i x hxi hxa)
  have lo := (lower_mass hc hd hw sᶜ).trans (measureReal_mono sub)
  have tot := hw.2
  rw [← sum_compl_add_sum s w, Nat.cast_add, mul_add] at tot
  linarith only [lo, tot, measureReal_add_measureReal_compl (μ := μ) ha]

end Cells

variable [MetricSpace X] [MeasurableSpace X] {μ ν : Measure X}

private def feasible (μ ν : Measure X) (r : ℝ) : Prop :=
  0 < r ∧ ∀ A : Set X, MeasurableSet A → μ.real A ≤ ν.real (thickening r A) + r

private lemma feasible_nonempty (μ ν : Measure X) [IsFiniteMeasure μ] :
    {r | feasible μ ν r}.Nonempty := by
  refine ⟨μ.real Set.univ + 1, by positivity, ?_⟩
  intro A _
  exact (measureReal_mono (Set.subset_univ A)).trans
    (le_add_of_nonneg_of_le measureReal_nonneg (by linarith))

private lemma directed_nonneg (μ ν : Measure X) : 0 ≤ directed μ ν :=
  Real.sInf_nonneg fun _ h => h.1.le

private lemma directed_le {r : ℝ} (h : feasible μ ν r) : directed μ ν ≤ r :=
  csInf_le (show BddBelow {t | feasible μ ν t} from ⟨0, fun _ ht => ht.1.le⟩) h

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private lemma above_directed {r : ℝ} (hr : directed μ ν < r) : feasible μ ν r := by
  obtain ⟨t, ht, htr⟩ := exists_lt_of_csInf_lt (feasible_nonempty μ ν) hr
  refine ⟨ht.1.trans htr, fun A ha => (ht.2 A ha).trans ?_⟩
  exact add_le_add (measureReal_mono (thickening_mono htr.le A)) htr.le

/- 原帖的单向公式对一般有限测度可能不对称。两方向的最大值是标准距离。-/
private lemma symmetric_eq (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    levyProkhorovDist μ ν = max (directed μ ν) (directed ν μ) := by
  have one (a b : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b] :
      directed a b ≤ levyProkhorovDist a b := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    have hr0 : 0 < r := lt_of_le_of_lt ENNReal.toReal_nonneg hr
    have he : levyProkhorovEDist a b < ENNReal.ofReal r := by
      rw [← ENNReal.toReal_lt_toReal (levyProkhorovEDist_lt_top a b).ne
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr0.le]
      exact hr
    apply directed_le
    refine ⟨hr0, fun A hA => ?_⟩
    have hb := ENNReal.toReal_mono (by finiteness)
      (left_measure_le_of_levyProkhorovEDist_lt he hA)
    rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hr0.le] at hb
    exact hb
  apply le_antisymm
  · have h0 : 0 ≤ max (directed μ ν) (directed ν μ) := le_max_of_le_left (directed_nonneg μ ν)
    apply ENNReal.toReal_le_of_le_ofReal h0
    apply levyProkhorovEDist_le_of_forall
    intro r A h hr hA
    rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hr.ne,
        ENNReal.toReal_ofReal h0] at h
    constructor
    · rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
          ENNReal.toReal_add (by finiteness) hr.ne]
      exact (above_directed (max_lt_iff.mp h).1).2 A hA
    · rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
          ENNReal.toReal_add (by finiteness) hr.ne]
      exact (above_directed (max_lt_iff.mp h).2).2 A hA
  · exact max_le (one μ ν) ((one ν μ).trans_eq (levyProkhorovDist_comm ν μ))

section Threshold

variable {m : Solver} {g : Grid} {ε : ℝ}

/- 数值归约的有限部分。若 t 处允许的质量损失为 b，则将 b 按单位质量
向下取整即得 Hall 条件中的虚拟顶点数。-/
private lemma scaled_match (hm : IsSolver m) {n : ℕ} (u v : Fin n → ℕ)
    (E : Fin n → Fin n → Bool) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ s : Finset (Fin n),
      a * (∑ i ∈ s, u i : ℕ) ≤ a * (∑ j ∈ nbr E s, v j : ℕ) + b) :
    a * (m n u v E : ℝ) ≤ b := by
  have hk : m n u v E ≤ ⌊b / a⌋₊ := by
    apply (hm n u v E).2
    apply (match_iff u v E _).mpr
    intro s
    rw [add_comm, ← Nat.sub_le_iff_le_add]
    apply Nat.le_floor
    rw [le_div_iff₀ ha]
    by_cases hle : (∑ j ∈ nbr E s, v j) ≤ ∑ i ∈ s, u i
    · rw [Nat.cast_sub hle]
      linarith only [h s]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero, zero_mul]
      exact hb
  rw [mul_comm, ← le_div_iff₀ ha]
  exact (Nat.cast_le.mpr hk).trans (Nat.floor_le (div_nonneg hb ha.le))

private def edges (g : Grid) (t : ℚ) := fun i j => decide (g.d i j ≤ t)

private lemma threshold (g : Grid) {b : ℝ} (hb : 0 ≤ b) :
    ∃ t ∈ g.radii, (t : ℝ) ≤ b ∧
      ∀ i j, (g.d i j : ℝ) ≤ b → edges g t i j = true := by
  let T := g.radii.filter fun t : ℚ => (t : ℝ) ≤ b
  have ne : T.Nonempty := ⟨0, mem_filter.mpr ⟨mem_insert_self _ _, by simpa using hb⟩⟩
  have ht := mem_filter.mp (T.max'_mem ne)
  refine ⟨T.max' ne, ht.1, ht.2, ?_⟩
  intro i j hij
  apply decide_eq_true
  exact le_max' T _ (mem_filter.mpr ⟨mem_insert_of_mem
    (mem_image.mpr ⟨(i,j), mem_univ _, rfl⟩), hij⟩)

private lemma estimate_le [BorelSpace X] (hm : IsSolver m) (hε : 0 ≤ ε) (hg : Represents μ ν ε g) :
    (estimate m g : ℝ) ≤ directed μ ν + ε := by
  obtain ⟨hp, _, C, hc, hd, hu, hv, he⟩ := hg
  have hp' : 0 < (g.step : ℝ) := by exact_mod_cast hp
  rw [← sub_le_iff_le_add]
  apply le_csInf (feasible_nonempty μ ν)
  intro r hr
  change feasible μ ν r at hr
  rw [sub_le_iff_le_add]
  have hb := add_nonneg hr.1.le hε
  obtain ⟨t, ht, ht', hgraph⟩ := threshold g hb
  have hmn : estimate m g ≤ max t (g.step * m g.n g.u g.v (edges g t)) :=
    inf'_le _ ht
  apply le_trans (Rat.cast_le.mpr hmn)
  rw [Rat.cast_max, Rat.cast_mul, Rat.cast_natCast]
  apply max_le ht'
  apply scaled_match hm _ _ _ hp' hb
  intro s
  have hsub : ∀ j, ∀ y ∈ C j, y ∈ thickening r (region C s) → j ∈ nbr (edges g t) s := by
    intro j y hy hy'
    obtain ⟨x, hx, hxy⟩ := mem_thickening_iff.mp hy'
    obtain ⟨i, hi, hxi⟩ := mem_region.mp hx
    refine (mem_nbr _).mpr ⟨i, hi, hgraph i j ?_⟩
    rw [dist_comm] at hxy
    linarith only [hxy, (abs_le.mp (he i j x hxi y hy)).1]
  have hneigh := upper_mass hc hd hv isOpen_thickening.measurableSet _ hsub
  have had := hr.2 _ (region_meas hc s)
  linarith only [hneigh, had, lower_mass hc hd hu s]

private lemma directed_le_estimate (hm : IsSolver m) (hε : 0 ≤ ε) (hg : Represents μ ν ε g) :
    directed μ ν ≤ (estimate m g : ℝ) + ε := by
  classical
  obtain ⟨hp, _, C, hc, hd, hu, hv, he⟩ := hg
  have hp' : 0 < (g.step : ℝ) := by exact_mod_cast hp
  obtain ⟨t, _, ht⟩ := exists_mem_eq_inf'
    (show g.radii.Nonempty from insert_nonempty _ _)
    (fun t => max t (g.step * m g.n g.u g.v (edges g t)))
  change estimate m g = _ at ht
  rw [ht, Rat.cast_max, Rat.cast_mul, Rat.cast_natCast]
  let k := m g.n g.u g.v (edges g t)
  have hall := (match_iff _ _ _ k).mp (hm g.n g.u g.v (edges g t)).1
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  rw [← max_add_add_right, max_lt_iff] at hr
  have hcost : (g.step : ℝ) * k + ε < r := hr.2
  apply directed_le
  refine ⟨lt_of_le_of_lt (by positivity) hcost, ?_⟩
  intro A ha
  let s := univ.filter fun i => (A ∩ C i).Nonempty
  have up := upper_mass hc hd hu ha s
    (fun i x hxi hxa => mem_filter.mpr ⟨mem_univ _, x, hxa, hxi⟩)
  have sub : region C (nbr (edges g t) s) ⊆ thickening r A := by
    intro y hy
    obtain ⟨j, hj, hyj⟩ := mem_region.mp hy
    obtain ⟨i, hi, hij⟩ := (mem_nbr _).mp hj
    obtain ⟨x, hxa, hxi⟩ := (mem_filter.mp hi).2
    refine mem_thickening_iff.mpr ⟨x, hxa, ?_⟩
    have hdt : g.d i j ≤ t := of_decide_eq_true hij
    rw [dist_comm]
    linarith only [hr.1, Rat.cast_le (K := ℝ) |>.mpr hdt, (abs_le.mp (he i j x hxi y hyj)).2]
  have lo := (lower_mass hc hd hv _).trans (measureReal_mono sub)
  have hs := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (hall s)) hp'.le
  rw [Nat.cast_add, mul_add] at hs
  linarith only [up, lo, hs, hcost]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private lemma reverse_rep (hg : Represents μ ν ε g) : Represents ν μ ε g.reverse := by
  obtain ⟨hp, hn, C, hc, hd, hu, hv, he⟩ := hg
  refine ⟨hp, fun i j => hn j i, C, hc, hd, hv, hu, ?_⟩
  intro i j x hx y hy
  rw [dist_comm]
  exact he j i y hy x hx

end Threshold

section Quantize

omit [MetricSpace X] in
private lemma round_cells {n : ℕ} {C : Fin n → Set X} (hc : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) {ε : ℝ} {h : ℚ}
    (hp : 0 < (h : ℝ)) (hs : (n : ℝ) * h ≤ ε / 2)
    (ht : μ.real Set.univ - ε / 2 < μ.real (⋃ i, C i)) :
    ∃ w : Fin n → ℕ, Fits μ C w h ε := by
  let w := fun i => ⌊μ.real (C i) / (h : ℝ)⌋₊
  refine ⟨w, ?_, ?_⟩
  · intro i
    rw [mul_comm, ← le_div_iff₀ hp]
    exact Nat.floor_le (div_nonneg measureReal_nonneg hp.le)
  · rw [measureReal_iUnion_fintype hd hc] at ht
    have hsum : ∑ i, μ.real (C i) ≤ ∑ i, ((h : ℝ) * w i + h) := by
      apply sum_le_sum
      intro i _
      have hi : μ.real (C i) < ((w i : ℝ) + 1) * h :=
        (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
      linarith only [hi]
    rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith only [ht, hs, hsum]

omit [MeasurableSpace X] in
private lemma approx_dist {s t : Set X} {ε : ℝ} (hp : 0 < ε)
    (bs : Bornology.IsBounded s) (bt : Bornology.IsBounded t)
    (ds : diam s ≤ ε / 3) (dt : diam t ≤ ε / 3) :
    ∃ q : ℚ, 0 ≤ q ∧ ∀ x ∈ s, ∀ y ∈ t, |dist x y - (q : ℝ)| ≤ ε := by
  by_cases hs : s.Nonempty
  · by_cases ht : t.Nonempty
    · obtain ⟨a, ha⟩ := hs
      obtain ⟨b, hb⟩ := ht
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show dist a b < dist a b + ε / 3 by linarith)
      refine ⟨q, Rat.cast_nonneg.mp (dist_nonneg.trans hq.le), ?_⟩
      intro x hx y hy
      have dx := (dist_le_diam_of_mem bs hx ha).trans ds
      have dy := (dist_le_diam_of_mem bt hy hb).trans dt
      have hxy := dist_dist_dist_le x y a b
      rw [Real.dist_eq, abs_le] at hxy
      rw [abs_le]
      constructor <;> linarith
    · exact ⟨0, le_rfl, fun _ _ y hy => (ht ⟨y, hy⟩).elim⟩
  · exact ⟨0, le_rfl, fun x hx => (hs ⟨x, hx⟩).elim⟩

private lemma grids_exist [BorelSpace X] [SeparableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ} (hp : 0 < ε) :
    ∃ g : Grid, Represents μ ν ε g := by
  obtain ⟨A, hm, hb, hd, hu, hdis⟩ :=
    MeasureTheory.SeparableSpace.exists_measurable_partition_diam_le X
      (show 0 < ε / 3 by positivity)
  let S := fun n : ℕ => ⋃ i : Fin n, A i.val
  have hmono : Monotone S := by
    intro n m h x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨i.val, lt_of_lt_of_le i.isLt h⟩, hi⟩
  have hcov : (⋃ n, S n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ i, A i by rw [hu]; trivial)
    exact Set.mem_iUnion.mpr ⟨n+1, Set.mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_self n⟩, hn⟩⟩
  have tailBound (a : Measure X) [IsFiniteMeasure a] :
      ∀ᶠ n in atTop, a.real Set.univ - ε / 2 < a.real (S n) := by
    have he := tendsto_measure_iUnion_atTop (μ := a) hmono
    rw [hcov] at he
    have h := (ENNReal.tendsto_toReal (measure_ne_top a Set.univ)).comp he
    exact h.eventually (lt_mem_nhds (show a.real Set.univ - ε / 2 < a.real Set.univ by linarith))
  obtain ⟨n, hμ, hν⟩ := ((tailBound μ).and (tailBound ν)).exists
  let C := fun i : Fin n => A i.val
  have hc (i : Fin n) : MeasurableSet (C i) := hm _
  have hcdis : Pairwise (fun i j => Disjoint (C i) (C j)) :=
    fun _ _ hij => hdis (fun h => hij (Fin.ext h))
  obtain ⟨h, h0, hsmall⟩ := exists_rat_btwn (show 0 < (ε / 2) / (n + 1 : ℝ) by positivity)
  have hs : (n : ℝ) * h ≤ ε / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp hsmall
    linarith
  obtain ⟨u, hu'⟩ := round_cells hc hcdis h0 hs hμ
  obtain ⟨v, hv'⟩ := round_cells hc hcdis h0 hs hν
  choose d d0 dapprox using fun i j : Fin n =>
    approx_dist hp (hb i.val) (hb j.val) (hd i.val) (hd j.val)
  exact ⟨⟨n,h,u,v,d⟩, Rat.cast_pos.mp h0, d0, C, hc, hcdis, hu', hv', dapprox⟩

end Quantize

private theorem error_bound [BorelSpace X] {m : Solver} (hm : IsSolver m)
    {ε : ℝ} (hε : 0 ≤ ε) {g : Grid} (hg : Represents μ ν ε g) :
    |(estimate m g : ℝ) - directed μ ν| ≤ ε := by
  rw [abs_le]
  constructor <;> linarith only [estimate_le hm hε hg, directed_le_estimate hm hε hg]


section Search

variable {L R : Type} [DecidableEq R]

private def hit (g : R → Option L) (B : Finset R) (x : L) : Prop :=
  ∃ r ∈ B, g r = some x

private structure Good (E : L → R → Bool) (g : R → Option L) (B : Finset R) : Prop where
  edge : ∀ r ∈ B, ∀ z, g r = some z → E z r = true
  unique : ∀ r ∈ B, ∀ s ∈ B, ∀ z, g r = some z → g s = some z → r = s

private def Stuck (E : L → R → Bool) (g : R → Option L) (x : L)
    (U T : Finset R) : Prop :=
  T ⊆ U ∧ (∀ r ∈ T, E x r ≠ true) ∧
    ∀ r ∈ U, r ∉ T → ∃ z, g r = some z ∧ ∀ s ∈ T, E z s ≠ true

private def Gained (E : L → R → Bool) (g : R → Option L) (x : L)
    (B : Finset R) (f : R → Option L) : Prop :=
  Good E f B ∧ ∀ z, hit f B z ↔ z = x ∨ hit g B z

variable {E : L → R → Bool} {g f : R → Option L} {B : Finset R} {x : L}

private lemma place {r : R} (hr : r ∈ B) (he : E x r = true)
    (hmiss : ¬ hit g B x) (hf : Good E f (B.erase r))
    (hi : ∀ z, hit f (B.erase r) z ↔ hit g B z) :
    Gained E g x B (Function.update f r (some x)) := by
  have hcase (s : R) (hs : s ∈ B) (z : L)
      (hz : Function.update f r (some x) s = some z) :
      (s = r ∧ z = x) ∨ (s ∈ B.erase r ∧ f s = some z ∧ z ≠ x) := by
    by_cases h : s = r
    · subst s
      rw [Function.update_self] at hz
      exact Or.inl ⟨rfl, (Option.some.inj hz).symm⟩
    · rw [Function.update_of_ne h] at hz
      have hs' := mem_erase.mpr ⟨h, hs⟩
      refine Or.inr ⟨hs', hz, ?_⟩
      rintro rfl
      exact hmiss ((hi _).mp ⟨s, hs', hz⟩)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s hs z hz
    rcases hcase s hs z hz with ⟨rfl, rfl⟩ | ⟨hs', heq, _⟩
    · exact he
    · exact hf.edge s hs' z heq
  · intro a ha b hb z haz hbz
    rcases hcase a ha z haz with ⟨har, hzx⟩ | ⟨ha', heq, hn⟩ <;>
      rcases hcase b hb z hbz with ⟨hbr, hzx'⟩ | ⟨hb', heq', hn'⟩
    · exact har.trans hbr.symm
    · exact (hn' hzx).elim
    · exact (hn hzx').elim
    · exact hf.unique a ha' b hb' z heq heq'
  · intro z
    constructor
    · rintro ⟨s, hs, hz⟩
      rcases hcase s hs z hz with ⟨_, hzx⟩ | ⟨hs', heq, _⟩
      · exact Or.inl hzx
      · exact Or.inr ((hi _).mp ⟨s, hs', heq⟩)
    · rintro (rfl | h)
      · exact ⟨r, hr, Function.update_self _ _ _⟩
      · obtain ⟨s, hs, hz⟩ := (hi _).mpr h
        obtain ⟨hne, hs'⟩ := mem_erase.mp hs
        exact ⟨s, hs', by rw [Function.update_of_ne hne, hz]⟩

private lemma Good.erase (hg : Good E g B) (r : R) : Good E g (B.erase r) :=
  ⟨fun s hs => hg.edge s (mem_of_mem_erase hs), fun a ha b hb =>
    hg.unique a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)⟩

private lemma hit_erase {r : R} (hr : r ∈ B) (z : L) :
    hit g B z ↔ g r = some z ∨ hit g (B.erase r) z := by
  constructor
  · rintro ⟨s, hs, hz⟩
    by_cases h : s = r
    · exact Or.inl (h ▸ hz)
    · exact Or.inr ⟨s, mem_erase.mpr ⟨h, hs⟩, hz⟩
  · rintro (h | ⟨s, hs, hz⟩)
    · exact ⟨r, hr, h⟩
    · exact ⟨s, mem_of_mem_erase hs, hz⟩

/- B 是本次增广可以改变的匹配范围，U 是其中尚未访问的部分。失败时
U 中已访问的顶点都有配偶，这些配偶无法再走到未访问部分。-/
private lemma search_spec (rs : List R) (hrs : ∀ r, r ∈ rs) (E : L → R → Bool)
    (g : R → Option L) (fuel : ℕ) (x : L) (U B : Finset R)
    (hsize : U.card ≤ fuel) (hsub : U ⊆ B) (hg : Good E g B) (hx : ¬ hit g B x) :
    Sum.elim (Gained E g x B) (Stuck E g x U) (augment rs E g fuel x U) := by
  induction fuel generalizing x U B with
  | zero =>
    have hempty : U = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hsize)
    subst U
    simp [augment, Stuck]
  | succ fuel ih =>
    rw [augment]
    cases hfind : rs.find? (fun r => decide (r ∈ U) && E x r) with
    | none =>
      refine ⟨Subset.rfl, ?_, fun _ h hn => (hn h).elim⟩
      intro r hr he
      exact List.find?_eq_none.mp hfind r (hrs r) (by simp [hr, he])
    | some r =>
      have htrue := List.find?_some hfind
      have hh := Bool.and_eq_true_iff.mp htrue
      have hr : r ∈ U := of_decide_eq_true hh.1
      have hrB := hsub hr
      have hsm : (U.erase r).card ≤ fuel := by
        have := card_erase_lt_of_mem hr
        omega
      simp only
      cases hgr : g r with
      | none =>
        apply place hrB hh.2 hx (hg.erase r)
        intro z
        rw [hit_erase (g := g) hrB z, hgr]
        simp
      | some y =>
        have hy : ¬ hit g (B.erase r) y := by
          rintro ⟨s, hs, hsy⟩
          exact (mem_erase.mp hs).1 (hg.unique s (mem_of_mem_erase hs) r hrB y hsy hgr)
        have hrec := ih y (U.erase r) (B.erase r) hsm (erase_subset_erase r hsub)
          (hg.erase r) hy
        simp only
        cases hfirst : augment rs E g fuel y (U.erase r) with
        | inl f =>
          rw [hfirst] at hrec
          change Gained E g y (B.erase r) f at hrec
          apply place hrB hh.2 hx hrec.1
          intro z
          rw [hrec.2, hit_erase (g := g) hrB z, hgr, Option.some.injEq, eq_comm (a := y)]
        | inr T =>
          rw [hfirst] at hrec
          change Stuck E g y (U.erase r) T at hrec
          have htu := hrec.1.trans (erase_subset r U)
          have hretry := ih x T B ((card_le_card hrec.1).trans hsm) (htu.trans hsub) hg hx
          simp only
          cases hsecond : augment rs E g fuel x T with
          | inl f => rw [hsecond] at hretry; exact hretry
          | inr V =>
            rw [hsecond] at hretry
            change Stuck E g x T V at hretry
            refine ⟨hretry.1.trans htu, hretry.2.1, ?_⟩
            intro s hs hsv
            by_cases hst : s ∈ T
            · exact hretry.2.2 s hst hsv
            by_cases hsr : s = r
            · subst s
              exact ⟨y, hgr, fun t ht => hrec.2.1 t (hretry.1 ht)⟩
            obtain ⟨z, hz, hno⟩ := hrec.2.2 s (mem_erase.mpr ⟨hsr, hs⟩) hst
            exact ⟨z, hz, fun t ht => hno t (hretry.1 ht)⟩


variable [Fintype R]

private def PerfectLeft (E : L → R → Bool) : Prop :=
  ∃ f : L → R, Function.Injective f ∧ ∀ x, E x (f x) = true

/- 若存在完整匹配 p，失败区域中的右顶点 r 映到 p(g(r))，在该有限
区域内得到一个单射。但 p(x) 也在此区域中且没有原像。-/
private lemma no_path {T : Finset R} (hg : Good E g univ) (hx : ¬ hit g univ x)
    (hs : Stuck E g x univ T) : ¬ PerfectLeft E := by
  rintro ⟨p, hp, he⟩
  let q := fun r => (g r).elim (p x) p
  have hq : ∀ r ∈ Tᶜ, ∃ z, g r = some z ∧ q r = p z ∧ q r ∈ Tᶜ := by
    intro r hr
    obtain ⟨z, hz, ht⟩ := hs.2.2 r (mem_univ _) (mem_compl.mp hr)
    have heq : q r = p z := by simp [q, hz]
    refine ⟨z, hz, heq, ?_⟩
    rw [heq, mem_compl]
    exact fun h => ht (p z) h (he z)
  have hmap : Set.MapsTo q ↑(Tᶜ : Finset R) ↑(Tᶜ : Finset R) := by
    intro r hr
    obtain ⟨_, _, _, h⟩ := hq r hr
    exact h
  have hinj : Set.InjOn q ↑(Tᶜ : Finset R) := by
    intro r hr s hst h
    obtain ⟨z, hz, hzr, _⟩ := hq r hr
    obtain ⟨w, hw, hws, _⟩ := hq s hst
    have := hp (hzr.symm.trans (h.trans hws))
    subst w
    exact hg.unique r (mem_univ _) s (mem_univ _) z hz hw
  have px : p x ∈ Tᶜ := mem_compl.mpr (fun h => hs.2.1 (p x) h (he x))
  obtain ⟨r, hr, heq⟩ := surjOn_of_injOn_of_card_le q hmap hinj le_rfl px
  obtain ⟨z, hz, hzr, _⟩ := hq r hr
  have hzx := hp (hzr.symm.trans heq)
  exact hx ⟨r, mem_univ _, hzx ▸ hz⟩

variable [DecidableEq L]

private lemma saturate_spec (rs : List R) (hrs : ∀ r, r ∈ rs)
    (E : L → R → Bool) (xs : List L) :
    match saturate rs E xs with
    | none => ¬ PerfectLeft E
    | some g => Good E g univ ∧ ∀ z ∈ xs, hit g univ z := by
  induction xs with
  | nil =>
    rw [saturate]
    exact ⟨⟨by simp, by simp⟩, by simp⟩
  | cons x xs ih =>
    rw [saturate]
    cases hs : saturate rs E xs with
    | none => rw [hs] at ih; exact ih
    | some g =>
      rw [hs] at ih
      change Good E g univ ∧ ∀ z ∈ xs, hit g univ z at ih
      by_cases hx : hit g univ x
      · simp only [if_pos (show ∃ r ∈ univ, g r = some x from hx)]
        refine ⟨ih.1, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · exact hx
        · exact ih.2 z h
      · simp only [if_neg (show ¬ ∃ r ∈ univ, g r = some x from hx)]
        have h := search_spec rs hrs E g (Fintype.card R) x univ univ
          (by simp) Subset.rfl ih.1 hx
        cases ha : augment rs E g (Fintype.card R) x univ with
        | inr T =>
          rw [ha] at h
          exact no_path ih.1 hx h
        | inl f =>
          rw [ha] at h
          change Gained E g x univ f at h
          refine ⟨h.1, ?_⟩
          intro z hz
          apply (h.2 z).mpr
          exact (List.mem_cons.mp hz).imp_right (ih.2 z)


private lemma saturate_iff (rs : List R) (hrs : ∀ r, r ∈ rs)
    (E : L → R → Bool) (xs : List L) (hxs : ∀ x, x ∈ xs) :
    (saturate rs E xs).isSome = true ↔ PerfectLeft E := by
  have h := saturate_spec rs hrs E xs
  cases hs : saturate rs E xs with
  | none =>
    rw [hs] at h
    exact iff_of_false (by simp) h
  | some g =>
    rw [hs] at h
    change Good E g univ ∧ ∀ z ∈ xs, hit g univ z at h
    have hex : ∀ z, ∃ r ∈ univ, g r = some z := fun z => h.2 z (hxs z)
    choose p hmem heq using hex
    refine iff_of_true rfl ⟨p, ?_, fun z => h.1.edge _ (hmem z) z (heq z)⟩
    intro a b hab
    exact Option.some.inj ((heq a).symm.trans (by rw [hab, heq]))

end Search

private lemma all_vertices {n : ℕ} (u : Fin n → ℕ) (x : UnitsAt u) :
    x ∈ vertices u := by
  obtain ⟨i, j⟩ := x
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_map.mpr
    ⟨j, List.mem_finRange _, rfl⟩⟩

private lemma test_iff {n : ℕ} (u v : Fin n → ℕ) (E : Fin n → Fin n → Bool) (k : ℕ) :
    testMatching u v E k = true ↔ CanMatch u v E k := by
  unfold testMatching
  dsimp only
  rw [saturate_iff _ _ _ _ (all_vertices u)]
  · constructor
    · rintro ⟨p, hp, he⟩
      refine ⟨p, hp, ?_⟩
      intro x y hxy
      have hx := he x
      rw [hxy] at hx
      exact hx
    · rintro ⟨p, hp, he⟩
      refine ⟨p, hp, ?_⟩
      intro x
      cases hpx : p x with
      | inl y => exact he x y hpx
      | inr _ => rfl
  · rintro (y | j)
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨y, all_vertices _ _, rfl⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))

private lemma matching_correct : IsSolver matching := by
  obtain ⟨m, hm⟩ := solver_exists
  intro n u v E
  have hm' := hm n u v E
  let b := m n u v E
  have bound : b ≤ ∑ i, u i := by
    apply hm'.2
    apply (match_iff _ _ _ _).mpr
    exact fun s => le_add_left (sum_le_sum_of_subset (subset_univ s))
  have hcan (k : ℕ) : CanMatch u v E k ↔ b ≤ k := by
    refine ⟨fun hk => hm'.2 hk, fun hk => (match_iff _ _ _ _).mpr ?_⟩
    intro s
    exact ((match_iff _ _ _ _).mp hm'.1 s).trans (Nat.add_le_add_left hk _)
  have hset : ((range (∑ i, u i)).filter fun k => testMatching u v E k = false) = range b := by
    ext k
    rw [mem_filter, mem_range, mem_range, ← Bool.not_eq_true, test_iff, hcan, not_le]
    exact ⟨fun h => h.2, fun h => ⟨h.trans_le bound, h⟩⟩
  unfold matching
  rw [hset, card_range]
  exact hm'

end OMA.S_mo_111865_c2

open OMA.S_mo_111865_c2

theorem OMA.solution : type_of% @OMA.S_mo_111865_c2.main := by
  refine ⟨matching_correct, ?_⟩
  intro X _ _ _ μ ν _ _
  constructor
  · intro _ ε hε
    exact grids_exist μ ν hε
  intro m hm ε hε g hg
  have hab := error_bound hm hε hg
  have hba := error_bound hm hε (reverse_rep hg)
  refine ⟨hab, ?_⟩
  rw [Rat.cast_max, symmetric_eq, abs_le]
  rw [abs_le] at hab hba
  constructor
  · rw [le_sub_iff_add_le, ← max_add_add_left]
    exact max_le_max (le_sub_iff_add_le.mp hab.1) (le_sub_iff_add_le.mp hba.1)
  · rw [sub_le_iff_le_add, ← max_add_add_left]
    exact max_le_max (sub_le_iff_le_add.mp hab.2) (sub_le_iff_le_add.mp hba.2)
