import OMAStatements.S_mo_223869_c2

open OMA.S_mo_223869_c2

namespace GridProof

variable {m d : ℕ} {K S : Set (Vec m)} {c : Vec m}

private lemma upper {a : Vec m} (ha : a ∈ K) : score K c ≤ payoff c a := by
  apply csInf_le _ (Set.mem_image_of_mem _ ha)
  exact ⟨0, by rintro _ ⟨b, _, rfl⟩; exact abs_nonneg _⟩

private lemma lower (hne : K.Nonempty) {t : ℝ} (h : ∀ a ∈ K, t ≤ payoff c a) :
    t ≤ score K c := by
  apply le_csInf (hne.image _)
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

private lemma simplex_ne [NeZero m] : (stdSimplex ℝ (Fin m)).Nonempty := by
  have hw : (stdSimplex ℝ (Fin m)).Nonempty := by
    refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩
    · intro i
      simp only
      split <;> norm_num
    · simp
  exact hw

private lemma optimum [NeZero m] (hk : IsCompact K) (hne : K.Nonempty) : attained K := by
  have hp : Continuous (Function.uncurry (payoff (m := m))) := by
    unfold Function.uncurry payoff
    fun_prop
  have hs : Continuous (score K) := hk.continuous_sInf (f := payoff) hp
  obtain ⟨w, hw', hmax⟩ := (isCompact_stdSimplex ℝ (Fin m)).exists_isMaxOn simplex_ne hs.continuousOn
  have hcont : Continuous (payoff w) := by
    unfold payoff
    fun_prop
  obtain ⟨a, ha, hmin⟩ := hk.exists_isMinOn hne hcont.continuousOn
  exact ⟨w, hw', ⟨a, ha, le_antisymm (lower hne (fun _ hb => hmin hb)) (upper ha)⟩, hmax⟩

private lemma rounding [NeZero m] {N : ℕ} (hN : 0 < N) (hc : c ∈ stdSimplex ℝ (Fin m)) :
    ∃ q ∈ mesh (m := m) N, ∑ j, |c j - q j| ≤ 2 * (m : ℝ) / N := by
  classical
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hfloor (j : Fin m) := Nat.floor_le (mul_nonneg (hc.1 j) hn.le)
  have hbound (j : Fin m) : ⌊c j * (N : ℝ)⌋₊ ≤ N := by
    have h1 : c j ≤ 1 := stdSimplex.le_one ⟨c, hc⟩ j
    have h2 := (hfloor j).trans (mul_le_of_le_one_left hn.le h1)
    exact_mod_cast h2
  let k : Fin m → Fin (N+1) := fun j => ⟨⌊c j * (N : ℝ)⌋₊, Nat.lt_succ_of_le (hbound j)⟩
  let v : Vec m := fun j => (k j : ℝ) / N
  have hv (j) : v j ≤ c j := (div_le_iff₀ hn).mpr (hfloor j)
  have hv0 (j) : 0 ≤ v j := by unfold v; positivity
  have herr (j) : c j - v j ≤ 1 / (N : ℝ) := by
    change c j - (↑⌊c j * (N : ℝ)⌋₊ : ℝ) / N ≤ _
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]
    linarith [Nat.lt_floor_add_one (c j * (N : ℝ))]
  let r := 1 - ∑ i, v i
  have hr : (∑ j, (c j - v j)) = r := by rw [Finset.sum_sub_distrib, hc.2]
  have hr0 : 0 ≤ r := hr ▸ Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hv i))
  have hr1 : r ≤ (m : ℝ) / N := by
    rw [← hr]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ => herr j)).trans_eq (by simp [div_eq_mul_inv])
  let q : Vec m := fun j => v j + if j = 0 then r else 0
  have hq : q ∈ stdSimplex ℝ (Fin m) := by
    constructor
    · intro j
      exact add_nonneg (hv0 j) (ite_nonneg hr0 le_rfl)
    · simp [q, Finset.sum_add_distrib, r]
  refine ⟨q, ?_, ?_⟩
  · unfold mesh
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hq⟩
  calc
    _ ≤ ∑ j, ((c j - v j) + if j = 0 then r else 0) := by
      apply Finset.sum_le_sum
      intro j _
      unfold q
      rw [← sub_sub]
      exact (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (sub_nonneg.mpr (hv j)), abs_of_nonneg (ite_nonneg hr0 le_rfl)])
    _ = r + r := by simp [Finset.sum_add_distrib, hr]
    _ ≤ _ := by rw [mul_div_assoc]; linarith


private lemma search [NeZero m] {δ : ℝ} (hk : K.Nonempty)
    (hfin : S.Finite) (hsub : S ⊆ K)
    (hcover : ∀ a ∈ K, ∃ b ∈ S, ‖a - b‖ ≤ δ) : certified K S δ := by
  classical
  obtain ⟨a₀, ha₀⟩ := hk
  obtain ⟨b₀, hb₀, _⟩ := hcover a₀ ha₀
  have hs : S.Nonempty := ⟨b₀, hb₀⟩
  refine ⟨hfin, hs, hsub, ?_⟩
  intro N hN
  constructor
  · obtain ⟨w, hw⟩ := simplex_ne (m := m)
    obtain ⟨v, hv, _⟩ := rounding hN hw
    obtain ⟨q, hq, hmax⟩ := (mesh (m := m) N).exists_max_image (score S) ⟨v, hv⟩
    exact ⟨q, hq, fun _ hx => hmax _ hx⟩
  intro q hq hmax
  have hw : q ∈ stdSimplex ℝ (Fin m) := by
    unfold mesh at hq
    exact (Finset.mem_filter.mp hq).2
  refine ⟨hw, lower ⟨a₀, ha₀⟩ ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, hdist⟩ := hcover a ha
    have hdiff : payoff q b - payoff q a ≤ δ := by
      unfold payoff
      apply (abs_sub_abs_le_abs_sub _ _).trans
      rw [← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ j, q j * δ := by
          apply Finset.sum_le_sum
          intro j _
          rw [← mul_sub, abs_mul, abs_of_nonneg (hw.1 j), abs_sub_comm]
          apply mul_le_mul_of_nonneg_left _ (hw.1 j)
          simpa only [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm (a - b) j).trans hdist
        _ = δ := by rw [← Finset.sum_mul, hw.2, one_mul]
    linarith [upper (c := q) hb]
  · intro B hB hb c hc
    obtain ⟨v, hv, hdist⟩ := rounding hN hc
    rw [← sub_le_iff_le_add]
    apply le_trans _ (hmax hv)
    apply lower hs
    intro a ha
    have hdiff : payoff c a - payoff v a ≤ 2 * (m : ℝ) * B / N := by
      unfold payoff
      apply (abs_sub_abs_le_abs_sub _ _).trans
      rw [← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ j, |c j - v j| * B := by
          apply Finset.sum_le_sum
          intro j _
          rw [← sub_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hb a ha j) (abs_nonneg _)
        _ ≤ 2 * (m : ℝ) / N * B := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hdist hB
        _ = _ := by ring
    linarith [upper (c := c) (hsub ha)]


private lemma sampling {X : Set (Vec d)} {F : Vec d → Vec m}
    (hx : IsCompact X) (hf : DifferentiableOn ℝ F X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T, patches X F δ T := by
  let D := fderivWithin ℝ F X
  let U := fun y => {x | (‖D y‖ + 1) * ‖x - y‖ ≤ δ ∧
    ‖F x - F y - D y (x - y)‖ ≤ ‖x - y‖}
  have hu : ∀ y ∈ X, U y ∈ nhdsWithin y X := by
    intro y hy
    have hsmall := (hf y hy).hasFDerivWithinAt.isLittleO.bound (show (0 : ℝ) < 1 by norm_num)
    have hcont : ContinuousWithinAt (fun x => (‖D y‖ + 1) * ‖x - y‖) X y := by fun_prop
    have hnear := hcont.eventually (gt_mem_nhds (show (‖D y‖ + 1) * ‖y - y‖ < δ by simpa))
    change ∀ᶠ x in nhdsWithin y X, x ∈ U y
    filter_upwards [hnear, hsmall] with x hx' he
    exact ⟨le_of_lt hx', by simpa [D] using he⟩
  obtain ⟨T, ht, hcov⟩ := hx.elim_nhdsWithin_subcover U hu
  refine ⟨T, ht, ?_⟩
  intro x h
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hcov h)
  obtain ⟨hyt, hxy⟩ := Set.mem_iUnion.mp hy
  exact ⟨y, hyt, hxy⟩

end GridProof

open GridProof

theorem OMA.solution : type_of% @OMA.S_mo_223869_c2.main := by
  constructor
  · intro n m _ _ A
    have hfin := Set.finite_range A
    have hne := Set.range_nonempty A
    exact ⟨optimum hfin.isCompact hne, search hne hfin (Set.Subset.refl _)
      (fun a ha => ⟨a, ha, by simp⟩)⟩
  intro d m _ X hx hne F hf
  have hd : DifferentiableOn ℝ F X :=
    differentiableOn_pi.mpr fun j => (hf j).differentiableOn (by simp)
  refine ⟨optimum (hx.image_of_continuousOn hd.continuousOn) (hne.image F), ?_⟩
  intro δ hδ
  refine ⟨sampling hx hd hδ, ?_⟩
  intro T ht
  apply search (hne.image F) (T.finite_toSet.image F) (Set.image_mono (fun y hy => ht.1 y hy))
  rintro _ ⟨x, hx', rfl⟩
  obtain ⟨y, hy, hr, he⟩ := ht.2 x hx'
  refine ⟨F y, Set.mem_image_of_mem F hy, ?_⟩
  let D := fderivWithin ℝ F X y
  calc
    _ ≤ ‖F x - F y - D (x - y)‖ + ‖D (x - y)‖ := norm_le_norm_sub_add _ _
    _ ≤ ‖x - y‖ + ‖D‖ * ‖x - y‖ := add_le_add he (D.le_opNorm _)
    _ = (‖D‖ + 1) * ‖x - y‖ := by ring
    _ ≤ δ := hr

