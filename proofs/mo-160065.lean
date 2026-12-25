import OMAStatements.S_mo_160065
import Mathlib
-- Problem: mo-160065
-- Upstream: https://mathoverflow.net/questions/160065
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Polynomial Filter Topology OMA.S_mo_160065

lemma D (x y z : ℤ) (h : x ^ 4 + y ^ 4 = 3 * z ^ 4) : x = 0 ∧ y = 0 ∧ z = 0 := by
  by_cases hz : z = 0
  · have := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 (h.trans (by simp [hz]))
    simp_all
  obtain ⟨a, rfl | rfl⟩ := x.even_or_odd' <;> obtain ⟨b, rfl | rfl⟩ := y.even_or_odd' <;> obtain ⟨c, rfl | rfl⟩ := z.even_or_odd' <;>
    ring_nf at h <;> try omega
  have := D a b c (by linarith)
  omega
termination_by z.natAbs
decreasing_by omega

-- sign changes on ordered intervals give all roots
lemma E {p : ℝ[X]} {n} (u v : Fin n → ℝ) (h : ∀ i, u i ≤ v i) (H : ∀ i j, i < j → v i ≤ u j) (s : ∀ i, p.eval (u i) * p.eval (v i) < 0) :
    ∃ r : Fin n → ℝ, StrictMono r ∧ ∀ i, p.eval (r i) = 0 := by
  have (i : Fin n) : ∃ t ∈ Set.Ioo (u i) (v i), p.eval t = 0 := by
    obtain h' | h' := mul_neg_iff.1 (s i)
    · exact intermediate_value_Ioo' (h i) p.continuousOn h'.symm
    · exact intermediate_value_Ioo (h i) p.continuousOn h'
  choose r h h' using this
  exact ⟨r, fun i j k => (h i).2.trans_le ((H i j k).trans (h j).1.le), h'⟩

theorem OMA.solution : type_of% @OMA.S_mo_160065.main := by
  -- the hyperelliptic part is the family Y ^ 2 - f of the third part
  refine ⟨⟨D, ?_⟩, fun f x hx => ?_, ?T⟩
  · intro P
    have d : P.natDegree = 4 := by
      unfold P
      compute_degree!
    rw [HasAllRealRoots, d]
    refine ⟨rfl, E (fun i => i - 2) (fun i => i - 1) (fun i => by linarith) (fun i j h => ?_) fun i => ?_, fun t h => ?_⟩
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · fin_cases i <;> norm_num [P]
    · simp [P] at h
      linear_combination (1 + (2 * t ^ 2 - 2) * ((2 * t ^ 3 - 3 * t) ^ 2 + 2 - t ^ 2)) * h
  · have hx : 0 < aeval x f := by simpa using hx
    obtain ⟨δ, hδ, h⟩ := ?T (X ^ 2 - C f) (monic_X_pow_sub_C _ two_ne_zero) (by simp) x (by
      rw [natDegree_X_pow_sub_C]
      refine ⟨![-√(aeval x f), √(aeval x f)], Fin.strictMono_iff_lt_succ.2 ?_, fun i => ?_⟩
      · simpa using hx
      · fin_cases i <;> simp [realSlice, hx.le])
    exact ⟨δ, hδ, fun r hr => by simpa [ratSlice] using (h r hr).2⟩
  · intro F hm _ x ⟨u, hu, he⟩
    have e : realSlice F x = ∏ i, (X - C (u i)) := by
      refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) (hm.map _) (Finset.prod_dvd_of_coprime (fun i _ j _ h => pairwise_coprime_X_sub_C hu.injective h) fun i _ => dvd_iff_isRoot.2 (he i)) ?_
      simp [realSlice, hm.natDegree_map]
    have c y : Continuous fun x => (realSlice F x).eval y := by
      simp only [realSlice, eval_map, eval₂_eq_sum_range]
      exact continuous_finsetSum _ fun i _ => (Polynomial.continuous _).mul continuous_const
    have : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, i < j → u i + t < u j - t := by
      simp only [eventually_all]
      exact fun i j h => (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hu h)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, H, ht⟩ := (this.and self_mem_nhdsWithin).exists
    have ht : 0 < t := ht
    have : ∀ᶠ y in 𝓝 x, ∀ i, (realSlice F y).eval (u i - t) * (realSlice F y).eval (u i + t) < 0 := by
      refine eventually_all.2 fun i => ((c _).mul (c _)).continuousAt.eventually_lt continuousAt_const ?_
      simp only [Pi.mul_apply, e, eval_prod]
      rw [← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      refine mul_neg_of_neg_of_pos ?_ (Finset.prod_pos fun j hj => ?_)
      · simp
        nlinarith
      · simp at hj ⊢
        obtain h | h := lt_or_gt_of_ne hj <;> nlinarith [H _ _ h]
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 this
    refine ⟨δ, hδ, fun r hr => ?_⟩
    have d : (ratSlice F r).natDegree = F.natDegree := hm.natDegree_map _
    have : (ratSlice F r).map (algebraMap ℚ ℝ) = realSlice F r := by
      rw [ratSlice, realSlice, Polynomial.map_map]
      congr 1
      ext <;> simp
    rw [HasAllRealRoots, d, this]
    exact ⟨rfl, E _ _ (fun i => by linarith) (fun i j k => (H i j k).le) (h hr)⟩
