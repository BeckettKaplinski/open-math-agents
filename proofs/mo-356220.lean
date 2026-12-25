import OMAStatements.S_mo_356220

-- Idea: under CH a Luzin set of the plane (uncountable, meeting every nowhere dense set in a countable set) works,
-- because the closure of a monotone set has empty interior. Two countable diagonals are added for the infinite subsets.

open OMA.S_mo_356220 Cardinal Set

theorem B {T : Set (ℝ × ℝ)} (s : ℝ) (h : s ≠ 0) (u : ∀ p ∈ T, ∀ q ∈ T, 0 ≤ s * ((q.2 - p.2) * (q.1 - p.1))) : IsNowhereDense T := by
  have v : closure T ×ˢ closure T ⊆ {x | 0 ≤ s * ((x.2.2 - x.1.2) * (x.2.1 - x.1.1))} := by
    rw [← closure_prod_eq]
    exact closure_minimal (fun x h => u _ h.1 _ h.2) (isClosed_le (by fun_prop) (by fun_prop))
  by_contra k
  have ⟨z, k⟩ := nonempty_iff_ne_empty.2 k
  have ⟨t, a, b⟩ := (((show Continuous fun t : ℝ => z + (t, -s * t) by fun_prop).tendsto' 0 z (by simp)).eventually (mem_interior_iff_mem_nhds.1 k) |>.filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  have := @v (z, _) ⟨interior_subset k, a⟩
  simp at this b
  have : 0 < (s * t) ^ 2 := by positivity
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_356220.main := by
  intro h
  have ⟨e⟩ := Cardinal.eq.1 (show #(ℵ₁).ord.ToType = #(ℕ → ℝ × ℝ) by simp [← h, mk_real])
  have w (i : (ℵ₁).ord.ToType) : (Iio i).Countable := by
    have := mk_Iio_lt i (by simp)
    rwa [mk_ord_toType, lt_aleph_one_iff, mk_le_aleph0_iff] at this
  choose x y using fun i => (dense_of_mem_residual (isMeagre_biUnion (I := {j | j ≤ i ∧ IsNowhereDense (range (e j))}) (((w i).insert i).mono fun j _ => by grind) fun j h => h.2.closure.isMeagre)).nonempty
  have K (T : Set (ℝ × ℝ)) (u : IsNowhereDense T) : {i | x i ∈ T}.Countable := by
    obtain rfl | n := T.eq_empty_or_nonempty
    · simp
    have ⟨t, a, b, c⟩ := (TopologicalSpace.IsSeparable.of_separableSpace T).exists_countable_dense_subset
    have ⟨f, g⟩ := b.exists_eq_range (closure_nonempty_iff.1 (n.mono c))
    refine (w (e.symm f)).mono fun i o => ?_
    by_contra q
    exact y i (mem_biUnion (x := e.symm f) (by simpa [← g] using ⟨not_lt.1 q, u.mono a⟩) (by simpa [← g] using c o))
  let D (s : ℝ) := range fun n : ℕ => ((n : ℝ), s * n)
  let S := range x ∪ (D 1 ∪ D (-1))
  have W T (l : T ⊆ S) u : T.Countable := (((K T u).image x).union ((countable_range _).union (countable_range _))).mono fun p o => (l o).imp_left (by grind)
  have I s : (D s).Infinite := infinite_range_of_injective fun a b h => by simpa using congr($h.1)
  have Q s : ∀ p ∈ D s, ∀ q ∈ D s, p ≠ q → p.1 ≠ q.1 ∧ (q.2 - p.2) / (q.1 - p.1) = s := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
    grind
  refine ⟨S, fun c => ?_, fun T l u => W T l (B 1 (by simp) fun p a q b => ?_), fun T l u => W T l (B (-1) (by simp) fun p a q b => ?_),
    ⟨D 1, by grind, I _, countable_range _, by grind [UpMonotone]⟩, ⟨D (-1), by grind, I _, countable_range _, fun p a q b c => .inr ((Q _ p a q b c).2 ▸ by simp)⟩⟩
  · have := countable_univ_iff.1 ((c.biUnion fun p _ => K {p} (B 1 (by simp) (by simp))).mono fun i _ => by simp [S])
    simpa using mk_le_aleph0 (α := (ℵ₁).ord.ToType)
  · by_cases o : p = q
    · simp [o]
    simpa using mul_nonneg_iff.2 (div_nonneg_iff.1 (u p a q b o).2)
  · by_cases o : p = q
    · simp [o]
    obtain o | o := u p a q b o
    · simp [o]
    simpa using (mul_neg_iff.2 (div_neg_iff.1 o)).le
