import OMAReductions.R_opg_odd_incongruent_covering_systems_R3

private lemma geometric_bound (p n : ℕ) (hp : p.Prime) :
    (∑ j ∈ Finset.range n, (1 / (p : ℚ)) ^ j) < (p : ℚ) / (p - 1) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℚ) < p := zero_lt_one.trans hp1
  have hr : 1 / (p : ℚ) < 1 := (div_lt_one hp0).mpr hp1
  have hpos : (0 : ℚ) < p - 1 := sub_pos.mpr hp1
  have hmul : (p : ℚ) / (p - 1) * (1 / (p : ℚ) - 1) = -1 := by
    field_simp
    ring
  rw [geom_sum_eq hr.ne, div_lt_iff_of_neg (sub_neg.mpr hr), hmul]
  exact neg_lt_sub_iff_lt_add.mpr (by simpa using pow_pos (one_div_pos.mpr hp0) n)

theorem OMA.solution : OMA.R_opg_odd_incongruent_covering_systems_R3.H1 := by
  classical
  intro P S hprime hP hS
  have h1 : 1 ∉ S := fun h => (lt_irrefl 1) (hS 1 h).1
  let T := insert 1 S
  let E := T.sup fun m => P.sup fun p => m.factorization p
  let φ : ℕ → (∀ p ∈ P, ℕ) := fun m p _ => m.factorization p
  let B := P.pi fun _ => Finset.range (E + 1)
  let weight (f : ∀ p ∈ P, ℕ) :=
    ∏ p ∈ P.attach, (1 / (p.val : ℚ)) ^ f p.val p.property
  have hsub : T.image φ ⊆ B := by
    intro f hf
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hf
    apply Finset.mem_pi.mpr
    intro p hp
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := fun q => m.factorization q) hp).trans
      (Finset.le_sup (f := fun k : ℕ => P.sup fun q => k.factorization q) hm))
  /- Extending the product to P adds only factors with exponent zero. -/
  have reconstruct (m : ℕ) (hm : m ∈ T) :
      m = ∏ p ∈ P.attach, p.val ^ φ m p.val p.property := by
    have h : m ≠ 0 ∧ m.primeFactors ⊆ P := by
      rcases Finset.mem_insert.mp hm with rfl | hs
      · simp
      · exact ⟨(zero_lt_one.trans (hS m hs).1).ne', (hS m hs).2⟩
    refine (Nat.prod_primeFactors_pow_factorization h.1).trans ?_
    rw [Finset.prod_attach P (fun p => p ^ m.factorization p)]
    refine Finset.prod_subset h.2 fun p _ hp => ?_
    rw [Finsupp.notMem_support_iff.mp (show p ∉ m.factorization.support from hp), pow_zero]
  have hinj : Set.InjOn φ ↑T := by
    intro m hm k hk heq
    exact (reconstruct m hm).trans (by rw [heq, ← reconstruct k hk])
  have hw (m : ℕ) (hm : m ∈ T) : (1 : ℚ) / m = weight (φ m) := by
    unfold weight
    simp only [one_div, inv_pow, Finset.prod_inv_distrib]
    apply congrArg Inv.inv
    exact_mod_cast reconstruct m hm
  calc
    _ = ∑ m ∈ T, (1 : ℚ) / m := by simp [T, h1, add_comm]
    _ = ∑ f ∈ T.image φ, weight f := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl hw
    _ ≤ ∑ f ∈ B, weight f := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ => ?_
      exact Finset.prod_nonneg fun p _ => pow_nonneg (by positivity) _
    _ = ∏ p ∈ P, ∑ j ∈ Finset.range (E + 1), (1 / (p : ℚ)) ^ j :=
      (Finset.prod_sum P (fun _ => Finset.range (E + 1))
        (fun p j => (1 / (p : ℚ)) ^ j)).symm
    _ < _ := by
      refine Finset.prod_lt_prod_of_nonempty ?_ (fun p hp => geometric_bound p _ (hprime p hp)) hP
      intro p hp
      have hp0 : (0 : ℚ) < p := by exact_mod_cast (hprime p hp).pos
      exact Finset.sum_pos (fun j _ => pow_pos (one_div_pos.mpr hp0) j)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos E)⟩
