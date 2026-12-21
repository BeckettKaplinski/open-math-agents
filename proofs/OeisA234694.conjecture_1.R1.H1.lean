import OMAReductions.R_OeisA234694_conjecture_1_R1

-- Credit: @dogaozden

-- A composite x > 1 has a prime factor at most √x, so cannot be coprime to ⌊√x⌋!.
private def cert (x : ℕ) : Bool := 1 < x && Nat.Coprime x x.sqrt.factorial

private theorem cert_prime {x : ℕ} (h : cert x) : x.Prime := by
  simp [cert] at h
  rw [Nat.coprime_factorial_iff (by omega)] at h
  by_contra hn
  exact h.2.not_ge (Nat.le_sqrt.mpr (by simpa [sq] using Nat.minFac_sq_le_self (by omega) hn))

private theorem cert_iff (x : ℕ) : cert x ↔ x.Prime := by
  refine ⟨cert_prime, fun h => ?_⟩
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h.one_lt, h.coprime_factorial_of_lt (Nat.sqrt_lt_self h.one_lt)⟩

private def tab := (List.range 2300).filter cert

private theorem nthP {i : ℕ} (hi : i < tab.length) :
    Nat.nth Nat.Prime i = tab.getD i 0 := by
  let p := fun x : ℕ => x < 2300 ∧ x.Prime
  let : DecidablePred p := fun x => inferInstanceAs (Decidable (x < 2300 ∧ x.Prime))
  have hf : (Set.ofPred p).Finite := (Set.finite_Iio 2300).subset fun x hx => hx.1
  have hs : hf.toFinset.sort = tab := by
    apply hf.toFinset.sortedLT_sort.eq_of_mem_iff
    · exact ((List.sortedLT_range 2300).pairwise.filter cert).sortedLT
    · intro x
      rw [Finset.mem_sort, Set.Finite.mem_toFinset]
      simp [tab, Set.ofPred, p, cert_iff]
      rfl
  rw [← hs, ← Nat.nth_eq_getD_sort hf]
  rw [← hs, Finset.length_sort] at hi
  have hm : p (Nat.nth p i) := Nat.nth_mem _ (fun _ => hi)
  have E : Nat.count Nat.Prime (Nat.nth p i) = i := by
    refine Eq.trans ?_ (Nat.count_nth_of_lt_card_finite hf hi)
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro x hx
    exact ⟨fun hp => ⟨(Finset.mem_range.mp hx).trans hm.1, hp⟩, And.right⟩
  exact (congrArg (Nat.nth Nat.Prime) E.symm).trans (Nat.nth_count hm.2)

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_OeisA234694_conjecture_1_R1.H1 := by
  have h : ∀ n ≤ 60, 9 < n → ∃ k < n, 1 ≤ k ∧ n - k - 1 < tab.length ∧
      let p := k + tab.getD (n - k - 1) 0
      p - 1 < tab.length ∧ cert p ∧ cert (tab.getD (p - 1) 0 - p + 1) := by decide +kernel
  intro n a b
  obtain ⟨k, u, v, hk, hp, p, q⟩ := h n b a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨k, Finset.mem_Ico.mpr ⟨v, u⟩, ?_⟩
  dsimp only
  rw [nthP hk, nthP hp, if_pos ⟨cert_prime p, cert_prime q⟩]
  exact Nat.zero_lt_one
