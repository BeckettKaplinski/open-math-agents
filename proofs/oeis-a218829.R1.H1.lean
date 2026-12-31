import OMAReductions.R_oeis_a218829_R1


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



private def tab := (List.range 18000).filter cert

private theorem nthP {i : ℕ} (hi : i < tab.length) :
    Nat.nth Nat.Prime i = tab.getD i 0 := by
  let p := fun x : ℕ => x < 18000 ∧ x.Prime
  let : DecidablePred p := fun x => inferInstanceAs (Decidable (x < 18000 ∧ x.Prime))
  have hf : (Set.ofPred p).Finite := (Set.finite_Iio 18000).subset fun x hx => hx.1
  have hs : hf.toFinset.sort = tab := by
    apply hf.toFinset.sortedLT_sort.eq_of_mem_iff
    · exact ((List.sortedLT_range 18000).pairwise.filter cert).sortedLT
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


open OMA.S_oeis_a218829

private def pAt (m : ℕ) := tab.getD (m - 1) 0

private def countAt (n : ℕ) :=
  ((Finset.Ioo 0 n).filter fun k => cert (pAt k + 2) ∧ cert (pAt (pAt (n - k)) + 2)).card

set_option maxRecDepth 40000 in
private theorem certs : 1987 ≤ tab.length ∧ (∀ m ≤ 299, pAt m ≤ 1987) ∧
    ∀ n ≤ 300, 2 < n →
      0 < countAt n ∧ (countAt n = 1 ↔ n ∈ ({3, 22, 25, 38, 101, 273} : Finset ℕ)) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a218829_R1.H1 := by
  intro n lo hi
  obtain ⟨hl, hb, hc⟩ := certs
  have E (m : ℕ) (hm : m ≤ 1987) : prime m = pAt m := nthP (by omega : m - 1 < tab.length)
  have A : a n = countAt n := by
    unfold a countAt
    congr 1
    apply Finset.filter_congr
    intro k hk
    rw [Finset.mem_Ioo] at hk
    rw [E k (by omega), E (n-k) (by omega), E _ (hb (n-k) (by omega)), cert_iff, cert_iff]
  rw [A]
  exact hc n hi lo
