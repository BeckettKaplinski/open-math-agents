import OMAStatements.S_oeis_a362559

/- Gus Wiseman's partition conjecture, OEIS A362559.
   First Lean proof and complementary-weight identity: PR #10094.
   Reindexing by reflection gives the identity for arbitrary complementary weights. -/
open OMA.S_oeis_a362559

private def weighted (w : ℕ → ℕ) (y : List ℕ) :=
  ∑ i : Fin y.length, w i.val * y[i.val]

private theorem complementary (y : List ℕ) (w : ℕ → ℕ) (c : ℕ)
    (hc : ∀ i : Fin y.length, w i.val + w i.rev.val = c) :
    weighted w y + weighted w y.reverse = c * y.sum := by
  have reflection : weighted w y.reverse = ∑ i : Fin y.length, w i.rev.val * y[i.val] := by
    refine Fintype.sum_equiv (.trans (finCongr (by simp)) Fin.revPerm) _ _ fun i => ?_
    simp [Fin.val_rev]
    grind
  rw [reflection, weighted, ← Finset.sum_add_distrib]
  simp only [← Nat.add_mul, hc, ← Finset.mul_sum]
  simp

theorem OMA.solution : type_of% @OMA.S_oeis_a362559.main := by
  intro n y _ hy
  have h : weightedSum y + weightedSum y.reverse = (y.length + 1) * n := by
    rw [← hy.2.2]
    exact complementary y (· + 1) _ (fun i => by simp only [Fin.val_rev]; omega)
  have hd : n ∣ weightedSum y + weightedSum y.reverse := h ▸ dvd_mul_left _ _
  exact ⟨fun h₁ => (Nat.dvd_add_right h₁).mp hd, fun h₂ => (Nat.dvd_add_left h₂).mp hd⟩
