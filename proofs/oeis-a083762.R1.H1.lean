import OMAReductions.R_oeis_a083762_R1

open OMA.S_oeis_a083762

private lemma sInf_eq_of {S : Set ℕ} {v : ℕ} (hv : v ∈ S) (hmin : ∀ d ∈ S, v ≤ d) :
    sInf S = v :=
  le_antisymm (Nat.sInf_le hv) (le_csInf ⟨v, hv⟩ hmin)

private lemma sr0 : seqRev 0 = [1] := by
  unfold seqRev
  have hs : sInf {m : ℕ | 0 < m ∧ Nat.Prime (10 * m + 1)} = 1 :=
    sInf_eq_of ⟨by omega, by norm_num⟩ (fun d hd => hd.1)
  rw [hs]

private lemma sr1 : seqRev 1 = [3, 1] := by
  conv_lhs => unfold seqRev
  dsimp only
  rw [sr0]
  have hc : concatList ([1] : List ℕ).reverse = 1 := by decide
  rw [hc]
  have hs : sInf {m : ℕ | 0 < m ∧ m ∉ ([1] : List ℕ) ∧ Nat.Prime (10 * concat10 1 m + 1)} = 3 := by
    refine sInf_eq_of ⟨by omega, by decide, ?_⟩ (fun d ⟨hd0, hnot, hpr⟩ => ?_)
    · have : concat10 1 3 = 13 := by decide
      rw [this]; norm_num
    · by_contra hlt
      have hc2 : d = 1 ∨ d = 2 := by omega
      rcases hc2 with rfl | rfl
      · exact hnot (by simp)
      · have : concat10 1 2 = 12 := by decide
        rw [this] at hpr; norm_num at hpr
  rw [hs]

private lemma sr2 : seqRev 2 = [2, 3, 1] := by
  conv_lhs => unfold seqRev
  dsimp only
  rw [sr1]
  have hc : concatList ([3, 1] : List ℕ).reverse = 13 := by decide
  rw [hc]
  have hs : sInf {m : ℕ | 0 < m ∧ m ∉ ([3, 1] : List ℕ) ∧ Nat.Prime (10 * concat10 13 m + 1)} = 2 := by
    refine sInf_eq_of ⟨by omega, by decide, ?_⟩ (fun d ⟨hd0, hnot, _⟩ => ?_)
    · have : concat10 13 2 = 132 := by decide
      rw [this]; norm_num
    · have hne1 : d ≠ 1 := fun h => hnot (by simp [h])
      omega
  rw [hs]

private lemma sr3 : seqRev 3 = [4, 2, 3, 1] := by
  conv_lhs => unfold seqRev
  dsimp only
  rw [sr2]
  have hc : concatList ([2, 3, 1] : List ℕ).reverse = 132 := by decide
  rw [hc]
  have hs : sInf {m : ℕ | 0 < m ∧ m ∉ ([2, 3, 1] : List ℕ) ∧ Nat.Prime (10 * concat10 132 m + 1)} = 4 := by
    refine sInf_eq_of ⟨by omega, by decide, ?_⟩ (fun d ⟨hd0, hnot, _⟩ => ?_)
    · have : concat10 132 4 = 1324 := by decide
      rw [this]; norm_num
    · by_contra hlt
      have hc3 : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases hc3 with rfl | rfl | rfl <;> exact hnot (by simp)
  rw [hs]

theorem OMA.solution : OMA.R_oeis_a083762_R1.H1 := by
  have ha0 : a 0 = 1 := by unfold a; rw [sr0]; rfl
  have ha1 : a 1 = 3 := by unfold a; rw [sr1]; rfl
  have ha2 : a 2 = 2 := by unfold a; rw [sr2]; rfl
  have ha3 : a 3 = 4 := by unfold a; rw [sr3]; rfl
  refine ⟨ha0, ha1, ha2, ha3, fun m hm1 hm4 => ?_⟩
  have hc : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨0, ha0⟩
  · exact ⟨2, ha2⟩
  · exact ⟨1, ha1⟩
  · exact ⟨3, ha3⟩
