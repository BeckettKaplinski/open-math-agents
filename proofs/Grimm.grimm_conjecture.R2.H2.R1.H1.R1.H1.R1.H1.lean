import OMAReductions.R_Grimm_grimm_conjecture_R2_H2_R1_H1_R1_H1_R1

/-!
For starts between 8 and 300, eighteen successive prime bounds rule out
a run of k composites with 4n ≤ k². The choice of a three-element set is immaterial.
-/

-- Step Grimm.grimm_conjecture.R2.H2.R1.H1.R1.H1.R1.H1
-- Credit: @qwe75983

-- Cover a range of starting points by a single prime at its right endpoint.
private def Covered (lo : ℕ) : Prop :=
  ∀ n, lo ≤ n → n ≤ 300 → ∃ p : ℕ, n ≤ p ∧ (p - n)^2 < 4*n ∧ p.Prime

private theorem extendCover (p : ℕ) {lo : ℕ} 
 (tail : Covered (p + 1)) (hp : p.Prime := by norm_num) (h : (p - lo)^2 < 4*lo := by decide) : Covered lo := by
  intro n hlow hhigh
  by_cases hn : n ≤ p
  · have hc := Nat.pow_le_pow_left (Nat.sub_le_sub_left hlow p) 2
    exact ⟨p, hn, hc.trans_lt (h.trans_le (Nat.mul_le_mul_left _ hlow)), hp⟩
  · exact tail n (by omega) hhigh

private theorem cover_range : Covered 8 := by
  refine extendCover 13 ?_
  refine extendCover 19 ?_
  refine extendCover 23 ?_
  refine extendCover 31 ?_
  refine extendCover 43 ?_
  refine extendCover 53 ?_
  refine extendCover 67 ?_
  refine extendCover 83 ?_
  refine extendCover 101 ?_
  refine extendCover 113 ?_
  refine extendCover 131 ?_
  refine extendCover 151 ?_
  refine extendCover 173 ?_
  refine extendCover 199 ?_
  refine extendCover 227 ?_
  refine extendCover 257 ?_
  refine extendCover 283 ?_
  refine extendCover 317 ?_
  intro n hn hu
  omega

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro n k hn hn8 hk hcomp
  obtain ⟨p, hnp, hi, hp⟩ := cover_range n hn8 hn
  have hik : p - n < k := by
    by_contra! h
    exact (not_le.2 (hi.trans_le hk)) (Nat.pow_le_pow_left h 2)
  have hnot : ¬(n + (p - n)).Prime := (hcomp ⟨p - n, hik⟩).2
  rw [Nat.add_sub_of_le hnp] at hnot
  exact (hnot hp).elim
