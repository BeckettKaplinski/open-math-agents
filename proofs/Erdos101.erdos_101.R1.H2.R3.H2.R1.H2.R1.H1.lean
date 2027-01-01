import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1
import Mathlib

open EuclideanGeometry Finset
open scoped Classical

private lemma vl {p q z : ℝ²} (hpq : p ≠ q) (h0 : p 1 = q 1) : z ∈ line[ℝ, p, q] ↔ z 1 = p 1 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp [AffineMap.lineMap_apply, h0]
  · intro hz
    have h1 : q 0 - p 0 ≠ 0 := fun he => hpq (by
      ext i
      fin_cases i <;> [exact (sub_eq_zero.1 he).symm; exact h0])
    refine ⟨(z 0 - p 0) / (q 0 - p 0), ?_⟩
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply, h0, hz, h1]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro S A hA
  refine (mul_comm _ _).trans_le ((card_mul_le_card_mul
    (fun (L : AffineSubspace ℝ ℝ²) (z : ℝ²) => z ∈ L) (fun L hL => ?_) fun z hz =>
      card_le_one.2 fun L h1 M h2 => ?_).trans_eq (mul_one _))
  · refine (?_ : _ = 4).ge
    rw [← (hA L (mem_filter.1 hL).1).2, ← Set.ncard_coe_finset]
    congr 1
    ext
    simp [bipartiteAbove, and_comm]
  · simp only [bipartiteBelow, mem_filter] at h1 h2
    obtain ⟨⟨hL, p, -, q, -, hp, hq, hpq, h0⟩, hzL⟩ := h1
    obtain ⟨⟨hM, p', -, q', -, hp', hq', hpq', h0'⟩, hzM⟩ := h2
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hA L hL
    obtain ⟨⟨c, _, d, _, _, rfl⟩, _⟩ := hA M hM
    rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq] at hzL ⊢
    rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hp' hq' hpq'] at hzM ⊢
    have e := ((vl hpq h0).1 hzL).symm.trans ((vl hpq' h0').1 hzM)
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne ((vl hpq' h0').2 e)
      ((vl hpq' h0').2 (h0.symm.trans e)) hpq
