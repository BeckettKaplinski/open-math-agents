import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1

-- Credit: @drdedge

open IsLocalRing

/- Lift arbitrary scalars and the whole augmentation ideal from generators.
No choice of lifts is required to preserve products or sums. -/

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro B S M _i0 _i1 _i2 _i3 J X Y ρ hg hx hy
  simp only [← Algebra.algebraMap_eq_smul_one] at hx hy ⊢
  have hall (a : S) : ∃ b, ρ b = algebraMap S (Module.End S M) a := by
    have ht : Subring.closure X ≤ ρ.range.comap (algebraMap S (Module.End S M)) :=
      Subring.closure_le.mpr (fun _ ha => hx _ ha)
    exact ht (show a ∈ Subring.closure X by rw [hg]; exact Subring.mem_top a)
  have hJ (a : S) (ha : a ∈ Ideal.span Y) :
      ∃ b ∈ J, ρ b = algebraMap S (Module.End S M) a := by
    induction ha using Submodule.span_induction with
    | mem x hx' => exact hy x hx'
    | zero => exact ⟨0, J.zero_mem, by rw [map_zero, map_zero]⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨b, hb, eb⟩ := ihx
      obtain ⟨c, hc, ec⟩ := ihy
      exact ⟨b + c, J.add_mem hb hc, by rw [map_add, map_add, eb, ec]⟩
    | smul x y _ ih =>
      obtain ⟨b, eb⟩ := hall x
      obtain ⟨c, hc, ec⟩ := ih
      exact ⟨b * c, J.mul_mem_left b hc, by rw [smul_eq_mul, map_mul, map_mul, eb, ec]⟩
  intro a
  by_cases ha : a ∈ Ideal.span Y
  · obtain ⟨b, hb, eb⟩ := hJ a ha
    exact ⟨b, eb, fun _ => hb⟩
  · obtain ⟨b, eb⟩ := hall a
    exact ⟨b, eb, fun h => (ha h).elim⟩
