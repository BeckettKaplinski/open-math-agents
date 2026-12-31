import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3_H3_R3

/-! Translate least representatives into the interval from 1 to p. -/
-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R3.H3.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R3.H3.R3
-- Credit: @PythonProgrammer77
-- H1 := ∀ k p : ℕ, 2 ≤ k → 0 < p → ∀ E : Finset (ZMod p), (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) → E.card ≤ Erdos142.r k p

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3_H3_R3.H1 := by
  intro k p hk hp E he
  let _ : NeZero p := ⟨hp.ne'⟩
  let S := E.image (fun x => x.val + 1)
  have card : S.card = E.card :=
    Finset.card_image_of_injective _ (fun _ _ h => ZMod.val_injective p (Nat.add_right_cancel h))
  have sub : S ⊆ Finset.Icc 1 p := by
    intro n hn
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, ZMod.val_lt x⟩
  have free : (S : Set ℕ).IsAPOfLengthFree k := by
    rintro T hT ⟨a,d,ht,hs⟩
    have mem (i : ℕ) (hi : i < k) : a + i*d ∈ S := by
      apply hT
      rw [hs]
      exact ⟨i, ENat.natCast_lt_natCast.mpr hi, by simp⟩
    have hd : d ≠ 0 := by
      intro h
      subst d
      have small : ENat.card T ≤ 1 := by
        apply (ENat.card_le_one_iff_subsingleton _).mpr
        have same (x : T) : x.val = a := by
          have hx := (Set.ext_iff.mp hs x.val).mp x.property
          obtain ⟨i,_,e⟩ := hx
          simpa using e.symm
        exact ⟨fun x y => Subtype.ext ((same x).trans (same y).symm)⟩
      rw [ht] at small
      exact (not_le_of_gt (ENat.natCast_lt_natCast.mpr (show 1 < k by omega))) small
    have ha := Finset.mem_Icc.mp (sub (mem 0 (by omega)))
    have hb := Finset.mem_Icc.mp (sub (mem 1 (by omega)))
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at ha hb
    exfalso
    apply he
    refine ⟨(a : ZMod p)-1,d,?_,?_⟩
    · intro h
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) ((ZMod.natCast_eq_zero_iff d p).mp h)
      omega
    · intro i hi
      obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp (mem i hi)
      have e := congrArg (fun n : ℕ => (n : ZMod p)) eq
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val] at e
      rwa [show (a : ZMod p) - 1 + i * d = x by linear_combination -e]
  rw [← card]
  refine le_csSup ?_ ⟨S,sub,free,rfl⟩
  refine ⟨(Finset.Icc 1 p).card, ?_⟩
  rintro _ ⟨U,hu,_,rfl⟩
  exact Finset.card_le_card hu
