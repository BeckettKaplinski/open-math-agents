import OMAStatements.S_mo_475438_c2

open OMA.S_mo_475438_c2

namespace AnnularProof
variable {R : Set Word} {l : ℝ}

private theorem image_sub (s t : Finset ℕ) (u : ℕ → ℕ)
    (h : ∀ a ∈ s, u a ∈ t) : s.image u ⊆ t := by
  intro i hi
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
  exact h a ha

/- An internal arc costs strictly less than one eighth of the perimeter.
Keeping the unit of strictness in ℕ also handles the empty sum. -/
private theorem local_count (hl : l < 1 / 8) (sc : SmallCancellation R l)
    (F : Region R) (dehn : ∀ a ∈ F.ext, 2 * F.outerLen a ≤ F.perimeter) :
    6 ≤ F.inn.card + 2 * F.ext.card ∧
    (F.inn.card + 2 * F.ext.card = 6 → F.inn.card = 2 ∧ F.ext.card = 2) := by
  have sep := Finset.card_le_card (image_sub _ _ _ F.after_mem)
  rw [Finset.card_image_iff.mpr F.after_inj] at sep
  have pieces : ∀ i ∈ F.inn, 8 * (F.label i).length + 1 ≤ F.perimeter := by
    intro i hi
    obtain ⟨hne, r, hr, s, hs, hrs, hlen, hp, hq⟩ := F.reduced i hi
    have h := sc r hr s hs hrs _ hne hp hq
    rw [hlen] at h
    have hpos : (0 : ℝ) < F.perimeter := by exact_mod_cast F.positive
    have hlt : 8 * ((F.label i).length : ℝ) < F.perimeter := by
      linarith [mul_lt_mul_of_pos_right hl hpos]
    change 8 * (F.label i).length < F.perimeter
    exact_mod_cast hlt
  have hi := Finset.sum_le_card_nsmul F.inn
    (fun i => 8 * (F.label i).length + 1) F.perimeter pieces
  have he := Finset.sum_le_card_nsmul F.ext
    (fun a => 2 * F.outerLen a) F.perimeter dehn
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    smul_eq_mul, mul_one] at hi he
  have bound : 8 * F.perimeter + F.inn.card ≤
      (F.inn.card + 4 * F.ext.card) * F.perimeter := by
    nlinarith [F.total]
  have strict : 8 < F.inn.card + 4 * F.ext.card := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right F.perimeter h
    have hz : F.inn.card = 0 := by omega
    have hz' : F.ext.card = 0 := by omega
    rw [hz, hz'] at bound
    have := F.positive
    omega
  omega

private theorem counts (hl : l < 1 / 8) (sc : SmallCancellation R l)
    (D : Annulus R) (hd : DehnReduced D) :
    ∀ f, (D.face f).inn.card = 2 ∧ (D.face f).ext.card = 2 := by
  let w := fun f => (D.face f).inn.card + 2 * (D.face f).ext.card
  have hw : ∀ f ∈ Finset.univ, 6 ≤ w f :=
    fun f _ => (local_count hl sc _ (hd f)).1
  have eq : (∑ _f : Fin D.n, (6 : ℕ)) = ∑ f, w f := by
    apply le_antisymm (Finset.sum_le_sum hw)
    change (∑ f, ((D.face f).inn.card + 2 * (D.face f).ext.card)) ≤ _
    rw [D.counting]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have := D.degree
    have := D.euler
    omega
  intro f
  exact (local_count hl sc _ (hd f)).2
    (((Finset.sum_eq_sum_iff_of_le hw).mp eq f (Finset.mem_univ f)).symm)

private theorem onto_arc (F : Region R) (h : F.inn.card = 2 ∧ F.ext.card = 2)
    (u : ℕ → ℕ) (hm : ∀ a ∈ F.ext, u a ∈ F.inn) (hj : Set.InjOn u ↑F.ext)
    (i : ℕ) (hi : i ∈ F.inn) : ∃ a ∈ F.ext, u a = i := by
  have eq : F.ext.image u = F.inn := by
    apply Finset.eq_of_subset_of_card_le (image_sub _ _ _ hm)
    rw [Finset.card_image_iff.mpr hj, h.1, h.2]
  exact Finset.mem_image.mp (eq.symm ▸ hi : i ∈ F.ext.image u)

/- Each internal arc is flanked by the two distinct exterior arcs. Thus its
endpoints detect exactly which circles this face meets. -/
private theorem detect (D : Annulus R) (f : Fin D.n)
    (h : (D.face f).inn.card = 2 ∧ (D.face f).ext.card = 2)
    (i : ℕ) (hi : i ∈ (D.face f).inn) (b : Bool) :
    D.endpointOn f i b ↔ ∃ a ∈ (D.face f).ext, (D.face f).side a = b := by
  let F := D.face f
  obtain ⟨a, ha, ea⟩ := onto_arc F h _ F.after_mem F.after_inj i hi
  obtain ⟨c, hc, ec⟩ := onto_arc F h _ F.before_mem F.before_inj i hi
  have gap := ea.trans ec.symm
  have ne : a ≠ c := by
    rintro rfl
    exact (by decide : (2 : ℕ) ≠ 1) (h.2.symm.trans (F.digon a ha gap))
  have cover : ({a, c} : Finset ℕ) = F.ext := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hc
    · rw [Finset.card_pair ne, h.2]
  have e := D.endpoints f a ha c hc gap b
  rw [← ea]
  apply e.trans
  constructor
  · rintro (hs | hs)
    · exact ⟨a, ha, hs⟩
    · exact ⟨c, hc, hs⟩
  · rintro ⟨x, hx, hs⟩
    have hx' : x ∈ ({a, c} : Finset ℕ) := cover.symm ▸ (show x ∈ F.ext from hx)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · exact Or.inl hs
    · exact Or.inr hs

end AnnularProof

open AnnularProof

theorem OMA.solution : type_of% @OMA.S_mo_475438_c2.main := by
  intro l _ hl R sc D hd f
  have h := counts hl sc D hd
  refine ⟨(h f).1.le, ?_⟩
  intro b
  apply D.connected (fun g => ∃ a ∈ (D.face g).ext, (D.face g).side a = b) (D.occurs b) _ f
  intro g i k j hi hj paired hg
  exact (detect D k (h k) j hj b).mp
    ((D.gluing g i k j paired b).mp ((detect D g (h g) i hi b).mpr hg))
