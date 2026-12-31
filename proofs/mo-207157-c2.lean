import OMAStatements.S_mo_207157_c2

namespace OMA.S_mo_207157_c2
noncomputable section
variable {n : ℕ}

private def valAt (t : Finset (E n)) (w : E n → ℝ) (r : Row n) : ℝ :=
  (∑ v ∈ t, r.1 v * w v) + r.2

private lemma combine (t : Finset (E n)) (w : E n → ℝ) (r q : Row n) (a b : ℝ) :
    valAt t w (a • r + b • q) = a * valAt t w r + b * valAt t w q := by
  simp only [valAt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    mul_add, Finset.mul_sum, mul_assoc]
  ring

private lemma bounds (u : E n) (R : Finset (Row n)) (f : Row n → ℝ)
    (hz : ∀ r ∈ R, r.1 u = 0 → f r ≤ 0)
    (hp : ∀ r ∈ R, r.1 u < 0 → ∀ q ∈ R, 0 < q.1 u →
      q.1 u * f r + (-r.1 u) * f q ≤ 0) :
    ∃ z : ℝ, ∀ r ∈ R, r.1 u * z + f r ≤ 0 := by
  classical
  let L := R.filter fun r => r.1 u < 0
  let U := R.filter fun r => 0 < r.1 u
  let lo := fun r : Row n => f r / (-r.1 u)
  let hi := fun r : Row n => -f r / r.1 u
  have sep : ∃ z : ℝ, (∀ r ∈ L, lo r ≤ z) ∧ (∀ q ∈ U, z ≤ hi q) := by
    by_cases h : L.Nonempty
    · obtain ⟨r, hr, hm⟩ := L.exists_max_image lo h
      refine ⟨lo r, hm, ?_⟩
      obtain ⟨hrR, hrn⟩ := Finset.mem_filter.mp hr
      intro q hq
      obtain ⟨hqR, hqp⟩ := Finset.mem_filter.mp hq
      apply (div_le_div_iff₀ (neg_pos.mpr hrn) hqp).2
      linarith only [hp r hrR hrn q hqR hqp]
    by_cases k : U.Nonempty
    · obtain ⟨q, _, hm⟩ := U.exists_min_image hi k
      exact ⟨hi q, fun r hr => (h ⟨r, hr⟩).elim, hm⟩
    exact ⟨0, fun r hr => (h ⟨r, hr⟩).elim, fun q hq => (k ⟨q, hq⟩).elim⟩
  obtain ⟨z, hl, hu⟩ := sep
  refine ⟨z, fun r hr => ?_⟩
  rcases lt_trichotomy (r.1 u) 0 with hn | he | hpos
  · have h := (div_le_iff₀ (neg_pos.mpr hn)).1 (hl r (Finset.mem_filter.mpr ⟨hr, hn⟩))
    linarith only [h]
  · simpa [he] using hz r hr he
  · have h := (le_div_iff₀ hpos).1 (hu r (Finset.mem_filter.mpr ⟨hr, hpos⟩))
    linarith only [h]

private lemma step (u : E n) (R : Finset (Row n)) (t : Finset (E n)) (w : E n → ℝ) :
    (∀ r ∈ eliminate u R, valAt t w r ≤ 0) ↔
    ∃ z : ℝ, ∀ r ∈ R, r.1 u * z + valAt t w r ≤ 0 := by
  classical
  simp only [eliminate, Finset.forall_mem_union, Finset.mem_filter, and_imp,
    Finset.forall_mem_image, Finset.mem_product, combine]
  constructor
  · rintro ⟨hz, hp⟩
    apply bounds u R (valAt t w) hz
    intro r hr hn q hq hpos
    exact @hp (r, q) hr hn hq hpos
  · rintro ⟨z, h⟩
    constructor
    · intro r hr he
      simpa [he] using h r hr
    · rintro ⟨r, q⟩ hr hn hq hpos
      dsimp at *
      linarith only [mul_nonpos_of_nonneg_of_nonpos hpos.le (h r hr),
        mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hn.le) (h q hq)]

private lemma project (l : List (E n)) (hl : l.Nodup) (R : Finset (Row n)) :
    (∀ r ∈ l.foldl (fun A u => eliminate u A) R, r.2 ≤ 0) ↔
    ∃ w : E n → ℝ, ∀ r ∈ R, valAt l.toFinset w r ≤ 0 := by
  classical
  induction l generalizing R with
  | nil => simp [valAt]
  | cons u l ih =>
    obtain ⟨hu, hl⟩ := List.nodup_cons.mp hl
    have ht : u ∉ l.toFinset := by simpa using hu
    rw [List.foldl_cons, ih hl, List.toFinset_cons]
    simp only [step]
    constructor
    · rintro ⟨w, z, h⟩
      refine ⟨fun v => if v = u then z else w v, fun r hr => ?_⟩
      have he : (∑ v ∈ l.toFinset, r.1 v * (if v = u then z else w v)) =
          ∑ v ∈ l.toFinset, r.1 v * w v := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [if_neg (show v ≠ u from fun e => ht (e ▸ hv))]
      unfold valAt
      simp only [Finset.sum_insert ht, if_true, he, add_assoc]
      exact h r hr
    · rintro ⟨w, h⟩
      refine ⟨w, w u, fun r hr => ?_⟩
      simpa only [valAt, Finset.sum_insert ht, add_assoc] using h r hr

private lemma eqRows (s : Finset (E n)) (w : E n → ℝ) (A : Finset (Row n)) :
    (∀ r ∈ A, valAt s w r ≤ 0) ∧ (∀ r ∈ A, valAt s w (-r) ≤ 0) ↔
    ∀ r ∈ A, valAt s w r = 0 := by
  have neg (r : Row n) : valAt s w (-r) = -valAt s w r := by
    simp [valAt, neg_mul, Finset.sum_neg_distrib, add_comm]
  simp only [neg, neg_nonpos]
  exact ⟨fun ⟨h, k⟩ r hr => le_antisymm (h r hr) (k r hr),
    fun h => ⟨fun r hr => (h r hr).le, fun r hr => (h r hr).ge⟩⟩

private lemma start (s : Finset (E n)) (x : E n) (w : E n → ℝ) :
    (∀ r ∈ initial s x, valAt s w r ≤ 0) ↔
    (∀ v ∈ s, 0 ≤ w v) ∧ (∑ v ∈ s, w v) = 1 ∧ (∑ v ∈ s, w v • v) = x := by
  classical
  simp only [initial, Finset.forall_mem_union, Finset.forall_mem_image]
  rw [eqRows, Finset.forall_mem_insert, Finset.forall_mem_image]
  refine and_congr ?_ (and_congr ?_ ?_)
  · apply forall_congr'
    intro v
    apply forall_congr'
    intro hv
    simp [valAt, ite_mul, Finset.sum_ite_eq', hv]
  · simp [valAt, ← sub_eq_add_neg, sub_eq_zero]
  · rw [funext_iff]
    simp [valAt, ← sub_eq_add_neg, sub_eq_zero, Finset.sum_apply, mul_comm]

end
end OMA.S_mo_207157_c2

open OMA.S_mo_207157_c2

theorem OMA.solution : type_of% @OMA.S_mo_207157_c2.main := by
  classical
  constructor
  · intro n s _ x
    simp only [fromVertices, add_le_iff_nonpos_right, Finset.max'_le_iff,
      Finset.forall_mem_insert, le_refl, true_and, Finset.forall_mem_image]
    rw [project s.toList s.nodup_toList, Finset.toList_toFinset, Finset.mem_convexHull']
    exact exists_congr (start s x)
  · intro n m a b x
    let f := fun i => max 0 (a i x - b i)
    have hn : ∀ i ∈ Finset.univ, 0 ≤ f i := fun i _ => le_max_left _ _
    change 1 + (∑ i, f i) ≤ 1 ↔ _
    rw [add_le_iff_nonpos_right, show (∑ i, f i) ≤ 0 ↔ (∑ i, f i) = 0 from
      ⟨fun h => le_antisymm h (Finset.sum_nonneg hn), fun h => h.le⟩,
      Finset.sum_eq_zero_iff_of_nonneg hn]
    simp [f]
