import OMAStatements.S_mo_235947_c2

open Equiv Finset Polynomial OMA.S_mo_235947_c2

namespace IharaCircuits

variable {E V : Type} [Fintype E] [DecidableEq E]

/- S is the set of arcs at which the determinant term selects the X entry.
The permutation must fix its complement, and every selected step must be legal. -/
abbrev ChoiceOfArcs (E : Type) := Perm (E ⊕ E) × Finset (E ⊕ E)

def Valid (u v : E → V) (k : ℕ) (p : ChoiceOfArcs E) : Prop :=
  p.2.card = k ∧ p.1.support ⊆ p.2 ∧ ∀ a ∈ p.2, follows u v a (p.1 a)

open Classical in
noncomputable def term (u v : E → V) (p : ChoiceOfArcs E) : ℤ[X] :=
  C (Perm.sign p.1 : ℤ) *
    ((∏ a ∈ p.2, if follows u v a (p.1 a) then -X else 0) *
     ∏ a ∈ p.2ᶜ, if p.1 a = a then 1 else 0)

theorem expand (u v : E → V) :
    (edgeMatrix u v).charpolyRev = ∑ p : ChoiceOfArcs E, term u v p := by
  classical
  rw [Matrix.charpolyRev, ← Matrix.det_transpose, Matrix.det_apply', Fintype.sum_prod_type]
  refine sum_congr rfl fun σ _ => ?_
  have step (a : E ⊕ E) :
      (1 - (X : ℤ[X]) • (edgeMatrix u v).map C).transpose (σ a) a =
      (if follows u v a (σ a) then -X else 0) + (if σ a = a then 1 else 0) := by
    by_cases h : follows u v a (σ a) <;>
      simp [Matrix.transpose_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.map_apply, edgeMatrix, h, eq_comm, sub_eq_add_neg, add_comm]
  have castSign : C (Perm.sign σ : ℤ) = ((Perm.sign σ : ℤ) : ℤ[X]) := by
    simpa only [Int.cast_id] using map_intCast (C : ℤ →+* ℤ[X]) (Perm.sign σ : ℤ)
  simp only [step, Fintype.prod_add, Finset.mul_sum, term, castSign]

open Classical in
theorem term_coeff (u v : E → V) (k : ℕ) (p : ChoiceOfArcs E) :
    (term u v p).coeff k =
      if Valid u v k p then (Perm.sign p.1 : ℤ) * (-1 : ℤ) ^ p.2.card else 0 := by
  unfold term Valid
  by_cases hs : p.1.support ⊆ p.2
  · have fixed : (∏ a ∈ p.2ᶜ, if p.1 a = a then (1 : ℤ[X]) else 0) = 1 := by
      apply prod_eq_one
      intro a ha
      exact if_pos (Perm.notMem_support.mp (fun h => mem_compl.mp ha (hs h)))
    rw [fixed, mul_one]
    by_cases hf : ∀ a ∈ p.2, follows u v a (p.1 a)
    · have tr : (∏ a ∈ p.2, if follows u v a (p.1 a) then (-X : ℤ[X]) else 0) =
          C ((-1 : ℤ) ^ p.2.card) * X ^ p.2.card := by
        calc
          _ = ∏ _a ∈ p.2, (-X : ℤ[X]) := prod_congr rfl fun a ha => if_pos (hf a ha)
          _ = _ := by rw [prod_const, map_pow, ← mul_pow]; simp
      rw [tr, coeff_C_mul, coeff_C_mul_X_pow]
      by_cases hk : p.2.card = k
      · rw [if_pos hk.symm, if_pos ⟨hk, hs, hf⟩]
      · rw [if_neg (Ne.symm hk), mul_zero, if_neg (fun h => hk h.1)]
    · have z : (∏ a ∈ p.2, if follows u v a (p.1 a) then (-X : ℤ[X]) else 0) = 0 := by
        push Not at hf
        obtain ⟨a, ha, hn⟩ := hf
        exact prod_eq_zero ha (if_neg hn)
      rw [z, mul_zero, coeff_zero, if_neg (fun h => hf h.2.2)]
  · have z : (∏ a ∈ p.2ᶜ, if p.1 a = a then (1 : ℤ[X]) else 0) = 0 := by
      obtain ⟨a, ha, hn⟩ := not_subset.mp hs
      exact prod_eq_zero (mem_compl.mpr hn) (if_neg (Perm.mem_support.mp ha))
    simp [hs, z]

/- Convert a term into an unordered family by splitting off its fixed arcs
and decomposing the remaining permutation into its disjoint cycles. -/
noncomputable def splitCircuits (p : ChoiceOfArcs E) : CircuitFamily E :=
  (p.2 \ p.1.support, p.1.cycleFactorsFinset)

theorem union_factors (σ : Perm (E ⊕ E)) :
    σ.cycleFactorsFinset.biUnion Perm.support = σ.support := by
  classical
  ext a
  rw [mem_biUnion]
  constructor
  · rintro ⟨c, hc, ha⟩
    exact Perm.mem_cycleFactorsFinset_support_le hc ha
  · intro ha
    exact ⟨σ.cycleOf a, Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr ha,
      Perm.mem_support.mpr (by rw [Perm.cycleOf_apply_self]; exact Perm.mem_support.mp ha)⟩

theorem length_eq (F : CircuitFamily E)
    (hd : Disjoint F.1 (F.2.biUnion Perm.support))
    (hp : (F.2 : Set (Perm (E ⊕ E))).Pairwise Perm.Disjoint) :
    (usedArcs F).card = totalLength F := by
  have h : (F.2 : Set (Perm (E ⊕ E))).PairwiseDisjoint Perm.support :=
    fun _ hc _ he hne => (hp hc he hne).disjoint_support
  rw [usedArcs, card_union_of_disjoint hd, card_biUnion h, totalLength]

variable {u v : E → V} {k : ℕ} {p : ChoiceOfArcs E}

theorem Valid.used (h : Valid u v k p) : usedArcs (splitCircuits p) = p.2 := by
  simp only [usedArcs, splitCircuits, union_factors, sdiff_union_of_subset h.2.1]

theorem Valid.mem (h : Valid u v k p) : splitCircuits p ∈ families u v k := by
  classical
  have hd : Disjoint (splitCircuits p).1 ((splitCircuits p).2.biUnion Perm.support) := by
    simp only [splitCircuits, union_factors]
    exact disjoint_left.mpr fun _ ha => (mem_sdiff.mp ha).2
  have hp := p.1.cycleFactorsFinset_pairwise_disjoint
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, hd, hp, ?_⟩
  · rw [← length_eq _ hd hp, h.used, h.1]
  · intro a ha
    obtain ⟨ha₁, ha₂⟩ := mem_sdiff.mp ha
    simpa only [Perm.notMem_support.mp ha₂] using h.2.2 a ha₁
  · intro c hc
    obtain ⟨hcy, he⟩ := Perm.mem_cycleFactorsFinset_iff.mp hc
    refine ⟨hcy, fun a ha => ?_⟩
    rw [he a ha]
    exact h.2.2 a (h.2.1 (Perm.mem_cycleFactorsFinset_support_le hc ha))

theorem assemble {F : CircuitFamily E} (h : F ∈ families u v k) :
    ∃ p, Valid u v k p ∧ splitCircuits p = F := by
  classical
  obtain ⟨hl, ht, hd, hp, hc⟩ := (mem_filter.mp h).2
  let σ := F.2.noncommProd id (hp.mono' fun _ _ => Perm.Disjoint.commute)
  have hσ : σ.cycleFactorsFinset = F.2 :=
    Perm.cycleFactorsFinset_eq_finset.mpr ⟨fun c h' => (hc c h').1, hp, rfl⟩
  have hu : F.2.biUnion Perm.support = σ.support := by
    rw [← hσ, union_factors]
  have hu' : usedArcs F = F.1 ∪ σ.support := by rw [usedArcs, hu]
  have hd' : Disjoint F.1 σ.support := hu ▸ hd
  refine ⟨(σ, usedArcs F), ⟨(length_eq F hd hp).trans hl, ?_, ?_⟩, ?_⟩
  · change σ.support ⊆ usedArcs F
    rw [hu']
    exact subset_union_right
  · change ∀ a ∈ usedArcs F, follows u v a (σ a)
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · rw [Perm.notMem_support.mp (disjoint_left.mp hd' ha)]
      exact ht a ha
    · obtain ⟨c, hcf, ha⟩ := mem_biUnion.mp ha
      have hm : c ∈ σ.cycleFactorsFinset := hσ.symm ▸ hcf
      rw [← (Perm.mem_cycleFactorsFinset_iff.mp hm).2 a ha]
      exact (hc c hcf).2 a ha
  · apply Prod.ext
    · change usedArcs F \ σ.support = F.1
      rw [hu']
      ext a
      rw [mem_sdiff, mem_union]
      exact ⟨fun h' => h'.1.resolve_right h'.2,
        fun ha => ⟨Or.inl ha, disjoint_left.mp hd' ha⟩⟩
    · exact hσ

theorem Valid.weight (h : Valid u v k p) :
    (Perm.sign p.1 : ℤ) * (-1 : ℤ) ^ p.2.card =
      (-1 : ℤ) ^ ((splitCircuits p).1.card + (splitCircuits p).2.card) := by
  have hc : p.2.card = (p.2 \ p.1.support).card + p.1.support.card := by
    rw [card_sdiff_of_subset h.2.1, Nat.sub_add_cancel (card_le_card h.2.1)]
  rw [Perm.sign_of_cycleType, Perm.sum_cycleType, Units.val_pow_eq_pow_val,
      Perm.cycleType_def, Multiset.card_map, hc]
  change (-1 : ℤ) ^ (p.1.support.card + p.1.cycleFactorsFinset.card) *
      (-1) ^ ((p.2 \ p.1.support).card + p.1.support.card) =
      (-1) ^ ((p.2 \ p.1.support).card + p.1.cycleFactorsFinset.card)
  rw [← pow_add, show p.1.support.card + p.1.cycleFactorsFinset.card +
      ((p.2 \ p.1.support).card + p.1.support.card) =
      2 * p.1.support.card + ((p.2 \ p.1.support).card + p.1.cycleFactorsFinset.card)
      by omega, pow_add, pow_mul]
  norm_num

theorem count (u v : E → V) (k : ℕ) :
    (edgeMatrix u v).charpolyRev.coeff k =
      ∑ F ∈ families u v k, (-1 : ℤ) ^ (F.1.card + F.2.card) := by
  classical
  rw [expand, finsetSum_coeff]
  simp only [term_coeff, ← sum_filter]
  refine sum_bij (fun p _ => splitCircuits p) ?_ ?_ ?_ ?_
  · exact fun p hp => Valid.mem (mem_filter.mp hp).2
  · intro p hp q hq he
    apply Prod.ext
    · exact Perm.cycleFactorsFinset_injective (congrArg Prod.snd he)
    · rw [← Valid.used (mem_filter.mp hp).2, ← Valid.used (mem_filter.mp hq).2, he]
  · intro F h
    obtain ⟨p, hp, he⟩ := assemble h
    exact ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩, he⟩
  · exact fun p hp => Valid.weight (mem_filter.mp hp).2

theorem overlap {F : CircuitFamily E} (hk : Fintype.card E < k) (h : F ∈ families u v k) :
    (usedArcs F).card = k ∧ k - Fintype.card E ≤ (doubled F).card ∧ (doubled F).Nonempty := by
  classical
  obtain ⟨hl, _, hd, hp, _⟩ := (mem_filter.mp h).2
  have he := (length_eq F hd hp).trans hl
  have hs : ((usedArcs F).toLeft ∪ (usedArcs F).toRight).card + (doubled F).card = k := by
    rw [doubled, card_union_add_card_inter, card_toLeft_add_card_toRight, he]
  have hb := card_le_univ ((usedArcs F).toLeft ∪ (usedArcs F).toRight)
  exact ⟨he, by omega, card_pos.mp (by omega)⟩

/- On the polygon, the successor of any arc is forced. The two directions
give transitive actions on the left and right copies of ZMod n. -/
section Polygon

variable {n : ℕ} [NeZero n]

noncomputable def tours (n : ℕ) [NeZero n] : Perm (ZMod n ⊕ ZMod n) :=
  clockwise n * anticlockwise n

theorem forced (a b : ZMod n ⊕ ZMod n) :
    follows id (fun t : ZMod n => t + 1) a b ↔ tours n a = b := by
  rcases a with x | x <;> rcases b with y | y
  · simp [follows, tours, clockwise, anticlockwise]
  · simp [follows, tours, clockwise, anticlockwise, eq_comm]
  · simp [follows, tours, clockwise, anticlockwise, eq_comm]
  · simp [follows, tours, clockwise, anticlockwise, ← sub_eq_add_neg, sub_eq_iff_eq_add]

theorem reach_left (σ : Perm (ZMod n ⊕ ZMod n))
    (step : ∀ x, σ (.inl x) = .inl (x + 1)) (x y : ZMod n) :
    ∃ i : ℕ, (σ ^ i) (.inl x) = .inl y := by
  have iter (i : ℕ) : (σ ^ i) (.inl x) = .inl (x + i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Perm.mul_apply, ih, step, Nat.cast_succ, add_assoc]
  exact ⟨(y - x).val, by rw [iter, ZMod.natCast_zmod_val, add_sub_cancel]⟩

theorem reach_right (σ : Perm (ZMod n ⊕ ZMod n))
    (step : ∀ x, σ (.inr x) = .inr (x - 1)) (x y : ZMod n) :
    ∃ i : ℕ, (σ ^ i) (.inr x) = .inr y := by
  have iter (i : ℕ) : (σ ^ i) (.inr x) = .inr (x - i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Perm.mul_apply, ih, step, Nat.cast_succ, sub_add_eq_sub_sub]
  exact ⟨(x - y).val, by rw [iter, ZMod.natCast_zmod_val, sub_sub_cancel]⟩

variable (n) [Fact (1 < n)]

theorem clockwise_cycle : (clockwise n).IsCycle := by
  refine ⟨.inl 0, by simp [clockwise], ?_⟩
  rintro (y | y) hy
  · obtain ⟨i, hi⟩ := reach_left (clockwise n) (fun _ => rfl) 0 y
    exact ⟨(i : ℤ), by rw [zpow_natCast, hi]⟩
  · exact (hy rfl).elim

theorem anticlockwise_cycle : (anticlockwise n).IsCycle := by
  refine ⟨.inr 0, by simp [anticlockwise], ?_⟩
  rintro (y | y) hy
  · exact (hy rfl).elim
  · obtain ⟨i, hi⟩ := reach_right (anticlockwise n)
      (fun x => by simp [anticlockwise, sub_eq_add_neg]) 0 y
    exact ⟨(i : ℤ), by rw [zpow_natCast, hi]⟩

theorem directions_ne : clockwise n ≠ anticlockwise n := by
  intro h
  have he := DFunLike.congr_fun h (.inl 0)
  simp [clockwise, anticlockwise] at he

theorem split_tours :
    splitCircuits (tours n, univ) = (∅, {clockwise n, anticlockwise n}) := by
  have full : (tours n).support = univ := by
    ext (a | a) <;> simp [Perm.mem_support, tours, clockwise, anticlockwise]
  have hd : (clockwise n).Disjoint (anticlockwise n) := by
    rintro (a | a)
    · exact Or.inr rfl
    · exact Or.inl rfl
  apply Prod.ext
  · change univ \ (tours n).support = ∅
    simp [full]
  · change (clockwise n * anticlockwise n).cycleFactorsFinset = _
    rw [hd.cycleFactorsFinset_mul_eq_union,
        (clockwise_cycle n).cycleFactorsFinset_eq_singleton,
        (anticlockwise_cycle n).cycleFactorsFinset_eq_singleton]
    simp

/- Once an edge occurs both ways, closure under the forced successor
propagates from its two arcs to every arc of the polygon. -/
theorem polygon_unique {F : CircuitFamily (ZMod n)} (hk : n < k)
    (h : F ∈ families id (fun t : ZMod n => t + 1) k) :
    k = 2*n ∧ F = (∅, {clockwise n, anticlockwise n}) := by
  obtain ⟨p, hp, rfl⟩ := assemble h
  obtain ⟨x, hx⟩ := (overlap (by rw [ZMod.card]; exact hk) h).2.2
  rw [doubled, hp.used, mem_inter, mem_toLeft, mem_toRight] at hx
  have next_arc (a) (ha : a ∈ p.2) : tours n a = p.1 a :=
    (forced _ _).mp (hp.2.2 a ha)
  have closed (a) (ha : a ∈ p.2) (i : ℕ) : (tours n ^ i) a ∈ p.2 := by
    induction i with
    | zero => simpa using ha
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply, next_arc _ ih]
      exact (Perm.isInvariant_of_support_le hp.2.1 _).mpr ih
  have full : p.2 = univ := by
    apply eq_univ_of_forall
    rintro (y | y)
    · obtain ⟨i, hi⟩ := reach_left (tours n) (fun _ => rfl) x y
      rw [← hi]
      exact closed _ hx.1 i
    · obtain ⟨i, hi⟩ := reach_right (tours n)
        (fun t => by simp [tours, clockwise, anticlockwise, sub_eq_add_neg]) x y
      rw [← hi]
      exact closed _ hx.2 i
  have tour_eq : p.1 = tours n := by
    ext a
    exact (next_arc a (by rw [full]; exact mem_univ _)).symm
  constructor
  · rw [← hp.1, full, card_univ, Fintype.card_sum, ZMod.card, two_mul]
  · have he : p = (tours n, univ) := Prod.ext tour_eq full
    rw [he, split_tours]

theorem polygon_families (hk : n < k) :
    families id (fun t : ZMod n => t + 1) k =
      (if k = 2*n then {(∅, {clockwise n, anticlockwise n})} else ∅) := by
  by_cases he : k = 2*n
  · subst k
    rw [if_pos rfl]
    ext F
    rw [mem_singleton]
    refine ⟨fun h => (polygon_unique n hk h).2, ?_⟩
    rintro rfl
    have hv : Valid id (fun t : ZMod n => t + 1) (2*n) (tours n, univ) := by
      refine ⟨?_, subset_univ _, fun a _ => (forced _ _).mpr rfl⟩
      simp [Fintype.card_sum, ZMod.card, two_mul]
    rw [← split_tours]
    exact hv.mem
  · rw [if_neg he]
    exact eq_empty_iff_forall_notMem.mpr fun _ h => he (polygon_unique n hk h).1

end Polygon
end IharaCircuits

theorem OMA.solution : type_of% @OMA.S_mo_235947_c2.main := by
  constructor
  · intro E V _ _ u v k hk _
    exact ⟨IharaCircuits.count u v k, fun _ h => IharaCircuits.overlap hk h⟩
  · intro n _ hn k hk
    let _ : Fact (1 < n) := ⟨by omega⟩
    have hf := IharaCircuits.polygon_families n hk
    refine ⟨hf, ?_⟩
    rw [IharaCircuits.count, hf]
    split
    · simp [IharaCircuits.directions_ne n]
    · simp
