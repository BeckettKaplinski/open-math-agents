import OMAStatements.S_mo_72130

open OMA.S_mo_72130 Cardinal Set Ordinal

-- Nodes are pairs (rank i, bit), ordered by agreement of their comparison records with the dense points p j, j ≤ i.
-- A point x sends its record chain into a maximal chain M x; the fibres of (height, flag) inject into BranchesOfHeight,
-- so one fibre count bounds the size of L by κ * dedStar κ = dedStar κ (κ ≤ dedStar κ comes from an antichain).
theorem OMA.solution : type_of% @OMA.S_mo_72130.main := by
  intro κ k
  refine not_lt_of_ge (csSup_le' ?_)
  rintro _ ⟨L, _, _, _, D, d, c, rfl⟩
  have B (T) [PartialOrder T] (t : IsOrderTree T) (m : #T = κ) h : #(BranchesOfHeight T h) ≤ dedStar κ :=
    le_csSup ⟨2 ^ κ, by rintro _ ⟨A, _, _, rfl, o, rfl⟩; exact (mk_subtype_le _).trans_eq mk_set⟩ ⟨T, _, t, m, h, rfl⟩
  have K : κ ≤ dedStar κ := by
    let _ : PartialOrder κ.out := { le := Eq, le_refl := .refl, le_trans := fun _ _ _ => .trans, le_antisymm := fun _ _ h _ => h }
    refine (mk_out κ).symm.trans_le (.trans (mk_le_of_injective (f := fun t => ⟨{t}, ⟨.singleton, fun s h i => i.antisymm fun a j =>
      (h.total j (i rfl)).elim id .symm⟩, Subsingleton.isWellOrder _, @type_eq_one_of_unique _ _ (Subsingleton.isWellOrder _) _ _⟩) fun a b h => by simpa using congr($h.1)) (B κ.out (fun t => ?_) (mk_out κ) 1))
    have : IsEmpty (Iio t) := ⟨fun ⟨_, h⟩ => h.ne (show _ ≤ t from h.le)⟩
    exact Subsingleton.isWellOrder _
  let I := κ.ord.ToType
  obtain ⟨p, rfl⟩ : ∃ p : I → L, range p = D :=
    have ⟨e⟩ := Cardinal.eq.1 ((mk_ord_toType κ).trans c.symm)
    ⟨fun i => e i, (e.surjective.range_comp _).trans Subtype.range_coe⟩
  obtain ⟨T, ⟨q⟩⟩ : ∃ T, Nonempty (T ≃ I × Bool) := ⟨_, ⟨.refl _⟩⟩
  let P a j := p j < p (q a).1 ∨ j = (q a).1 ∧ (q a).2
  let _ : PartialOrder T := {
    le a b := (q a).1 ≤ (q b).1 ∧ ∀ j ≤ (q a).1, P a j ↔ P b j
    le_refl a := ⟨le_rfl, fun _ _ => .rfl⟩
    le_trans a b c h k := ⟨h.1.trans k.1, fun j i => (h.2 j i).trans (k.2 j (i.trans h.1))⟩
    le_antisymm a b h k := q.injective (by
      have e := h.1.antisymm k.1
      have := h.2 _ le_rfl
      simp [P, e] at this
      exact Prod.ext e this) }
  have C (Q : I → Prop) : IsChain (· ≤ ·) {a | ∀ j ≤ (q a).1, P a j ↔ Q j} := fun a h b k _ =>
    (le_total (q a).1 (q b).1).imp (fun i => ⟨i, fun j l => (h j l).trans (k j (l.trans i)).symm⟩)
      fun i => ⟨i, fun j l => (k j l).trans (h j (l.trans i)).symm⟩
  have O a b (h : a ≤ b) (i : (q b).1 ≤ (q a).1) : b ≤ a := ⟨i, fun x y => (h.2 x (y.trans i)).symm⟩
  let W s (h : IsChain (· ≤ ·) s) : ((· < ·) : s → s → Prop) ↪r ((· < ·) : I → I → Prop) := ⟨⟨fun a => (q a).1, fun a b i =>
    Subtype.ext ((h.total a.2 b.2).elim (fun j => j.antisymm (O _ _ j i.ge)) fun j => .symm (j.antisymm (O _ _ j i.le)))⟩,
    fun {a b} => ⟨fun i => ((h.total a.2 b.2).resolve_right fun j => j.1.not_gt i).lt_of_not_ge fun j : b.1 ≤ a.1 => j.1.not_gt i,
      fun i : a.1 < b.1 => i.le.1.lt_of_not_ge fun e => i.not_ge (O _ _ i.le e)⟩⟩
  choose M m c using fun x => (C (p · < x)).exists_maxChain
  have w x := (W _ (m x).1).isWellOrder
  let J := (κ.ord + 1).ToType
  let H x : J := ToType.mk ⟨type ((· < ·) : M x → M x → Prop), Order.lt_add_one_iff.2 ((W _ (m x).1).ordinal_type_le.trans_eq (type_toType _))⟩
  have S x y (e : M x = M y) (f : (∃ z < x, ∀ i, p i < z ↔ p i < x) ↔ ∃ z < y, ∀ i, p i < z ↔ p i < y) : ¬ x < y := by
    intro l
    by_cases h : ∃ i, x ≤ p i ∧ p i < y
    · obtain ⟨i, ⟨a, b⟩, n⟩ := wellFounded_lt.has_min {i | x ≤ p i ∧ p i < y} h
      replace n j (h : j < i) k := n j k h
      have u : q.symm (i, false) ∈ M x := c x fun j h => by
        simp [P] at *
        grind
      have v : q.symm (i, true) ∈ M y := c y fun j h => by
        simp [P] at *
        grind
      rcases (m y).1.total (e ▸ u) v with ⟨_, h⟩ | ⟨_, h⟩ <;> simpa [P] using h i
    · have g i : p i < x ↔ p i < y := by grind
      obtain ⟨z, a, b⟩ := f.2 ⟨x, l, g⟩
      obtain ⟨i, u, v⟩ := d.exists_mem_open isOpen_Ioo ⟨x, a, l⟩
      grind
  have A := k.trans K
  refine (mk_le_mk_mul_of_mk_preimage_le (fun x => (H x, ∃ z < x, ∀ i, p i < z ↔ p i < x)) fun b => .trans (mk_le_of_injective
    (f := fun x => ⟨M x, m x, w x, by obtain ⟨x, rfl⟩ := x; simp [H]⟩) ?_) (B T (fun t => (W _ ((C (P t)).mono fun a (h : a < t) => h.le.2)).isWellOrder)
      ((mk_congr q).trans (by simpa [I] using mul_eq_left k (ofNat_le_aleph0.trans k) two_ne_zero)) b.1.toOrd)).trans (mul_le_of_le A ?_ le_rfl)
  · rintro ⟨x, rfl⟩ ⟨y, e⟩ h
    have g := congr($h.1)
    have e := iff_of_eq congr($e.2)
    exact Subtype.ext (le_antisymm (not_lt.1 (S _ _ g.symm e)) (not_lt.1 (S _ _ g e.symm)))
  · simp [J]
    exact mul_le_of_le A (add_le_of_le A K (one_le_aleph0.trans A)) (ofNat_le_aleph0.trans A)
