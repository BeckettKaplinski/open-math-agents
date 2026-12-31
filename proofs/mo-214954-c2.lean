import OMAStatements.S_mo_214954_c2

open OMA.S_mo_214954_c2

section
variable {α : Type} [Fintype α] [DecidableEq α] [Group α]

private theorem count_returns {d : ℕ} (hd : 0 < d) :
    returns (· * ·) (1 : α) d = Nat.card {g : α // orderOf g = d} := by
  classical
  have hw (i : α) (k : ℕ) : walk (· * ·) 1 i k = i ^ k := by
    induction k with
    | zero => simp [walk]
    | succ k ih => rw [walk, ih, pow_succ]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold returns
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, hw, orderOf_eq_iff hd]

private theorem no_masks [IsSimpleGroup α] :
    masks (· * ·) (1 : α) = 0 := by
  rw [masks, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro s _ ⟨he, hb, ht, hs, hr⟩
  let H : Subgroup α :=
    { carrier := ↑s
      one_mem' := he
      mul_mem' := fun {i j} hi hj => (hr i hi j).mpr hj
      inv_mem' := fun {i} hi => (hr i hi i⁻¹).mp (by simpa using he) }
  have hN : H.Normal := by
    constructor
    intro i hi g
    apply (hs (g * i) g⁻¹).mpr
    simpa using (show i ∈ s from hi)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H hN with h | h
  · apply hb
    ext i
    change i ∈ H ↔ _
    simp [h]
  · apply ht
    ext i
    change i ∈ H ↔ _
    simp [h]

private theorem simple_of_masks [Nontrivial α]
    (hm : masks (· * ·) (1 : α) = 0) : IsSimpleGroup α := by
  classical
  rw [masks, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hm
  constructor
  intro H hN
  let s := Finset.univ.filter fun i => i ∈ H
  have hs (i : α) : i ∈ s ↔ i ∈ H := by simp [s]
  by_cases hb : s = {1}
  · left
    ext i
    rw [← hs, hb]
    simp
  by_cases ht : s = Finset.univ
  · right
    ext i
    rw [← hs, ht]
    simp
  have swap (i j : α) (h : i * j ∈ H) : j * i ∈ H := by
    simpa [mul_assoc] using hN.conj_mem (i * j) h j
  exfalso
  apply hm (Finset.mem_univ s)
  refine ⟨(hs 1).mpr H.one_mem, hb, ht, ?_, ?_⟩
  · intro i j
    rw [hs, hs]
    exact ⟨swap i j, swap j i⟩
  · intro i hi j
    rw [hs, hs]
    exact H.mul_mem_cancel_left ((hs i).mp hi)

end

theorem OMA.solution : type_of% @OMA.S_mo_214954_c2.main := by
  classical
  intro n x _ _
  rw [score, Finset.card_pos]
  constructor
  · rintro ⟨G, gG, fG, sG, hcard, hx⟩
    let := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card] at hcard
    let f := (Fintype.equivFinOfCardEq hcard).symm
    let : Mul (Fin n) := f.mul
    let : Group (Fin n) := f.group
    let u : Fin n ≃* G := f.mulEquiv
    let : IsSimpleGroup (Fin n) := u.isSimpleGroup
    refine ⟨hcard ▸ Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial G),
      (1, (· * ·)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    refine ⟨one_mul, fun i => ⟨i⁻¹, inv_mul_cancel i⟩, mul_assoc, no_masks, ?_⟩
    intro d hd
    rw [hx d hd]
    refine (count_returns (α := Fin n) (Nat.pos_of_mem_divisors hd)).trans ?_
    exact Nat.card_congr (u.toEquiv.subtypeEquiv fun i => by
      change orderOf i = d ↔ orderOf (u i) = d
      rw [u.orderOf_eq])
  · rintro ⟨hn, ⟨e, a⟩, hp⟩
    obtain ⟨_, he, hi, ha, hm, hx⟩ := Finset.mem_filter.mp hp
    let : Mul (Fin n) := ⟨a⟩
    let : One (Fin n) := ⟨e⟩
    let : Inv (Fin n) := ⟨fun i => (hi i).choose⟩
    let : Group (Fin n) := Group.ofLeftAxioms ha he (fun i => (hi i).choose_spec)
    let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn)
    refine ⟨Fin n, inferInstance, inferInstance, simple_of_masks hm, by simp, ?_⟩
    intro d hd
    exact (hx d hd).symm.trans (count_returns (Nat.pos_of_mem_divisors hd))
