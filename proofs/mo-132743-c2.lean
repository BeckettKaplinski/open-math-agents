import OMAStatements.S_mo_132743_c2

open OMA.S_mo_132743_c2

private theorem sum_cons {α : Type} [Fintype α] {n : ℕ}
    (g : (Fin (n + 1) → α) → ℕ) :
    (∑ f, g f) = ∑ x : α, ∑ y : Fin n → α, g (Fin.cons x y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp g, Fintype.sum_prod_type]
  rfl

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k N : ℕ}

/- 从任意状态出发，递推之和恰好是能够满足两个末端条件的后续矩阵数。 -/
private theorem column_spec (m n : ℕ) (w : Fin k → ℕ) (R : Finset (Fin k → F)) :
    columnCount m n w R =
      ∑ X : Fin n → Fin k → F,
        if (∀ r, w r + weight (fun j => X j r) = m) ∧
            (R.filter fun a => ∀ j, (∑ r, a r * X j r) = 0) = ∅ then 1 else 0 := by
  induction n generalizing w R with
  | zero =>
    rw [columnCount, Fintype.sum_unique]
    simp [weight]
  | succ n ih =>
    rw [columnCount, sum_cons]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ih]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [weight, Fin.sum_univ_succ, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
      Finset.filter_filter, Nat.add_assoc]

/- 每个保留下来的系数向量给出一个非平凡关系，反之亦然。 -/
private theorem no_relation (v : Fin k → Fin N → F) :
    (((Finset.univ : Finset (Fin k → F)).erase 0).filter
      fun a => ∀ j, (∑ r, a r * v r j) = 0) = ∅ ↔ LinearIndependent F v := by
  rw [Finset.filter_eq_empty_iff, Fintype.linearIndependent_iff]
  constructor
  · intro h a ha r
    by_contra hr
    have hne : a ≠ 0 := fun he => hr (congrFun he r)
    apply h (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    intro j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun ha j
  · intro h a ha hj
    apply (Finset.mem_erase.mp ha).1
    apply funext
    apply h a
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hj j

private theorem prefixes_card (F : Type) [Field F] [Fintype F] [DecidableEq F] (N k m : ℕ) :
    (prefixes F N k m).card = countByColumns F N k m := by
  classical
  rw [prefixes, Finset.card_filter, countByColumns, column_spec]
  apply Fintype.sum_equiv (Equiv.piComm (fun (_ : Fin k) (_ : Fin N) => F))
  intro v
  simp only [Equiv.piComm_apply, zero_add, no_relation]

/- 首坐标为零时有一种选法，否则有 q - 1 种。 -/
private theorem sum_bit (F : Type) [Field F] [Fintype F] [DecidableEq F] (f : ℕ → ℕ) :
    (∑ x : F, f (if x = 0 then 0 else 1)) = f 0 + (Fintype.card F - 1) * f 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), if_pos rfl]
  have h : ∀ x ∈ Finset.univ.erase (0 : F), f (if x = 0 then 0 else 1) = f 1 :=
    fun x hx => by rw [if_neg (Finset.mem_erase.mp hx).1]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, smul_eq_mul]

omit [Fintype F] in
private theorem weight_cons (x : F) (y : Fin N → F) :
    weight (Fin.cons x y) = (if x = 0 then 0 else 1) + weight y := by
  simp only [weight, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem sparse_card (F : Type) [Field F] [Fintype F] [DecidableEq F] (N m : ℕ) :
    (sparseVectors F N m).card = N.choose m * (Fintype.card F - 1) ^ m := by
  rw [sparseVectors, Finset.card_filter]
  induction N generalizing m with
  | zero =>
    rw [Fintype.sum_unique]
    cases m <;> simp [weight]
  | succ N ih =>
    rw [sum_cons]
    simp only [weight_cons]
    rw [sum_bit F (fun b => ∑ y : Fin N → F, if b + weight y = m then 1 else 0)]
    cases m with
    | zero => simp only [zero_add, ih, Nat.choose_zero_right, pow_zero, mul_one,
        Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero,
        add_zero]
    | succ m =>
      simp only [zero_add, Nat.add_comm 1, Nat.add_right_cancel_iff, ih,
        Nat.choose_succ_succ', pow_succ]
      ring

open Classical in
private theorem success_card (F : Type) [Field F] [Fintype F] [DecidableEq F] (N i m : ℕ) :
    (((prefixes F N i m) ×ˢ (sparseVectors F N m)).filter
      fun p => LinearIndependent F (Fin.snoc p.1 p.2)).card = (prefixes F N (i+1) m).card := by
  apply Finset.card_equiv ((Equiv.prodComm _ _).trans
    (Fin.snocEquiv (fun _ : Fin (i+1) => Fin N → F)))
  rintro ⟨v, x⟩
  change ((v, x) ∈ _ ↔ Fin.snoc v x ∈ prefixes F N (i+1) m)
  simp only [prefixes, sparseVectors, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    true_and, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro ⟨⟨⟨hv, _⟩, hx⟩, h⟩
    exact ⟨⟨hv, hx⟩, h⟩
  · rintro ⟨⟨hv, hx⟩, h⟩
    have hpre := h.comp Fin.castSucc (Fin.castSucc_injective i)
    rw [Fin.snoc_comp_castSucc] at hpre
    exact ⟨⟨⟨hv, hpre⟩, hx⟩, h⟩

theorem OMA.solution : type_of% @OMA.S_mo_132743_c2.main := by
  intro F _ _ _ N i m _ hm _ hex
  classical
  intro Ω E d b
  have hΩ : Ω.card = d := by
    dsimp only [Ω, d]
    rw [Finset.card_product, prefixes_card, sparse_card]
  have hE : E.card = b := (success_card F N i m).trans (prefixes_card F N (i+1) m)
  have hpre : 0 < countByColumns F N i m := by
    rw [← prefixes_card, Finset.card_pos]
    obtain ⟨v, hv⟩ := hex
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  have hq : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  exact ⟨Nat.mul_pos hpre (Nat.mul_pos (Nat.choose_pos hm) (pow_pos hq _)), hΩ, hE,
    by rw [hΩ, hE]⟩
