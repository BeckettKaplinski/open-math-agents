import OMAStatements.S_mo_229230

-- Credit: @CydeWeys (earlier Lean proof), @scottypotty62-sketch (row bound and new Lean proof)
-- Source: https://mathoverflow.net/questions/229230
-- Shorter proof for the cyclic problem, via a weighted inequality for arbitrary disjointness rows.

open Finset Equiv
open scoped Classical
namespace RowBound
variable {r n : ℕ}

def Before (A B : Finset (Fin r)) (p : Perm (Fin r)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, p x < p y

/-- A lowest-total-rank set takes the first k positions. -/
lemma early {U : Type} [Fintype U] (f : U → ℕ) (hf : Function.Injective f)
    (k : ℕ) (hk : k ≤ Fintype.card U) :
    ∃ C ∈ powersetCard k (univ : Finset U), ∀ x ∈ C, ∀ y ∉ C, f x < f y := by
  classical
  obtain ⟨C,hC,m⟩ := exists_min_image (powersetCard k (univ : Finset U))
    (fun s => ∑ x ∈ s, f x) (powersetCard_nonempty.mpr (by simpa))
  refine ⟨C,hC,fun x hx y hy => ?_⟩
  have hn : y ∉ C.erase x := fun h => hy (mem_of_mem_erase h)
  have h := m (insert y (C.erase x)) (by
    rw [mem_powersetCard, card_insert_of_notMem hn, card_erase_add_one hx]
    exact ⟨subset_univ _, (mem_powersetCard.mp hC).2⟩)
  simp only [sum_insert hn] at h
  rw [← sum_erase_add _ f hx, add_comm (f y)] at h
  exact lt_of_le_of_ne (le_of_add_le_add_left h) (fun he => hy (hf he ▸ hx))

/-- Sort the union, then relabel the first |A| positions to A.
A covering argument suffices, without the reverse counting inequality. -/
lemma cover (A B : Finset (Fin r)) (h : Disjoint A B) :
    Fintype.card (Perm (Fin r)) ≤
      Nat.choose (A.card+B.card) A.card * #{p : Perm (Fin r) | Before A B p} := by
  classical
  let U := A ∪ B
  let X : Finset U := univ.filter fun u => u.val ∈ A
  have hx : X.card = A.card := by
    refine card_bij (fun u _ => u.val) (fun u hu => (mem_filter.mp hu).2)
      (fun _ _ _ _ he => Subtype.ext he) ?_
    exact fun x ha => ⟨⟨x,mem_union_left _ ha⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩
  let W := powersetCard A.card (univ : Finset U)
  let E (C : Finset U) := univ.filter fun p : Perm (Fin r) =>
    ∀ x ∈ C, ∀ y ∉ C, p x.val < p y.val
  have hU : Fintype.card U = A.card+B.card := by
    rw [Fintype.card_coe, card_union_of_disjoint h]
  have hall : (univ : Finset (Perm (Fin r))) ⊆ W.biUnion E := by
    intro p _
    obtain ⟨C,hC,hp⟩ := early (fun x : U => (p x.val).val)
      (Fin.val_injective.comp (p.injective.comp Subtype.val_injective)) A.card
      (by rw [hU]; omega)
    exact mem_biUnion.mpr ⟨C,hC,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  rw [← card_univ]
  apply (card_le_card hall).trans
  have hw : W.card = (A.card+B.card).choose A.card := by
    unfold W; rw [card_powersetCard,card_univ,hU]
  rw [← hw]
  apply card_biUnion_le_card_mul
  intro C hc
  let e := Finset.equivOfCardEq (s:=X) (t:=C) (hx.trans (mem_powersetCard.mp hc).2.symm)
  let σ : Perm (Fin r) := e.extendSubtype.extendSubtype
  refine card_le_card_of_injOn (fun p => p * σ) ?_ (fun _ _ _ _ he => mul_right_cancel he)
  intro p hp
  refine mem_filter.mpr ⟨mem_univ _, fun x ha y hb => ?_⟩
  change p (σ x) < p (σ y)
  unfold σ
  have hxa : x ∈ U := mem_union_left _ ha
  have hyb : y ∈ U := mem_union_right _ hb
  rw [Equiv.extendSubtype_apply_of_mem _ x hxa, Equiv.extendSubtype_apply_of_mem _ y hyb]
  exact (mem_filter.mp hp).2 _ (e.extendSubtype_mem _ (mem_filter.mpr ⟨mem_univ _,ha⟩))
    _ (e.extendSubtype_not_mem _ (fun hy => disjoint_left.mp h (mem_filter.mp hy).2 hb))

/-- Each index can charge its weight to every disjoint column of its row.
The rows need not form intervals, have a common size, or even be distinct. -/
theorem weighted (A B : Fin n → Finset (Fin r)) (w : Fin n → ℝ) (d : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : 0 ≤ d) (h : ∀ i, Disjoint (A i) (B i))
    (bound : ∀ i, (∑ j : Fin n with Disjoint (A i) (B j), w j) ≤ d) :
    (∑ i, w i / (Nat.choose ((A i).card + (B i).card) (A i).card : ℝ)) ≤ d := by
  let P := Perm (Fin r)
  have hp : 0 < (Fintype.card P : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Perm (Fin r)))
  apply le_of_mul_le_mul_right _ hp
  rw [sum_mul]
  calc
    _ ≤ ∑ i, ∑ p : P, if Before (A i) (B i) p then w i else 0 := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, div_mul_eq_mul_div,
        div_le_iff₀ (by exact_mod_cast Nat.choose_pos (Nat.le_add_right (A i).card (B i).card))]
      have g := cover _ _ (h i)
      rw [mul_comm _ (w i), mul_assoc, mul_comm (Nat.cast (Finset.card _)) (Nat.cast (Nat.choose _ _))]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      exact_mod_cast g
    _ ≤ _ := by
      rw [sum_comm]
      suffices h' : ∀ p : P, (∑ i : Fin n with Before (A i) (B i) p, w i) ≤ d by
        simpa [sum_filter, mul_comm] using sum_le_sum (s := univ) (fun p _ => h' p)
      intro p
      let S := univ.filter fun i => Before (A i) (B i) p
      change ∑ i ∈ S, w i ≤ d
      rcases S.eq_empty_or_nonempty with he | hn
      · simpa [he] using hd
      let cut := fun i => (A i).sup fun x => (p x).val + 1
      obtain ⟨i, _, hi⟩ := exists_min_image S cut hn
      apply le_trans _ (bound i)
      apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hw j)
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr fun x hx hy => ?_⟩
      have hm : (p x).val + 1 ≤ cut i := le_sup (f := fun u => (p u).val + 1) hx
      have hs : cut j < (p x).val + 1 :=
        (Finset.sup_lt_iff (Nat.succ_pos _)).mpr fun y hya => Nat.succ_lt_succ ((mem_filter.mp hj).2 y hya x hy)
      exact (not_lt_of_ge (hm.trans (hi j hj))) hs

end RowBound

theorem OMA.solution : type_of% @OMA.S_mo_229230.main := by
  intro r n t ht A B h
  simp only [← one_div]
  apply RowBound.weighted A B (fun _ => 1) _ (by simp) (by positivity)
  · exact fun i => (h i i).mpr ⟨0, Nat.zero_le _, by simp [Nat.mod_eq_of_lt i.isLt]⟩
  intro i
  have hsub : (univ.filter fun j : Fin n => Disjoint (A i) (B j)) ⊆
      (range (t+1)).image (fun k => (⟨(i.val+k)%n, Nat.mod_lt _ (by omega)⟩ : Fin n)) := by
    intro j hj
    obtain ⟨k,hk,hj2⟩ := (h i j).mp ((mem_filter.mp hj).2)
    exact mem_image.mpr ⟨k, mem_range.mpr (by omega), Fin.ext hj2.symm⟩
  have hcard := (card_le_card hsub).trans card_image_le
  rw [card_range] at hcard
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hcard
