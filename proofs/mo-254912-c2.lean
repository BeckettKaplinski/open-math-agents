import OMAStatements.S_mo_254912_c2

open OMA.S_mo_254912_c2 Finset
namespace Counting
variable {n : ℕ}

def covers (g : Graph n) (s : Finset (Edge n)) : Prop := ∀ e ∈ s, g e = true

instance (g : Graph n) (s : Finset (Edge n)) : Decidable (covers g s) := by
  unfold covers
  infer_instance

lemma extensions (s : Finset (Edge n)) :
    (∑ g : Graph n, if covers g s then (1 : ℚ) else 0) =
      2 ^ (univ \ s).card := by
  let a : Edge n → Bool → ℚ := fun e b => if e ∈ s → b = true then 1 else 0
  calc
    _ = ∑ g : Graph n, ∏ e, a e (g e) := by
      apply sum_congr rfl
      intro g _
      simp [a, prod_boole, covers]
    _ = ∏ e, ∑ b, a e b := (Fintype.prod_sum (κ := fun _ => Bool) a).symm
    _ = ∏ e : Edge n, if e ∉ s then (2 : ℚ) else 1 := by
      apply prod_congr rfl
      intro e _
      by_cases h : e ∈ s <;> norm_num [Fintype.sum_bool, a, h]
    _ = _ := by
      rw [← prod_filter, prod_const]
      congr 2
      ext
      simp

def piece (g : Graph n) (i : Index n) (t : Term n) : ℚ :=
  if covers g (edges i t) then weight i t else 0

lemma factor (g : Graph n) (p q : Fin n) (k : Root n) :
    (∑ t, piece g ((p,q),k) t) =
      1 - ((left g p q : ℚ) - right g p q) / (k.val : ℚ) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [piece, edges, covers, forall_mem_insert, mem_singleton, forall_eq,
    notMem_empty, false_implies, implies_true, if_true, weight]
  unfold left right
  rw [← sum_boole, ← sum_boole, sub_div, Finset.sum_div, Finset.sum_div]
  have hn (P : Prop) [Decidable P] (x : ℚ) :
      (if P then -x else 0) = -(if P then x else 0) := by split <;> simp
  simp only [ite_div, zero_div, neg_div, hn, sum_neg_distrib]
  ring

lemma indicator (g : Graph n) :
    (∏ i, ∑ t, piece g i t) = if valid g then 1 else 0 := by
  split
  · rename_i h
    apply prod_eq_one
    rintro ⟨⟨p,q⟩,k⟩ _
    rw [factor, h p q]
    simp
  · rename_i h
    unfold valid at h
    push Not at h
    obtain ⟨p,q,hpq⟩ := h
    have hl : left g p q ≤ n := by
      unfold left
      exact (card_filter_le _ _).trans (by simp)
    have hr : right g p q ≤ n := by
      unfold right
      exact (card_filter_le _ _).trans (by simp)
    let d : ℤ := (left g p q : ℤ) - right g p q
    have hd : d ≠ 0 := by unfold d; omega
    let k : Root n := ⟨d, by
      rw [mem_erase, mem_image]
      refine ⟨hd, (d+n).toNat, mem_range.mpr ?_, ?_⟩ <;> unfold d <;> omega⟩
    apply prod_eq_zero (mem_univ ((p,q),k))
    rw [factor]
    have he : (k.val : ℚ) = (left g p q : ℚ) - right g p q := by
      change (d : ℚ) = _
      simp [d]
    have hn : (k.val : ℚ) ≠ 0 := by
      change (d : ℚ) ≠ 0
      exact_mod_cast hd
    rw [← he, div_self hn, sub_self]

lemma collect (g : Graph n) (f : Index n → Term n) :
    (∏ i, piece g i (f i)) = (∏ i, weight i (f i)) *
      (if covers g (univ.biUnion fun i => edges i (f i)) then 1 else 0) := by
  unfold piece
  rw [Fintype.prod_ite_zero]
  have he : covers g (univ.biUnion fun i => edges i (f i)) ↔
      ∀ i, covers g (edges i (f i)) := by
    simp only [covers, mem_biUnion, mem_univ, true_and]
    grind
  split_ifs with h h' h'
  · simp
  · exact (h' (he.mpr h)).elim
  · exact (h (he.mp h')).elim
  · simp

end Counting
open Counting

theorem OMA.solution : type_of% @OMA.S_mo_254912_c2.main := by
  intro n
  constructor
  · rw [← sum_boole]
    simp_rw [← indicator, Fintype.prod_sum (κ := fun _ : Index n => Term n), collect]
    rw [sum_comm]
    unfold countFormula
    apply sum_congr rfl
    intro f _
    rw [← mul_sum, extensions]
  · intro g
    simp only [generate, mem_filter, mem_univ, true_and, valid]
    constructor
    · rintro ⟨hd,ho⟩ p q
      by_cases h : p = q
      · subst q
        exact hd p
      · exact ho p q h
    · exact fun h => ⟨fun p => h p p, fun p q _ => h p q⟩
