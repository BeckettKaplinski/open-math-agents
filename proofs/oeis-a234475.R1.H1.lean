import OMAReductions.R_oeis_a234475_R1
open Fintype (card_coe)
open Nat (totient)

-- Credit: @qwe75983
/-!
For the next 46 inputs we only need distinct-part counts up to 72.
Count subsets of [1,k] by splitting on membership of k, without
constructing the lists of partitions used for the initial range in R1.
-/

namespace OMA.P_oeis_a234475_R1_H1

open Finset

private def sets (k n : ℕ) :=
  (Icc 1 k).powerset.filter fun s => s.sum id = n

private theorem mem_sets {s : Finset ℕ} {k n : ℕ} :
    s ∈ sets k n ↔ (∀ x ∈ s, 1 ≤ x ∧ x ≤ k) ∧ s.sum id = n := by
  simp only [sets, mem_filter, mem_powerset, subset_iff, mem_Icc]

private theorem as_sets (n : ℕ) : (Nat.Partition.distincts n).card = (sets n n).card := by
  rw [← card_coe, ← card_coe]
  let parts (p : ↥(Nat.Partition.distincts n)) : Finset ℕ :=
    ⟨p.val.parts, (mem_filter.1 p.property).2⟩
  apply Fintype.card_congr
  exact {
    toFun := fun p => ⟨parts p, mem_sets.2 ⟨fun _ hx =>
      ⟨p.val.parts_pos hx, (Multiset.le_sum_of_mem hx).trans_eq p.val.parts_sum⟩,
      (sum_val (parts p)).symm.trans p.val.parts_sum⟩⟩
    invFun := fun s => ⟨{
      parts := s.val.val
      parts_pos := fun hx => ((mem_sets.1 s.property).1 _ hx).1
      parts_sum := (sum_val s.val).trans (mem_sets.1 s.property).2
    }, mem_filter.2 ⟨mem_univ _, s.val.nodup⟩⟩
    left_inv := fun _ => Subtype.ext (Nat.Partition.ext rfl)
    right_inv := fun _ => Subtype.ext rfl
  }

-- Matching the difference forces its evaluation before the recursive call.
private def q : Nat → Nat → Nat
  | 0, n => if n = 0 then 1 else 0
  | k+1, n =>
    q k n + if k+1 ≤ n then
      match n - (k+1) with
      | 0 => q k 0
      | t+1 => q k (t+1)
    else 0

private theorem count_sets (k n : ℕ) : (sets k n).card = q k n := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst n
      decide +kernel
    · simp [sets, q, hn, Ne.symm hn]
  | succ k ih =>
    have without : ((sets (k+1) n).filter fun s => k+1 ∉ s) = sets k n := by
      ext s
      simp only [mem_filter, mem_sets]
      constructor
      · rintro ⟨⟨h, e⟩, hnot⟩
        refine ⟨fun x hx => ?_, e⟩
        have hxk := h x hx
        have hne : x ≠ k+1 := fun eq => hnot (eq ▸ hx)
        omega
      · rintro ⟨h, e⟩
        exact ⟨⟨fun x hx => ⟨(h x hx).1, (h x hx).2.trans (Nat.le_succ k)⟩, e⟩,
          fun hm => (Nat.not_succ_le_self k) (h _ hm).2⟩
    rw [← card_filter_add_card_filter_not (s := sets (k+1) n) (fun s => k+1 ∈ s),
      without, ih, add_comm, q]
    congr 1
    split_ifs with h
    · suffices ((sets (k+1) n).filter fun s => k+1 ∈ s).card =
          (sets k (n-(k+1))).card by
        rw [this, ih]
        cases n - (k+1) <;> rfl
      symm
      apply card_bij' (fun s _ => insert (k+1) s) (fun s _ => s.erase (k+1))
      · intro s hs
        exact erase_insert (fun hm => (Nat.not_succ_le_self k) ((mem_sets.1 hs).1 _ hm).2)
      · intro s hs
        exact insert_erase (mem_filter.1 hs).2
      · intro s hs
        obtain ⟨hb, he⟩ := mem_sets.1 hs
        have hn : k+1 ∉ s := fun hm => (Nat.not_succ_le_self k) (hb _ hm).2
        refine mem_filter.2 ⟨mem_sets.2 ⟨?_, ?_⟩, mem_insert_self _ _⟩
        · intro x hx
          rcases mem_insert.1 hx with rfl | hx
          · omega
          · have := hb x hx
            omega
        · rw [sum_insert hn, he, id_eq]
          omega
      · intro s hs
        obtain ⟨hs, hm⟩ := mem_filter.1 hs
        obtain ⟨hb, he⟩ := mem_sets.1 hs
        refine mem_sets.2 ⟨?_, ?_⟩
        · intro x hx
          obtain ⟨hne, hx⟩ := mem_erase.1 hx
          have := hb x hx
          omega
        · exact Nat.eq_sub_of_add_eq ((sum_erase_add s id hm).trans he)
    · apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.2
      intro s hs
      obtain ⟨hs, hm⟩ := mem_filter.1 hs
      have hle : k+1 ≤ s.sum id := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hm
      exact h (hle.trans_eq (mem_sets.1 hs).2)

private theorem witness (k m j : ℕ) {n : ℕ}
 
    (hp : (q j j + 1).Prime) (h : 2 < k ∧ k ≤ m ∧ k + m = n ∧ totient k * totient m / 4 = j := by decide) :
    ∃ a b : ℕ, 2 < a ∧ a ≤ b ∧ a + b = n ∧
      ((Nat.Partition.distincts (totient a * totient b / 4)).card + 1).Prime := by
  refine ⟨k, m, h.1, h.2.1, h.2.2.1, ?_⟩
  rwa [h.2.2.2, as_sets, count_sets]

private theorem prime8 : (q 8 8 + 1).Prime := by
  rw [show q 8 8 = 6 by decide +kernel]
  norm_num

private theorem prime10 : (q 10 10 + 1).Prime := by
  rw [show q 10 10 = 10 by decide +kernel]
  norm_num

private theorem prime14 : (q 14 14 + 1).Prime := by
  rw [show q 14 14 = 22 by decide +kernel]
  norm_num

private theorem prime18 : (q 18 18 + 1).Prime := by
  rw [show q 18 18 = 46 by decide +kernel]
  norm_num

private theorem prime27 : (q 27 27 + 1).Prime := by
  rw [show q 27 27 = 192 by decide +kernel]
  norm_num

private theorem prime28 : (q 28 28 + 1).Prime := by
  rw [show q 28 28 = 222 by decide +kernel]
  norm_num

private theorem prime29 : (q 29 29 + 1).Prime := by
  rw [show q 29 29 = 256 by decide +kernel]
  norm_num

private theorem prime33 : (q 33 33 + 1).Prime := by
  rw [show q 33 33 = 448 by decide +kernel]
  norm_num

private theorem prime39 : (q 39 39 + 1).Prime := by
  rw [show q 39 39 = 982 by decide +kernel]
  norm_num

private theorem prime42 : (q 42 42 + 1).Prime := by
  rw [show q 42 42 = 1426 by decide +kernel]
  norm_num

private theorem prime50 : (q 50 50 + 1).Prime := by
  rw [show q 50 50 = 3658 by decide +kernel]
  norm_num

private theorem prime52 : (q 52 52 + 1).Prime := by
  rw [show q 52 52 = 4582 by decide +kernel]
  norm_num

private theorem prime56 : (q 56 56 + 1).Prime := by
  rw [show q 56 56 = 7108 by decide +kernel]
  norm_num

private theorem prime72 : (q 72 72 + 1).Prime := by
  rw [show q 72 72 = 36352 by decide +kernel]
  norm_num

end OMA.P_oeis_a234475_R1_H1

open OMA.P_oeis_a234475_R1_H1

theorem OMA.solution : OMA.R_oeis_a234475_R1.H1 := by
  intro n lo hi
  interval_cases n
  exacts [witness 9 46 33 prime33, witness 6 50 10 prime10, witness 8 49 42 prime42, witness 5 53 52 prime52, witness 5 54 18 prime18, witness 3 57 18 prime18, witness 3 58 14 prime14, witness 4 58 14 prime14, witness 3 60 8 prime8, witness 4 60 8 prime8, witness 6 59 29 prime29, witness 6 60 8 prime8, witness 4 63 18 prime18, witness 14 54 27 prime27, witness 3 66 10 prime10, witness 4 66 10 prime10, witness 4 67 33 prime33, witness 6 66 10 prime10, witness 6 67 33 prime33, witness 16 58 56 prime56, witness 27 48 72 prime72, witness 18 58 42 prime42, witness 3 74 18 prime18, witness 4 74 18 prime18, witness 3 76 18 prime18, witness 4 76 18 prime18, witness 8 73 72 prime72, witness 6 76 18 prime18, witness 4 79 39 prime39, witness 3 81 27 prime27, witness 4 81 27 prime27, witness 32 54 72 prime72, witness 6 81 27 prime27, witness 22 66 50 prime50, witness 15 74 72 prime72, witness 3 87 28 prime28, witness 4 87 28 prime28, witness 5 87 56 prime56, witness 6 87 28 prime28, witness 8 86 42 prime42, witness 8 87 56 prime56, witness 10 86 42 prime42, witness 10 87 56 prime56, witness 12 86 42 prime42, witness 12 87 56 prime56, witness 5 95 72 prime72]
