import OMAStatements.S_oeis_a237685
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

-- Kimberling's extremal partition and the repeated-part argument
-- follow the first solution of A237685 (#31891, desk note #147088).
open OMA.S_oeis_a237685 Multiset

-- In a collision, at most one contributor is unchanged. The
-- other one has at least doubled a previously repeated part.
lemma growth {n : ℕ} (p : n.Partition) (i : ℕ) :
    (mergeParts^[i] p.parts).sum=n ∧
    ∀ y, 1 < (mergeParts^[i] p.parts).count y → 2^i ≤ y := by
  induction i with
  | zero =>
    exact ⟨p.parts_sum,fun _ h => p.parts_pos (count_pos.mp (lt_trans Nat.zero_lt_one h))⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    let q := mergeParts^[i] p.parts
    constructor
    · change (∑ x ∈ q.toFinset, q.count x*x) = n
      simpa [Finset.sum_multiset_count,q] using ih.1
    intro y hy
    have c : 1 < (q.toFinset.filter fun x => y = q.count x*x).card := by
      simpa only [mergeParts,count_map,q,Finset.card_def,Finset.filter_val,Multiset.toFinset_val] using hy
    obtain ⟨a,ha,b,hb,e⟩ := Finset.one_lt_card.mp c
    simp only [Finset.mem_filter,mem_toFinset] at ha hb
    have step (x : ℕ) (h : x ∈ q ∧ y=q.count x*x) (ne : x≠y) : 2^(i+1) ≤ y := by
      have d : 1 < q.count x := by
        have := count_pos.mpr h.1
        by_contra! r
        exact ne (by simpa [show q.count x=1 by omega] using h.2.symm)
      rw [h.2,pow_succ']
      exact Nat.mul_le_mul d (ih.2 x d)
    by_cases r : a=y
    · exact step _ hb (by omega)
    exact step _ ha r

lemma lower {n d : ℕ} (p : n.Partition) (hn : 0<n) (hd : hasDepth p.parts d) : 2^d ≤ n := by
  cases d with
  | zero => exact hn
  | succ i =>
    have h := hd.2 i (by omega)
    simp only [nodup_iff_count_le_one,not_forall,not_le] at h
    obtain ⟨y,hy⟩ := h
    have s := (growth p (i+1)).1
    rw [Function.iterate_succ_apply'] at s
    rw [pow_succ']
    refine (Nat.mul_le_mul hy ((growth p i).2 y hy)).trans ?_
    conv_rhs => rw [← s]
    apply Multiset.le_sum_of_mem
    apply Multiset.mem_map.mpr
    exact ⟨y,by simpa using (count_pos.mp (lt_trans Nat.zero_lt_one hy)),rfl⟩

/-- Reverse the first merge: replace a distinguished part 2x by x,x.
    The remaining parts are distinct and at least 2x. -/
lemma witness (d : ℕ) (x : ℕ) (hx : 0 < x) :
    ∃ t : Finset ℕ, (∀ z ∈ t, x ≤ z) ∧
      (x ::ₘ t.val).sum = 2^d*x ∧ hasDepth (x ::ₘ t.val) d := by
  induction d generalizing x with
  | zero => exact ⟨∅, by simp, by simp, by simp [hasDepth]⟩
  | succ d ih =>
    obtain ⟨t,ht,hs,hd⟩ := ih (2*x) (by omega)
    have hn : x ∉ t := fun h => by have := ht x h; omega
    refine ⟨insert x t, ?_, ?_, ?_⟩
    · simpa [Finset.forall_mem_insert] using fun z hz => (show x ≤ 2*x by omega).trans (ht z hz)
    · simp only [Finset.insert_val_of_notMem hn, sum_cons, pow_succ] at hs ⊢
      rw [mul_assoc]; omega
    · rw [Finset.insert_val_of_notMem hn]
      have hm : mergeParts (x ::ₘ x ::ₘ t.val) = (2*x) ::ₘ t.val := by
        simp only [mergeParts, dedup_cons_of_mem (mem_cons_self x _),
          dedup_cons_of_notMem hn, dedup_eq_self.mpr t.nodup, map_cons]
        have hz : t.val.count x = 0 := count_eq_zero_of_notMem hn
        simp only [count_cons_self, hz, Nat.reduceAdd]
        congr 1
        conv_rhs => rw [← Multiset.map_id t.val]
        apply Multiset.map_congr rfl
        intro y hy
        have hxy : y ≠ x := fun e => hn (e ▸ hy)
        simp [hxy, nodup_iff_count_eq_one.mp t.nodup y hy]
      refine ⟨by simpa only [Function.iterate_succ_apply, hm] using hd.1, ?_⟩
      intro i hi
      cases i with
      | zero => simp
      | succ i => simpa only [Function.iterate_succ_apply, hm] using hd.2 i (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a237685.main := by
  intro d
  obtain ⟨t,ht,m,h⟩ := witness d 1 one_pos
  let p : Nat.Partition (2^d) :=
    ⟨1 ::ₘ t.val,by
      intro x hx
      rcases mem_cons.mp hx with rfl|r
      · exact one_pos
      exact ht x r,by simpa using m⟩
  exact ⟨⟨pow_pos (by decide) d,p,h⟩,fun _ ⟨hn,q,g⟩ => lower q hn g⟩
