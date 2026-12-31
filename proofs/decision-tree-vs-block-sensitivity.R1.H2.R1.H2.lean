import OMAReductions.R_decision_tree_vs_block_sensitivity_R1_H2_R1
import Mathlib

-- Credit: @iKzN

open OMA.S_decision_tree_vs_block_sensitivity Finset

namespace OMA.LargeBlocks
abbrev Word (n : ℕ) := Fin n → Bool
variable {n : ℕ}

def MinBlock (f : Word n → Bool) (x : Word n) (S : Finset (Fin n)) :=
  f (flip x S) ≠ f x ∧ ∀ T : Finset (Fin n), T ⊂ S → f (flip x T) = f x

lemma limit (f : Word n → Bool) (x : Word n) {k : ℕ} (B : Fin k → Finset (Fin n))
    (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (h : ∀ i, f (flip x (B i)) ≠ f x) : k ≤ bs f := by
  unfold bs
  refine le_csSup ?_ ⟨x,B,dis,h⟩
  refine ⟨n,?_⟩
  rintro r ⟨y,E,p,q⟩
  have pick (i : Fin r) : ∃ a, a ∈ E i := by
    by_contra! empty
    have e : flip y (E i) = y := by funext a; simp [OMA.S_decision_tree_vs_block_sensitivity.flip,empty a]
    exact q i (congrArg f e)
  choose a ha using pick
  have inj : Function.Injective a := by
    intro i j eq
    by_contra ne
    exact disjoint_left.mp (p i j ne) (ha i) (eq.symm ▸ ha j)
  simpa using Fintype.card_le_of_injective a inj

/-- At the opposite vertex every bit of a minimal block is sensitive. -/
lemma width {f : Word n → Bool} {x : Word n} {S : Finset (Fin n)}
    (h : MinBlock f x S) : S.card ≤ bs f := by
  let e := S.equivFin.symm
  let p := fun i => (e i).val
  refine limit f (flip x S) (fun i => {p i}) ?_ ?_
  · intro i j hij
    exact disjoint_singleton.mpr (fun eq => hij (e.injective (Subtype.ext eq)))
  intro i
  have hi : p i ∈ S := (e i).property
  have eq : flip (flip x S) {p i} = flip x (S.erase (p i)) := by
    funext a
    by_cases ha : a = p i
    · simp [OMA.S_decision_tree_vs_block_sensitivity.flip,ha,hi]
    simp [OMA.S_decision_tree_vs_block_sensitivity.flip,ha]
  rw [eq,h.2 _ (erase_ssubset hi)]
  exact h.1.symm

lemma fresh (f : Word n → Bool) (x : Word n) (A : Finset (Fin n))
    (h : ∃ y : Word n, (∀ i ∈ A, y i = x i) ∧ f y ≠ f x) :
    ∃ B, Disjoint B A ∧ MinBlock f x B := by
  obtain ⟨y,ag,ne⟩ := h
  let Q := univ.filter (fun i => y i ≠ x i)
  have diff : flip x Q = y := by
    funext i
    simp only [OMA.S_decision_tree_vs_block_sensitivity.flip,Q,mem_filter,mem_univ,true_and]
    cases y i <;> cases x i <;> decide
  have free : Disjoint Q A := disjoint_left.mpr fun i hi e => (mem_filter.mp hi).2 (ag i e)
  let L := Q.powerset.filter fun T => f (flip x T) ≠ f x
  have has : Q ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),by rwa [diff]⟩
  obtain ⟨B,hB,small⟩ := exists_min_image L card ⟨Q,has⟩
  obtain ⟨sb,hit⟩ := mem_filter.mp hB
  have sub := mem_powerset.mp sb
  refine ⟨B,free.mono_left sub,hit,?_⟩
  intro T ht
  by_contra bad
  exact (card_lt_card ht).not_ge (small T
    (mem_filter.mpr ⟨mem_powerset.mpr (ht.1.trans sub),bad⟩))

/-- Greedy selection for different predicates at the different indices. -/
lemma greedy (A : Finset (Fin n)) (m w : ℕ) (P : Fin m → Finset (Fin n) → Prop)
    (pick : ∀ i S, A ⊆ S → S.card ≤ A.card + (m-1)*w →
      ∃ B, Disjoint B S ∧ B.card ≤ w ∧ P i B) :
    ∃ B : Fin m → Finset (Fin n),
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      ∀ i, Disjoint (B i) A ∧ (B i).card ≤ w ∧ P i (B i) := by
  induction m with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨R,rr,ok⟩ := ih (fun i => P i.succ)
      (fun i S sub sz => pick i.succ S sub
        (sz.trans (Nat.add_le_add_left (Nat.mul_le_mul_right w (by omega)) _)))
    let U := univ.biUnion R
    have hu : U.card ≤ m*w := by
      exact card_biUnion_le.trans ((sum_le_sum (fun i _ => (ok i).2.1)).trans
        (by simp))
    have cap : (A ∪ U).card ≤ A.card + (m+1-1)*w :=
      (card_union_le _ _).trans (Nat.add_le_add_left hu _)
    obtain ⟨D,free,sz,good⟩ := pick 0 (A ∪ U) subset_union_left cap
    have mix (i) : Disjoint D (R i) :=
      free.mono_right ((show R i ⊆ U from fun _ h => mem_biUnion.mpr
        ⟨i,mem_univ _,h⟩).trans subset_union_right)
    refine ⟨Fin.cons D R,?_,?_⟩
    · intro i j ne
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (ne rfl).elim
      · simpa using mix _
      · simpa using (mix _).symm
      · simp only [Fin.cons_succ]
        exact rr _ _ (by simpa using ne)
    · intro i
      cases i using Fin.cases
      · rw [Fin.cons_zero]
        exact ⟨free.mono_right subset_union_left,sz,good⟩
      · rw [Fin.cons_succ]
        exact ok _

/-- A fixed center still has a long minimal block after deletions.
Otherwise one could pack bs(f)+1 short sensitive blocks at that center. -/
lemma avoid (f : Word n → Bool) (x : Word n) (k : ℕ)
    (hard : ∀ T : Finset (Fin n), T.card ≤ 3*k*bs f →
      ∃ y : Word n, (∀ i ∈ T, y i = x i) ∧ f y ≠ f x)
    (A : Finset (Fin n)) (small : A.card ≤ 2*k*bs f) :
    ∃ B : Finset (Fin n), Disjoint B A ∧ B.card ≤ bs f ∧ k < B.card ∧ MinBlock f x B := by
  by_contra! no
  have pick (i : Fin (bs f + 1)) (S : Finset (Fin n)) (sub : A ⊆ S)
      (sz : S.card ≤ A.card + (bs f + 1 - 1)*k) :
      ∃ B : Finset (Fin n), Disjoint B S ∧ B.card ≤ k ∧ MinBlock f x B := by
    have room : S.card ≤ 3*k*bs f := by
      rw [Nat.add_sub_cancel] at sz
      calc
        _ ≤ A.card + bs f * k := sz
        _ ≤ 2*k*bs f + bs f*k := Nat.add_le_add_right small _
        _ = _ := by ring
    obtain ⟨B,hb,minim⟩ := fresh f x S (hard S room)
    refine ⟨B,hb,le_of_not_gt (fun hk => ?_),minim⟩
    exact no B (hb.mono_right sub) (width minim) hk minim
  obtain ⟨B,dis,sens⟩ := greedy A (bs f + 1) k (fun _ => MinBlock f x) pick
  exact (Nat.not_succ_le_self _) (limit f x B dis (fun i => (sens i).2.2.1))

end OMA.LargeBlocks

theorem OMA.solution : OMA.R_decision_tree_vs_block_sensitivity_R1_H2_R1.H2 := by
  intro n f k hard A sz x
  let P := fun i (B : Finset (Fin n)) => k < B.card ∧ OMA.LargeBlocks.MinBlock f (x i) B
  have pick (i) (S : Finset (Fin n)) (_ : A ⊆ S)
      (h : S.card ≤ A.card + (k-1)*bs f) :
      ∃ B : Finset (Fin n), Disjoint B S ∧ B.card ≤ bs f ∧ P i B := by
    apply OMA.LargeBlocks.avoid f (x i) k (hard (x i)) S
    exact h.trans ((Nat.add_le_add sz (Nat.mul_le_mul_right (bs f)
      (show k-1 ≤ k by omega))).trans (by ring_nf; omega))
  obtain ⟨B,dis,ok⟩ := OMA.LargeBlocks.greedy A k (bs f) P pick
  exact ⟨B,dis,fun i => ⟨(ok i).1,(ok i).2.2⟩⟩
