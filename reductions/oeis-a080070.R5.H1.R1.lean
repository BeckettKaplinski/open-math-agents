import OMAReductions.R_oeis_a080070_R5

/-!
# A080070. A shrinking forest test for the lower density of final leaves

Source: https://oeis.org/A080070
This refines the mark count of @NIGHTPURI in oeis-a080070.R5.

A mark means the last root has no children. Immediately after a marked
forest p followed by a leaf, the last root has children p.refl.mirror.
Until the next mark these children evolve autonomously. Reflect and mirror
the child forest, then retain only the children of its last root. Each
such step strictly decreases size. The empty forest is absorbing.

At a marked time m with b marks so far, the next deadline is 5*b+1.
The tail test uses only the forest at m and its current count. It never
constructs a later term of the growing sequence. Only deadlines strictly
between m and twice m require checking, by the doubling bound in R5.
The return test is exact in both directions.
-/

namespace OMA.R_oeis_a080070_R5_H1_R1
open OMA.S_oeis_a080070 OMA.S_oeis_a080070.BT
open OMA.R_oeis_a080070_R5

/-- Initial lower bound through the first 512 terms. -/
def H1 : Prop :=
  ∀ n : ℕ, 18 ≤ n → n ≤ 512 →
    n ≤ 5 * ((Finset.range (n+1)).filter (fun i => (seqT i).refl matches node leaf _)).card

/-- For marks in the critical strip, the shrinking process must exhaust
the child forest before the available budget runs out. -/
def H2 : Prop :=
  ∀ tip : BT → BT, tip leaf = leaf → (∀ p x : BT, tip (p.fappend (node x leaf)) = x) →
    ∀ m : ℕ, 256 < m → ∀ p : BT, seqT m = p.fappend (node leaf leaf) →
      let b := ((Finset.range (m+1)).filter (fun i => (seqT i).refl matches node leaf _)).card
      m ≤ 5*b → 512 < 5*b+1 → 5*b+1 < 2*m →
      (fun x : BT => tip x.refl.mirror)^[5*b-m] p.refl.mirror = leaf

theorem tip_exists :
    ∃ tip : BT → BT, tip leaf = leaf ∧ ∀ p x : BT, tip (p.fappend (node x leaf)) = x := by
  let tip := fun t : BT => match t.refl with
    | leaf => leaf
    | node a _ => a.refl
  refine ⟨tip, rfl, ?_⟩
  intro p x
  unfold tip
  rw [appendR]
  exact plane_inv x

theorem mark_tip (tip : BT → BT)
    (last : ∀ p x : BT, tip (p.fappend (node x leaf)) = x)
    (n : ℕ) (hn : 0 < n) :
    ((seqT n).refl matches node leaf _) = true ↔ tip (seqT n) = leaf := by
  have ne : seqT n ≠ leaf := by
    intro h
    have := word_len n
    rw [h, word, List.length_nil] at this
    omega
  obtain ⟨p,x,e⟩ := snoc ne
  rw [e, last]
  exact test p x

theorem shrink (tip : BT → BT)
    (last : ∀ p x : BT, tip (p.fappend (node x leaf)) = x)
    {x : BT} (hx : x ≠ leaf) :
    (tip x.refl.mirror).word.length + 2 ≤ x.word.length := by
  obtain ⟨p,y,e,h,_⟩ := step_loss hx
  rw [e, last]
  exact h

theorem advance (tip : BT → BT)
    (last : ∀ p x : BT, tip (p.fappend (node x leaf)) = x)
    (n : ℕ) (h : tip (seqT n) ≠ leaf) (hn : 0 < n) :
    tip (seqT (n+1)) = tip (tip (seqT n)).refl.mirror := by
  have ne : seqT n ≠ leaf := by
    intro e
    have := word_len n
    rw [e, word, List.length_nil] at this
    omega
  obtain ⟨p,x,e⟩ := snoc ne
  rw [e,last] at h
  obtain ⟨q,y,eq,_,_⟩ := step_loss h
  change tip (node leaf (seqT n).refl.mirror) = _
  rw [e, last, turn_append, eq, last]
  exact last (node leaf (node p.refl.mirror q)) y

theorem no_return (tip : BT → BT) (base : tip leaf = leaf)
    (last : ∀ p x : BT, tip (p.fappend (node x leaf)) = x)
    (d n : ℕ) (hn : 0 < n) :
    (fun x : BT => tip x.refl.mirror)^[d] (tip (seqT n)) ≠ leaf ↔
      ∀ j ≤ d, ((seqT (n+j)).refl matches node leaf _) ≠ true := by
  induction d generalizing n with
  | zero =>
    change tip (seqT n) ≠ leaf ↔ _
    constructor
    · intro h j hj
      rw [show n+j = n by omega]
      exact fun e => h ((mark_tip tip last n hn).mp e)
    · exact fun h e => h 0 le_rfl ((mark_tip tip last n hn).mpr e)
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : tip (seqT n) = leaf
    · have fixed : (fun x : BT => tip x.refl.mirror) leaf = leaf := base
      rw [h, show tip leaf.refl.mirror = leaf from base, Function.iterate_fixed (f := fun x : BT => tip x.refl.mirror) fixed d]
      exact iff_of_false (fun e => e rfl)
        (fun all => all 0 (by omega) ((mark_tip tip last n hn).mpr h))
    rw [← advance tip last n h hn, ih (n+1) (by omega)]
    constructor
    · intro all j hj
      cases j with
      | zero => exact fun e => h ((mark_tip tip last n hn).mp e)
      | succ i =>
        rw [show n + (i+1) = n+1+i by omega]
        exact all i (by omega)
    · intro all i hi
      rw [show n+1+i = n+(i+1) by omega]
      exact all (i+1) (by omega)

theorem return_test (tip : BT → BT) (base : tip leaf = leaf)
    (last : ∀ p x : BT, tip (p.fappend (node x leaf)) = x)
    (m d : ℕ) (p : BT) (hp : seqT m = p.fappend (node leaf leaf)) :
    (fun x : BT => tip x.refl.mirror)^[d] p.refl.mirror = leaf ↔
      ∃ j ≤ d, ((seqT (m+1+j)).refl matches node leaf _) = true := by
  have ht : tip (seqT (m+1)) = p.refl.mirror := by
    change tip (node leaf (seqT m).refl.mirror) = _
    rw [hp, turn_append]
    exact last (node leaf leaf) _
  rw [← ht]
  apply not_iff_not.mp
  refine (no_return tip base last d (m+1) (by omega)).trans ?_
  simp only [not_exists, not_and, ne_eq]

/-- Conversely, every tested deadline follows from the original bound.
Thus the shrinking condition introduces no stronger conjecture. -/
theorem necessary (bound : OMA.R_oeis_a080070_R5.H1) : H2 := by
  intro tip base last m hm p hp b hm' hn _
  apply (return_test tip base last m _ p hp).mpr
  by_contra missing
  let marks := fun n : ℕ =>
    (Finset.range (n+1)).filter (fun i => (seqT i).refl matches node leaf _)
  have sub : marks (5*b+1) ⊆ marks m := by
    intro i hi
    obtain ⟨lt,hit⟩ := Finset.mem_filter.mp hi
    have le := Finset.mem_range.mp lt
    by_cases e : i ≤ m
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hit⟩
    exact (missing ⟨i-(m+1), by omega, by rw [show m+1+(i-(m+1)) = i by omega]; exact hit⟩).elim
  have h₁ : (marks (5*b+1)).card ≤ b := Finset.card_le_card sub
  have h₂ : 5*b+1 ≤ 5 * (marks (5*b+1)).card := bound _ (by omega)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a080070_R5.H1 := by
  intro smallCase tailCase
  let marks := fun n : ℕ =>
    (Finset.range (n+1)).filter (fun i => (seqT i).refl matches node leaf _)
  have member (i n : ℕ) : i ∈ marks n ↔
      i ≤ n ∧ ((seqT i).refl matches node leaf _) = true := by
    simp only [marks, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  obtain ⟨tip,base,last⟩ := tip_exists
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    change n ≤ 5 * (marks n).card
    by_cases early : n ≤ 512
    · exact smallCase n hn early
    have prev : n - 1 ≤ 5 * (marks (n-1)).card := ih (n-1) (by omega) (by omega)
    have sub : marks (n-1) ⊆ marks n := fun i h =>
      (member i n).mpr ⟨by have := ((member i _).mp h).1; omega, ((member i _).mp h).2⟩
    by_contra! bad
    have ht := Finset.card_le_card sub
    have deadline : n = 5 * (marks n).card + 1 := by omega
    have absent : n ∉ marks n := by
      intro h
      have lt := Finset.card_lt_card (show marks (n-1) ⊂ marks n from
        ⟨sub, fun back => by have := ((member n _).mp (back h)).1; omega⟩)
      omega
    have one : 1 ∈ marks n := (member 1 n).mpr ⟨by omega, by decide⟩
    let m := (marks n).max' ⟨1,one⟩
    have hm : m ∈ marks n := Finset.max'_mem _ _
    have high (i) (h : i ∈ marks n) : i ≤ m := Finset.le_max' _ _ h
    have pos : 0 < m := high 1 one
    obtain ⟨le,flag⟩ := (member m n).mp hm
    have strict : m < n := lt_of_le_of_ne le (fun e => absent (e ▸ hm))
    have twice : n < 2*m := by
      obtain ⟨i,mi,im,hit⟩ := mark_by_double m pos
      by_contra! ge
      exact mi.not_ge (high i ((member i n).mpr ⟨im.trans ge,hit⟩))
    have agree : marks n = marks m := by
      ext i
      constructor
      · intro h
        exact (member i m).mpr ⟨high i h, ((member i n).mp h).2⟩
      · rw [member,member]
        exact fun h => ⟨h.1.trans le,h.2⟩
    rw [agree] at deadline
    have nonempty : seqT m ≠ leaf := by
      intro h
      have := word_len m
      rw [h,word,List.length_nil] at this
      omega
    obtain ⟨p,x,hp⟩ := snoc nonempty
    have eq : x = leaf := by
      rw [hp] at flag
      exact (test p x).mp flag
    subst x
    have budget := tailCase tip base last m (by omega) p hp
    change m ≤ 5 * (marks m).card → 512 < 5 * (marks m).card + 1 →
      5 * (marks m).card + 1 < 2*m →
      (fun x : BT => tip x.refl.mirror)^[5 * (marks m).card - m] p.refl.mirror = leaf at budget
    obtain ⟨j,hj,hit⟩ := (return_test tip base last m _ p hp).mp
      (budget (by omega) (by omega) (by omega))
    have := high (m+1+j) ((member _ n).mpr ⟨by omega,hit⟩)
    omega

end OMA.R_oeis_a080070_R5_H1_R1
