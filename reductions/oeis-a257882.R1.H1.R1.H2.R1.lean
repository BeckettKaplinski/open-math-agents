import OMAReductions.R_oeis_a257882_R1_H1_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a257882_R1_H1_R1_H2_R1
open OMA.S_oeis_a257882 Finset
open scoped Classical

/-- Losing a position forces either consecutive descents or
substantial downward variation, even after trimming outliers.
S is an arbitrary set of retained positive magnitudes. -/
def H1 : Prop := ∀ a d v : ℤ, 0 < a → 0 < v → ∀ N : ℕ,
    (∀ i ≤ N, x a d i ≠ v) → ∀ S : Finset ℤ, (∀ q ∈ S, 0 < q) →
    let D := ((range N).filter fun i => y a d (i+1) < 0 ∧ y a d (i+2) < 0).card
    let Q := ((range (N+1)).image fun j => -y a d j).filter (0 < ·)
    ∃ k : ℕ, N+1 ≤ v.toNat + D + 3*(Q \ S).card + k ∧
      (k:ℤ)*(k+1) ≤ 6 * ∑ q ∈ S, q

/-- A sufficient condition purely on the differences. Only two
counts are required at a chosen cutoff b. The initial d is in
the history and can itself obstruct a backward move. -/
def H2 : Prop := ∀ a d : ℤ, 0 < a → ∀ K : ℕ, ∃ N b m : ℕ,
    let D := ((range N).filter fun i => y a d (i+1) < 0 ∧ y a d (i+2) < 0).card
    let Q := ((range (N+1)).image fun j => -y a d j).filter (0 < ·)
    3*b*(b+1) ≤ m*(m+1) ∧
      K + D + 3*(Q.filter fun q => (b:ℤ) < q).card + m ≤ N

-- Distinct positive integers pack above a triangle. From
-- @Zihanbubu, PR 403248, reductions/oeis-a257881.R1.H2.R1.H1.R1.H1.R1.lean.
private theorem mass (s : Finset ℕ) (g : ℕ → ℤ) (inj : Function.Injective g)
    (pos : ∀ i ∈ s, 0 < g i) :
    (s.card : ℤ) * (s.card + 1 : ℤ) ≤ 2 * ∑ i ∈ s, g i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := s.exists_max_image g ne
      have sub : s.image g ⊆ Icc (1 : ℤ) (g i) := by
        intro z hz
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
        exact mem_Icc.mpr ⟨pos j hj,hm j hj⟩
      have C := card_le_card sub
      rw [card_image_of_injective _ inj, Int.card_Icc] at C
      have L : (s.card : ℤ) ≤ g i := by have := pos i hi; omega
      have K := ih (s.erase i) (erase_ssubset hi)
        (fun j hj => pos j (mem_of_mem_erase hj))
      have E : ((s.erase i).card : ℤ) = s.card - 1 := by
        have := card_erase_add_one hi
        omega
      rw [E] at K
      rw [← sum_erase_add _ _ hi]
      nlinarith
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp

/-- For one role in the charging argument, at most one origin is
lost per excluded magnitude. On every subset of the remaining
origins the sum of the payments is bounded by the retained mass. -/
lemma trim (G : Finset ℕ) (Q S : Finset ℤ) (hs : ∀ q ∈ S, 0 < q)
    (f : ℕ → ℤ) (h : ∀ i ∈ G, 0 < f i → f i ∈ Q)
    (inj : ∀ i ∈ G, ∀ j ∈ G, 0 < f i → f i = f j → i = j) :
    ∃ E ⊆ G, E.card ≤ (Q \ S).card ∧
      ∀ W ⊆ G, Disjoint W E → (∑ i ∈ W, f i) ≤ ∑ q ∈ S, q := by
  let E := G.filter fun i => 0 < f i ∧ f i ∉ S
  refine ⟨E,filter_subset _ _,?_,?_⟩
  · apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨hg,hp,hn⟩ := mem_filter.mp hi
      exact mem_sdiff.mpr ⟨h i hg hp,hn⟩
    · intro i hi j hj eq
      obtain ⟨hg,hp,_⟩ := mem_filter.mp hi
      exact inj i hg j (mem_filter.mp hj).1 hp eq
  intro W hw dis
  let T := W.filter fun i => 0 < f i
  have ht : T ⊆ W := filter_subset _ _
  have hi : Set.InjOn f ↑T := fun i h₁ j h₂ eq =>
    inj i (hw (ht h₁)) j (hw (ht h₂)) (mem_filter.mp h₁).2 eq
  have sub : T.image f ⊆ S := by
    intro q hq
    obtain ⟨i,hh,rfl⟩ := mem_image.mp hq
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hh
    by_contra out
    exact disjoint_left.mp dis h₁ (mem_filter.mpr ⟨hw h₁,h₂,out⟩)
  calc
    _ ≤ ∑ i ∈ T, f i := by
      unfold T
      rw [sum_filter]
      apply sum_le_sum
      intro i _
      split <;> omega
    _ = ∑ q ∈ T.image f, q := by rw [sum_image hi]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun q hq _ => (hs q hq).le

lemma three_roles (G : Finset ℕ) (Q S : Finset ℤ) (hs : ∀ q ∈ S, 0 < q)
    (X f g h : ℕ → ℤ) (hx : Function.Injective X)
    (pos : ∀ i ∈ G, 0 < X i)
    (pay : ∀ i ∈ G, X i ≤ f i + g i + h i)
    (ok : ∀ u ∈ [f,g,h], (∀ i ∈ G, 0 < u i → u i ∈ Q) ∧
      (∀ i ∈ G, ∀ j ∈ G, 0 < u i → u i = u j → i = j)) :
    ∃ k : ℕ, G.card ≤ 3*(Q \ S).card + k ∧
      (k:ℤ)*(k+1) ≤ 6 * ∑ q ∈ S, q := by
  obtain ⟨a,_,ca,ma⟩ := trim G Q S hs f (ok f (by simp)).1 (ok f (by simp)).2
  obtain ⟨b,_,cb,mb⟩ := trim G Q S hs g (ok g (by simp)).1 (ok g (by simp)).2
  obtain ⟨c,_,cc,mc⟩ := trim G Q S hs h (ok h (by simp)).1 (ok h (by simp)).2
  let W := G \ (a ∪ b ∪ c)
  have sub : W ⊆ G := sdiff_subset
  have dis : Disjoint W (a ∪ b ∪ c) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 h₂
  rw [disjoint_union_right, disjoint_union_right] at dis
  refine ⟨W.card,?_,?_⟩
  · have bound := card_le_card (show G ⊆ W ∪ (a ∪ b ∪ c) by
      intro i hi
      by_cases hmem : i ∈ a ∪ b ∪ c
      · exact mem_union_right _ hmem
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hmem⟩))
    have := card_union_le W (a ∪ b ∪ c)
    have := card_union_le (a ∪ b) c
    have := card_union_le a b
    omega
  have low := mass W X hx fun i hi => pos i (sub hi)
  have up : (∑ i ∈ W, X i) ≤ ∑ i ∈ W, (f i + g i + h i) :=
    sum_le_sum fun i hi => pay i (sub hi)
  rw [sum_add_distrib, sum_add_distrib] at up
  linarith only [low,up,ma W sub dis.1.1,mb W sub dis.1.2,mc W sub dis.2]

/-- For a skipped target v, every ascent starting above v
needs its own earlier blocker, as in @Zihanbubu's sibling
reductions/oeis-a257882.R1.H1.R1.H1.R1.lean. -/
lemma blocker (a d v : ℤ) (hv : 0 < v) (N : ℕ) (miss : ∀ i ≤ N, x a d i ≠ v)
    (i : ℕ) (hi : i ≤ N) (up : 0 < y a d (i+1)) (high : v < x a d i) :
    ∃ j ≤ N, -y a d j = x a d i - v := by
  rcases Kimberling.choices a d i with down|rise
  · exact (down.2.1.not_ge up.le).elim
  by_contra bad
  apply rise.2.2.2.1 (v-x a d i) (by omega) (by omega)
  · rintro ⟨j,hj,he⟩
    exact bad ⟨j,hj.trans hi,by omega⟩
  · rintro ⟨j,hj,he⟩
    exact miss j (hj.trans hi) (by omega)

theorem packing : H1 := by
  intro a d v ha hv N miss S hs D Q
  obtain ⟨ix,iy,_,hp,hn⟩ := Kimberling.basics a d ha.le
  let G := (range N).filter fun i => v < x a d i ∧
    ¬ (y a d (i+1) < 0 ∧ y a d (i+2) < 0)
  have size : N+1 ≤ v.toNat + D + G.card := by
    let L := (range N).filter fun i => x a d i < v
    let J := (range N).filter fun i => y a d (i+1) < 0 ∧ y a d (i+2) < 0
    have sub : range N ⊆ L ∪ J ∪ G := by
      intro i hi
      have hv' := miss i (mem_range.mp hi).le
      by_cases h : x a d i < v
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))
      by_cases hj : y a d (i+1) < 0 ∧ y a d (i+2) < 0
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,hj⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨hi,by omega,hj⟩)
    have c : L.card ≤ (Ioo (0:ℤ) v).card := by
      apply card_le_card_of_injOn (x a d) _ ix.injOn
      intro i hi
      refine mem_Ioo.mpr ⟨?_,(mem_filter.mp hi).2⟩
      cases i with
      | zero => exact ha
      | succ i => exact hp i
    rw [Int.card_Ioo] at c
    have e := card_le_card sub
    rw [card_range] at e
    have j : J.card = D := rfl
    have := card_union_le (L ∪ J) G
    have := card_union_le L J
    omega

  let X := fun i => x a d i - v
  let f := fun i => if 0 < y a d (i+1) then X i else 0
  let g := fun i => if y a d (i+1) < 0 then X (i+1) else 0
  let h := fun i => if y a d (i+1) < 0 then -y a d (i+1) else 0
  have hi (i : ℕ) (h₁ : i ∈ G) : i < N := mem_range.mp (mem_filter.mp h₁).1
  have mem (i : ℕ) (hin : i ≤ N) (up : 0 < y a d (i+1))
      (ht : 0 < X i) : X i ∈ Q := by
    obtain ⟨j,hj,e⟩ := blocker a d v hv N miss i hin up (sub_pos.mp ht)
    exact mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_range.mpr (by omega),e⟩,ht⟩
  have inx : Function.Injective X := by
    intro i j e
    unfold X at e
    exact ix (by omega)
  have pos (i : ℕ) (h₁ : i ∈ G) : 0 < X i := sub_pos.mpr (mem_filter.mp h₁).2.1
  have pay (i : ℕ) (_ : i ∈ G) : X i ≤ f i + g i + h i := by
    have := hn i
    unfold f g h X
    rw [Kimberling.x_add]
    split_ifs <;> omega
  have bound : ∃ k : ℕ, G.card ≤ 3*(Q \ S).card + k ∧
      (k:ℤ)*(k+1) ≤ 6 * ∑ q ∈ S, q := by
    apply three_roles G Q S hs X f g h inx pos pay
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl
    · constructor
      · intro i h₁ high
        unfold f at high ⊢
        split <;> rename_i up
        · exact mem i (hi i h₁).le up (pos i h₁)
        · rw [if_neg up] at high; omega
      · intro i _ j _ h₁ e
        unfold f at h₁ e
        apply inx
        split_ifs at h₁ e <;> omega
    · constructor
      · intro i h₁ high
        unfold g at high ⊢
        have hn' : y a d (i+2) ≠ 0 := hn (i+1)
        have hd := (mem_filter.mp h₁).2.2
        split
        next neg =>
          rw [if_pos neg] at high
          have hu : 0 < y a d (i+2) := by omega
          exact mem (i+1) (hi i h₁) hu high
        next nonneg => rw [if_neg nonneg] at high; omega
      · intro i _ j _ h₁ e
        unfold g at h₁ e
        apply Nat.succ.inj
        apply inx
        split_ifs at h₁ e <;> omega
    · constructor
      · intro i h₁ high
        unfold h at high ⊢
        split
        next neg =>
          exact mem_filter.mpr ⟨mem_image.mpr ⟨i+1,mem_range.mpr (Nat.succ_lt_succ (hi i h₁)),rfl⟩,by omega⟩
        next nonneg => rw [if_neg nonneg] at high; omega
      · intro i _ j _ h₁ e
        unfold h at h₁ e
        apply Nat.succ.inj
        apply iy
        change y a d (i+1) = y a d (j+1)
        split_ifs at h₁ e <;> omega
  obtain ⟨k,hk,hm⟩ := bound
  exact ⟨k,by omega,hm⟩

/-- A second criterion retaining every downward magnitude.
At the 5/32 variation scale from the zero-start sibling, a
1/48 bound on consecutive descents suffices to fill the first
N/96 positions. This needs no upper bound on individual jumps. -/
theorem travel (a d : ℤ) (ha : 0 < a) (K N : ℕ)
    (hk : 96*K ≤ N) :
    let D := ((range N).filter fun i => y a d (i+1) < 0 ∧ y a d (i+2) < 0).card
    let Q := ((range (N+1)).image fun j => -y a d j).filter (0 < ·)
    48*D ≤ N → 32*(∑ q ∈ Q, q) ≤ 5*(N:ℤ)^2 →
    ∀ v : ℤ, 0 < v → v ≤ K → ∃ i ≤ N, x a d i = v := by
  intro D Q hd hm v hv hv'
  by_contra! miss
  have hs : ∀ q ∈ Q, 0 < q := fun _ h => (mem_filter.mp h).2
  obtain ⟨k,hk',h⟩ := packing a d v ha hv N miss Q hs
  change N+1 ≤ v.toNat + D + 3*(Q \ Q).card + k at hk'
  simp at hk'
  have up : 31*(N:ℤ) < 32*(k:ℤ) := by omega
  have sq := mul_self_lt_mul_self (by positivity) up
  nlinarith [sq_nonneg (N:ℤ)]

lemma triangle (b : ℕ) :
    2*(∑ q ∈ Icc (1:ℤ) b, q) = (b:ℤ)*(b+1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have e : Icc (1:ℤ) (↑(b+1)) = insert ((b:ℤ)+1) (Icc (1:ℤ) b) := by
      ext q; simp only [mem_Icc,mem_insert]; omega
    rw [e,sum_insert (by simp)]
    push_cast
    linarith

/-- A check using only differences through index N+1 guarantees
that every positive position up to K was visited by index N. -/
theorem covered (pay : H1) (a d : ℤ) (ha : 0 < a) (K N b m : ℕ) :
    let D := ((range N).filter fun i => y a d (i+1) < 0 ∧ y a d (i+2) < 0).card
    let Q := ((range (N+1)).image fun j => -y a d j).filter (0 < ·)
    3*b*(b+1) ≤ m*(m+1) →
    K + D + 3*(Q.filter fun q => (b:ℤ) < q).card + m ≤ N →
    ∀ v : ℤ, 0 < v → v ≤ K → ∃ i ≤ N, x a d i = v := by
  intro D Q hm hn v hv hv'
  by_contra! miss
  let S := Icc (1:ℤ) b
  have hs : ∀ q ∈ S, 0 < q := fun _ h => (mem_Icc.mp h).1
  obtain ⟨k,hk,h⟩ := pay a d v ha hv N miss S hs
  have trim_eq : Q \ S = Q.filter fun q => (b:ℤ) < q := by
    ext q
    constructor
    · intro hq'
      obtain ⟨hq,hout⟩ := mem_sdiff.mp hq'
      have hp := (mem_filter.mp hq).2
      exact mem_filter.mpr ⟨hq,lt_of_not_ge (fun hl => hout (mem_Icc.mpr ⟨hp,hl⟩))⟩
    · intro h'
      obtain ⟨hq,hl⟩ := mem_filter.mp h'
      exact mem_sdiff.mpr ⟨hq,fun he => hl.not_ge (mem_Icc.mp he).2⟩
  change N+1 ≤ v.toNat + D + 3*(Q \ S).card + k at hk
  rw [trim_eq] at hk
  have high : (m:ℤ) < k := by omega
  have e : 2*(∑ q ∈ S, q) = (b:ℤ)*(b+1) := triangle b
  have h' : 3*(b:ℤ)*(b+1) ≤ (m:ℤ)*(m+1) := by exact_mod_cast hm
  nlinarith [mul_self_le_mul_self (show 0 ≤ (m:ℤ) by omega) high.le]

theorem main : H1 → H2 → OMA.R_oeis_a257882_R1_H1_R1.H2 := by
  intro pay h a d ha ha' v hv
  have pos : 0 < a := by omega
  obtain ⟨N,b,m,hm,hn⟩ := h a d pos v.toNat
  obtain ⟨i,_,e⟩ := covered pay a d pos v.toNat N b m hm hn v hv (by omega)
  exact ⟨i,e⟩

end OMA.R_oeis_a257882_R1_H1_R1_H2_R1
