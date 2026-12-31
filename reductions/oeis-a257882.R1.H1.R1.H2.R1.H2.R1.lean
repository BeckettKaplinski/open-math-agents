import OMAReductions.R_oeis_a257882_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @kumagi
-- Source: https://oeis.org/A257882
-- Uses the Rule 1 injectivity and positivity lemmas of @Brean0
-- in the first reduction, and my coverage theorem in #423388.
-- The short-move argument builds on my zero-start lemma in #423787.
-- Here the cutoff is 7n/16 and the first power of the drop is used.
namespace OMA.R_oeis_a257882_R1_H1_R1_H2_R1_H2_R1
open OMA.S_oeis_a257882 Finset
open scoped Classical

/-- A finite bound on the tail of negative magnitudes. No
injectivity, positivity or greedy rule is needed for this count. -/
def H1 : Prop := ∀ (Y : ℕ → ℤ) (n b : ℕ),
    let D := fun N : ℕ => ((range N).filter fun i =>
      Y (i+1) < 0 ∧ Y (i+2) < 0).card
    let Q := ((range (n+1)).image fun j => -Y j).filter (0 < ·)
    let H := (Icc (1:ℤ) b).filter fun q => ¬∃ j ≤ n, Y j = -q
    2*(Q.filter fun q => (b:ℤ) < q).card + 2*b ≤ n+3+D n+2*H.card

/-- At dyadic times only a small fraction of the initial
interval of backward moves should still be absent. -/
def H2 : Prop := ∀ a d : ℤ, 0 < a → ∃ L : ℕ, ∀ k ≥ L,
    let n : ℕ := 2^k
    1000 * ((Icc (1:ℤ) (7*(n:ℤ)/16)).filter fun q => ¬∃ j ≤ n, y a d j = -q).card ≤ n

/-- Downward variation along the two parity subsequences. -/
def H3 : Prop := ∀ a d : ℤ, 0 < a → ∃ L : ℕ, ∀ k ≥ L,
    let n : ℕ := 2^k
    200 * (∑ i ∈ range n, max 0 (x a d i - x a d (i+2))) ≤ (n:ℤ)^2

lemma runs (Y : ℕ → ℤ) (n : ℕ) :
    let D := fun N : ℕ => ((range N).filter fun i =>
      Y (i+1) < 0 ∧ Y (i+2) < 0).card
    let R := fun N => ((range N).filter fun i => Y (i+1) < 0).card
    2*R n + (if Y (n+1) < 0 then 1 else 0) ≤ n+D n+1 := by
  intro D R
  induction n with
  | zero => simp [R,D]; split <;> omega
  | succ i ih =>
    have fresh (p : ℕ → Prop) [DecidablePred p] :
        ((range (i+1)).filter p).card =
          ((range i).filter p).card + (if p i then 1 else 0) := by
      rw [range_add_one,filter_insert]
      split
      · rw [card_insert_of_notMem (by simp)]
      simp
    unfold R D at *
    rw [fresh,fresh]
    have eq : Y (i+1+1) = Y (i+2) := rfl
    split_ifs at * <;> omega

theorem tail : H1 := by
  intro Y n b D Q H
  let R := (range n).filter fun i => Y (i+1) < 0
  let T := Q.filter fun q => (b:ℤ) < q
  have sub : Q ⊆ insert (-Y 0) (R.image fun i => -Y (i+1)) := by
    intro q hq
    obtain ⟨hq,pos⟩ := mem_filter.mp hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    cases j with
    | zero => exact mem_insert_self _ _
    | succ j =>
      apply mem_insert_of_mem
      have := mem_range.mp hj
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,rfl⟩
  have cap : Q.card ≤ R.card + 1 :=
    (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add card_image_le le_rfl))
  have lower : Icc (1:ℤ) b ∪ T ⊆ Q ∪ H := by
    intro q hq
    rcases mem_union.mp hq with low|high
    · by_cases h : ∃ j ≤ n, Y j = -q
      · obtain ⟨j,hj,e⟩ := h
        apply mem_union_left
        have := (mem_Icc.mp low).1
        exact mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_range.mpr (by omega),by omega⟩,by omega⟩
      exact mem_union_right _ (mem_filter.mpr ⟨low,h⟩)
    exact mem_union_left _ (mem_filter.mp high).1
  have dis : Disjoint (Icc (1:ℤ) b) T := by
    apply disjoint_left.mpr
    intro q lo hi
    exact (not_lt_of_ge (mem_Icc.mp lo).2) (mem_filter.mp hi).2
  have s := (card_le_card lower).trans (card_union_le _ _)
  rw [card_union_of_disjoint dis,Int.card_Icc] at s
  have p : 2*R.card + (if Y (n+1)<0 then 1 else 0) ≤ n+D n+1 := runs Y n
  change 2*T.card + 2*b ≤ _
  omega

/-- Keep the variation of the block alone. This permits the
potential estimate below instead of charging the whole prefix. -/
theorem block (X Y : ℕ → ℤ) (inj : Function.Injective Y)
    (step : ∀ i, X (i+1) = X i + Y (i+1)) (n : ℕ) :
    let D := fun N : ℕ => ((range N).filter fun i =>
      Y (i+1) < 0 ∧ Y (i+2) < 0).card
    let H := ((Icc (1:ℤ) (7*(n:ℤ)/16)).filter fun q => ¬∃ j ≤ n, Y j = -q)
    let V := fun N : ℕ => ∑ i ∈ range N, max 0 (X i-X (i+2))
    7*(n:ℤ)*D (2*n) ≤ 7*(n:ℤ)*D n + 14*n*H.card + 8*(V (2*n)-V n) := by
  intro D H V
  let P := fun i => Y (i+1) < 0 ∧ Y (i+2) < 0
  let G := (Ico n (2*n)).filter fun i => 7*(n:ℤ) < 8*(X i-X (i+2))
  let S := fun (r : ℕ) => (range (2*n)).filter fun i =>
    n ≤ i ∧ Y (i+r+1) < 0 ∧ 16*(-Y (i+r+1)) ≤ 7*(n:ℤ)
  have small (r : ℕ) : (S r).card ≤ H.card := by
    apply card_le_card_of_injOn (fun i => -Y (i+r+1))
    · intro i hi
      obtain ⟨_,lo,neg,h⟩ := mem_filter.mp hi
      change -Y (i+r+1) ∈ H
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      rintro ⟨j,hj,eq⟩
      have := inj (show Y j = Y (i+r+1) by omega)
      omega
    · intro i _ j _ he
      have := inj (neg_injective he)
      omega
  have sub : (range (2*n)).filter P ⊆
      ((range n).filter P ∪ S 0) ∪ (S 1 ∪ G) := by
    intro i hi
    obtain ⟨hi,neg,neg'⟩ := mem_filter.mp hi
    by_cases old : i < n
    · exact mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨mem_range.mpr old,neg,neg'⟩))
    by_cases a : 16*(-Y (i+1)) ≤ 7*(n:ℤ)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,by omega,neg,a⟩))
    apply mem_union_right
    by_cases b : 16*(-Y (i+2)) ≤ 7*(n:ℤ)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,by omega,neg',b⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,mem_range.mp hi⟩,?_⟩
    have e : X (i+2) = X (i+1)+Y (i+2) := step (i+1)
    have := step i
    omega
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have count : (D (2*n):ℤ) ≤ D n + 2*(H.card:ℤ) + G.card := by
    have r := small 0
    have t := small 1
    unfold D
    unfold P at h
    omega
  have pay : (∑ _i ∈ G, 7*(n:ℤ)) ≤ ∑ i ∈ G, 8*max 0 (X i-X (i+2)) := by
    apply sum_le_sum
    intro i hi
    have := (mem_filter.mp hi).2
    omega
  have cover : (∑ i ∈ G, max 0 (X i-X (i+2))) ≤
      ∑ i ∈ Ico n (2*n), max 0 (X i-X (i+2)) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_max_left _ _)
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at pay
  rw [sum_Ico_eq_sub _ (by omega : n ≤ 2*n)] at cover
  unfold V
  linarith only [pay,cover,mul_le_mul_of_nonneg_left count (Int.natCast_nonneg n)]

/-- The estimate retains V(n) in the bound for D(n). Upon
doubling, the newly charged variation cancels part of that term. -/
theorem potential (a d : ℤ) (ha : 0 < a) (L : ℕ)
    (holes : ∀ k ≥ L, let n : ℕ := 2^k
      1000 * ((Icc (1:ℤ) (7*(n:ℤ)/16)).filter fun q => ¬∃ j ≤ n, y a d j = -q).card ≤ n)
    (variation : ∀ k ≥ L, let n : ℕ := 2^k
      200 * (∑ i ∈ range n, max 0 (x a d i-x a d (i+2))) ≤ (n:ℤ)^2) :
    let D := fun N : ℕ => ((range N).filter fun i =>
      y a d (i+1) < 0 ∧ y a d (i+2) < 0).card
    let V := fun N : ℕ => ∑ i ∈ range N, max 0 (x a d i-x a d (i+2))
    ∀ k ≥ L, let n : ℕ := 2^k
      896*(n:ℤ)*D n ≤ 7*(n:ℤ)^2 + 2048*V n + 896*n*(2:ℤ)^L := by
  intro D V k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro n
    have cap : D n ≤ n := (card_le_card (filter_subset _ _)).trans (card_range _).le
    have b : (D n:ℤ) ≤ (2:ℤ)^L := by exact_mod_cast cap
    have v : 0 ≤ V n := sum_nonneg fun _ _ => le_max_left _ _
    linarith only [mul_le_mul_of_nonneg_left b (Int.natCast_nonneg n), v, sq_nonneg (n:ℤ)]
  | succ k hk ih =>
    let n : ℕ := 2^k
    let H := ((Icc (1:ℤ) (7*(n:ℤ)/16)).filter fun q => ¬∃ j ≤ n, y a d j = -q)
    have h : 1000*(H.card:ℤ) ≤ n := by
      have q : 1000*H.card ≤ n := holes k hk
      exact_mod_cast q
    have t : 200*V n ≤ (n:ℤ)^2 := variation k hk
    have b : 7*(n:ℤ)*D (2*n) ≤ 7*(n:ℤ)*D n + 14*n*H.card + 8*(V (2*n)-V n) :=
      block _ _ (Kimberling.basics a d ha.le).2.1 (Kimberling.x_add a d) n
    change 896*(n:ℤ)*D n ≤ 7*(n:ℤ)^2 + 2048*V n + 896*n*(2:ℤ)^L at ih
    dsimp only
    rw [pow_succ']
    change 896*((↑(2*n:ℕ):ℤ))*D (2*n) ≤
      7*((↑(2*n:ℕ):ℤ))^2 + 2048*V (2*n) + 896*((↑(2*n:ℕ):ℤ))*(2:ℤ)^L
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [ih,t,b,mul_le_mul_of_nonneg_left h (Int.natCast_nonneg n),
      sq_nonneg (n:ℤ)]

lemma counts (holes : H2) (variation : H3) (a d : ℤ) (ha : 0 < a) :
    let D := fun N : ℕ => ((range N).filter fun i =>
      y a d (i+1) < 0 ∧ y a d (i+2) < 0).card
    ∃ L : ℕ, ∀ k ≥ L, let n : ℕ := 2^k
      1000 * ((Icc (1:ℤ) (7*(n:ℤ)/16)).filter fun q => ¬∃ j ≤ n, y a d j = -q).card ≤ n ∧
      10000 * D n ≤ 193*n + 10000*2^L := by
  intro D
  obtain ⟨J,g⟩ := holes a d ha
  obtain ⟨I,h⟩ := variation a d ha
  let L := max J I
  refine ⟨L,?_⟩
  intro k hk n
  refine ⟨g k (by unfold L at hk; omega),?_⟩
  let V := fun N : ℕ => ∑ i ∈ range N, max 0 (x a d i-x a d (i+2))
  have p : 896*(n:ℤ)*D n ≤ 7*(n:ℤ)^2 + 2048*V n + 896*n*(2:ℤ)^L :=
    potential a d ha L (fun j hj => g j (by unfold L at hj; omega))
      (fun j hj => h j (by unfold L at hj; omega)) k hk
  have q : 200*V n ≤ (n:ℤ)^2 := h k (by unfold L at hk; omega)
  have np : 0 < n := by unfold n; positivity
  have claim : 10000*(D n:ℤ) ≤ 193*(n:ℤ) + 10000*(2:ℤ)^L := by
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℤ) by omega)
    linarith only [p,q,sq_nonneg (n:ℤ)]
  exact_mod_cast claim

lemma cutoff (t : ℕ) (ht : 71 ≤ t) :
    3*(56*t)*(56*t+1) ≤ (97*t)*(97*t+1) := by
  nlinarith [Nat.mul_le_mul_left t ht]

/-- At all sufficiently large powers of two, the hypotheses
supply the parent's test simultaneously for all K ≤ n/300. -/
theorem window (runs_bound : H1) (holes : H2) (variation : H3)
    (a d : ℤ) (ha : 0 < a) :
    let D := fun N : ℕ => ((range N).filter fun i =>
      y a d (i+1) < 0 ∧ y a d (i+2) < 0).card
    let Q := fun n : ℕ => ((range (n+1)).image fun j => -y a d j).filter (0 < ·)
    ∃ C : ℕ, ∀ k K : ℕ, let n : ℕ := 2^k
      C ≤ n → 300*K ≤ n →
      ∃ b m : ℕ, 3*b*(b+1) ≤ m*(m+1) ∧
        K + D n + 3*((Q n).filter fun q => (b:ℤ) < q).card + m ≤ n := by
  intro D Q
  obtain ⟨L,h⟩ := counts holes variation a d ha
  refine ⟨65536*(2^L+1),?_⟩
  intro k K n hn hK
  have kl : L ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (show 2^L ≤ 2^k by change 2^L ≤ n; omega)
  have non : 0 < 2^L := by positivity
  have ge : 7 ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (show 2^7 ≤ 2^k by change 128 ≤ n; omega)
  let t := 2^(k-7)
  have scale : n = 128*t := by
    change 2^k = 2^7 * 2^(k-7)
    rw [←pow_add,Nat.add_sub_of_le ge]
  have floor_eq : 7*(n:ℤ)/16 = ((↑(56*t:ℕ)):ℤ) := by omega
  let W := (Icc (1:ℤ) ((↑(56*t:ℕ)):ℤ)).filter fun q => ¬∃ j ≤ n, y a d j = -q
  have test : 1000 * ((Icc (1:ℤ) (7*(n:ℤ)/16)).filter fun q => ¬∃ j ≤ n, y a d j = -q).card ≤ n ∧
      10000 * D n ≤ 193*n + 10000*2^L := h k kl
  rw [floor_eq] at test
  let T := (Q n).filter fun q => ((↑(56*t:ℕ)):ℤ) < q
  have cap : 2*T.card+2*(56*t) ≤ n+3+D n+2*W.card := runs_bound (y a d) n (56*t)
  refine ⟨56*t,97*t,cutoff t (by omega),?_⟩
  change 1000*W.card ≤ n ∧ _ at test
  change K + D n + 3*T.card + 97*t ≤ n
  omega

/-- Quantitative form. The initial waiting time depends on the
seeds, while the coefficient of K is absolute. -/
theorem linear (holes : H2) (variation : H3) (a d : ℤ) (ha : 0 < a) :
    ∃ C : ℕ, ∀ K : ℕ, ∀ v : ℤ, 0 < v → v ≤ K →
      ∃ i ≤ max C (600*K), x a d i = v := by
  obtain ⟨C,h⟩ := window tail holes variation a d ha
  refine ⟨2*(C+1),?_⟩
  intro K v hv vk
  let s := max (C+1) (300*K)
  let k := s.log2+1
  have p : s < 2^k := Nat.lt_log2_self
  have u : 2^k ≤ 2*s := by
    unfold k
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by unfold s; omega))
  unfold s at p u
  obtain ⟨b,m,hm,hb⟩ := h k K (by omega) (by omega)
  obtain ⟨i,hi,e⟩ := OMA.R_oeis_a257882_R1_H1_R1_H2_R1.covered
    OMA.R_oeis_a257882_R1_H1_R1_H2_R1.packing a d ha K (2^k) b m hm hb v hv vk
  exact ⟨i,by omega,e⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a257882_R1_H1_R1_H2_R1.H2 := by
  intro runs_bound holes variation a d ha K
  obtain ⟨C,h⟩ := window runs_bound holes variation a d ha
  let k := C+300*K
  have p : C+300*K < 2^k := Nat.lt_two_pow_self
  obtain ⟨b,m,hm,hb⟩ := h k K (by omega) (by omega)
  exact ⟨2^k,b,m,hm,hb⟩

end OMA.R_oeis_a257882_R1_H1_R1_H2_R1_H2_R1
