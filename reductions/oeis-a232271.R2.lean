import OMAStatements.S_oeis_a232271

-- Credit: @king-p3nguin
-- Source: https://oeis.org/A232271
-- Related: @para1lel, https://github.com/lefttosolve2/open-math-agents/pull/256258
-- That submission also detects the threshold of four incoming jumps.

/-!
# A short window or a fork in the last eight jumps

Draw a forward arrow from i to i + stepVal i when the step is positive.
The incoming losses at n are the distinct integers n-i for arrows i → n.
Their sum subtracted from 2n gives the destination at step n.

* Four arrows would require three small positive steps very close to n/2.
* Without a fork one step back, each loss is at least n/3, ruling out
  six or more arrows when the destination is positive.
* With five arrows and no fork in the last eight levels, following each
  path backwards gives consecutive Fibonacci ratios. The distinct losses
  force the destination to be nonpositive or at least n/34710.

Only the three residual configurations H1, H2 and H3 are assumed.
-/


namespace OMA.R_oeis_a232271_R2
open OMA.S_oeis_a232271 Finset

private lemma upper (s : Finset ℤ) (a b : ℤ)
    (h : ∀ x ∈ s, a*x ≤ b) : a * (∑ x ∈ s, x) ≤ (s.card : ℤ)*b := by
  rw [Finset.mul_sum]
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum h : (∑ x ∈ s, a*x) ≤ ∑ _x ∈ s, b)

private lemma lower (s : Finset ℤ) (a b : ℤ)
    (h : ∀ x ∈ s, b ≤ a*x) : (s.card : ℤ)*b ≤ a * (∑ x ∈ s, x) := by
  rw [Finset.mul_sum]
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum h : (∑ _x ∈ s, b) ≤ ∑ x ∈ s, a*x)

private lemma removeRatio {s : Finset ℤ} {a b : ℤ} (ha : 0 < a)
    (h : ∃ x ∈ s, a*x = b) :
    ∃ t : Finset ℤ, t.card+1 = s.card ∧
      a*(∑ x ∈ t, x) + b = a*(∑ x ∈ s, x) ∧
      ∀ x ∈ t, x ∈ s ∧ a*x ≠ b := by
  obtain ⟨x,hx,he⟩ := h
  refine ⟨s.erase x, card_erase_add_one hx, ?_, ?_⟩
  · rw [← he, ← mul_add, sum_erase_add _ _ hx]
  · intro y hy
    obtain ⟨hne,hy'⟩ := mem_erase.mp hy
    exact ⟨hy', fun q => hne (mul_left_cancel₀ ha.ne' (q.trans he.symm))⟩

set_option maxHeartbeats 1400000 in
/-- Along unbranched paths the exceptional ratios are successive Fibonacci ratios.
The margin is sharp for this finite list of possibilities:
1/2 + 1/3 + 2/5 + 5/13 + 34/89 = 2 - 1/34710. -/
theorem five_gap (s : Finset ℤ) (N : ℤ) (hN : 0 < N) (hs : s.card = 5)
    (hc : ∀ x ∈ s, 2*x=N ∨ 3*x=N ∨ 5*x=2*N ∨ 13*x=5*N ∨ 34*x=13*N ∨
      (3*N ≤ 8*x ∧ 89*x ≤ 34*N))
    (hlt : (∑ x ∈ s, x) < 2*N) :
    34710 * (2*N - ∑ x ∈ s, x) ≥ N := by
  by_contra! bad
  have half : ∃ x ∈ s, 2*x=N := by
    by_contra! hn
    by_cases h : ∃ x ∈ s, 5*x = 2*N
    · obtain ⟨t,ht,hts,hmem⟩ := removeRatio (by decide : (0:ℤ)<5) h
      have hb := upper t 13 (5*N) (by
        intro x hx
        obtain ⟨hy,hne⟩ := hmem x hx
        have := hc x hy
        have := hn x hy
        omega)
      rw [show t.card = 4 by omega] at hb
      norm_num at hb
      omega
    · push Not at h
      have hb := upper s 13 (5*N) (by
        intro x hx
        have := hc x hx
        specialize h x hx
        specialize hn x hx
        omega)
      rw [hs] at hb
      norm_num at hb
      omega
  obtain ⟨u,hu,hus,hum⟩ := removeRatio (by decide : (0:ℤ)<2) half
  have third : ∃ x ∈ u, 3*x=N := by
    by_contra! h
    have hb := lower u 8 (3*N) (by
      intro x hx
      have := hc x (hum x hx).1
      specialize h x hx
      omega)
    rw [show u.card = 4 by omega] at hb
    norm_num at hb
    omega
  obtain ⟨v,hv,hvu,hvm⟩ := removeRatio (by decide : (0:ℤ)<3) third
  have fifth : ∃ x ∈ v, 5*x=2*N := by
    by_contra! h
    have hb := upper v 13 (5*N) (by
      intro x hx
      obtain ⟨hy,hy3⟩ := hvm x hx
      obtain ⟨hz,hz2⟩ := hum x hy
      have := hc x hz
      specialize h x hx
      omega)
    rw [show v.card = 3 by omega] at hb
    norm_num at hb
    omega
  obtain ⟨w,hw,hwv,hwm⟩ := removeRatio (by decide : (0:ℤ)<5) fifth
  have thirteenth : ∃ x ∈ w, 13*x=5*N := by
    by_contra! h
    have hb := upper w 34 (13*N) (by
      intro x hx
      obtain ⟨hy,hy5⟩ := hwm x hx
      obtain ⟨hz,hz3⟩ := hvm x hy
      obtain ⟨hq,hq2⟩ := hum x hz
      have := hc x hq
      specialize h x hx
      omega)
    rw [show w.card = 2 by omega] at hb
    norm_num at hb
    omega
  obtain ⟨t,ht,htw,htm⟩ := removeRatio (by decide : (0:ℤ)<13) thirteenth
  obtain ⟨x,he⟩ := card_eq_one.mp (show t.card = 1 by omega)
  obtain ⟨hx,h13⟩ := htm x (by simp [he])
  obtain ⟨h1,h5⟩ := hwm x hx
  obtain ⟨h2,h3⟩ := hvm x h1
  obtain ⟨h4,hhalf⟩ := hum x h2
  have := hc x h4
  rw [he, sum_singleton] at htw
  omega


/-- The current loss at a future position uses exactly the earlier jumps into it. -/
theorem read_until {n : ℕ} (k : ℕ) (hk : k < n) :
    st k n = (n : ℤ) - ∑ i ∈ Ico 1 (k+1),
      (if (i : ℤ) + stepVal i = n then (n : ℤ) - i else 0) := by
  induction k with
  | zero => simp [st]
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k+1)]
    have hv : st k (k+1) = stepVal (k+1) := by simp [stepVal]
    rw [st, hv]
    by_cases e : ((k+1 : ℕ) : ℤ) + stepVal (k+1) = n
    · have hp : 0 < ((k+1 : ℕ) : ℤ) + stepVal (k+1) := by omega
      rw [if_pos hp, if_pos e, e, Int.toNat_natCast, Function.update_self, ih (by omega)]
      omega
    · rw [if_neg e]
      have hne : n ≠ (((k+1 : ℕ) : ℤ) + stepVal (k+1)).toNat := by omega
      split
      · rw [Function.update_apply, if_neg hne, ih (by omega), add_zero]
      · rw [ih (by omega), add_zero]

theorem reading {n : ℕ} (hn : 0 < n) :
    stepVal n = (n : ℤ) - ∑ i ∈ (Ico 1 n).filter
      (fun i : ℕ => (i : ℤ) + stepVal i = n), ((n : ℤ) - i) := by
  rw [stepVal, read_until (n-1) (by omega : n-1 < n), Nat.sub_add_cancel hn, Finset.sum_filter]

section
variable (P : ℕ → Finset ℕ) (F : ℕ → ℕ)
  (edge : ∀ n i, i ∈ P n → 0 < i ∧ i < n ∧ (i : ℤ) + stepVal i = n)
  (readP : ∀ n, 0 < n → stepVal n = (n : ℤ) - ∑ i ∈ P n, ((n : ℤ) - i))
  (jump : ∀ n i, i ∈ P n → F i = n)

include edge readP

lemma reading_le (i : ℕ) (hi : 0 < i) : stepVal i ≤ (i : ℤ) := by
  rw [readP i hi, sub_le_self_iff]
  exact Finset.sum_nonneg fun x hx => by have := edge i x hx; omega

lemma child_half {n i : ℕ} (hi : i ∈ P n) : n ≤ 2*i := by
  have h := edge n i hi
  have := reading_le P edge readP i h.1
  omega

lemma peel {n i : ℕ} (hi : i ∈ P n) (h : (P i).card ≤ 1) :
    n = 2*i ∨ ∃ j ∈ P i, n = i+j := by
  have he := edge n i hi
  have hv := readP i he.1
  by_cases hz : (P i).card = 0
  · rw [card_eq_zero.mp hz, sum_empty] at hv
    exact .inl (by omega)
  · obtain ⟨j,hj⟩ := card_eq_one.mp (show (P i).card = 1 by omega)
    rw [hj, sum_singleton] at hv
    exact .inr ⟨j, by simp [hj], by omega⟩

include jump

set_option maxHeartbeats 1200000 in
/-- If there is no fork within eight edges behind n, each incoming loss
is a short Fibonacci ratio or lies in the last narrow band. -/
theorem chain_ratios {n i : ℕ} (hi : i ∈ P n)
    (hq : ∀ j k : ℕ, 0 < j → 1 ≤ k → k ≤ 8 → F^[k] j = n → (P j).card ≤ 1) :
    let x := (n : ℤ) - i
    2*x=n ∨ 3*x=n ∨ 5*x=2*n ∨ 13*x=5*n ∨ 34*x=13*n ∨ (3*(n:ℤ) ≤ 8*x ∧ 89*x ≤ 34*n) := by
  dsimp only
  have first : F^[1] i = n := jump n i hi
  have extend : ∀ {a b k : ℕ}, b ∈ P a → F^[k] a = n → F^[k+1] b = n := by
    intro a b k h e
    rw [Function.iterate_succ_apply, jump a b h, e]
  rcases peel P edge readP hi (hq i 1 (edge n i hi).1 (by decide) (by decide) first) with e1 | ⟨i2,h2,e1⟩
  · zify at e1
    left
    all_goals linarith only [e1]
  have hop2 := extend h2 first
  rcases peel P edge readP h2 (hq i2 2 (edge i i2 h2).1 (by decide) (by decide) hop2) with e2 | ⟨i3,h3,e2⟩
  · zify at e1 e2
    right; left
    all_goals linarith only [e1, e2]
  have hop3 := extend h3 hop2
  rcases peel P edge readP h3 (hq i3 3 (edge i2 i3 h3).1 (by decide) (by decide) hop3) with e3 | ⟨i4,h4,e3⟩
  · zify at e1 e2 e3
    right; right; left
    all_goals linarith only [e1, e2, e3]
  have hop4 := extend h4 hop3
  rcases peel P edge readP h4 (hq i4 4 (edge i3 i4 h4).1 (by decide) (by decide) hop4) with e4 | ⟨i5,h5,e4⟩
  · zify at e1 e2 e3 e4
    right; right; right; right; right; constructor
    all_goals linarith only [e1, e2, e3, e4, Int.natCast_nonneg i4]
  have hop5 := extend h5 hop4
  rcases peel P edge readP h5 (hq i5 5 (edge i4 i5 h5).1 (by decide) (by decide) hop5) with e5 | ⟨i6,h6,e5⟩
  · zify at e1 e2 e3 e4 e5
    right; right; right; left
    all_goals linarith only [e1, e2, e3, e4, e5]
  have hop6 := extend h6 hop5
  rcases peel P edge readP h6 (hq i6 6 (edge i5 i6 h6).1 (by decide) (by decide) hop6) with e6 | ⟨i7,h7,e6⟩
  · zify at e1 e2 e3 e4 e5 e6
    right; right; right; right; right; constructor
    all_goals linarith only [e1, e2, e3, e4, e5, e6, Int.natCast_nonneg i6]
  have hop7 := extend h7 hop6
  rcases peel P edge readP h7 (hq i7 7 (edge i6 i7 h7).1 (by decide) (by decide) hop7) with e7 | ⟨i8,h8,e7⟩
  · zify at e1 e2 e3 e4 e5 e6 e7
    right; right; right; right; left
    all_goals linarith only [e1, e2, e3, e4, e5, e6, e7]
  have hop8 := extend h8 hop7
  rcases peel P edge readP h8 (hq i8 8 (edge i7 i8 h8).1 (by decide) (by decide) hop8) with e8 | ⟨i9,h9,e8⟩
  · zify at e1 e2 e3 e4 e5 e6 e7 e8
    right; right; right; right; right; constructor
    all_goals linarith only [e1, e2, e3, e4, e5, e6, e7, e8, Int.natCast_nonneg i8]
  have hhalf := child_half P edge readP h9
  have hlt := (edge i8 i9 h9).2.1
  zify at e1 e2 e3 e4 e5 e6 e7 e8 hhalf hlt
  right; right; right; right; right
  constructor <;> linarith only [e1, e2, e3, e4, e5, e6, e7, e8, hhalf, hlt]

end
section
variable (P : ℕ → Finset ℕ)
  (edge : ∀ n i, i ∈ P n → 0 < i ∧ i < n ∧ (i : ℤ) + stepVal i = n)
  (readP : ∀ n, 0 < n → stepVal n = (n : ℤ) - ∑ i ∈ P n, ((n : ℤ) - i))
include edge readP

/-- Four incoming jumps force at least three distinct small positive steps
in a fixed window of 143 positions around half of n. -/
theorem four_window {n : ℕ} (hn : 0 < n) (hc : (P n).card = 4)
    (ht : (n : ℤ) + stepVal n ≤ 71) :
    3 ≤ ((Icc (n/2-71) (n/2+71)).filter
      (fun j => 0 < stepVal j ∧ stepVal j ≤ 142)).card := by
  let S := (Icc (n/2-71) (n/2+71)).filter (fun j => 0 < stepVal j ∧ stepVal j ≤ 142)
  let J := fun j : ℕ => ((j : ℤ) + stepVal j).toNat
  have hsum : (∑ i ∈ P n, ((n : ℤ) - 2 * ((n : ℤ) - i))) ≤ 142 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, hc, nsmul_eq_mul]
    have := readP n hn
    omega
  have cover : P n ⊆ insert (n/2) (S.image J) := by
    intro i hi
    have he := edge n i hi
    have hhalf := child_half P edge readP hi
    have hs : (n : ℤ) - 2 * ((n : ℤ) - i) ≤ 142 :=
      (Finset.single_le_sum (f := fun j : ℕ => (n : ℤ) - 2 * ((n : ℤ) - j))
        (fun j hj => by have := child_half P edge readP hj; omega) hi).trans hsum
    rw [mem_insert]
    by_cases h : 2*i = n
    · exact .inl (by omega)
    have hv := readP i he.1
    have hne : (P i).Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty.mp h0, sum_empty] at hv
      omega
    obtain ⟨j,hj⟩ := hne
    have ej := edge i j hj
    have hb : (i : ℤ) - j ≤ ∑ k ∈ P i, ((i : ℤ) - k) :=
      Finset.single_le_sum (f := fun k : ℕ => (i : ℤ) - k)
        (fun k hk => by have := edge i k hk; omega) hj
    right
    refine mem_image.mpr ⟨j, ?_, ?_⟩
    · simp only [S, mem_filter, mem_Icc]
      omega
    · dsimp [J]
      omega
  have hsize := card_le_card cover
  have hstep := card_insert_le (n/2) (S.image J)
  have him : (S.image J).card ≤ S.card := card_image_le
  change 3 ≤ S.card
  omega
end

/-- Four incoming jumps, with three small positive steps near half the index. -/
def H1 : Prop :=
  let P (n : ℕ) := (Ico 1 n).filter (fun i : ℕ => (i : ℤ) + stepVal i = n)
  ∀ n : ℕ, 2^30 ≤ n → (P n).card = 4 →
    3 ≤ ((Icc (n/2-71) (n/2+71)).filter
      (fun j => 0 < stepVal j ∧ stepVal j ≤ 142)).card →
    (∑ i ∈ P n, ((n : ℤ) - i)) < 2*(n : ℤ)-71 ∨
    2*(n : ℤ) ≤ ∑ i ∈ P n, ((n : ℤ) - i)

/-- Five or more incoming jumps with a fork one step back. -/
def H2 : Prop :=
  let P (n : ℕ) := (Ico 1 n).filter (fun i : ℕ => (i : ℤ) + stepVal i = n)
  ∀ n : ℕ, 2^30 ≤ n → 5 ≤ (P n).card →
    (∃ i ∈ P n, 2 ≤ (P i).card) →
    (∑ i ∈ P n, ((n : ℤ) - i)) < 2*(n : ℤ)-71 ∨
    2*(n : ℤ) ≤ ∑ i ∈ P n, ((n : ℤ) - i)

/-- Five incoming jumps, no immediate fork, and a fork two to eight jumps back.
The positive-step map sends a stopped path to 0. -/
def H3 : Prop :=
  let P (n : ℕ) := (Ico 1 n).filter (fun i : ℕ => (i : ℤ) + stepVal i = n)
  let F (i : ℕ) := if 0 < stepVal i then ((i : ℤ) + stepVal i).toNat else 0
  ∀ n : ℕ, 2^30 ≤ n → (P n).card = 5 → (∀ i ∈ P n, (P i).card ≤ 1) →
    (∃ j k : ℕ, 0 < j ∧ 2 ≤ k ∧ k ≤ 8 ∧ F^[k] j = n ∧ 2 ≤ (P j).card) →
    (∑ i ∈ P n, ((n : ℤ) - i)) < 2*(n : ℤ)-71 ∨
    2*(n : ℤ) ≤ ∑ i ∈ P n, ((n : ℤ) - i)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a232271.main := by
  intro h1 h2 h3 n hn
  let P (m : ℕ) := (Ico 1 m).filter (fun i : ℕ => (i : ℤ) + stepVal i = m)
  let F (i : ℕ) := if 0 < stepVal i then ((i : ℤ) + stepVal i).toNat else 0
  have edge : ∀ m i, i ∈ P m → 0 < i ∧ i < m ∧ (i : ℤ) + stepVal i = m := by
    intro m i hi
    obtain ⟨h,he⟩ := mem_filter.mp hi
    obtain ⟨hl,hu⟩ := mem_Ico.mp h
    exact ⟨by omega,hu,he⟩
  have readP : ∀ m, 0 < m → stepVal m = (m : ℤ) - ∑ i ∈ P m, ((m : ℤ) - i) :=
    fun _ h => reading h
  have jump : ∀ m i, i ∈ P m → F i = m := by
    intro m i hi
    have he := edge m i hi
    dsimp [F]
    rw [if_pos (by omega : 0 < stepVal i)]
    omega
  have hn' : 0 < n := by omega
  by_contra! bad
  have hv := readP n hn'
  let L : Finset ℤ := (P n).image (fun i : ℕ => (n : ℤ) - i)
  have hi : Set.InjOn (fun i : ℕ => (n : ℤ) - i) ↑(P n) := by
    intro i _ j _ h
    dsimp only at h
    omega
  have hc : L.card = (P n).card := card_image_of_injOn hi
  have hs : (∑ x ∈ L, x) = ∑ i ∈ P n, ((n : ℤ) - i) := sum_image hi
  have hc4 : 4 ≤ (P n).card := by
    by_contra! he
    have cap := upper L 2 n (by
      intro x hx
      obtain ⟨i,hp,rfl⟩ := mem_image.mp hx
      have := child_half P edge readP hp
      omega)
    have hu : (L.card : ℤ)*n ≤ 3*(n : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  by_cases hfour : (P n).card = 4
  · have h := h1 n hn hfour (four_window P edge readP hn' hfour bad.2)
    change (∑ i ∈ P n, ((n : ℤ) - i)) < 2*(n : ℤ)-71 ∨
      2*(n : ℤ) ≤ ∑ i ∈ P n, ((n : ℤ) - i) at h
    omega
  have nofork : ∀ i ∈ P n, (P i).card ≤ 1 := by
    intro i hpi
    by_contra! hf
    have h := h2 n hn (show 5 ≤ (P n).card by omega) ⟨i,hpi,hf⟩
    change (∑ i ∈ P n, ((n : ℤ) - i)) < 2*(n : ℤ)-71 ∨
      2*(n : ℤ) ≤ ∑ i ∈ P n, ((n : ℤ) - i) at h
    omega
  have hfive : (P n).card = 5 := by
    by_contra he
    have bound := lower L 3 n (by
      intro x hx
      obtain ⟨i,hp,rfl⟩ := mem_image.mp hx
      rcases peel P edge readP hp (nofork i hp) with heq | ⟨j,hj,heq⟩
      · omega
      · have := child_half P edge readP hj
        omega)
    have hd : 6*(n : ℤ) ≤ (L.card : ℤ)*n :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have quiet : ∀ j k : ℕ, 0 < j → 1 ≤ k → k ≤ 8 → F^[k] j = n → (P j).card ≤ 1 := by
    intro j k hj hk hk' hiter
    by_cases hcase : k = 1
    · subst k
      change F j = n at hiter
      dsimp [F] at hiter
      split at hiter
      · apply nofork
        simp only [P, mem_filter, mem_Ico]
        omega
      · omega
    by_contra! hf
    have h := h3 n hn hfive nofork ⟨j,k,hj,by omega,hk',hiter,hf⟩
    change (∑ i ∈ P n, ((n : ℤ) - i)) < 2*(n : ℤ)-71 ∨
      2*(n : ℤ) ≤ ∑ i ∈ P n, ((n : ℤ) - i) at h
    omega
  have hgap := five_gap L n (by omega) (hc.trans hfive) (by
    intro x hx
    obtain ⟨i,hp,rfl⟩ := mem_image.mp hx
    exact chain_ratios P F edge readP jump hp quiet) (by omega)
  omega

end OMA.R_oeis_a232271_R2
