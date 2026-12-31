import OMAStatements.S_oeis_a397740

-- Reduction oeis-a397740.R2 of A397740: Partial sums of A400000.
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a397740_R2

/-!
# One slope for the skyline

The theorem roof_single_slope is unconditional. It says that uniform
integrability of the heights is equivalent to tightness of the first
finite return times to a line of slope one. The backwards implication
from tightness to the height estimate is the difficult one. The height
estimate and the means of the clipped heights suffice for the problem.

The return condition H2 uses only one slope and counts sites without
weight. The second bound H1 uses a fixed finite cap in each limit.
Both estimates remain open. See LTS notes 3416909 and 3416910.

Sections BandStep and BandLimit prove a general counting lemma by
telescoping clipped sums. TailBudget handles the visibility geometry.
It includes a coarse linear bound to keep the argument self-contained.
The sharper numerical estimate of notes 3416750 to 3416752 is separate.

The least crossing and limit arguments adapt the R1 file by para1lel.
The slope and packing estimates draw on notes by Ho2ru (A400000,
2733145 and 2733426), wzwzwz9394 (2484931), Falcury (3410694)
and vavo (3207529).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/251976 (via LTS Wiki)
-- Credit: @para1lel for the crossing and limit arguments

open Finset Filter OMA.S_oeis_a397740

section FirstRoof

lemma roofs_length (n : ℕ) : (cityPrefix n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cityPrefix, ih]

variable {x : ℕ → ℕ}

lemma roofs_index (hx : ∀ j, x j = nextHeight (cityPrefix j)) {i n : ℕ} (hi : i < n) :
    (cityPrefix n)[i]! = x i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [cityPrefix, List.getElem!_eq_getElem?_getD, List.getElem?_append, roofs_length]
    split
    · rw [← List.getElem!_eq_getElem?_getD]
      exact ih (by omega)
    · have he : i = n := by omega
      subst i
      simp [hx]

lemma roofs_sum (hx : ∀ j, x j = nextHeight (cityPrefix j)) (n : ℕ) :
    a n = ∑ j ∈ range n, x j := by
  unfold a
  induction n with
  | zero => simp [cityPrefix]
  | succ n ih => simp [cityPrefix, ih, sum_range_succ, hx n]

lemma roofs_least (z : List ℕ) :
    visibleCount z (nextHeight z) = nextHeight z ∧
      ∀ t < nextHeight z, t < visibleCount z t := by
  have bd (t : ℕ) : visibleCount z t ≤ z.length :=
    (card_filter_le _ _).trans_eq (card_range _)
  have mono : Monotone (visibleCount z) := by
    intro u v huv
    apply card_le_card
    intro i h
    rw [mem_filter] at h ⊢
    exact ⟨h.1, fun k hk => (h.2 k hk).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ huv) _)⟩
  have ex : ∃ a, visibleCount z a ≤ a := ⟨z.length, bd _⟩
  let a := Nat.find ex
  have h : visibleCount z a ≤ a := Nat.find_spec ex
  have ha (t) (ht : t < a) : t < visibleCount z t := lt_of_not_ge (Nat.find_min ex ht)
  have fix : visibleCount z a = a := by
    by_cases hz : a = 0
    · omega
    have := ha (a-1) (by omega)
    have := mono (Nat.sub_le a 1)
    omega
  have hit : nextHeight z = a := by
    have he : (List.range (z.length+1)).find? (fun i => decide (visibleCount z i = i)) =
        some a := by
      apply List.find?_eq_some_iff_getElem.mpr
      refine ⟨by simp [fix], a, by simp only [List.length_range]; have := bd a; omega,
        by simp, ?_⟩
      intro t ht
      simpa using (ha t ht).ne'
    simp [nextHeight, he]
  rw [hit]
  exact ⟨fix, ha⟩

lemma roofs_views (hx : ∀ j, x j = nextHeight (cityPrefix j)) (j : ℕ) :
    let V := fun t : ℕ => (range j).filter fun i =>
      ∀ k ∈ Ioo i j, (j-i)*x k ≤ (j-k)*x i + (k-i)*t
    (V (x j)).card = x j ∧ (∀ t < x j, t < (V t).card) ∧ x j ≤ j ∧
      V (x j) = V (x j - 1) := by
  intro V
  have hv (t : ℕ) : visibleCount (cityPrefix j) t = (V t).card := by
    unfold visibleCount
    rw [roofs_length]
    congr 1
    apply filter_congr
    intro i hi
    rw [roofs_index hx (mem_range.mp hi)]
    apply forall_congr'
    intro k
    apply forall_congr'
    intro hk
    rw [roofs_index hx (mem_Ioo.mp hk).2]
  have hg := roofs_least (cityPrefix j)
  rw [← hx j, hv] at hg
  have h1 (t) (ht : t < x j) : t < (V t).card := by rw [← hv]; exact hg.2 t ht
  have hj : x j ≤ j := hg.1.symm.le.trans ((card_filter_le _ _).trans_eq (card_range _))
  refine ⟨hg.1, h1, hj, ?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro i hi
    simp only [V, mem_filter] at hi ⊢
    exact ⟨hi.1, fun k hk => (hi.2 k hk).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)⟩
  rw [hg.1]
  by_cases hz : x j = 0
  · omega
  have := h1 (x j-1) (by omega)
  omega

end FirstRoof

section RoofEdges

variable {x : ℕ → ℕ}

lemma roofs_positive (hx : ∀ j, x j = nextHeight (cityPrefix j))
    {j : ℕ} (hj : 0 < j) : 0 < x j := by
  rw [← (roofs_views hx j).1]
  apply card_pos.mpr
  refine ⟨j-1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩
  intro k hk
  obtain ⟨_, _⟩ := mem_Ioo.mp hk
  omega

/-- Three equal roofs cannot all be on top in the same interval. -/
lemma roofs_triple (hx : ∀ j, x j = nextHeight (cityPrefix j))
    {i k j : ℕ} (hik : i < k) (hkj : k < j) (hi : x i = x j) (hk : x k = x j)
    (h : ∀ a ∈ Ioo i j, x a ≤ x j) : False := by
  let V := fun t : ℕ => (range j).filter fun i =>
    ∀ k ∈ Ioo i j, (j-i)*x k ≤ (j-k)*x i + (k-i)*t
  have top : i ∈ V (x j) := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), fun a ha => ?_⟩
    rw [hi, ← Nat.add_mul, show j-a+(a-i) = j-i by
      obtain ⟨_, _⟩ := mem_Ioo.mp ha; omega]
    exact Nat.mul_le_mul_left _ (h a ha)
  have drop : V (x j) = V (x j - 1) := (roofs_views hx j).2.2.2
  rw [drop] at top
  have low := (mem_filter.mp top).2 k (mem_Ioo.mpr ⟨hik,hkj⟩)
  rw [hi, hk, show j-i = j-k+(k-i) by omega, Nat.add_mul] at low
  have hpos := roofs_positive hx (by omega : 0 < j)
  have bad := Nat.mul_lt_mul_of_pos_left (show x j - 1 < x j by omega)
    (show 0 < k-i by omega)
  omega

/-- Many long visible edges remain even at the halfway trial. -/
lemma roofs_many (hx : ∀ j, x j = nextHeight (cityPrefix j)) :
    ∃ B : ℕ → Finset ℕ, (∀ j, x j ≤ 4 * (B j).card) ∧
      ∀ j, ∀ i ∈ B j, i < j ∧ x j ≤ 4 * (j-i) ∧
        ∀ k ∈ Ioo i j, (j-i)*x k ≤ (j-k)*x i + (k-i)*(x j/2) := by
  let V := fun j : ℕ => (range j).filter fun i =>
    ∀ k ∈ Ioo i j, (j-i)*x k ≤ (j-k)*x i + (k-i)*(x j/2)
  refine ⟨fun j => (V j).filter fun i => x j ≤ 4 * (j-i), ?_, ?_⟩
  · intro j
    by_cases hz : x j = 0
    · simp [hz]
    have more : x j / 2 < (V j).card :=
      (roofs_views hx j).2.1 _ (by omega)
    have few : ((V j).filter fun i => ¬ x j ≤ 4 * (j-i)).card ≤ x j / 4 := by
      rw [← card_range (x j / 4)]
      apply card_le_card_of_injOn (fun i => j-i-1)
      · intro i hi
        obtain ⟨hi, h⟩ := mem_filter.mp hi
        have := mem_range.mp (mem_filter.mp hi).1
        apply mem_range.mpr
        dsimp
        omega
      intro i hi k hk he
      have := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
      have := mem_range.mp (mem_filter.mp (mem_filter.mp hk).1).1
      dsimp at he
      omega
    have := card_filter_add_card_filter_not (s := V j) (fun i => x j ≤ 4 * (j-i))
    dsimp
    omega
  intro j i hi
  obtain ⟨hi, h⟩ := mem_filter.mp hi
  obtain ⟨hir, hi⟩ := mem_filter.mp hi
  exact ⟨mem_range.mp hir, h, hi⟩

end RoofEdges

section RoofGaps

variable {x : ℕ → ℕ}

lemma roof_exchange (I J : Finset ℕ) (p : ℕ → ℕ → Prop)
    [∀ i, DecidablePred (p i)] :
    (∑ i ∈ I, (J.filter (p i)).card) =
      ∑ j ∈ J, (I.filter fun i => p i j).card := by
  simp only [card_filter]
  exact sum_comm

lemma roof_bound (I : Finset ℕ) (f : ℕ → ℕ) (c : ℕ) (h : ∀ i ∈ I, f i ≤ c) :
    ∑ i ∈ I, f i ≤ I.card * c := by
  simpa using sum_le_card_nsmul I f c h

set_option maxHeartbeats 500000 in
lemma roof_waits (x : ℕ → ℕ) (n : ℕ) :
    ∃ G : ℕ → ℕ, ∀ i < n, 0 < G i ∧ i + G i ≤ n ∧
      (i + G i < n → x i < x (i+G i)) ∧ ∀ k ∈ Ico i (i+G i), x k ≤ x i := by
  let R := fun i => insert n ((Ioo i n).filter fun j => x i < x j)
  have ne (i) : (R i).Nonempty := ⟨n, mem_insert_self _ _⟩
  refine ⟨fun i => (R i).min' (ne i) - i, fun i hi => ?_⟩
  let j := (R i).min' (ne i)
  have hle : j ≤ n := min'_le (R i) n (mem_insert_self _ _)
  have hlt : i < j := by
    have h : j ∈ R i := min'_mem _ _
    rcases mem_insert.mp h with h | h
    · rw [h]; exact hi
    exact (mem_Ioo.mp (mem_filter.mp h).1).1
  change 0 < j-i ∧ i+(j-i) ≤ n ∧ (i+(j-i) < n → x i < x (i+(j-i))) ∧ ∀ k ∈ Ico i (i+(j-i)), x k ≤ x i
  refine ⟨by omega, by omega, ?_, fun k hk => ?_⟩
  · rw [show i+(j-i) = j by omega]
    intro hj
    have h : j ∈ R i := min'_mem _ _
    rcases mem_insert.mp h with h | h
    · omega
    exact (mem_filter.mp h).2
  obtain ⟨_, _⟩ := mem_Ico.mp hk
  by_contra! gt
  have hne : i ≠ k := by intro h; rw [h] at gt; omega
  have hmem : k ∈ R i := by
    apply mem_insert_of_mem
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, gt⟩
  have m : j ≤ k := min'_le (R i) k hmem
  omega

lemma roof_overlap (hx : ∀ j, x j = nextHeight (cityPrefix j))
    {s : Finset ℕ} (w t z : ℕ)
    (hr : ∀ i ∈ s, x i = t ∧ z ∈ Ico i (i+w) ∧
      ∀ k ∈ Ico i (i+w), x k ≤ x i) :
    s.card ≤ 2 := by
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    let c := s.max' hs
    have ha := hr a (min'_mem _ _)
    have hc := hr c (max'_mem _ _)
    apply le_trans _ (card_le_two (a := a) (b := c))
    apply card_le_card
    intro b hb
    simp only [mem_insert, mem_singleton]
    have ha' : a ≤ b := min'_le _ _ hb
    have hc' : b ≤ c := le_max' _ _ hb
    by_contra! h
    apply roofs_triple hx (show a < b by omega) (show b < c by omega)
      (ha.1.trans hc.1.symm) ((hr b hb).1.trans hc.1.symm)
    intro k hk
    obtain ⟨_, _⟩ := mem_Ioo.mp hk
    have := (mem_Ico.mp ha.2.1).2
    have := (mem_Ico.mp hc.2.1).1
    rw [← ha.1.trans hc.1.symm]
    exact ha.2.2 k (mem_Ico.mpr ⟨by omega, by omega⟩)
  simp [not_nonempty_iff_eq_empty.mp hs]

/-- Count low starting roofs whose wait to a higher roof is long. -/
lemma roof_pack (hx : ∀ j, x j = nextHeight (cityPrefix j))
    {n : ℕ} {G : ℕ → ℕ}
    (hg : ∀ i < n, 0 < G i ∧ i + G i ≤ n ∧
      ∀ k ∈ Ico i (i+G i), x k ≤ x i) (t w : ℕ) :
    ((range n).filter fun i => x i < t ∧ w ≤ G i).card * w ≤ n * (t * 2) := by
  let s := (range n).filter fun i => x i < t ∧ w ≤ G i
  let p := fun i z => z ∈ Ico i (i+w)
  have hi (i) (h : i ∈ s) : i < n ∧ x i < t ∧ w ≤ G i := by
    simpa [s] using h
  have hw (i) (h : i ∈ s) : ((range n).filter (p i)).card = w := by
    have hlen := (hg i (hi i h).1).2.1
    have := (hi i h).2.2
    have he : (range n).filter (p i) = Ico i (i+w) := by
      ext z
      simp only [p, mem_filter, mem_range, mem_Ico]
      omega
    rw [he, Nat.card_Ico]
    omega
  have he : s.card * w = ∑ i ∈ s, ((range n).filter (p i)).card := by
    rw [sum_congr rfl hw, sum_const, smul_eq_mul]
  rw [show ((range n).filter fun i => x i < t ∧ w ≤ G i) = s from rfl,
    he, roof_exchange s (range n) p]
  refine le_trans (roof_bound _ _ (t*2) ?_) (by rw [card_range])
  intro z _
  let a := s.filter fun i => p i z
  have sub : a ⊆ (range t).biUnion (fun u => a.filter fun i => x i = u) := by
    intro i h
    exact mem_biUnion.mpr ⟨x i, mem_range.mpr (hi i (mem_filter.mp h).1).2.1,
      mem_filter.mpr ⟨h,rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine le_trans (roof_bound _ _ 2 ?_) (by rw [card_range])
  intro u _
  apply roof_overlap hx w u z
  intro i h
  obtain ⟨hi', hu⟩ := mem_filter.mp h
  obtain ⟨h, hz⟩ := mem_filter.mp hi'
  refine ⟨hu, hz, fun k hk => (hg i (hi i h).1).2.2 k ?_⟩
  have := (hi i h).2.2
  obtain ⟨_, _⟩ := mem_Ico.mp hk
  exact mem_Ico.mpr ⟨by omega, by omega⟩

end RoofGaps

section RiseSlope

/-- A finite list of positive slopes in [1/G,4] that double at each step. -/
lemma roof_doubling {s : Finset ℕ} {G : ℕ} (hG : 0 < G) (d y : ℕ → ℕ)
    (h : ∀ j ∈ s, 0 < d j ∧ d j ≤ G*y j ∧ y j ≤ 4*d j)
    (sep : ∀ j ∈ s, ∀ k ∈ s, k < j → 2*y k*d j ≤ y j*d k) :
    2^s.card ≤ 8*G := by
  have step (a : Finset ℕ) (ha : a ⊆ s) (j) (hj : j ∈ s) (hl : ∀ k ∈ a, k < j) :
      2^a.card * d j ≤ G*y j := by
    induction a using Finset.strongInductionOn generalizing j with
    | _ a ih =>
      by_cases hn : a.Nonempty
      · let k := a.max' hn
        have hk : k ∈ a := max'_mem _ _
        have hk' : k ∈ s := ha hk
        have prev := ih (a.erase k) (erase_ssubset hk) (Subset.trans (erase_subset _ _) ha)
          k hk' (by
            intro i hi
            obtain ⟨hni,him⟩ := mem_erase.mp hi
            exact lt_of_le_of_ne (le_max' _ _ him) hni)
        have eq : a.card = (a.erase k).card+1 := (card_erase_add_one hk).symm
        rw [eq, pow_succ]
        apply le_of_mul_le_mul_right _ (h k hk').1
        calc
          _ = (2^(a.erase k).card*d k)*(2*d j) := by ring
          _ ≤ (G*y k)*(2*d j) := Nat.mul_le_mul_right _ prev
          _ = G*(2*y k*d j) := by ring
          _ ≤ G*(y j*d k) := Nat.mul_le_mul_left _ (sep j hj k hk' (hl _ hk))
          _ = _ := by ring
      simpa [not_nonempty_iff_eq_empty.mp hn] using (h j hj).2.1
  by_cases hn : s.Nonempty
  · let j := s.max' hn
    have hj : j ∈ s := max'_mem _ _
    have hp := step (s.erase j) (erase_subset _ _) j hj (by
      intro i hi
      obtain ⟨hni,him⟩ := mem_erase.mp hi
      exact lt_of_le_of_ne (le_max' _ _ him) hni)
    rw [← card_erase_add_one hj, pow_succ]
    apply le_of_mul_le_mul_right _ (h j hj).1
    calc
      _ = (2^(s.erase j).card*d j)*2 := by ring
      _ ≤ G*(4*d j)*2 := Nat.mul_le_mul_right _ (hp.trans
        (Nat.mul_le_mul_left _ (h j hj).2.2))
      _ = _ := by ring
  rw [not_nonempty_iff_eq_empty.mp hn, card_empty, pow_zero]
  omega

lemma roof_twice {a d h H u : ℕ} (had : a ≤ d) (hu : u < h) (hu' : u < H)
    (hv : d*h ≤ (d-a)*u + a*(H/2)) :
    2*(h-u)*d ≤ (H-u)*a := by
  have hp := Nat.mul_le_mul_left a (show 2*(H/2) ≤ H by omega)
  have eq1 := congrArg (fun y => y*u) (show d-a+a=d by omega)
  have eq2 := congrArg (fun y => y*d) (show h-u+u=h by omega)
  have eq3 := congrArg (fun y => y*a) (show H-u+u=H by omega)
  nlinarith only [hv, hp, eq1, eq2, eq3, Nat.zero_le (a*u)]

lemma roof_rises {x G : ℕ → ℕ} {n i : ℕ} {s : Finset ℕ} (hi : i < n)
    (hg : ∀ a < n, 0 < G a ∧ a + G a ≤ n ∧
      ∀ k ∈ Ico a (a+G a), x k ≤ x a)
    (he : i+G i < n → x i < x (i+G i)) (hs : ∀ j ∈ s, j < n)
    (hv : ∀ j ∈ s, x i < x j ∧ i < j ∧ x j ≤ 4 * (j-i) ∧
        ∀ k ∈ Ioo i j, (j-i)*x k ≤ (j-k)*x i + (k-i)*(x j/2)) :
    2^s.card ≤ 8*G i ∧ ∀ j ∈ s, j-i ≤ G i * (x j - x i) := by
  have wait (j) (h : j ∈ s) : j-i ≤ G i * (x j - x i) := by
    obtain ⟨ht, hj, _, view⟩ := hv j h
    have := hs j h
    have := (hg i hi).1
    by_cases hfar : i+G i < j
    · have up := he (by omega)
      have mid := view (i+G i) (mem_Ioo.mpr ⟨by omega, hfar⟩)
      rw [show j-(i+G i) = (j-i)-G i by omega, show i+G i-i = G i by omega] at mid
      have hh := roof_twice (show G i ≤ j-i by omega) up ht mid
      rw [Nat.mul_comm (x j - x i)] at hh
      exact (Nat.le_mul_of_pos_left _ (by omega)).trans hh
    exact (show j-i ≤ G i by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨?_, wait⟩
  refine roof_doubling (hg i hi).1 (fun j => j-i) (fun j => x j - x i) ?_ ?_
  · intro j hj
    obtain ⟨hu, hj', hd, _⟩ := hv j hj
    exact ⟨by omega, wait j hj, by omega⟩
  · intro j hj k hk hkj
    obtain ⟨hu, hj', _, view⟩ := hv j hj
    obtain ⟨hu', hk', _⟩ := hv k hk
    have mid := view k (mem_Ioo.mpr ⟨hk', hkj⟩)
    rw [show j-k = (j-i)-(k-i) by omega] at mid
    exact roof_twice (by omega) hu' hu mid

end RiseSlope

section CloseGaps

lemma roof_geo {n k : ℕ} (a : ℕ → ℕ) (m : ℕ) (h : ∀ t, a t * 2^(k+t) ≤ n) :
    2^k * ∑ t ∈ range m, a t ≤ 2*n := by
  induction m generalizing k a with
  | zero => simp
  | succ m ih =>
    have ht := ih (k := k+1) (fun i => a (i+1)) (by
      intro i
      rw [show k+1+i=k+(i+1) by omega]
      exact h _)
    have hz := h 0
    rw [Nat.add_zero, Nat.mul_comm] at hz
    rw [pow_succ, Nat.mul_right_comm] at ht
    rw [sum_range_succ', Nat.mul_add]
    omega

/-- Mark waits of size 4^(k+t) starting at height below 2^(k+t).
The sum over all levels t is small even after multiplication by 2^k. -/
lemma roof_marks {x G : ℕ → ℕ} {n : ℕ}
    (hx : ∀ j, x j = nextHeight (cityPrefix j))
    (hg : ∀ a < n, 0 < G a ∧ a + G a ≤ n ∧
      ∀ k ∈ Ico a (a+G a), x k ≤ x a)
    (k : ℕ) :
    2^k * (∑ i ∈ range n, ((range n).filter
      fun t => x i < 2^(k+t) ∧ (2^(k+t))^2 ≤ G i).card) ≤ 4*n := by
  rw [roof_exchange _ _ (fun i t => x i < 2^(k+t) ∧ (2^(k+t))^2 ≤ G i)]
  rw [show 4*n = 2*(n*2) by omega]
  apply roof_geo
  intro t
  have pack := roof_pack hx hg (2^(k+t)) ((2^(k+t))^2)
  rw [sq, ← mul_assoc, Nat.mul_comm (2^(k+t)) 2, ← mul_assoc] at pack
  simp only [sq]
  exact le_of_mul_le_mul_right pack (by positivity)

lemma roof_credit {r G u n k : ℕ} (h : 2^r ≤ 8*G) (hr : r ≤ n)
    (hb : (2^k)^2 ≤ G) (hn : 0 < n) :
    2^k * r ≤ (2*k+5)*(u + 2^k *
      ((range n).filter fun t => u < 2^(k+t) ∧ (2^(k+t))^2 ≤ G).card) := by
  let s := (range n).filter fun t => (2^(k+t))^2 ≤ G
  have pos : 0 < s.card := card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_range.mpr hn, hb⟩⟩
  have enough : (r-(2*k+3)+1)/2 ≤ s.card := by
    rw [← card_range ((r-(2*k+3)+1)/2)]
    apply card_le_card
    intro t ht
    have ht := mem_range.mp ht
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    have hd : 2^((k+t)*2+3) ≤ 2^r := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add, pow_mul, show (2:ℕ)^3 = 8 by decide, Nat.mul_comm] at hd
    exact Nat.le_of_mul_le_mul_left (hd.trans h) (by decide)
  have ratio : r ≤ (2*k+5)*s.card := by
    have := Nat.mul_le_mul_left (2*k+3) pos
    nlinarith only [this, show r ≤ 2*k+3+2*s.card by omega]
  have few : (s.filter fun t => ¬ u < 2^(k+t)).card ≤ u/2^k := by
    rw [← card_range (u/2^k)]
    apply card_le_card
    intro t ht
    have hu := le_of_not_gt (mem_filter.mp ht).2
    rw [pow_add, Nat.mul_comm] at hu
    apply mem_range.mpr
    apply lt_of_lt_of_le Nat.lt_two_pow_self
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr hu
  have he := card_filter_add_card_filter_not (s := s) (fun t => u < 2^(k+t))
  have hm : s.filter (fun t => u < 2^(k+t)) =
      (range n).filter (fun t => u < 2^(k+t) ∧ (2^(k+t))^2 ≤ G) := by
    ext t
    simp only [s, mem_filter, and_assoc, and_comm]
  rw [hm] at he
  refine (Nat.mul_le_mul_left (2^k) ratio).trans ?_
  rw [Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  have hl := Nat.mul_le_mul_left (2^k) (show s.card ≤ u/2^k +
      ((range n).filter fun t => u < 2^(k+t) ∧ (2^(k+t))^2 ≤ G).card by omega)
  rw [Nat.mul_add] at hl
  exact hl.trans (Nat.add_le_add_right (Nat.mul_div_le u (2^k)) _)

end CloseGaps

section RiseTotal

lemma roof_scale (b : ℕ) : b*(2*(2*b+6)+5) ≤ 2^(2*b+6) := by
  rw [pow_add, mul_comm 2 b, pow_mul]
  have h : b+1 ≤ 2^b := Nat.lt_two_pow_self
  have := Nat.pow_le_pow_left h 2
  nlinarith only [this, Nat.zero_le b, Nat.zero_le (b^2)]

lemma roof_near {k g r : ℕ} (h : 2^r ≤ 8*g) (hg : g < (2^k)^2) :
    r ≤ 2*k+3 := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  rw [pow_add, mul_comm 2 k, pow_mul, Nat.mul_comm, show (2:ℕ)^3 = 8 by decide]
  exact h.trans (Nat.mul_le_mul_left _ hg.le)

set_option maxHeartbeats 650000 in
lemma roof_rising_total {x : ℕ → ℕ} {n b k : ℕ} {A : Finset ℕ}
    (hx : ∀ j, x j = nextHeight (cityPrefix j)) (hk : b*(2*k+5) ≤ 2^k)
    (ha : A ⊆ range n)
    (R : ℕ → Finset ℕ)
    (hr : ∀ i ∈ range n, ∀ j ∈ R i, j ∈ A ∧ x i < x j ∧ i < j ∧
      x j ≤ 4*(j-i) ∧ ∀ l ∈ Ioo i j, (j-i)*x l ≤ (j-l)*x i + (l-i)*(x j/2)) :
    let W := A.biUnion (fun j => Icc (j-(2^k)^2*x j) j)
    b * (∑ i ∈ range n, (R i).card) ≤
      b*(2*k+3)*W.card + (∑ i ∈ range n, x i) + 4*n := by
  intro W
  obtain ⟨G, hG⟩ := roof_waits x n
  have hg : ∀ i < n, 0 < G i ∧ i + G i ≤ n ∧
      ∀ l ∈ Ico i (i+G i), x l ≤ x i := fun i hi =>
    ⟨(hG i hi).1, (hG i hi).2.1, (hG i hi).2.2.2⟩
  let M := fun i => (range n).filter fun t => x i < 2^(k+t) ∧ (2^(k+t))^2 ≤ G i
  have per (i) (hi : i ∈ range n) :
      b*(R i).card ≤ b*(2*k+3)*(if i ∈ W then 1 else 0) +
        (x i + 2^k*(M i).card) := by
    have hn := mem_range.mp hi
    have hs : R i ⊆ range n := fun j hj => ha (hr i hi j hj).1
    obtain ⟨pow,dist⟩ := roof_rises (s := R i) hn hg (hG i hn).2.2.1
      (fun j hj => mem_range.mp (hs hj)) (fun j hj => (hr i hi j hj).2)
    by_cases hbig : (2^k)^2 ≤ G i
    · apply le_add_left
      have cr := roof_credit (u := x i) pow ((card_le_card hs).trans_eq (card_range _))
        hbig (by omega : 0 < n)
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*k+5 by omega)
      rw [← Nat.mul_assoc, Nat.mul_comm (2*k+5)]
      exact (Nat.mul_le_mul_right _ hk).trans cr
    by_cases hn' : (R i).Nonempty
    · obtain ⟨j,hj⟩ := hn'
      have hji := hr i hi j hj
      have hd : j-i ≤ (2^k)^2*x j := (dist j hj).trans
        (Nat.mul_le_mul (lt_of_not_ge hbig).le (Nat.sub_le _ _))
      have hw : i ∈ W := mem_biUnion.mpr ⟨j,hji.1,
        mem_Icc.mpr ⟨by omega, hji.2.2.1.le⟩⟩
      rw [if_pos hw, Nat.mul_one]
      exact le_add_right (Nat.mul_le_mul_left _ (roof_near pow (by omega)))
    simp [not_nonempty_iff_eq_empty.mp hn']
  have sum := sum_le_sum per
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id,
    sum_add_distrib, ← mul_sum] at sum
  have sub : ((range n).filter fun i => i ∈ W) ⊆ W := by
    intro i hi
    exact (mem_filter.mp hi).2
  rw [Nat.add_assoc]
  exact sum.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card sub))
    (Nat.add_le_add_left (roof_marks hx hg k) _))

end RiseTotal

section FarView

lemma roof_shallow {c d u v h a : ℕ}
    (hd : u*h < c*d) (ha : 4*c*a ≤ h*h)
    (hmid : d*v ≤ a*u + (d-a)*(h/2)) : 4*v ≤ 3*h := by
  have lt : 0 < c*d := lt_of_le_of_lt (Nat.zero_le _) hd
  have hc : 0 < c := Nat.pos_of_mul_pos_right lt
  have hd' : 0 < d := Nat.pos_of_mul_pos_left lt
  have ha' : 4*a*u ≤ d*h := by
    apply Nat.le_of_mul_le_mul_left _ hc
    calc
      _ = 4*c*a*u := by ring
      _ ≤ h*h*u := Nat.mul_le_mul_right _ ha
      _ = u*h*h := by ring
      _ ≤ c*d*h := Nat.mul_le_mul_right _ hd.le
      _ = _ := by ring
  have hb : (d-a)*(h/2) ≤ d*(h/2) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h2 := Nat.mul_le_mul_left d (show 2*(h/2) ≤ h by omega)
  apply Nat.le_of_mul_le_mul_left _ hd'
  nlinarith only [ha', hb, hmid, h2]

lemma roof_far {x : ℕ → ℕ} {i j c : ℕ} (hi : i < j)
    (hv : ∀ k ∈ Ioo i j, (j-i)*x k ≤ (j-k)*x i + (k-i)*(x j/2))
    (hu : x j ≤ x i) (hd : x i*x j < c*(j-i)) :
    x j*x j ≤ c*j ∧ ∀ k < j, 4*c*(j-k) ≤ x j*x j → 4*x k ≤ 3*x j := by
  have h := (Nat.mul_le_mul_right (x j) hu).trans_lt hd
  refine ⟨h.le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)), ?_⟩
  intro k hk hp
  have hki : i < k := by
    by_contra! he
    have hm := Nat.mul_le_mul (show c ≤ 4*c by omega) (show j-i ≤ j-k by omega)
    omega
  have hv' := hv k (mem_Ioo.mpr ⟨hki,hk⟩)
  rw [show k-i = (j-i)-(j-k) by omega] at hv'
  exact roof_shallow hd hp hv'

lemma roof_far_layer {n m c : ℕ} (hc : 0 < c) (x : ℕ → ℕ)
    (s : Finset ℕ) (hs : ∀ j ∈ s, j < n ∧ m ≤ x j ∧ 3*x j < 4*m ∧
      x j*x j ≤ c*j ∧ ∀ k < j, 4*c*(j-k) ≤ x j*x j → 4*x k ≤ 3*x j) :
    m * (∑ j ∈ s, x j) ≤ 6*c*n := by
  let w := (m*m)/(4*c)
  have hwm : 4*c*w ≤ m*m := Nat.mul_div_le _ _
  have bound (j) (hj : j ∈ s) : 4*c*w ≤ x j*x j :=
    hwm.trans (Nat.mul_le_mul (hs j hj).2.1 (hs j hj).2.1)
  have gap (j) (hj : j ∈ s) (k) (hk : k ∈ s) (h : k < j) : w < j-k := by
    by_contra! he
    have hl := (hs j hj).2.2.2.2 k h
      ((Nat.mul_le_mul_left _ he).trans (bound j hj))
    have := (hs k hk).2.1
    have := (hs j hj).2.2.1
    omega
  let D := fun j => Icc (j-w) j
  have dis : (s : Set ℕ).PairwiseDisjoint D := by
    intro j hj k hk hne
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨_,_⟩ := mem_Icc.mp hi
    obtain ⟨_,_⟩ := mem_Icc.mp hi'
    rcases lt_or_gt_of_ne hne with h|h
    · have := gap k hk j hj h
      omega
    have := gap j hj k hk h
    omega
  have card (j) (hj : j ∈ s) : (D j).card = w+1 := by
    have le : w ≤ j := Nat.le_of_mul_le_mul_left
      (((Nat.mul_le_mul_right w (show c ≤ 4*c by omega)).trans
        (bound j hj)).trans (hs j hj).2.2.2.1) hc
    have he (z : ℕ) (hz : z ≤ j) : (Icc (j-z) j).card = z+1 := by
      rw [Nat.card_Icc]
      omega
    exact he w le
  have sub : s.biUnion D ⊆ range n := by
    intro i hi
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hi
    exact mem_range.mpr ((mem_Icc.mp h).2.trans_lt (hs j hj).1)
  have cnt := (card_le_card sub).trans_eq (card_range n)
  rw [card_biUnion dis, sum_congr rfl card, sum_const, smul_eq_mul] at cnt
  have wlo : m*m ≤ 4*c*(w+1) := (Nat.lt_mul_div_succ _ (by positivity)).le
  have size : s.card*(m*m) ≤ 4*c*n := calc
    _ ≤ s.card*(4*c*(w+1)) := Nat.mul_le_mul_left _ wlo
    _ = 4*c*(s.card*(w+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ cnt
  have mass : 3 * (∑ j ∈ s, x j) ≤ s.card * (4*m) := by
    rw [mul_sum]
    exact roof_bound _ _ _ (fun j hj => (hs j hj).2.2.1.le)
  have h2 := Nat.mul_le_mul_left m mass
  nlinarith only [size, h2, Nat.zero_le (c*n)]

/-- At each scale, a long descending view clears a disjoint interval behind
its target. Split off the lowest layer and induct on the number of targets. -/
lemma roof_far_total {n H c : ℕ} (hc : 0 < c) (x : ℕ → ℕ)
    (s : Finset ℕ) (hh : 0 < H)
    (hs : ∀ j ∈ s, j < n ∧ H ≤ x j ∧
      x j*x j ≤ c*j ∧ ∀ k < j, 4*c*(j-k) ≤ x j*x j → 4*x k ≤ 3*x j) :
    H * (∑ j ∈ s, x j) ≤ 24*c*n := by
  induction s using Finset.strongInductionOn generalizing H with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image s x h
      let m := x i
      have hlo : H ≤ m := (hs i hi).2.1
      let p := fun j => 3*x j < 4*m
      have small := roof_far_layer (m := m) (n := n) hc x (s.filter p) (by
        intro j hj
        obtain ⟨hj,hp⟩ := mem_filter.mp hj
        exact ⟨(hs j hj).1, hmin _ hj, hp, (hs j hj).2.2⟩)
      have sub : s.filter (fun j => ¬ p j) ⊂ s := by
        apply (ssubset_iff_of_subset (filter_subset _ _)).mpr
        refine ⟨i,hi,fun hm => (mem_filter.mp hm).2 ?_⟩
        change 3*m < 4*m
        omega
      have big' := ih _ sub (H := (4*m+2)/3) (by omega) (by
        intro j hj
        obtain ⟨hj,hp⟩ := mem_filter.mp hj
        change ¬ 3*x j < 4*m at hp
        exact ⟨(hs j hj).1, by omega, (hs j hj).2.2⟩)
      have left := Nat.mul_le_mul_right (∑ j ∈ s.filter fun j => ¬ p j, x j)
        (show 4*m ≤ 3*((4*m+2)/3) by omega)
      refine (Nat.mul_le_mul_right _ hlo).trans ?_
      rw [← sum_filter_add_sum_filter_not s p x]
      nlinarith only [small, big', left]
    simp [not_nonempty_iff_eq_empty.mp h]

end FarView

section FallScore

/-- The descending slope loses enough at each new view to cross an integer
boundary after multiplication by 2u/c. -/
lemma roof_drop {u h H a d c : ℕ} (hc : 0 < c) (ha : 0 < a) (had : a < d)
    (hh : h ≤ u) (hH : H ≤ u)
    (horizon : c*d ≤ u*H) (view : d*h ≤ (d-a)*u + a*(H/2)) :
    (2*u*(u-H))/(c*d) < (2*u*(u-h))/(c*a) := by
  have v1 := congrArg (fun z => z*u) (show d-a+a=d by omega)
  have v2 := congrArg (fun z => z*d) (show u-h+h=u by omega)
  have v3 := congrArg (fun z => z*a) (show u-H+H=u by omega)
  have h2 := Nat.mul_le_mul_left a (show 2*(H/2) ≤ H by omega)
  have sep : 2*(u-H)*a + H*a ≤ 2*(u-h)*d := by
    nlinarith only [h2, v1, v2, v3, view]
  let t := (2*u*(u-H))/(c*d)
  have hp : t*(c*d) ≤ 2*u*(u-H) := Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hc ha)).mpr
  apply Nat.le_of_mul_le_mul_right _ (ha.trans had)
  calc
    (t+1)*(c*a)*d = (t*(c*d))*a + (c*d)*a := by ring
    _ ≤ (2*u*(u-H))*a + (u*H)*a :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hp) (Nat.mul_le_mul_right _ horizon)
    _ = u*(2*(u-H)*a + H*a) := by ring
    _ ≤ u*(2*(u-h)*d) := Nat.mul_le_mul_left _ sep
    _ = _ := by ring

lemma roof_score_bound {u h b d : ℕ} (hb : 0 < b) (hd : 0 < d) (hu : u ≤ b*d) :
    (2*u*(u-h))/(b*b*d) ≤ (2*u)/b := by
  apply (Nat.le_div_iff_mul_le hb).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hb hd)
  rw [Nat.mul_assoc _ b (b*d), ← Nat.mul_assoc b b d]
  exact (Nat.div_mul_le_self _ _).trans
    (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans hu))

lemma roof_falling_count {x : ℕ → ℕ} {i b : ℕ} (hb : 0 < b) (s : Finset ℕ)
    (hs : ∀ j ∈ s, i < j ∧ b ≤ x j ∧ x j ≤ x i ∧ b*b*(j-i) ≤ x i*x j ∧
      ∀ k ∈ Ioo i j, (j-i)*x k ≤ (j-k)*x i + (k-i)*(x j/2)) :
    b*s.card ≤ 4*x i := by
  by_cases hn : s.Nonempty
  · obtain ⟨j,hj⟩ := hn
    have hi := (hs j hj).2.1.trans (hs j hj).2.2.1
    let U := x i
    let p := fun j => U ≤ b*(j-i)
    let q := fun j => (2*U*(U-x j))/(b*b*(j-i))
    have dec (k j) (hk : k ∈ s) (hj : j ∈ s) (h : k < j) : q j < q k := by
      obtain ⟨hk', _, hku, _⟩ := hs k hk
      obtain ⟨_, _, hju, hd, hv⟩ := hs j hj
      have hv' := hv k (mem_Ioo.mpr ⟨hk', h⟩)
      rw [show j-k=(j-i)-(k-i) by omega] at hv'
      exact roof_drop (by positivity) (by omega) (by omega) hku hju hd hv'
    have mid : (s.filter p).card ≤ (2*U)/b+1 := by
      rw [← card_range ((2*U)/b+1)]
      apply card_le_card_of_injOn q
      · intro k hk
        obtain ⟨hk,hp⟩ := mem_filter.mp hk
        exact mem_range.mpr (Nat.lt_succ_of_le
          (roof_score_bound hb (Nat.sub_pos_of_lt (hs k hk).1) hp))
      intro l hl r hr he
      rcases lt_trichotomy l r with h|h|h
      · exact False.elim ((dec l r (mem_filter.mp hl).1 (mem_filter.mp hr).1 h).ne he.symm)
      · exact h
      exact False.elim ((dec r l (mem_filter.mp hr).1 (mem_filter.mp hl).1 h).ne he)
    have near : (s.filter fun j => ¬ p j).card ≤ U/b := by
      rw [← card_range (U/b)]
      apply card_le_card_of_injOn (fun j => j-i-1)
      · intro k hk
        obtain ⟨hk,hp⟩ := mem_filter.mp hk
        have h := (hs k hk).1
        have hle : k-i ≤ U/b := (Nat.le_div_iff_mul_le hb).mpr
          (by rw [Nat.mul_comm]; exact (lt_of_not_ge hp).le)
        exact mem_range.mpr (show k-i-1 < U/b by omega)
      intro l hl r hr he
      have := (hs l (mem_filter.mp hl).1).1
      have := (hs r (mem_filter.mp hr).1).1
      dsimp at he
      omega
    have eq := card_filter_add_card_filter_not (s := s) p
    have total : s.card ≤ (2*U)/b + 1 + U/b := by omega
    refine (Nat.mul_le_mul_left b total).trans ?_
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le (2*U) b
    have := Nat.mul_div_le U b
    omega
  simp [not_nonempty_iff_eq_empty.mp hn]

end FallScore

section TailBudget

/- A prefix estimate with no limiting assumptions. The union is over all
tall targets, including those discarded by the long descending view test. -/
set_option maxHeartbeats 1000000 in
lemma roof_tail_budget {x : ℕ → ℕ} (hx : ∀ j, x j = nextHeight (cityPrefix j))
    {n H b k : ℕ} (hb : 0 < b) (hH : 24*(b*b)*b ≤ H) (hk : b*(2*k+5) ≤ 2^k)
    {A : Finset ℕ} (ha : A ⊆ range n) (ht : ∀ j ∈ A, H ≤ x j) :
    let W := A.biUnion (fun j => Icc (j-(2^k)^2*x j) j)
    b * (∑ j ∈ A, x j) ≤ 4*(b*(2*k+3))*W.card + 20*(∑ i ∈ range n, x i) + 17*n := by
  intro W
  have hbh : b ≤ H := (Nat.le_mul_of_pos_left _ (by positivity)).trans hH
  obtain ⟨B,many,vis⟩ := roofs_many hx
  let bad := fun j => ∃ i ∈ B j, x j ≤ x i ∧ x i*x j < b*b*(j-i)
  let D := A.filter bad
  let C := A.filter fun j => ¬ bad j
  have discarded : b*(∑ j ∈ D, x j) ≤ n := by
    have h := roof_far_total (n := n) (H := H) (c := b*b) (by positivity)
      x D (by omega) (by
        intro j hj
        obtain ⟨hj,i,hi,hu,hd⟩ := mem_filter.mp hj
        have hv := vis j i hi
        exact ⟨mem_range.mp (ha hj), ht j hj, roof_far hv.1 hv.2.2 hu hd⟩)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 24*(b*b) by positivity)
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ hH).trans h
  let R := fun i => C.filter fun j => i ∈ B j ∧ x i < x j
  let L := fun i => C.filter fun j => i ∈ B j ∧ ¬ x i < x j
  have rising : b * (∑ i ∈ range n, (R i).card) ≤
      b*(2*k+3)*W.card + (∑ i ∈ range n, x i) + 4*n := by
    apply roof_rising_total hx hk ha R
    intro i _ j hj
    obtain ⟨hj,hi,hu⟩ := mem_filter.mp hj
    exact ⟨(mem_filter.mp hj).1,hu,vis j i hi⟩
  have falling : b * (∑ i ∈ range n, (L i).card) ≤ 4 * ∑ i ∈ range n, x i := by
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro i _
    apply roof_falling_count hb
    intro j hj
    obtain ⟨hj,hi,hu⟩ := mem_filter.mp hj
    obtain ⟨hj,hgood⟩ := mem_filter.mp hj
    have hv := vis j i hi
    exact ⟨hv.1,hbh.trans (ht _ hj), le_of_not_gt hu,
      le_of_not_gt (fun h => hgood ⟨i,hi,le_of_not_gt hu,h⟩), hv.2.2⟩
  have edge (i : ℕ) : (C.filter fun j => i ∈ B j).card = (R i).card + (L i).card := by
    have := card_filter_add_card_filter_not (s := C.filter fun j => i ∈ B j)
      (fun j => x i < x j)
    simp only [filter_filter] at this
    exact this.symm
  have hrow (j) (hj : j ∈ C) : B j = (range n).filter (fun i => i ∈ B j) := by
    ext i
    rw [mem_filter]
    exact ⟨fun hi => ⟨mem_range.mpr ((vis j i hi).1.trans
      (mem_range.mp (ha (mem_filter.mp hj).1))),hi⟩, And.right⟩
  have mass : (∑ j ∈ C, x j) ≤
      4*((∑ i ∈ range n, (R i).card) + (∑ i ∈ range n, (L i).card)) := by
    have bound := sum_le_sum (s := C) (fun j _ => many j)
    rw [← mul_sum, sum_congr rfl (fun j hj => congrArg Finset.card (hrow j hj)),
      roof_exchange C (range n) (fun j i => i ∈ B j), sum_congr rfl (fun i _ => edge i),
      sum_add_distrib] at bound
    exact bound
  have keep := Nat.mul_le_mul_left b mass
  rw [Nat.mul_left_comm b 4, Nat.mul_add b] at keep
  have split : ∑ j ∈ A, x j = (∑ j ∈ D, x j) + (∑ j ∈ C, x j) :=
    (sum_filter_add_sum_filter_not A bad x).symm
  rw [split, Nat.mul_add b, Nat.mul_assoc 4 (b*(2*k+3))]
  omega

lemma roof_clipped_split (x : ℕ → ℕ) (n H : ℕ) :
    (∑ j ∈ range n, x j) ≤ (∑ j ∈ range n, min (x j) H) +
      ∑ j ∈ (range n).filter (fun j => H ≤ x j), x j := by
  rw [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  split <;> omega

lemma roof_union_sub {A : Finset ℕ} {n : ℕ} (hA : A ⊆ range n) (f : ℕ → ℕ) :
    A.biUnion (fun j => Icc (j-f j) j) ⊆ range n := by
  intro i hi
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hi
  exact mem_range.mpr ((mem_Icc.mp h).2.trans_lt (mem_range.mp (hA hj)))

/-- Only the existence of a linear bound is used below. -/
lemma roof_linear {x : ℕ → ℕ} (hx : ∀ j, x j = nextHeight (cityPrefix j)) :
    ∃ C : ℕ, ∀ n, ∑ j ∈ range n, x j ≤ C*n := by
  let H := 24*(21*21)*21
  refine ⟨21*H+4*(21*(2*9+3))+17, fun n => ?_⟩
  let A := (range n).filter (fun j => H ≤ x j)
  have ha : A ⊆ range n := filter_subset _ _
  let W := A.biUnion fun j => Icc (j-(2^9)^2*x j) j
  have hw : W.card ≤ n := (card_le_card (roof_union_sub ha
    (fun j => (2^9)^2*x j))).trans_eq (card_range _)
  have hc : (∑ j ∈ range n, min (x j) H) ≤ n*H :=
    (roof_bound _ _ H (fun _ _ => min_le_right _ _)).trans_eq (by rw [card_range])
  have ht := roof_tail_budget hx (k := 9) (b := 21) (H := H)
    (by decide) le_rfl (by decide) ha (fun _ h => (mem_filter.mp h).2)
  have hp := roof_clipped_split x n H
  change 21*(∑ j ∈ A, x j) ≤ 4*(21*(2*9+3))*W.card +
    20*(∑ i ∈ range n, x i) + 17*n at ht
  change (∑ j ∈ range n, x j) ≤ (∑ j ∈ range n, min (x j) H) + ∑ j ∈ A, x j at hp
  rw [mul_comm n H] at hc
  rw [add_mul, add_mul, mul_assoc 21 H]
  omega

end TailBudget

section BandStep

/-- Chain short returns until the distance first exceeds A. Maximality
avoids any need to choose the short returns consistently. -/
lemma roof_band_step (x : ℕ → ℕ) {n H T A i j : ℕ} (hj : j < n)
    (hh : 2*H ≤ x j) (hij : i ∈ Icc (j-x j/2) j)
    (good : ∀ k ∈ Icc i (i+A), k < n → x k < H ∧
      ¬ ((∃ l ∈ Ioo k n, x k + l ≤ x l + k) ∧
        ∀ l ∈ Ioo k n, x k + l ≤ x l + k → T < l-k)) :
    ∃ u ∈ range n, i ∈ Ico (u-min (x u) (A+T)) (u-A) := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hij
  have far : i+A < j := by
    by_contra! h
    have := (good j (mem_Icc.mpr ⟨hr,h⟩) hj).1
    omega
  let s := (Icc i (i+A)).filter fun l => x i + l ≤ x l + i
  have ne : s.Nonempty := ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩,le_rfl⟩⟩
  let k := s.max' ne
  have hk : k ∈ s := max'_mem _ _
  obtain ⟨hk,hx⟩ := mem_filter.mp hk
  obtain ⟨hik,hk'⟩ := mem_Icc.mp hk
  obtain ⟨low,short⟩ := good k hk (by omega)
  have first : ∃ l ∈ Ioo k n, x k + l ≤ x l + k :=
    ⟨j,mem_Ioo.mpr ⟨by omega, hj⟩,by omega⟩
  have ret : ∃ u ∈ Ioo k n, x k + u ≤ x u + k ∧ u-k ≤ T := by
    by_contra! h
    exact short ⟨first,fun u hu h' => h u hu h'⟩
  obtain ⟨u,hu,hup,hlen⟩ := ret
  obtain ⟨hku,hun⟩ := mem_Ioo.mp hu
  have hout : i+A < u := by
    by_contra! h
    have hm : u ∈ s := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h⟩, by omega⟩
    have : u ≤ k := le_max' _ _ hm
    omega
  exact ⟨u, mem_range.mpr hun, mem_Ico.mpr ⟨by omega, by omega⟩⟩

lemma roof_band_card (x : ℕ → ℕ) (n A T : ℕ) :
    ((range n).biUnion fun j => Ico (j-min (x j) (A+T)) (j-A)).card +
      (∑ j ∈ range n, min (x j) A) ≤ ∑ j ∈ range n, min (x j) (A+T) := by
  refine le_trans (Nat.add_le_add_right card_biUnion_le _) ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [Nat.card_Ico]
  omega

lemma roof_one_band (x : ℕ → ℕ) (n H A T : ℕ) :
    let M := (range n).filter fun j => 2*H ≤ x j
    let U := M.biUnion fun j => Icc (j-x j/2) j
    let F := (range n).filter fun k => (∃ l ∈ Ioo k n, x k + l ≤ x l + k) ∧
        ∀ l ∈ Ioo k n, x k + l ≤ x l + k → T < l-k
    U.card + (∑ j ∈ range n, min (x j) A) ≤
      (∑ j ∈ range n, min (x j) (A+T)) +
      (A+1)*(((range n).filter fun k => H ≤ x k).card + F.card) := by
  intro M U F
  let B := ((range n).filter fun k => H ≤ x k) ∪ F
  let bad := B.biUnion fun k => Icc (k-A) k
  let band := (range n).biUnion fun j => Ico (j-min (x j) (A+T)) (j-A)
  have small : bad.card ≤ (A+1)*(((range n).filter fun k => H ≤ x k).card + F.card) := by
    apply card_biUnion_le.trans
    refine (roof_bound _ _ (A+1) ?_).trans ?_
    · intro k _
      rw [Nat.card_Icc]
      omega
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (card_union_le _ _)
  have sub : U ⊆ band ∪ bad := by
    intro i hi
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
    obtain ⟨hj,hh⟩ := mem_filter.mp hj
    apply mem_union.mpr
    by_cases h : i ∈ bad
    · exact Or.inr h
    left
    apply mem_biUnion.mpr
    apply roof_band_step x (mem_range.mp hj) hh hij
    intro k hk hn
    obtain ⟨_,_⟩ := mem_Icc.mp hk
    have hn' : k ∉ B := fun he =>
      h (mem_biUnion.mpr ⟨k,he,mem_Icc.mpr ⟨by omega, by omega⟩⟩)
    exact ⟨lt_of_not_ge (fun e => hn' (mem_union.mpr
      (Or.inl (mem_filter.mpr ⟨mem_range.mpr hn,e⟩)))),
      fun e => hn' (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_range.mpr hn,e⟩)))⟩
  have h := (card_le_card sub).trans (card_union_le band bad)
  have hc : band.card + (∑ j ∈ range n, min (x j) A) ≤
      ∑ j ∈ range n, min (x j) (A+T) := roof_band_card x n A T
  omega

end BandStep

section BandLimit

lemma roof_many_bound (x : ℕ → ℕ) (H n : ℕ) :
    H*((range n).filter fun i => H ≤ x i).card ≤ ∑ i ∈ range n, x i := by
  let S := (range n).filter fun i => H ≤ x i
  calc
    _ = ∑ _i ∈ S, H := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ S, x i := sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

lemma roof_half_mono (x : ℕ → ℕ) (n : ℕ) {H K : ℕ} (h : H ≤ K) :
    (((range n).filter fun i => K ≤ x i).biUnion fun j => Icc (j-x j/2) j).card ≤
      (((range n).filter fun i => H ≤ x i).biUnion fun j => Icc (j-x j/2) j).card := by
  apply card_le_card
  intro i hi
  obtain ⟨j,hj,hi⟩ := mem_biUnion.mp hi
  obtain ⟨hj,hk⟩ := mem_filter.mp hj
  exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hj,h.trans hk⟩, hi⟩

/- Each step takes one more band [A+1,A+T]. Its error, after scaling by
Q, is at most n. No rate of decay in the return hypothesis is needed. -/
set_option maxHeartbeats 600000 in
lemma roof_bands {x : ℕ → ℕ} {C : ℕ}
    (lin : ∀ n, ∑ i ∈ range n, x i ≤ C*n)
    (tight : ∀ K : ℕ, ∃ T : ℕ, ∀ᶠ n : ℕ in atTop,
      K*((range n).filter fun i => (∃ j ∈ Ioo i n, x i+j ≤ x j+i) ∧
        ∀ j ∈ Ioo i n, x i+j ≤ x j+i → T < j-i).card ≤ n)
    (Q m : ℕ) :
    ∃ A H : ℕ, ∀ᶠ n : ℕ in atTop,
      m*Q*(((range n).filter fun j => 2*H ≤ x j).biUnion
        fun j => Icc (j-x j/2) j).card ≤
      Q*(∑ j ∈ range n, min (x j) A) + m*n := by
  induction m with
  | zero => exact ⟨0,0, Eventually.of_forall fun _ => by simp⟩
  | succ m ih =>
    obtain ⟨A,H,prev⟩ := ih
    let L := Q*(A+1)
    obtain ⟨T,post⟩ := tight (2*L)
    let h := max H (2*L*(C+1))
    refine ⟨A+T,h, (prev.and post).mono ?_⟩
    intro n hn
    let U := ((range n).filter fun j => 2*h ≤ x j).biUnion fun j => Icc (j-x j/2) j
    let B := (range n).filter fun j => h ≤ x j
    let F := (range n).filter fun i => (∃ j ∈ Ioo i n, x i+j ≤ x j+i) ∧
        ∀ j ∈ Ioo i n, x i+j ≤ x j+i → T < j-i
    have error : L*(B.card+F.card) ≤ n := by
      have hB : 2*L*B.card ≤ n := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < C+1 by omega)
        calc
          _ = (2*L*(C+1))*B.card := by ring
          _ ≤ h*B.card := Nat.mul_le_mul_right _ (le_max_right _ _)
          _ ≤ C*n := (roof_many_bound x h n).trans (lin n)
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      have hF : 2*L*F.card ≤ n := hn.2
      rw [mul_add]
      rw [mul_assoc] at hB hF
      omega
    have old : m*Q*U.card ≤ Q*(∑ j ∈ range n, min (x j) A) + m*n :=
      (Nat.mul_le_mul_left _ (roof_half_mono x n (show 2*H ≤ 2*h from
        Nat.mul_le_mul_left _ (le_max_left _ _)))).trans hn.1
    have new : U.card + (∑ j ∈ range n, min (x j) A) ≤
        (∑ j ∈ range n, min (x j) (A+T)) + (A+1)*(B.card+F.card) :=
      roof_one_band x n h A T
    have s := Nat.mul_le_mul_left Q new
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc Q (A+1)] at s
    change Q*(A+1)*(B.card+F.card) ≤ n at error
    change (m+1)*Q*U.card ≤ Q*(∑ j ∈ range n, min (x j) (A+T)) + (m+1)*n
    rw [add_mul m 1, one_mul, add_mul, add_mul m 1, one_mul]
    omega

lemma roof_half_limit {x : ℕ → ℕ} {C : ℕ}
    (lin : ∀ n, ∑ i ∈ range n, x i ≤ C*n)
    (tight : ∀ K : ℕ, ∃ T : ℕ, ∀ᶠ n : ℕ in atTop,
      K*((range n).filter fun i => (∃ j ∈ Ioo i n, x i+j ≤ x j+i) ∧
        ∀ j ∈ Ioo i n, x i+j ≤ x j+i → T < j-i).card ≤ n)
    (R : ℕ) :
    ∃ H : ℕ, ∀ᶠ n : ℕ in atTop,
      R*(((range n).filter fun j => H ≤ x j).biUnion
        fun j => Icc (j-x j/2) j).card ≤ n := by
  let m := 2*R*C+1
  obtain ⟨A,H,h⟩ := roof_bands lin tight (2*R) m
  refine ⟨2*H,h.mono ?_⟩
  intro n hn
  have b : (∑ j ∈ range n, min (x j) A) ≤ C*n :=
    (sum_le_sum fun i _ => min_le_left (x i) A).trans (lin n)
  have l : 2*R*(∑ j ∈ range n, min (x j) A) ≤ m*n := by
    apply (Nat.mul_le_mul_left _ b).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m*2 by dsimp [m]; positivity)
  rw [← Nat.mul_assoc (m*2), Nat.mul_assoc m 2 R, Nat.mul_right_comm m 2 n]
  omega

end BandLimit

section Enlarge

/-- The half-height intervals can be stretched by any fixed factor.
Keep the tallest remaining roof and remove the intervals meeting its own. -/
lemma roof_enlarge {x : ℕ → ℕ} (hx : ∀ j, x j ≤ j) (K : ℕ) (M : Finset ℕ) :
    (M.biUnion fun j => Icc (j-K*x j) j).card ≤
      (2*K+4)*(M.biUnion fun j => Icc (j-x j/2) j).card := by
  let U := fun j => Icc (j-x j/2) j
  let W := fun j => Icc (j-K*x j) j
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    by_cases h : M.Nonempty
    · obtain ⟨t,ht,hm⟩ := exists_max_image M x h
      let B := M.filter fun j => Disjoint (U j) (U t)
      let J := Icc (t-(K*x t+x t)) (t+x t)
      have bs : B ⊂ M := by
        apply (ssubset_iff_of_subset (filter_subset _ _)).mpr
        refine ⟨t,ht,fun hj => ?_⟩
        apply not_disjoint_iff.mpr _ (mem_filter.mp hj).2
        have he : t ∈ U t := mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩
        exact ⟨t,he,he⟩
      have sub : M.biUnion W ⊆ B.biUnion W ∪ J := by
        intro i hi
        obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
        apply mem_union.mpr
        by_cases h : Disjoint (U j) (U t)
        · exact Or.inl (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,h⟩,hij⟩)
        obtain ⟨z,hzj,hzt⟩ := not_disjoint_iff.mp h
        obtain ⟨_,_⟩ := mem_Icc.mp hzj
        obtain ⟨_,_⟩ := mem_Icc.mp hzt
        obtain ⟨_,_⟩ := mem_Icc.mp hij
        have l := hm j hj
        have := Nat.mul_le_mul_left K l
        exact Or.inr (mem_Icc.mpr ⟨by omega, by omega⟩)
      have dis : Disjoint (B.biUnion U) (U t) :=
        (disjoint_biUnion_left _ _ _).mpr (fun _ h => (mem_filter.mp h).2)
      have inc : B.biUnion U ∪ U t ⊆ M.biUnion U := by
        intro i hi
        rcases mem_union.mp hi with h|h
        · exact biUnion_subset_biUnion_of_subset_left U (filter_subset _ _) h
        exact mem_biUnion.mpr ⟨t,ht,h⟩
      have size : J.card ≤ (2*K+4)*(U t).card := by
        have ht' := hx t
        have hw : (U t).card = x t/2+1 := by
          rw [Nat.card_Icc]
          omega
        rw [hw, Nat.card_Icc]
        have div := Nat.mul_le_mul_left K (show x t ≤ 2*(x t/2) + 1 by omega)
        have he : K*x t ≤ 2*(K*(x t/2)) + K := by
          convert div using 1
          ring
        rw [show (2*K+4)*(x t/2+1) = 2*(K*(x t/2))+2*K+4*(x t/2)+4 by ring]
        omega
      have hcard := card_le_card inc
      rw [card_union_of_disjoint dis] at hcard
      refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
      apply le_trans (Nat.add_le_add (ih B bs) size)
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ hcard
    simp [not_nonempty_iff_eq_empty.mp h]

end Enlarge

section SingleSlope

/-- A single fixed slope detects precisely the missing tail condition.
A site with no return inside the prefix is excluded from the count. -/
theorem roof_single_slope {x : ℕ → ℕ} (hx : ∀ j, x j = nextHeight (cityPrefix j)) :
    (∀ K : ℕ, ∃ T : ℕ, ∀ᶠ n : ℕ in atTop,
      K*((range n).filter fun i => (∃ j ∈ Ioo i n, x i+j ≤ x j+i) ∧
        ∀ j ∈ Ioo i n, x i+j ≤ x j+i → T < j-i).card ≤ n) ↔
    (∀ K : ℕ, ∃ H : ℕ, ∀ᶠ n : ℕ in atTop,
      K*(∑ j ∈ (range n).filter (fun j => H ≤ x j), x j) ≤ n) := by
  constructor
  · intro tight K
    obtain ⟨C,lin⟩ := roof_linear hx
    let b := (20*C+18)*K+1
    let k := 2*b+6
    let L := (2^k)^2
    let D := 4*(b*(2*k+3))
    obtain ⟨u,small⟩ := roof_half_limit lin tight (D*(2*L+4))
    let H := max u (24*(b*b)*b)
    have hb : 0 < b := Nat.succ_pos _
    have hi (j) : x j ≤ j := (roofs_views hx j).2.2.1
    refine ⟨H,small.mono ?_⟩
    intro n hn
    let A := (range n).filter fun j => H ≤ x j
    let W := A.biUnion fun j => Icc (j-L*x j) j
    have hw : D*W.card ≤ n := by
      apply (Nat.mul_le_mul_left D (roof_enlarge hi L A)).trans
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (roof_half_mono x n (show u ≤ H from
        le_max_left _ _))).trans hn
    have bt : b*(∑ j ∈ A, x j) ≤ D*W.card + 20*(∑ i ∈ range n, x i) + 17*n :=
      roof_tail_budget hx hb (le_max_right _ _) (roof_scale b)
        (filter_subset _ _) (fun _ hj => (mem_filter.mp hj).2)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 20*C+18 by omega)
    rw [← Nat.mul_assoc]
    refine (Nat.mul_le_mul_right _ (show (20*C+18)*K ≤ b from Nat.le_succ _)).trans ?_
    refine bt.trans ?_
    have := lin n
    rw [Nat.add_mul, Nat.mul_assoc 20]
    omega
  intro tails K
  obtain ⟨H,ht⟩ := tails K
  refine ⟨H,ht.mono ?_⟩
  intro n hn
  let S := (range n).filter fun j => H ≤ x j
  let F := (range n).filter fun i => (∃ j ∈ Ioo i n, x i+j ≤ x j+i) ∧
        ∀ j ∈ Ioo i n, x i+j ≤ x j+i → H < j-i
  have sub : F ⊆ S.biUnion fun j => Ico (j-x j) j := by
    intro i hi
    obtain ⟨_,⟨j,hj,h⟩,hs⟩ := mem_filter.mp hi
    have := hs j hj h
    obtain ⟨_,hj⟩ := mem_Ioo.mp hj
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,by omega⟩,
      mem_Ico.mpr ⟨by omega,by omega⟩⟩
  apply le_trans _ hn
  apply Nat.mul_le_mul_left
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  apply sum_le_sum
  intro j _
  rw [Nat.card_Ico]
  omega

end SingleSlope

/-- The means with every height clipped at any one fixed level. -/
def H1 : Prop :=
  let x := fun i => nextHeight (cityPrefix i)
  ∀ H K : ℕ, 3 < H → ∀ᶠ n : ℕ in atTop,
    K*(∑ j ∈ range n, min (x j) H) ≤ (3*K+1)*n

/-- Tightness of first finite returns at slope one. Read i ↦ j as the
later roof j reaching the line of slope one from the roof at i. -/
def H2 : Prop :=
  let x := fun i => nextHeight (cityPrefix i)
  ∀ K : ℕ, ∃ T : ℕ, ∀ᶠ n : ℕ in atTop,
      K*((range n).filter fun i => (∃ j ∈ Ioo i n, x i+j ≤ x j+i) ∧
        ∀ j ∈ Ioo i n, x i+j ≤ x j+i → T < j-i).card ≤ n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397740.main := by
  intro clipped tight
  change limsup (fun n : ℕ => (((a n : ℝ) / (n : ℝ)) : EReal)) atTop ≤ (3 : EReal)
  let x := fun i => nextHeight (cityPrefix i)
  have hx (i) : x i = nextHeight (cityPrefix i) := rfl
  have bound (K : ℕ) : ∀ᶠ n : ℕ in atTop, K*a n ≤ (3*K+2)*n := by
    obtain ⟨H,hh⟩ := (roof_single_slope hx).mp tight K
    let M := max 4 H
    have mh : 3 < M := lt_of_lt_of_le (by decide : 3 < 4) (le_max_left 4 H)
    have hc : ∀ᶠ n : ℕ in atTop, K*(∑ i ∈ range n, min (x i) M) ≤ (3*K+1)*n :=
      clipped M K mh
    refine (hc.and hh).mono ?_
    intro n hn
    have sub : (range n).filter (fun j => M ≤ x j) ⊆ (range n).filter (fun j => H ≤ x j) := by
      intro j hj
      obtain ⟨hj,h⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj,(le_max_right _ _).trans h⟩
    rw [roofs_sum hx]
    refine (Nat.mul_le_mul_left _ (roof_clipped_split x n M)).trans ?_
    rw [Nat.mul_add, show 3*K+2 = (3*K+1)+1 by omega, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hn.1 ((Nat.mul_le_mul_left _
      (sum_le_sum_of_subset (f := x) sub)).trans hn.2)
  by_contra! large
  obtain ⟨b,hb,hl⟩ := EReal.lt_iff_exists_real_btwn.mp large
  have gt : (3 : ℝ) < b := EReal.coe_lt_coe_iff.mp hb
  have pos : 0 < b-3 := by linarith
  obtain ⟨K,hK⟩ := exists_nat_gt (2/(b-3))
  have hK' : (0:ℝ) < K := lt_trans (by positivity) hK
  have hsl : 3*(K:ℝ)+2 ≤ K*b := by
    have := (div_lt_iff₀ pos).mp hK
    linarith
  have he : ∀ᶠ n : ℕ in atTop, (((a n : ℝ) / (n : ℝ)) : EReal) ≤ (b : EReal) := by
    refine ((bound K).and (eventually_ge_atTop 1)).mono ?_
    intro n hn
    apply EReal.coe_le_coe_iff.mpr
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn.2)
    apply (div_le_iff₀ hp).mpr
    apply le_of_mul_le_mul_left _ hK'
    calc
      _ ≤ (3*(K:ℝ)+2)*n := by exact_mod_cast hn.1
      _ ≤ ((K:ℝ)*b)*n := mul_le_mul_of_nonneg_right hsl hp.le
      _ = _ := by ring
  exact hl.not_ge (limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := (⊥ : EReal))
    (fun _ => bot_le)) he)

end OMA.R_oeis_a397740_R2
