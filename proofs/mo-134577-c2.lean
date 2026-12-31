import OMAStatements.S_mo_134577_c2

open OMA.S_mo_134577_c2
open Multiset

namespace PartitionBijections

variable {n : ℕ}

private theorem match_of_perm (stat : Nat.Partition n → ℕ) (f : Equiv.Perm (Nat.Partition n))
    (hf : ∀ p, evenParts p = stat (f p)) : MatchesEvenParts stat := by
  refine ⟨⟨f, hf⟩, fun k => Finset.card_equiv f ?_⟩
  intro p
  simp only [Finset.mem_filter, Finset.mem_univ, hf]

private theorem different : ∃ n : ℕ, ∃ p : Nat.Partition n,
    evenColumns p ≠ evenParts p ∧ evenColumns p ≠ largestRepeated p ∧
    evenColumns p ≠ halfMult p ∧ evenColumns p ≠ oddArmZeroLeg p := by
  refine ⟨5, ⟨{3, 2}, by simp, by simp⟩, ?_⟩
  decide

/- Young 图转置。先按行数格子，再用行列之间的不等式证明转置是对合。 -/

private def Positive (s : Multiset ℕ) : Prop := ∀ x ∈ s, 0 < x

private theorem columns_pos (s : Multiset ℕ) : Positive (columns s) := by
  intro x hx
  exact Nat.pos_of_ne_zero (mem_filter.mp hx).2

private theorem sum_heights (s : Multiset ℕ) (m : ℕ) (hm : s.sum ≤ m) :
    ∑ j ∈ Finset.range m, height s j = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [height]
  | cons a s ih =>
    rw [sum_cons] at hm
    have hr : (Finset.range m).filter (· < a) = Finset.range a := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simp only [height, countP_cons, Finset.sum_add_distrib, Finset.sum_boole, hr,
      Finset.card_range, Nat.cast_id, sum_cons]
    rw [show (∑ j ∈ Finset.range m, s.countP (j < ·)) = s.sum from ih (by omega)]
    exact Nat.add_comm _ _

private theorem sum_columns (s : Multiset ℕ) : (columns s).sum = s.sum := by
  exact (Nat.Partition.ofSums s.sum ((range s.sum).map (height s))
    (sum_heights s s.sum le_rfl)).parts_sum

private theorem height_anti (s : Multiset ℕ) : Antitone (height s) := by
  intro i j hij
  simp only [height, countP_eq_card_filter]
  exact card_le_card (monotone_filter_right s fun _ h => lt_of_le_of_lt hij h)

private theorem bound_of_height {s : Multiset ℕ} {i : ℕ} (h : 0 < height s i) :
    i < s.sum := by
  obtain ⟨a, ha, hi⟩ := countP_pos.mp h
  exact lt_of_lt_of_le hi (le_sum_of_mem ha)

private theorem lt_height_columns (s : Multiset ℕ) (i j : ℕ) :
    i < height (columns s) j ↔ j < height s i := by
  change i < (columns s).countP (j < ·) ↔ _
  unfold columns
  rw [countP_filter, countP_map]
  let t := (range s.sum).filter fun a => j < height s a ∧ height s a ≠ 0
  change i < t.card ↔ _
  constructor
  · intro h
    by_contra! hle
    have ht : t ≤ range i := by
      refine (le_iff_subset ((nodup_range _).filter _)).mpr ?_
      intro a ha
      rw [mem_range]
      by_contra! hia
      exact (mem_filter.mp ha).2.1.not_ge ((height_anti s hia).trans hle)
    have := card_le_card ht
    rw [card_range] at this
    omega
  · intro h
    have hi := bound_of_height (Nat.zero_le j |>.trans_lt h)
    have ht : range (i + 1) ≤ t := by
      refine le_filter.mpr ⟨range_le.mpr hi, ?_⟩
      intro a ha
      have ha' := height_anti s (show a ≤ i from Nat.le_of_lt_succ (mem_range.mp ha))
      exact ⟨h.trans_le ha', by omega⟩
    have hcard := card_le_card ht
    rw [card_range] at hcard
    omega

private theorem height_step (s : Multiset ℕ) (i : ℕ) :
    height s i = height s (i + 1) + s.count (i + 1) := by
  induction s using Multiset.induction_on with
  | empty => simp [height]
  | cons a s ih =>
    simp only [height, countP_cons, count_cons] at ih ⊢
    split_ifs <;> omega

private theorem columns_twice {s : Multiset ℕ} (hs : Positive s) :
    columns (columns s) = s := by
  have hh : ∀ i, height (columns (columns s)) i = height s i := by
    intro i
    have h (j : ℕ) : j < height (columns (columns s)) i ↔ j < height s i := by
      rw [lt_height_columns, lt_height_columns]
    exact le_antisymm (le_of_not_gt fun e => (lt_irrefl _ (h _ |>.mp e)))
      (le_of_not_gt fun e => (lt_irrefl _ (h _ |>.mpr e)))
  apply Multiset.ext.mpr
  rintro (_ | i)
  · have h0 (u : Multiset ℕ) (hu : Positive u) : u.count 0 = 0 :=
      count_eq_zero.mpr (fun h => (lt_irrefl _ (hu 0 h)))
    rw [h0 _ (columns_pos _), h0 _ hs]
  · have h := height_step (columns (columns s)) i
    rw [hh, hh, height_step s i] at h
    exact (Nat.add_left_cancel h).symm

private theorem sup_columns {s : Multiset ℕ} (hs : Positive s) :
    (columns s).toFinset.sup id = s.card := by
  apply le_antisymm
  · refine Finset.sup_le_iff.mpr ?_
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp (mem_filter.mp (mem_toFinset.mp hx)).1
    exact countP_le_card _ _
  · by_cases hc : s.card = 0
    · rw [hc]
      exact Nat.zero_le _
    have h0 : height s 0 = s.card := countP_eq_card.mpr hs
    have hi := bound_of_height (show 0 < height s 0 by omega)
    refine Finset.le_sup (f := id) (b := s.card) ?_
    exact mem_toFinset.mpr (mem_filter.mpr
      ⟨mem_map.mpr ⟨0, mem_range.mpr hi, h0⟩, hc⟩)

private def transpose (n : ℕ) : Equiv.Perm (Nat.Partition n) :=
  let t : Nat.Partition n → Nat.Partition n := fun p =>
    ⟨columns p.parts, fun {i} => columns_pos _ i, (sum_columns _).trans p.parts_sum⟩
  have ht : Function.Involutive t := fun p =>
    Nat.Partition.ext (columns_twice (fun _ h => p.parts_pos h))
  ⟨t, t, ht, ht⟩

/- Glaisher 合并。每次把一对相同部件换成它们的和。
   不管合并次序如何，递归平分偶数部件总能恢复最初的奇数部件。 -/

private def expandOdd (a : ℕ) : Multiset ℕ :=
  if _h : 0 < a ∧ Even a then
    let r := expandOdd (a / 2)
    r + r
  else {a}
termination_by a
decreasing_by omega

private theorem expand_double {a : ℕ} (ha : 0 < a) :
    expandOdd (a + a) = expandOdd a + expandOdd a := by
  rw [expandOdd, dif_pos ⟨by omega, ⟨a, rfl⟩⟩, show (a + a) / 2 = a by omega]

private theorem merge_pairs (s : Multiset ℕ) (hs : Positive s) :
    ∃ d : Multiset ℕ, Positive d ∧ d.Nodup ∧ d.sum = s.sum ∧
      d.bind expandOdd = s.bind expandOdd := by
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases hn : s.Nodup
    · exact ⟨s, hs, hn, rfl, rfl⟩
    rw [nodup_iff_count_le_one] at hn
    push Not at hn
    obtain ⟨a, ha⟩ := hn
    obtain ⟨u, rfl⟩ := exists_cons_of_mem (count_pos.mp (show 0 < s.count a by omega))
    rw [count_cons_self] at ha
    obtain ⟨t, rfl⟩ := exists_cons_of_mem (count_pos.mp (show 0 < u.count a by omega))
    have hpos := hs a (by simp)
    have hsmall : ((a + a) ::ₘ t).card < m := by
      simp only [card_cons] at hcard ⊢
      omega
    have hp : Positive ((a + a) ::ₘ t) := by
      intro x hx
      rcases mem_cons.mp hx with rfl | hx
      · omega
      · exact hs x (by simp [hx])
    obtain ⟨d, hd, hn, hsum, he⟩ := ih _ hsmall _ hp rfl
    refine ⟨d, hd, hn, ?_, ?_⟩
    · rw [hsum, sum_cons, sum_cons, sum_cons, add_assoc]
    · rw [he, cons_bind, cons_bind, cons_bind, expand_double hpos, add_assoc]

private def oddPart (p : Nat.Partition n) : Multiset ℕ :=
  p.parts.filter (fun a => ¬ Even a)

private def halves (p : Nat.Partition n) : Multiset ℕ :=
  (p.parts.filter Even).map (· / 2)

private theorem halves_pos (p : Nat.Partition n) : Positive (halves p) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
  obtain ⟨ha, b, hb⟩ := mem_filter.mp ha
  have := p.parts_pos ha
  omega

private theorem reconstruct (p : Nat.Partition n) :
    (halves p).map (fun a => a + a) + oddPart p = p.parts := by
  unfold halves oddPart
  rw [map_map]
  have h : (p.parts.filter Even).map ((fun a : ℕ => a + a) ∘ (· / 2)) =
      p.parts.filter Even := by
    refine (map_congr rfl ?_).trans (map_id _)
    intro x hx
    obtain ⟨b, hb⟩ := (mem_filter.mp hx).2
    simp only [Function.comp_apply, id_eq]
    omega
  rw [h, filter_add_not]

private theorem weight (p : Nat.Partition n) :
    (halves p).sum + (halves p).sum + (oddPart p).sum = n := by
  have h := congrArg Multiset.sum (reconstruct p)
  rw [sum_add, sum_map_add, p.parts_sum] at h
  simpa only [map_id'] using h

private theorem odd_compression (p : Nat.Partition n) :
    ∃ d : Multiset ℕ, Positive d ∧ d.Nodup ∧ d.sum = (oddPart p).sum ∧
      d.bind expandOdd = oddPart p := by
  obtain ⟨d, hd, hn, hsum, he⟩ := merge_pairs (oddPart p)
    (fun _ ha => p.parts_pos (mem_filter.mp ha).1)
  refine ⟨d, hd, hn, hsum, he.trans ?_⟩
  have heq : (oddPart p).bind expandOdd =
      (oddPart p).bind (fun a => ({a} : Multiset ℕ)) := by
    apply Multiset.bind_congr
    intro a ha
    have h : ¬ Even a := (mem_filter.mp ha).2
    rw [expandOdd, dif_neg (fun e => h e.2)]
  rw [heq]
  exact (bind_singleton _ id).trans (map_id _)

/- 把偶数部件减半后得到的分拆记为 u。取 b = u 或其转置。
   输出两份 b 加上奇数部件经合并得到的互异部件。每个值的重数除以 2
   即可恢复 b，剩余的单个部件可还原成全部奇数部件。 -/

private theorem pair_perm (b : Nat.Partition n → Multiset ℕ)
    (hp : ∀ p, Positive (b p))
    (hw : ∀ p, (b p).sum = (halves p).sum)
    (hr : ∀ p q, b p = b q → halves p = halves q) :
    ∃ f : Equiv.Perm (Nat.Partition n), ∀ p i, (f p).parts.count i / 2 = (b p).count i := by
  choose d hd hn hsum hexp using (odd_compression (n := n))
  let f : Nat.Partition n → Nat.Partition n := fun p =>
    ⟨b p + b p + d p, by
      intro a ha
      rw [mem_add, mem_add] at ha
      rcases ha with (ha | ha) | ha
      · exact hp p a ha
      · exact hp p a ha
      · exact hd p a ha, by
      rw [sum_add, sum_add, hw, hsum]
      exact weight p⟩
  have hc (p : Nat.Partition n) (i : ℕ) : (f p).parts.count i / 2 = (b p).count i := by
    change (b p + b p + d p).count i / 2 = _
    rw [count_add, count_add]
    have := nodup_iff_count_le_one.mp (hn p) i
    omega
  have inj : Function.Injective f := by
    intro p q he
    have hb : b p = b q := by
      apply Multiset.ext.mpr
      intro i
      rw [← hc, ← hc, he]
    have hd' : d p = d q := by
      have h : b p + b p + d p = b q + b q + d q := congrArg Nat.Partition.parts he
      rw [hb] at h
      exact add_left_cancel h
    apply Nat.Partition.ext
    rw [← reconstruct p, ← reconstruct q, hr p q hb, ← hexp p, ← hexp q, hd']
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), hc⟩

private theorem halves_card (p : Nat.Partition n) : (halves p).card = evenParts p := by
  rw [halves, card_map, evenParts, countP_eq_card_filter]

private theorem sum_pairs (p : Nat.Partition n) (s : Multiset ℕ)
    (hc : ∀ i, p.parts.count i / 2 = s.count i) : halfMult p = s.card := by
  unfold halfMult pairCount
  simp_rw [hc]
  rw [← s.toFinset_sum_count_eq]
  symm
  apply Finset.sum_subset
  · intro i hi
    rw [mem_toFinset, ← count_pos] at hi ⊢
    have := hc i
    omega
  · intro i _ hi
    exact count_eq_zero.mpr (fun h => hi (mem_toFinset.mpr h))

private theorem max_pairs (p : Nat.Partition n) (s : Multiset ℕ)
    (hc : ∀ i, p.parts.count i / 2 = s.count i) :
    largestRepeated p = s.toFinset.sup id := by
  have h : (p.parts.toFinset.filter fun i => 2 ≤ p.parts.count i) = s.toFinset := by
    ext i
    simp only [Finset.mem_filter, mem_toFinset, ← count_pos]
    have := hc i
    omega
  rw [largestRepeated, h]

/- 从右向左加入列。新列的底格之臂长，恰为已加入的同高度列数。
   它是奇数时，新列正好使这一高度的配对数增加一。 -/

private theorem pairCount_cons (a : ℕ) (s : Multiset ℕ) :
    pairCount (a ::ₘ s) = pairCount s + if Odd (s.count a) then 1 else 0 := by
  have step (i : ℕ) : (a ::ₘ s).count i / 2 = s.count i / 2 +
      if i = a then (if Odd (s.count a) then 1 else 0) else 0 := by
    rw [count_cons]
    by_cases h : i = a
    · subst i
      simp only [if_true, Nat.odd_iff]
      split <;> omega
    · simp [h]
  have hs : (∑ i ∈ s.toFinset, s.count i / 2) =
      ∑ i ∈ insert a s.toFinset, s.count i / 2 := by
    refine Finset.sum_subset (Finset.subset_insert _ _) ?_
    intro i _ hi
    rw [count_eq_zero.mpr (fun h => hi (mem_toFinset.mpr h))]
    rfl
  unfold pairCount
  simp_rw [toFinset_cons, step, Finset.sum_add_distrib]
  rw [← hs]
  simp

private def arm (s : Multiset ℕ) (t : Finset ℕ) (j : ℕ) : ℕ :=
  (t.filter fun k => j < k ∧ height s j ≤ height s k).card

private theorem odd_arms (s : Multiset ℕ) (t : Finset ℕ) :
    (t.filter fun j => height s j ≠ 0 ∧ Odd (arm s t j)).card =
    pairCount ((t.val.map (height s)).filter (· ≠ 0)) := by
  induction t using Finset.induction_on_min with
  | empty => simp [pairCount]
  | insert a t hmin ih =>
    have ha : a ∉ t := fun h => lt_irrefl _ (hmin _ h)
    have old : (t.filter fun j => height s j ≠ 0 ∧ Odd (arm s (insert a t) j)) =
        t.filter fun j => height s j ≠ 0 ∧ Odd (arm s t j) := by
      apply Finset.filter_congr
      intro j hj
      have hj' := (hmin j hj).not_gt
      simp only [arm, Finset.filter_insert, hj', false_and, if_false]
    have newArm : arm s (insert a t) a = (t.val.map (height s)).count (height s a) := by
      have he : (t.filter fun k => a < k ∧ height s a ≤ height s k) =
          t.filter fun k => height s a = height s k := by
        apply Finset.filter_congr
        intro k hk
        have hak := hmin k hk
        have := height_anti s hak.le
        omega
      unfold arm
      rw [Finset.filter_insert, if_neg (by simp), he, count_map]
      rfl
    rw [Finset.filter_insert, old, Finset.insert_val_of_notMem ha, map_cons, newArm]
    by_cases h0 : height s a ≠ 0
    · rw [filter_cons_of_pos (p := (· ≠ 0)) _ h0, pairCount_cons,
        count_filter_of_pos (p := (· ≠ 0)) h0, ← ih]
      have hnot : a ∉ (t.filter fun j => height s j ≠ 0 ∧ Odd (arm s t j)) :=
        fun h => ha (Finset.mem_filter.mp h).1
      by_cases ho : Odd ((t.val.map (height s)).count (height s a))
      · rw [if_pos ⟨h0, ho⟩, if_pos ho, Finset.card_insert_of_notMem hnot]
      · rw [if_neg (fun h => ho h.2), if_neg ho, Nat.add_zero]
    · rw [filter_cons_of_neg (p := (· ≠ 0)) _ h0, if_neg (fun h => h0 h.1), ih]

private theorem odd_arm_eq (p : Nat.Partition n) :
    oddArmZeroLeg p = pairCount (columns p.parts) := by
  unfold columns
  rw [p.parts_sum]
  exact odd_arms p.parts (Finset.range n)

private theorem all_stats (n : ℕ) :
    MatchesEvenParts (n := n) largestRepeated ∧
    MatchesEvenParts (n := n) halfMult ∧
    MatchesEvenParts (n := n) oddArmZeroLeg ∧
    MatchesEvenParts (n := n) evenColumns := by
  obtain ⟨f, hf⟩ := pair_perm (n := n) halves halves_pos (fun _ => rfl) (fun _ _ h => h)
  obtain ⟨g, hg⟩ := pair_perm (n := n) (fun p => columns (halves p))
    (fun _ => columns_pos _) (fun _ => sum_columns _) (by
      intro p q he
      change columns (halves p) = columns (halves q) at he
      have h := congrArg columns he
      rwa [columns_twice (halves_pos p), columns_twice (halves_pos q)] at h)
  have hhalf (p : Nat.Partition n) : evenParts p = halfMult (f p) := by
    rw [sum_pairs _ _ (hf p), halves_card]
  refine ⟨match_of_perm _ g ?_, match_of_perm _ f hhalf,
    match_of_perm _ (f.trans (transpose n)) ?_, match_of_perm _ (transpose n) ?_⟩
  · intro p
    rw [max_pairs _ _ (hg p), sup_columns (halves_pos p), halves_card]
  · intro p
    rw [odd_arm_eq]
    change evenParts p = pairCount (columns (columns (f p).parts))
    rw [columns_twice (fun _ h => (f p).parts_pos h)]
    exact hhalf p
  · intro p
    change evenParts p = (columns (columns p.parts)).countP Even
    rw [columns_twice (fun _ h => p.parts_pos h)]
    rfl

end PartitionBijections

open PartitionBijections

theorem OMA.solution : type_of% @OMA.S_mo_134577_c2.main := by
  exact ⟨all_stats, different⟩
