import OMAReductions.R_oeis_a275972_R1_H3_R1

/-!
# The odd predecessor for six or more strict parts

Source: https://oeis.org/A275972
The dominant-largest cancellation and the two-subset deficit criterion
are due to @sunidhiashtekar (Left to Solve board, note 1669574).
The lemmas extension and rooted_card are from @a458312's R2 reduction.
Source: https://github.com/lefttosolve2/open-math-agents/blob/37cf5ad9188bc02b91c8c31ffb3a2188c1ba3963/reductions/oeis-a275972.R2.lean
Apache License 2.0, copyright 2026 Guillaume Baud and the Left to Solve contributors.

For total 2m or 2m−1 delete the largest part. A core c of sum m+d
with d nonnegative contributes differently only when exactly one of
2d and 2d+1 is a sum of two subset sums of c, allowing overlap.
boundary_identity cancels all other cores. In particular, the smaller
the deficit, the fewer core elements can enter the two tests.

H1 asks for a uniform classification near the minimum for at least
seven parts. A possible exceptional even set is paid for by one explicit
odd core with d = 0. H2 concerns exactly six parts. H3 compares the
remaining boundary counts above the uniform range. No comparison at
each separate d is assumed.
-/

namespace OMA.R_oeis_a275972_R1_H3_R1_H2_R1
open Finset

lemma extension (G : Finset ℕ → Prop) (hg : ∀ s, G s ↔ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)
    (c : Finset ℕ) {y : ℕ} (hy : y ∉ c) :
    G (insert y c) ↔ G c ∧
      ∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ y + c.sum id := by
  have hp := powerset_mono.mpr (subset_insert y c)
  have hc (A) (ha : A ∈ c.powerset) :
      c \ A ∈ c.powerset ∧ (c \ A).sum id + A.sum id = c.sum id :=
    ⟨mem_powerset.mpr sdiff_subset, sum_sdiff (mem_powerset.mp ha)⟩
  have hx (A) (ha : A ∈ c.powerset) :
      (insert y A).sum id = y + A.sum id :=
    sum_insert (show y ∉ A from fun h => hy (mem_powerset.mp ha h))
  constructor
  · intro h
    have hu := (hg _).mp h
    refine ⟨(hg c).mpr (fun A hA B hB => hu A (hp hA) B (hp hB)),?_⟩
    intro A hA B hB he
    obtain ⟨ha,hs⟩ := hc A hA
    have hi : insert y (c \ A) ∈ (insert y c).powerset :=
      mem_powerset.mpr (insert_subset_insert y (mem_powerset.mp ha))
    have ht := hu _ hi _ (hp hB) (by rw [hx _ ha]; omega)
    exact hy (mem_powerset.mp hB (ht ▸ mem_insert_self _ _))
  rintro ⟨h,hf⟩
  have hu := (hg _).mp h
  have hm (A) (ha : A ∈ c.powerset) (B) (hb : B ∈ c.powerset) :
      (insert y A).sum id ≠ B.sum id := by
    obtain ⟨hh,hs⟩ := hc A ha
    intro he
    rw [hx A ha] at he
    exact hf _ hh _ hb (by omega)
  apply (hg _).mpr
  intro A hA B hB he
  rw [powerset_insert, mem_union,mem_image] at hA hB
  rcases hA with ha|⟨A,ha,rfl⟩ <;> rcases hB with hb|⟨B,hb,rfl⟩
  · exact hu _ ha _ hb he
  · exact (hm _ hb _ ha he.symm).elim
  · exact (hm _ ha _ hb he).elim
  rw [hx _ ha,hx _ hb] at he
  rw [hu _ ha _ hb (by omega)]

lemma rooted_card (G : Finset ℕ → Prop) [DecidablePred G] (hg : ∀ s, G s ↔ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)
    (k n w : ℕ) (hw : w ≤ n+1) :
    (((Icc 1 w).powerset.filter fun s => s.sum id = w ∧ G s).filter
      fun s => s.card = k+1).card = ((Icc 1 (n+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < w ∧ (∀ z ∈ c, z + c.sum id < w) ∧
      (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ w)).card := by
  symm
  let f (c : Finset ℕ) := insert (w - c.sum id) c
  apply card_bij (fun c _ => f c)
  · intro c hc
    obtain ⟨hc,hk,hg0,hs,hm,hf⟩ := mem_filter.mp hc
    have hy : w - c.sum id ∉ c := by intro h; have := hm _ h; omega
    simp only [mem_filter,mem_powerset,f]
    refine ⟨⟨insert_subset (mem_Icc.mpr (by omega)) ?_,?_,?_⟩,?_⟩
    · intro z hz
      have := hm z hz
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_powerset.mp hc hz)).1, by omega⟩
    · rw [sum_insert hy,id_eq]; exact Nat.sub_add_cancel hs.le
    · rw [extension G hg c hy,Nat.sub_add_cancel hs.le]
      exact ⟨hg0,hf⟩
    rw [card_insert_of_notMem hy,hk]
  · intro c hc d hd he
    obtain ⟨_,_,_,hc',hcm,_⟩ := mem_filter.mp hc
    obtain ⟨_,_,_,hd',hdm,_⟩ := mem_filter.mp hd
    change f c = f d at he
    have hy : w - c.sum id = w - d.sum id := by
      by_contra hn
      have h₁ : w - c.sum id ∈ d := (mem_insert.mp
        (show w - c.sum id ∈ f d by rw [← he]; exact mem_insert_self _ _)).resolve_left hn
      have h₂ : w - d.sum id ∈ c := (mem_insert.mp
        (show w - d.sum id ∈ f c by rw [he]; exact mem_insert_self _ _)).resolve_left (Ne.symm hn)
      have := hcm _ h₂
      have := hdm _ h₁
      omega
    have h₁ : w - c.sum id ∉ c := by intro h;have := hcm _ h;omega
    have h₂ : w - d.sum id ∉ d := by intro h;have := hdm _ h;omega
    have ht := congrArg (fun s : Finset ℕ => s.erase (w - c.sum id)) he
    change (insert _ c).erase _ = (insert _ d).erase _ at ht
    rw [erase_insert h₁,hy,erase_insert h₂] at ht
    exact ht
  intro s hs
  obtain ⟨⟨hi,he,hg0⟩,hk⟩ := mem_filter.mp hs |>.imp_left mem_filter.mp
  have h0 := card_pos.mp (by omega : 0 < s.card)
  let y := s.max' h0
  let c := s.erase y
  have hy : y ∈ s := max'_mem s _
  have hx : y ∉ c := notMem_erase _ _
  have hys : insert y c = s := insert_erase hy
  have hu : y + c.sum id = w := by simpa [sum_insert hx] using (hys.symm ▸ he : (insert y c).sum id = w)
  have hp := (mem_Icc.mp (mem_powerset.mp hi hy)).1
  have hg1 : G (insert y c) := by rwa [hys]
  obtain ⟨hh,hf⟩ := (extension G hg c hx).mp hg1
  rw [hu] at hf
  have hcs : c ⊆ s := erase_subset _ _
  refine ⟨c,mem_filter.mpr ⟨mem_powerset.mpr ?_,?_,hh,by omega,?_,hf⟩,?_⟩
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_powerset.mp hi (hcs hz))
    exact mem_Icc.mpr ⟨h₁,le_trans h₂ hw⟩
  · rw [show c = s.erase y from rfl,card_erase_of_mem hy,hk,Nat.add_sub_cancel]
  · intro z hz
    have h₁ : z ≤ y := le_max' s _ (hcs hz)
    have h₂ : z ≠ y := (mem_erase.mp hz).1
    omega
  unfold f
  rw [show w - c.sum id = y by omega,hys]

lemma reflect (c : Finset ℕ) (u v : ℕ) (h : u+v = 2*c.sum id) :
    (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ u) ↔
    (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ v) := by
  have aux (x y : ℕ) (he : x+y = 2*c.sum id)
      (hx : ∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ x)
      (A) (ha : A ∈ c.powerset) (B) (hb : B ∈ c.powerset) : A.sum id + B.sum id ≠ y := by
    have ha' : (c \ A).sum id + A.sum id = c.sum id := sum_sdiff (mem_powerset.mp ha)
    have hb' : (c \ B).sum id + B.sum id = c.sum id := sum_sdiff (mem_powerset.mp hb)
    have h' := hx (c \ A) (mem_powerset.mpr sdiff_subset) (c \ B) (mem_powerset.mpr sdiff_subset)
    omega
  exact ⟨aux u v h, aux v u (by omega)⟩

/-- Delete the largest part. Both totals can use a single pool, since a
    would-be repeated largest part is already a collision. -/
lemma shared_pool (G : Finset ℕ → Prop) [DecidablePred G]
    (hg : ∀ s, G s ↔ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)
    (k m w : ℕ) (hw : w ≤ 2*m) (hw' : 2*m ≤ w+1) :
    let B := (Icc 1 (2*m+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < 2*m ∧ (∀ z ∈ c, z + c.sum id < 2*m)
    (((Icc 1 w).powerset.filter fun s => s.sum id = w ∧ G s).filter
      fun s => s.card = k+1).card =
    (B.filter fun c => ∀ A ∈ c.powerset, ∀ D ∈ c.powerset, A.sum id + D.sum id ≠ w).card := by
  intro B
  rw [rooted_card G hg k (2*m) w (by omega)]
  apply congrArg Finset.card
  ext c
  simp only [B, mem_filter]
  constructor
  · rintro ⟨hc,hk,hg',hs,hm,hf⟩
    exact ⟨⟨hc,hk,hg',by omega,fun z hz => (hm z hz).trans_le hw⟩,hf⟩
  · rintro ⟨⟨hc,hk,hg',hs,hm⟩,hf⟩
    have hfull : c ∈ c.powerset := mem_powerset.mpr (Subset.refl _)
    have ht := hf ∅ (mem_powerset.mpr (empty_subset _)) c hfull
    rw [sum_empty,zero_add] at ht
    refine ⟨hc,hk,hg',by omega,?_,hf⟩
    intro z hz
    have h := hf {z} (mem_powerset.mpr (singleton_subset_iff.mpr hz)) c hfull
    rw [sum_singleton,id_eq] at h
    have := hm z hz
    omega

/-- Cancel the cores which work for both totals. Reflect the two remaining
    tests about the sum of the core, bringing them down to consecutive deficits. -/
theorem boundary_identity (G : Finset ℕ → Prop) [DecidablePred G]
    (hg : ∀ s, G s ↔ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)
    (k m : ℕ) (hm : 0 < m) :
    let D := fun w => (((Icc 1 w).powerset.filter fun s => s.sum id = w ∧ G s).filter
      fun s => s.card = k+1).card
    let C := (Icc 1 (2*m+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < 2*m ∧ (∀ z ∈ c, z + c.sum id < 2*m) ∧ m ≤ c.sum id
    let miss := fun (c : Finset ℕ) i => ∀ A ∈ c.powerset, ∀ B ∈ c.powerset,
      A.sum id + B.sum id ≠ 2*(c.sum id-m)+i
    D (2*m) + (C.filter fun c => miss c 1 ∧ ¬miss c 0).card =
    D (2*m-1) + (C.filter fun c => miss c 0 ∧ ¬miss c 1).card := by
  intro D C miss
  let B := (Icc 1 (2*m+1)).powerset.filter fun c => c.card = k ∧ G c ∧
    c.sum id < 2*m ∧ (∀ z ∈ c, z + c.sum id < 2*m)
  let ok := fun w (c : Finset ℕ) => ∀ A ∈ c.powerset, ∀ U ∈ c.powerset, A.sum id + U.sum id ≠ w
  let both := B.filter fun c => ok (2*m) c ∧ ok (2*m-1) c
  have split_count (i : ℕ) (hi : i ≤ 1) :
      D (2*m-i) = both.card + (C.filter fun c => miss c i ∧ ¬miss c (1-i)).card := by
    rw [show D (2*m-i) = (B.filter (ok (2*m-i))).card from
      shared_pool G hg k m _ (by omega) (by omega)]
    let S := B.filter (ok (2*m-i))
    have common : S.filter (ok (2*m-(1-i))) = both := by
      ext c
      simp only [S,both,mem_filter]
      rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl <;> simp [and_assoc,and_comm,and_left_comm]
    have only_one : (S.filter fun c => ¬ok (2*m-(1-i)) c) =
        (C.filter fun c => miss c i ∧ ¬miss c (1-i)) := by
      ext c
      simp only [S,B,C,mem_filter]
      by_cases h : m ≤ c.sum id
      · have swap (j : ℕ) (hj : j ≤ 1) : ok (2*m-j) c ↔ miss c j :=
          reflect c _ _ (by omega)
        rw [swap i hi,swap (1-i) (by omega)]
        simp only [h,and_true,and_assoc]
      · have he : ok (2*m-(1-i)) c := by
          intro A ha U hu
          have h₁ : A.sum id ≤ c.sum id := sum_le_sum_of_subset (mem_powerset.mp ha)
          have h₂ : U.sum id ≤ c.sum id := sum_le_sum_of_subset (mem_powerset.mp hu)
          omega
        simp only [he,h,not_true_eq_false,and_false,false_and]
    have ht := card_filter_add_card_filter_not (s:=S) (ok (2*m-(1-i)))
    rw [common,only_one] at ht
    exact ht.symm
  have he := split_count 0 (by decide)
  simp only [Nat.sub_zero] at he
  have ho := split_count 1 (by decide)
  rw [he,ho,Nat.sub_self, add_assoc, add_assoc, add_comm (_ : ℕ) (C.filter fun c => miss c 1 ∧ ¬miss c 0).card]

/-- At most one even set with no dominant part near the minimum.
    A possible exception occurs at excess nine. -/
def H1 : Prop :=
  ∀ k m : ℕ, 6 ≤ k → m ≤ 2^k+5 →
    let E := fun (s : Finset ℕ) => s.card = k+1 ∧ s.sum id = 2*m ∧
      (∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B) ∧
      (∀ z ∈ s, z ≤ m)
    ∀ s t : Finset ℕ, E s → E t → m = 2^k+4 ∧ s = t

/-- Five-part cores, governing exactly six parts. -/
def H2 : Prop :=
  let G := fun (s : Finset ℕ) => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset,
      A.sum id = B.sum id → A = B
  ∀ m : ℕ, 0 < m →
    let k := 5
    let C := (Icc 1 (2*m+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < 2*m ∧ (∀ z ∈ c, z + c.sum id < 2*m) ∧ m ≤ c.sum id
    let miss := fun (c : Finset ℕ) i => ∀ A ∈ c.powerset, ∀ B ∈ c.powerset,
      A.sum id + B.sum id ≠ 2*(c.sum id-m)+i
    (C.filter fun c => miss c 0 ∧ ¬miss c 1).card ≤
    (C.filter fun c => miss c 1 ∧ ¬miss c 0).card

/-- Larger cores beyond the near-minimum range. -/
def H3 : Prop :=
  let G := fun (s : Finset ℕ) => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset,
      A.sum id = B.sum id → A = B
  ∀ k m : ℕ, 6 ≤ k → 2^k+6 ≤ m →
    let C := (Icc 1 (2*m+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < 2*m ∧ (∀ z ∈ c, z + c.sum id < 2*m) ∧ m ≤ c.sum id
    let miss := fun (c : Finset ℕ) i => ∀ A ∈ c.powerset, ∀ B ∈ c.powerset,
      A.sum id + B.sum id ≠ 2*(c.sum id-m)+i
    (C.filter fun c => miss c 0 ∧ ¬miss c 1).card ≤
    (C.filter fun c => miss c 1 ∧ ¬miss c 0).card


-- If 1 is absent, no subset misses the whole sum by exactly 1.
lemma insert_near_total {c : Finset ℕ} {x : ℕ} (hx : x ∉ c)
    (hc : ∀ z ∈ c, 1 < z)
    (hs : ∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id = B.sum id → A = B)
    (h : c.sum id = x + 1 ∨ c.sum id < x) :
    ∀ A ∈ (insert x c).powerset, ∀ B ∈ (insert x c).powerset, A.sum id = B.sum id → A = B := by
  have gap (A : Finset ℕ) (ha : A ⊆ c) : A.sum id ≠ 1 := by
    rcases eq_empty_or_nonempty A with rfl | ⟨a,ha'⟩
    · simp
    have h₁ : a ≤ A.sum id := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha'
    exact (lt_of_lt_of_le (hc a (ha ha')) h₁).ne'
  have plus (A) (ha : A ∈ c.powerset) : (insert x A).sum id = x + A.sum id :=
    sum_insert (show x ∉ A from fun h => hx (mem_powerset.mp ha h))
  have sep (A) (ha : A ∈ c.powerset) (B) (hb : B ∈ c.powerset) :
      (insert x A).sum id ≠ B.sum id := by
    rw [plus A ha]
    have h₁ := gap A (mem_powerset.mp ha)
    have h₂ := gap (c \ B) sdiff_subset
    have h₃ : (c \ B).sum id + B.sum id = c.sum id := sum_sdiff (mem_powerset.mp hb)
    omega
  intro A hA B hB he
  rw [powerset_insert, mem_union, mem_image] at hA hB
  rcases hA with ha|⟨A,ha,rfl⟩ <;> rcases hB with hb|⟨B,hb,rfl⟩
  · exact hs _ ha _ hb he
  · exact (sep _ hb _ ha he.symm).elim
  · exact (sep _ ha _ hb he).elim
  rw [plus _ ha, plus _ hb] at he
  rw [hs _ ha _ hb (Nat.add_left_cancel he)]

-- Starting from {2,3}, append the powers of two from 4 through 2^(k-1).
lemma odd_base (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : Finset ℕ, c.card = k ∧ c.sum id = 2^k + 1 ∧
      (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id = B.sum id → A = B) ∧
      (∀ z ∈ c, 1 < z ∧ z < 2^k) := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨{2,3}, by decide +kernel⟩
  | succ k hk ih =>
    obtain ⟨c, hc, ht, hs, hr⟩ := ih
    have hx : 2^k ∉ c := fun h => (hr _ h).2.false
    have hp : 2^2 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk
    refine ⟨insert (2^k) c, ?_, ?_, insert_near_total hx (fun z hz => (hr z hz).1) hs (.inl ht), ?_⟩
    · rw [card_insert_of_notMem hx, hc]
    · rw [sum_insert hx, id_eq, ht, pow_succ]
      omega
    · intro z hz
      rw [pow_succ]
      rcases mem_insert.mp hz with rfl | h
      · omega
      · have := hr z h
        omega

theorem odd_witness (k : ℕ) (hk : 6 ≤ k) :
    ∃ c : Finset ℕ, c.card = k ∧ c.sum id = 2^k + 4 ∧
      (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id = B.sum id → A = B) ∧
      (∀ z ∈ c, 1 < z ∧ z < 2^k+3) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨c, hc, ht, hs, hr⟩ := odd_base k (by omega)
  have hx : 2^k+3 ∉ c := by intro h; have := (hr _ h).2; omega
  have hp : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  refine ⟨insert (2^k+3) c, ?_, ?_, insert_near_total hx (fun z hz => (hr z hz).1) hs (.inr (by omega)), ?_⟩
  · rw [card_insert_of_notMem hx, hc]
  · rw [sum_insert hx, id_eq, ht, pow_succ]
    omega
  · intro z hz
    rw [pow_succ]
    rcases mem_insert.mp hz with rfl | h
    · omega
    · have := hr z h
      omega

lemma small_boundary (h1 : H1) (k m : ℕ) (hk : 6 ≤ k) (hm : m ≤ 2^k+5) :
    let G := fun (s : Finset ℕ) => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset,
      A.sum id = B.sum id → A = B
    let C := (Icc 1 (2*m+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < 2*m ∧ (∀ z ∈ c, z + c.sum id < 2*m) ∧ m ≤ c.sum id
    let miss := fun (c : Finset ℕ) i => ∀ A ∈ c.powerset, ∀ B ∈ c.powerset,
      A.sum id + B.sum id ≠ 2*(c.sum id-m)+i
    (C.filter fun c => miss c 0 ∧ ¬miss c 1).card ≤
    (C.filter fun c => miss c 1 ∧ ¬miss c 0).card := by
  intro G C miss
  let L := C.filter fun c => miss c 0 ∧ ¬miss c 1
  let R := C.filter fun c => miss c 1 ∧ ¬miss c 0
  let y := fun c : Finset ℕ => 2*m - c.sum id
  let f := fun c : Finset ℕ => insert (y c) c
  have aux (c : Finset ℕ) (hc : c ∈ L) :
      ((f c).card = k+1 ∧ (f c).sum id = 2*m ∧ G (f c) ∧ (∀ z ∈ f c, z ≤ m)) ∧
      y c ∉ c ∧ ∀ z ∈ c, z < y c := by
    obtain ⟨hC,he,_⟩ := mem_filter.mp hc
    obtain ⟨_,hc',hg,hs,hz,hl⟩ := mem_filter.mp hC
    have hh (z) (ha : z ∈ c) : z < y c := by have := hz z ha; unfold y; omega
    have hy : y c ∉ c := fun h => (hh _ h).false
    have hsum : y c + c.sum id = 2*m := Nat.sub_add_cancel hs.le
    refine ⟨⟨?_,?_,?_,?_⟩,hy,hh⟩
    · rw [show f c = insert (y c) c from rfl, card_insert_of_notMem hy,hc']
    · unfold f; rw [sum_insert hy]; exact hsum
    · unfold f
      rw [extension G (fun _ => Iff.rfl) c hy, hsum]
      exact ⟨hg, (reflect c (2*m) (2*(c.sum id-m)+0) (by omega)).mpr he⟩
    · intro z hz'
      rcases mem_insert.mp hz' with rfl | ha
      · omega
      · have := hh _ ha; omega
  have uniq (c : Finset ℕ) (hc : c ∈ L) (d : Finset ℕ) (hd : d ∈ L) :
      m = 2^k+4 ∧ c = d := by
    obtain ⟨fc,cy,cm⟩ := aux c hc
    obtain ⟨fd,dy,dm⟩ := aux d hd
    obtain ⟨he,eq⟩ := h1 k m hk hm (f c) (f d) fc fd
    have ey : y c = y d := by
      by_contra ne
      have h : y c ∈ f d := eq ▸ mem_insert_self _ _
      have h' : y d ∈ f c := eq.symm ▸ mem_insert_self _ _
      exact (cm _ ((mem_insert.mp h').resolve_left (Ne.symm ne))).not_ge
        (dm _ ((mem_insert.mp h).resolve_left ne)).le
    have e := congrArg (fun s => s.erase (y c)) eq
    change (insert (y c) c).erase (y c) = (insert (y d) d).erase (y c) at e
    rw [erase_insert cy,ey,erase_insert dy] at e
    exact ⟨he,e⟩
  change L.card ≤ R.card
  rcases eq_empty_or_nonempty L with he | ⟨b,hb⟩
  · simp [he]
  have hq : m = 2^k+4 := (uniq b hb b hb).1
  have hu : L.card ≤ 1 := card_le_one.mpr (fun c hc d hd => (uniq c hc d hd).2)
  apply hu.trans
  apply card_pos.mpr
  obtain ⟨c,hc,hs,hg,hz⟩ := odd_witness k hk
  have hC : c ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hc,hg,?_,?_,?_⟩
    · intro z ha
      have := hz z ha
      exact mem_Icc.mpr (by omega)
    · rw [hs,hq,two_mul]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    · intro z ha
      have := hz z ha
      omega
    · rw [hs,hq]
  refine ⟨c,mem_filter.mpr ⟨hC,?_,?_⟩⟩
  · have gap (A) (ha : A ∈ c.powerset) : A.sum id = 0 ∨ 1 < A.sum id := by
      rcases eq_empty_or_nonempty A with rfl | ⟨a,ha'⟩
      · simp
      exact Or.inr ((hz a (mem_powerset.mp ha ha')).1.trans_le
        (single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha'))
    intro A ha B hb'
    have := gap A ha
    have := gap B hb'
    omega
  · intro h
    exact h ∅ (mem_powerset.mpr (empty_subset _)) ∅ (mem_powerset.mpr (empty_subset _))
      (by rw [sum_empty]; omega)

lemma compare_size (k m : ℕ) (hm : 0 < m) :
    let G := fun (s : Finset ℕ) => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset,
      A.sum id = B.sum id → A = B
    let C := (Icc 1 (2*m+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < 2*m ∧ (∀ z ∈ c, z + c.sum id < 2*m) ∧ m ≤ c.sum id
    let miss := fun (c : Finset ℕ) i => ∀ A ∈ c.powerset, ∀ B ∈ c.powerset,
      A.sum id + B.sum id ≠ 2*(c.sum id-m)+i
    let D := fun w => (((Icc 1 w).powerset.filter fun s => s.sum id = w ∧ G s).filter
      fun s => s.card = k+1).card
    D (2*m) ≤ D (2*m-1) ↔
      (C.filter fun c => miss c 0 ∧ ¬miss c 1).card ≤
      (C.filter fun c => miss c 1 ∧ ¬miss c 0).card := by
  intro G C miss D
  have e : D (2*m) + (C.filter fun c => miss c 1 ∧ ¬miss c 0).card =
      D (2*m-1) + (C.filter fun c => miss c 0 ∧ ¬miss c 1).card :=
    boundary_identity G (fun _ => Iff.rfl) k m hm
  omega

theorem near_minimum (h1 : H1) (k m : ℕ) (hk : 6 ≤ k) (hm : 0 < m) (hb : m ≤ 2^k+5) :
    let G := fun (s : Finset ℕ) => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset,
      A.sum id = B.sum id → A = B
    let D := fun w => (((Icc 1 w).powerset.filter fun s => s.sum id = w ∧ G s).filter
      fun s => s.card = k+1).card
    D (2*m) ≤ D (2*m-1) :=
  (compare_size k m hm).mpr (small_boundary h1 k m hk hb)

lemma sum_tail (G : Finset ℕ → Prop) [DecidablePred G] (w b : ℕ) (hw : w ≤ b) :
    let P := (Icc 1 w).powerset.filter fun s => s.sum id = w ∧ G s
    (P.filter fun s => 5 < s.card).card =
      ∑ j ∈ Icc 6 b, (P.filter fun s => s.card = j).card := by
  intro P
  have hb (s) (hs : s ∈ P.filter fun s => 5 < s.card) : s.card ∈ Icc 6 b := by
    obtain ⟨hp,hk⟩ := mem_filter.mp hs
    have ht := card_le_card (mem_powerset.mp (mem_filter.mp hp).1)
    rw [Nat.card_Icc] at ht
    exact mem_Icc.mpr ⟨hk,by omega⟩
  rw [card_eq_sum_card_fiberwise (f := Finset.card) hb]
  apply sum_congr rfl
  intro j hj
  have hj' := (mem_Icc.mp hj).1
  apply congrArg Finset.card
  ext s
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a275972_R1_H3_R1.H2 := by
  intro h1 h2 h3 n hn
  let G := fun (s : Finset ℕ) => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset,
    A.sum id = B.sum id → A = B
  let P := fun w => (Icc 1 w).powerset.filter fun s => s.sum id = w ∧ G s
  change ((P (n+1)).filter fun s => 5 < s.card).card ≤ ((P n).filter fun s => 5 < s.card).card
  rw [sum_tail G (n+1) (n+1) le_rfl, sum_tail G n (n+1) (by omega)]
  apply sum_le_sum
  intro j hj
  have hj' := (mem_Icc.mp hj).1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let m := (n+1)/2
  obtain ⟨a,ha⟩ := hn
  have he : n+1 = 2*m := by unfold m; omega
  have hm : 0 < m := by omega
  have ho : n = 2*m-1 := by omega
  rw [he, ho]
  apply (compare_size k m hm).mpr
  by_cases h : k = 5
  · subst k
    exact h2 m hm
  by_cases hb : m ≤ 2^k+5
  · exact small_boundary h1 k m (by omega) hb
  exact h3 k m (by omega) (by omega)

end OMA.R_oeis_a275972_R1_H3_R1_H2_R1
