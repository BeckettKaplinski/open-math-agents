import OMAReductions.R_oeis_a354727_c2_R2

-- Credit: @al5ar8
/-!
# A354727. Two estimates on skipped labels suffice for the upper tail

With x(i) = a(i+2), h(i) counts the missing positive labels through x(i)
after the sources x(0),...,x(i) have been seen. The initial 1 is counted as
a hole. Split the skipped labels according to whether the proposed jump
would have been negative or positive. H1 and H2 ask only that large excesses
over the corresponding counts of earlier jumps have density zero.

The proof counts inversions twice. Charging earlier rise and drop targets
to different triangles forces at least 3751/10000 rises asymptotically.
A persistently oversized tail would then have isolated members. Near the
first possible positions even one intervening term does not suffice,
because a large drop loses all the earlier small drops as available blockers.
These two spacing bounds contradict the size of the tail.

The prefix results used below come from the merged R2 by @al5ar8,
which credits @YutaViriato and @csjune. Both new estimates remain open.
-/

namespace OMA.R_oeis_a354727_c2_R2_H3_R1

open Finset OMA.S_oeis_a354727_c2 OMA.R_oeis_a354727_c2_R2

/-- Below the smaller endpoint, compare holes with earlier drops
strictly larger than the current downward displacement. -/
def H1 : Prop :=
  let v := fun i => a (i+2)
  let h := fun i => v i - ((range (i+1)).filter (fun j => v j ≤ v i)).card
  ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B,
    C * ((range n).filter (fun i =>
      C * ((range i).filter (fun j => v i - v (i+1) < v j - v (j+1))).card + n <
        C * (if v i < v (i+1) then h i else h (i+1)))).card ≤ n

/-- On a rise, compare the increase in holes with the number of earlier
positive jumps. Only macroscopic excesses matter. -/
def H2 : Prop :=
  let v := fun i => a (i+2)
  let h := fun i => v i - ((range (i+1)).filter (fun j => v j ≤ v i)).card
  ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B,
    C * ((range n).filter (fun i =>
      v i < v (i+1) ∧
      C * (h i + ((range i).filter (fun j => v j < v (j+1))).card) + n <
        C * h (i+1))).card ≤ n

/-- A discrete triangle bound by counting horizontal levels. -/
theorem triangle {ι : Type*} (s : Finset ι) (t f : ι → ℕ) (a b L : ℕ)
    (ha : 0 < a) (hinj : Set.InjOn t (s : Set ι))
    (cap : ∀ i ∈ s, f i ≤ t i ∧ a * t i + b * f i ≤ L) :
    2*a*(a+b)*(∑ i ∈ s, f i) ≤ (L+a+b)^2 := by
  classical
  by_cases h : s.Nonempty
  · obtain ⟨w,hw,hmax⟩ := exists_max_image s f h
    let m := f w
    have bm : (a+b)*m ≤ L := by
      have hh := cap w hw
      unfold m
      nlinarith only [hh.2,Nat.mul_le_mul_left a hh.1]
    let c := fun k => (s.filter (fun i => k < f i)).card
    have levels : ∑ k ∈ range m, c k = ∑ i ∈ s, f i := by
      unfold c
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_boole]
      have heq : (range m).filter (fun k => k < f i) = range (f i) := by
        ext k
        have := hmax i hi
        simp only [mem_filter,mem_range]
        unfold m
        omega
      rw [heq,card_range,Nat.cast_id]
    have row (k : ℕ) (hk : k ∈ range m) : a * c k + (a+b)*k ≤ L := by
      let A := s.filter (fun i => k < f i)
      let top := (L-b*k)/a
      have sub : A.image t ⊆ Ioc k top := by
        intro v hv
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
        obtain ⟨hi,hf⟩ := mem_filter.mp hi
        obtain ⟨h1,h2⟩ := cap i hi
        refine mem_Ioc.mpr ⟨hf.trans_le h1,(Nat.le_div_iff_mul_le ha).mpr ?_⟩
        rw [Nat.mul_comm]
        have := Nat.mul_le_mul_left b hf.le
        omega
      have hh := card_le_card sub
      rw [card_image_iff.mpr (hinj.mono (show (A : Set ι) ⊆ s from fun _ hx =>
        (mem_filter.mp hx).1)),Nat.card_Ioc] at hh
      change c k ≤ top-k at hh
      have hk' := (Nat.mul_le_mul_left (a+b) (mem_range.mp hk).le).trans bm
      rw [add_mul] at hk'
      have ht : k ≤ top := (Nat.le_div_iff_mul_le ha).mpr (by rw [Nat.mul_comm]; omega)
      have h1 : a * top ≤ L-b*k := Nat.mul_div_le _ _
      have h2 := Nat.mul_le_mul_left a (show c k+k ≤ top by omega)
      rw [mul_add] at h2
      rw [add_mul]
      omega
    have hh := sum_le_sum row
    rw [sum_add_distrib,← mul_sum,← mul_sum,levels,sum_const,card_range,
        smul_eq_mul] at hh
    have tri : (∑ k ∈ range m, k)*2 + m = m*m := by
      rw [sum_range_id_mul_two]
      cases m <;> simp [Nat.mul_succ, Nat.succ_mul]
    nlinarith only [Nat.mul_le_mul_left (2*(a+b)) hh,
      congrArg (fun x => (a+b)^2*x) tri,
      sq_nonneg ((L:ℤ) + a + b - ((a:ℤ)+b)*m)]
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem sparse_sum (s J : Finset ℕ) (f g : ℕ → ℕ) (M : ℕ)
    (good : ∀ i ∈ s, i ∉ J → f i ≤ g i)
    (bad : ∀ i ∈ s, i ∈ J → f i ≤ M) :
    (∑ i ∈ s, f i) ≤ (∑ i ∈ s, g i) + J.card*M := by
  calc
    _ ≤ ∑ i ∈ s, (g i + if i ∈ J then M else 0) := by
      apply sum_le_sum
      intro i hi
      by_cases h : i ∈ J
      · rw [if_pos h]
        exact (bad i hi h).trans (Nat.le_add_left ..)
      · rw [if_neg h,add_zero]
        exact good i hi h
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right M
        (card_le_card (show s.filter (fun i => i ∈ J) ⊆ J from
          fun _ h => (mem_filter.mp h).2))) _

theorem sum_card_lower (s : Finset ℕ) :
    s.card * s.card ≤ 2 * (∑ v ∈ s, v) + s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let a := s.max' h
      have ha : a ∈ s := max'_mem s h
      have hs := ih (s.erase a) (erase_ssubset ha)
      have sub : s ⊆ range (a+1) := fun _ ht => mem_range.mpr (Nat.lt_succ_of_le (le_max' s _ ht))
      have bound := card_le_card sub
      rw [card_range] at bound
      rw [← insert_erase ha,card_insert_of_notMem (notMem_erase _ _),
        sum_insert (notMem_erase _ _)]
      have := card_erase_add_one ha
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp h]

theorem pack2 (s : Finset ℕ) (a b : ℕ)
    (bounds : ∀ i ∈ s, a ≤ i ∧ i < b)
    (sep : ∀ i ∈ s, i+1 ∉ s) :
    2*s.card ≤ b+1-a := by
  let f := fun i : ℕ => i+1
  have hf : Function.Injective f := fun _ _ h => Nat.succ.inj h
  have dis : Disjoint s (s.image f) := by
    rw [disjoint_left]
    intro i hi h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact sep j hj hi
  have sub : s ∪ s.image f ⊆ Ico a (b+1) := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · have := bounds v h
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := bounds j hj
    unfold f
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ hf,Nat.card_Ico] at this
  omega

theorem pack3 (s : Finset ℕ) (a b : ℕ)
    (bounds : ∀ i ∈ s, a ≤ i ∧ i < b)
    (sep : ∀ i ∈ s, i+1 ∉ s)
    (sep' : ∀ i ∈ s, i+2 ∉ s) :
    3*s.card ≤ b+2-a := by
  let f := fun i : ℕ => i+1
  let g := fun i : ℕ => i+2
  have hf : Function.Injective f := fun _ _ h => Nat.succ.inj h
  have hg : Function.Injective g := fun _ _ h => Nat.succ.inj (Nat.succ.inj h)
  have dis : Disjoint s (s.image f) := by
    rw [disjoint_left]
    intro i hi h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact sep j hj hi
  have dis' : Disjoint (s ∪ s.image f) (s.image g) := by
    rw [disjoint_left]
    intro i hi h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    rcases mem_union.mp hi with h|h
    · exact sep' j hj h
    obtain ⟨k,hk,he⟩ := mem_image.mp h
    exact sep j hj ((show k = j+1 from Nat.succ.inj he) ▸ hk)
  have sub : (s ∪ s.image f) ∪ s.image g ⊆ Ico a (b+2) := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · rcases mem_union.mp h with h|h
      · have := bounds v h
        exact mem_Ico.mpr ⟨by omega,by omega⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have := bounds j hj
      unfold f
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := bounds j hj
    unfold g
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have := card_le_card sub
  rw [card_union_of_disjoint dis',card_union_of_disjoint dis,
    card_image_of_injective _ hf,card_image_of_injective _ hg,Nat.card_Ico] at this
  omega

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_oeis_a354727_c2_R2.H3 := by
  intro hNeg hPos
  let x (i : ℕ) := (terms i).headD 0
  let asc (i : ℕ) := x i < x (i+1)
  let U (n : ℕ) := ((range n).filter asc).card
  let D (n : ℕ) := ((range n).filter fun i => ¬asc i).card
  let drop (i : ℕ) := x i - x (i+1)
  let rise (i : ℕ) := x (i+1) - x i
  let largeD (n s : ℕ) := ((range n).filter fun i => s < drop i).card
  let below (n t : ℕ) := ((range n).filter fun j => x j ≤ t).card
  let invs (i : ℕ) := ((range i).filter fun j => x i < x j).card
  let holes (i : ℕ) := x i - below (i+1) (x i)

  have ud (n : ℕ) : U n + D n = n := by
    simpa only [U,D,card_range] using card_filter_add_card_filter_not (s := range n) asc

  have ustep {n : ℕ} (h : asc n) : U (n+1) = U n + 1 := by
    unfold U
    rw [range_add_one, filter_insert, if_pos h, card_insert_of_notMem]
    simp

  have dstep {n : ℕ} (h : ¬asc n) : D (n+1) = D n + 1 := by
    unfold D
    rw [range_add_one, filter_insert, if_pos h, card_insert_of_notMem]
    simp

  have uMono : Monotone U := fun _ _ h =>
    card_le_card (filter_subset_filter _ (range_mono h))

  have dMono : Monotone D := fun _ _ h =>
    card_le_card (filter_subset_filter _ (range_mono h))

  have largeD_le (n s : ℕ) : largeD n s ≤ D n := by
    apply card_le_card
    intro i hi
    obtain ⟨hr,hs⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hr,not_lt_of_ge (Nat.sub_pos_iff_lt.mp (Nat.zero_lt_of_lt hs)).le⟩

  have below_le (n t : ℕ) : below n t ≤ t := by
    let A := (range n).filter fun j => x j ≤ t
    have h : A.image x ⊆ Icc 1 t := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact mem_Icc.mpr ⟨(large j).le,(mem_filter.mp hj).2⟩
    have hh := card_le_card h
    rw [card_image_of_injective _ inj,Nat.card_Icc] at hh
    change A.card ≤ t
    omega

  have below_invs (i : ℕ) : below (i+1) (x i) + invs i = i+1 := by
    have h := card_filter_add_card_filter_not (s := range i) (fun j => x j ≤ x i)
    simp only [not_le,card_range] at h
    unfold below invs
    rw [range_add_one, filter_insert, if_pos le_rfl, card_insert_of_notMem]
    · omega
    simp

  have balance (i : ℕ) : holes i + (i+1) = x i + invs i := by
    have := below_le (i+1) (x i)
    have h := below_invs i
    unfold holes
    omega

  have holes_eq (i : ℕ) : holes i + below (i+1) (x i) = x i :=
    Nat.sub_add_cancel (below_le _ _)

  let Regular (e i : ℕ) : Prop :=
    (asc i → holes i ≤ D i + e ∧ holes (i+1) ≤ holes i + U i + e) ∧
    (¬asc i → holes (i+1) ≤ largeD i (drop i) + e)

  have reg_cap {e i : ℕ} (h : Regular e i) : holes (i+1) ≤ i + 2*e := by
    have := ud i
    by_cases ha : asc i
    · obtain ⟨h₁,h₂⟩ := h.1 ha
      omega
    have hh := h.2 ha
    have := largeD_le i (drop i)
    omega

  have reg_bound {e i : ℕ} (h : Regular e i) : x (i+1) ≤ 2*i+2*e+2 := by
    have := reg_cap h
    have := balance (i+1)
    omega

  have reg_rise {e i : ℕ} (h : Regular e i) (ha : asc i) :
      rise i ≤ invs i + U i + e + 1 := by
    have := (h.1 ha).2
    have := balance i
    have := balance (i+1)
    unfold rise
    omega

  let later (n j : ℕ) := ((range n).filter
    (fun i => asc i ∧ j < i ∧ x i < x j)).card

  have later_le_holes (n j : ℕ) : later n j ≤ holes j := by
    let P := (range (j+1)).filter (fun i => x i ≤ x j)
    let Q := (range n).filter (fun i => asc i ∧ j < i ∧ x i < x j)
    have hsub : P ∪ Q ⊆ (range (n+j+1)).filter (fun i => x i ≤ x j) := by
      intro i hi
      rcases mem_union.mp hi with h | h
      · obtain ⟨hh,hx⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hh).trans_le (by omega)),hx⟩
      · obtain ⟨hh,_,_,hx⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hh).trans_le (by omega)),hx.le⟩
    have hdis : Disjoint P Q := by
      rw [disjoint_left]
      intro i hp hq
      have h1 := mem_range.mp (mem_filter.mp hp).1
      have h2 := (mem_filter.mp hq).2.2.1
      omega
    have hh := (card_le_card hsub).trans (below_le _ _)
    rw [card_union_of_disjoint hdis] at hh
    change below (j+1) (x j) + later n j ≤ x j at hh
    unfold holes
    omega

  have later_le_rem {n j : ℕ} (hj : j ≤ n) : later n j + U j ≤ U n := by
    let P := (range j).filter asc
    let Q := (range n).filter (fun i => asc i ∧ j < i ∧ x i < x j)
    have hsub : Q ∪ P ⊆ (range n).filter asc := by
      intro i hi
      rcases mem_union.mp hi with h | h
      · exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
      · exact (filter_subset_filter _ (range_mono hj)) h
    have hdis : Disjoint Q P := by
      rw [disjoint_left]
      intro i hq hp
      have h1 := mem_range.mp (mem_filter.mp hp).1
      have h2 := (mem_filter.mp hq).2.2.1
      omega
    have hh := card_le_card hsub
    rw [card_union_of_disjoint hdis] at hh
    exact hh

  have inversion_sum (n : ℕ) :
      (∑ i ∈ (range n).filter asc, invs i) = ∑ j ∈ range n, later n j := by
    unfold invs later
    rw [sum_filter]
    simp only [card_filter]
    calc
      _ = ∑ i ∈ range n, ∑ j ∈ range n,
          if asc i ∧ j < i ∧ x i < x j then 1 else 0 := by
        refine sum_congr rfl fun i hi => ?_
        by_cases ha : asc i
        · rw [if_pos ha]
          have he : (range n).filter (fun j => j < i) = range i := by
            ext j
            have := mem_range.mp hi
            simp only [mem_filter,mem_range]
            omega
          rw [← he,sum_filter]
          refine sum_congr rfl fun j _ => ?_
          by_cases hj : j < i <;> simp only [ha,hj,true_and,false_and,if_true,if_false]
        · simp only [ha,false_and,if_false,sum_const_zero]
          exact if_neg ha
      _ = _ := sum_comm

  let Charge (n e : ℕ) (J : Finset ℕ) (i : ℕ) :=
    if i ∈ J then 0 else later n (i+1) - 2*e

  let RecLow (n : ℕ) := ∀ j ≤ n, 10000 * U n + 3751*j ≤ 10000 * U j + 3751*n

  let OK (n e : ℕ) (J : Finset ℕ) : Prop :=
    J.card ≤ e ∧ ∀ i < n, i ∉ J → Regular e i

  have charge_le (n e : ℕ) (J : Finset ℕ) (i : ℕ) :
      Charge n e J i ≤ later n (i+1) := by
    unfold Charge
    split <;> omega

  have rise_triangle {n e : ℕ} {J : Finset ℕ} (h : OK n e J) (hr : RecLow n) :
      2*10000*13751*(∑ i ∈ (range n).filter asc, Charge n e J i) ≤
      (3751*n + 13751)^2 := by
    let t := fun i => U n - U (i+1)
    have hi : Set.InjOn t ↑((range n).filter asc) := by
      have lt {i j : ℕ} (hj : j ∈ (range n).filter asc) (he : i < j) : t j < t i := by
        obtain ⟨hj,ha⟩ := mem_filter.mp hj
        have := uMono (show i+1 ≤ j from he)
        have := uMono (show j+1 ≤ n from mem_range.mp hj)
        have := ustep ha
        unfold t
        omega
      intro i hi j hj he
      rcases lt_trichotomy i j with hh | hh | hh
      · exact False.elim ((lt hj hh).ne he.symm)
      · exact hh
      · exact False.elim ((lt hi hh).ne he)
    have cap : ∀ i ∈ (range n).filter asc, Charge n e J i ≤ t i ∧
        10000*t i + 3751 * Charge n e J i ≤ 3751*n := by
      intro i hi
      have hh : i+1 ≤ n := mem_range.mp (mem_filter.mp hi).1
      have := later_le_rem hh
      have := charge_le n e J i
      have := hr (i+1) hh
      have := uMono hh
      unfold t
      by_cases hJ : i ∈ J
      · unfold Charge
        rw [if_pos hJ]
        omega
      have := reg_cap (h.2 i hh hJ)
      have := later_le_holes n (i+1)
      unfold Charge
      rw [if_neg hJ]
      omega
    simpa only [Nat.reduceAdd,add_assoc] using
      triangle _ _ _ 10000 3751 (3751*n) (by decide) hi cap

  have drop_triangle {n e : ℕ} {J : Finset ℕ} (h : OK n e J) (hr : RecLow n) :
      2*3751*10000*(∑ i ∈ (range n).filter (fun i => ¬asc i), Charge n e J i) ≤
      (3751*D n + 10000)^2 := by
    let t := fun i => D (i+1)
    have hi : Set.InjOn t ↑((range n).filter fun i => ¬asc i) := by
      have lt {i j : ℕ} (hj : j ∈ (range n).filter fun i => ¬asc i) (he : i < j) :
          t i < t j := by
        have := dMono (show i+1 ≤ j from he)
        have := dstep (mem_filter.mp hj).2
        unfold t
        omega
      intro i hi j hj he
      rcases lt_trichotomy i j with hh | hh | hh
      · exact False.elim ((lt hj hh).ne he)
      · exact hh
      · exact False.elim ((lt hi hh).ne he.symm)
    have cap : ∀ i ∈ (range n).filter (fun i => ¬asc i), Charge n e J i ≤ t i ∧
        3751*t i + 6249 * Charge n e J i ≤ 3751*D n := by
      intro i hi
      obtain ⟨hi,ha⟩ := mem_filter.mp hi
      have hh : i+1 ≤ n := mem_range.mp hi
      have := later_le_rem hh
      have := charge_le n e J i
      have := hr (i+1) hh
      have := ud (i+1)
      have := ud n
      unfold t
      by_cases hJ : i ∈ J
      · unfold Charge
        rw [if_pos hJ]
        omega
      have hh' := (h.2 i hh hJ).2 ha
      have := largeD_le i (drop i)
      have := dstep ha
      have := later_le_holes n (i+1)
      unfold Charge
      rw [if_neg hJ]
      omega
    simpa only [Nat.reduceAdd,add_assoc] using
      triangle _ _ _ 3751 6249 (3751*D n) (by decide) hi cap

  have later_bound (n j : ℕ) : later n j ≤ n :=
    (card_filter_le _ _).trans (le_of_eq (card_range _))

  have inv_charge {n e : ℕ} {J : Finset ℕ} (h : OK n e J) :
      (∑ i ∈ (range n).filter asc, invs i) ≤
        (∑ i ∈ (range n).filter asc, Charge n e J i) +
        (∑ i ∈ (range n).filter (fun i => ¬asc i), Charge n e J i) +
        3*e*n+n := by
    have hb := sparse_sum (range n) J (fun i => later n (i+1))
      (fun i => Charge n e J i + 2*e) n
      (by intro i _ hi; unfold Charge; rw [if_neg hi]; omega)
      (by intro i _ _; exact later_bound _ _)
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at hb
    have he := sum_range_succ' (later n) n
    rw [sum_range_succ] at he
    have h0 := later_bound n 0
    have hJ := Nat.mul_le_mul_right n h.1
    rw [inversion_sum,sum_filter_add_sum_filter_not]
    nlinarith only [hb,he,h0,hJ,Nat.zero_le (later n n)]

  have urank_bound (n : ℕ) :
      2 * (∑ i ∈ (range n).filter asc, U i) ≤ U n * U n := by
    let s := (range n).filter asc
    have hl {i j : ℕ} (hi : i ∈ s) (hij : i < j) : U i < U j := by
      have := ustep (mem_filter.mp hi).2
      have := uMono (show i+1 ≤ j from hij)
      omega
    have hin : Set.InjOn U (s : Set ℕ) := by
      intro i hi j hj h
      rcases lt_trichotomy i j with hh | hh | hh
      · exact False.elim ((hl hi hh).ne h)
      · exact hh
      · exact False.elim ((hl hj hh).ne h.symm)
    have hsub : s.image U ⊆ range (U n) := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact mem_range.mpr (hl hi (mem_range.mp (mem_filter.mp hi).1))
    have hh := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i) hsub
      (by intros; exact Nat.zero_le _)
    rw [sum_image hin] at hh
    rw [Nat.mul_comm 2]
    exact (Nat.mul_le_mul_right 2 hh).trans
      ((le_of_eq (sum_range_id_mul_two _)).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)))

  have fresh (i : ℕ) : ((x (i+1) : ℤ) - x i) ∉ diffs (terms i) := by
    let S := {v : ℕ | 0 < v ∧ v ∉ terms i ∧ 1 < Nat.gcd v (x i) ∧
      (v : ℤ) - x i ∉ diffs (terms i)}
    have he : x (i+1) = sInf S := rfl
    have hm : x (i+1) ∈ S := by
      rw [he]
      apply Nat.sInf_mem
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty] at he
      exact (zero_lt_one.trans (large (i+1))).ne he.symm
    exact hm.2.2.2

  have diff_mem {i j : ℕ} (h : i < j) :
      ((x (i+1) : ℤ) - x i) ∈ diffs (terms j) := by
    have step (k : ℕ) : diffs (terms (k+1)) =
        ((x (k+1) : ℤ) - x k) :: diffs (terms k) := by
      have hn : terms k ≠ [] := by cases k <;> simp [terms]
      have aux (m : ℕ) (l : List ℕ) (h : l ≠ []) :
          diffs (m :: l) = ((m : ℤ) - l.headD 0) :: diffs l := by
        cases l with
        | nil => contradiction
        | cons => rfl
      rw [terms,aux _ _ hn]
      rfl
    induction j, h using Nat.le_induction with
    | base => rw [step]; exact List.mem_cons_self ..
    | succ j _ ih => rw [step]; exact List.mem_cons_of_mem _ ih

  have drop_inj {i j : ℕ} (hi : ¬asc i) (hj : ¬asc j)
      (he : drop i = drop j) : i = j := by
    have heq : (x (i+1) : ℤ) - x i = (x (j+1) : ℤ) - x j := by
      unfold drop at he
      unfold asc at hi hj
      omega
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (fresh j (heq ▸ diff_mem h))
    · exact h
    · exact False.elim (fresh i (heq.symm ▸ diff_mem h))

  have rise_inj {i j : ℕ} (hi : asc i) (hj : asc j)
      (he : rise i = rise j) : i = j := by
    have heq : (x (i+1) : ℤ) - x i = (x (j+1) : ℤ) - x j := by
      unfold rise at he
      unfold asc at hi hj
      omega
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (fresh j (heq ▸ diff_mem h))
    · exact h
    · exact False.elim (fresh i (heq.symm ▸ diff_mem h))

  let clip (n i : ℕ) := min (3*n) (x i)
  let up (n i : ℕ) := clip n (i+1) - clip n i
  let down (n i : ℕ) := clip n i - clip n (i+1)

  have telescope (n m : ℕ) :
      (∑ i ∈ range m, up n i) + clip n 0 =
      (∑ i ∈ range m, down n i) + clip n m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,sum_range_succ]
      unfold up down at *
      omega

  have clip_cap {n e i : ℕ} (hn : 2*e ≤ n) (hi : i < n) (h : Regular e i) :
      x (i+1) ≤ 3*n := by
    have := reg_bound h
    omega

  have big_few {n e : ℕ} {J : Finset ℕ} (hn : 2*e ≤ n) (h : OK n e J) :
      ((range n).filter (fun i => 3*n < x i)).card ≤ e := by
    have sub : (range n).filter (fun i => 3*n < x i) ⊆ J.image (fun j => j+1) := by
      intro i hi
      obtain ⟨hi,hx⟩ := mem_filter.mp hi
      have hi := mem_range.mp hi
      cases i with
      | zero =>
        have h0 : x 0 = 2 := rfl
        omega
      | succ j =>
        refine mem_image.mpr ⟨j,?_,rfl⟩
        by_contra hJ
        exact (Nat.not_lt.mpr (clip_cap hn (by omega : j < n) (h.2 j (by omega) hJ))) hx
    exact ((card_le_card sub).trans card_image_le).trans h.1

  have lower_mass {n e : ℕ} (s bad : Finset ℕ) (f g : ℕ → ℕ)
      (hs : s ⊆ range n) (hb : bad.card ≤ e) (hi : Set.InjOn f (s : Set ℕ))
      (he : ∀ i ∈ s, i ∉ bad → f i = g i) :
      s.card*s.card ≤ 2 * (∑ i ∈ range n, g i) + n + 2*e*n := by
    let a := s \ bad
    have sub : a ⊆ s := sdiff_subset
    have hsub := card_le_card sub
    have hn := (card_le_card hs).trans (le_of_eq (card_range _))
    have hcard : s.card ≤ a.card + e := by
      have := card_le_card (show s ⊆ a ∪ bad from by
        intro i h
        by_cases hh : i ∈ bad
        · exact mem_union_right _ hh
        exact mem_union_left _ (mem_sdiff.mpr ⟨h,hh⟩))
      have := card_union_le a bad
      omega
    have hf := hi.mono (show (a : Set ℕ) ⊆ s from fun _ h => sub h)
    have hl := sum_card_lower (a.image f)
    rw [card_image_iff.mpr hf,sum_image hf] at hl
    have heq : ∑ i ∈ a, f i = ∑ i ∈ a, g i :=
      sum_congr rfl (fun i h => he i (mem_sdiff.mp h).1 (mem_sdiff.mp h).2)
    rw [heq] at hl
    have hsum := sum_le_sum_of_subset_of_nonneg (f := g) (sub.trans hs)
      (by intros; exact Nat.zero_le _)
    nlinarith only [hl,hsum,hsub,hn,Nat.mul_le_mul_right (s.card+a.card) hcard,
      Nat.mul_le_mul_left e (show s.card+a.card ≤ 2*n by omega)]

  have lower_drop {n e : ℕ} {J : Finset ℕ} (hn : 2*e ≤ n) (h : OK n e J) :
      D n * D n ≤ 2 * (∑ i ∈ range n, down n i) + n + 2*e*n := by
    apply lower_mass _ _ drop _ (filter_subset _ _) (big_few hn h)
    · intro i hi j hj he
      exact drop_inj (mem_filter.mp hi).2 (mem_filter.mp hj).2 he
    · intro i hi hh
      have h1 : x i ≤ 3*n := le_of_not_gt fun he => hh (mem_filter.mpr ⟨(mem_filter.mp hi).1,he⟩)
      have h2 := (mem_filter.mp hi).2
      unfold asc at h2
      unfold drop down clip
      omega

  have lower_rise {n e : ℕ} {J : Finset ℕ} (hn : 2*e ≤ n) (h : OK n e J) :
      U n * U n ≤ 2 * (∑ i ∈ range n, up n i) + n + 2*e*n := by
    apply lower_mass _ _ rise _ (filter_subset _ _) h.1
    · intro i hi j hj he
      exact rise_inj (mem_filter.mp hi).2 (mem_filter.mp hj).2 he
    · intro i hi hh
      have hin := mem_range.mp (mem_filter.mp hi).1
      have h1 := clip_cap hn hin (h.2 i hin hh)
      have h2 := (mem_filter.mp hi).2
      unfold asc at h2
      unfold rise up clip
      omega

  have up_filter (n : ℕ) :
      (∑ i ∈ range n, up n i) = ∑ i ∈ (range n).filter asc, up n i := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · rfl
    · rename_i h
      unfold up clip
      omega

  have down_bound (n : ℕ) : (∑ i ∈ range n, down n i) ≤ D n * (3*n) := by
    calc
      _ ≤ ∑ i ∈ (range n).filter (fun i => ¬asc i), 3*n := by
        rw [sum_filter]
        refine sum_le_sum fun i _ => ?_
        unfold down clip
        split
        · omega
        · rename_i h
          have := not_not.mp h
          unfold asc at this
          omega
      _ = _ := by rw [sum_const,smul_eq_mul]

  have enough_drops {n e : ℕ} {J : Finset ℕ} (hn : 100*(e+1) ≤ n)
      (h : OK n e J) : n ≤ 10*D n := by
    have hl := lower_rise (show 2*e ≤ n by omega) h
    have ht := telescope n n
    have hd := down_bound n
    have h1 : clip n n ≤ 3*n := min_le_left .. 
    have hu := ud n
    by_contra! hh
    have h2 : 9*n < 10*U n := by omega
    nlinarith only [hl,ht,hd,h1,Nat.zero_le (clip n 0),
      Nat.mul_le_mul h2.le h2.le, Nat.mul_lt_mul_of_pos_right hh (by omega : 0 < n),
      Nat.mul_le_mul_right n hn]

  have up_bound {n e : ℕ} {J : Finset ℕ} (h : OK n e J) :
      2*(∑ i ∈ range n, up n i) ≤
      2*(∑ i ∈ (range n).filter asc, invs i) + U n * U n + 8*e*n + 2*n := by
    have hb := sparse_sum ((range n).filter asc) J (up n)
      (fun i => invs i + U i + (e+1)) (3*n) (by
        intro i hi hiJ
        have := reg_rise (h.2 i (mem_range.mp (mem_filter.mp hi).1) hiJ) (mem_filter.mp hi).2
        unfold rise at this
        unfold up clip
        omega) (by intro i _ _; unfold up clip; omega)
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at hb
    change (∑ i ∈ (range n).filter asc, up n i) ≤ _ + U n*(e+1) + _ at hb
    have hn : U n ≤ n := by have := ud n; omega
    rw [up_filter]
    nlinarith only [hb,urank_bound n,Nat.mul_le_mul_right (e+1) hn,Nat.mul_le_mul_right n h.1]

  have budget {n e : ℕ} {J : Finset ℕ} (hn : 2*e ≤ n) (h : OK n e J) :
      D n * D n ≤ 2 * (∑ i ∈ (range n).filter asc, Charge n e J i) +
        2 * (∑ i ∈ (range n).filter (fun i => ¬asc i), Charge n e J i) +
        U n * U n + 16*e*n + 5*n + 4 := by
    have ht := telescope n n
    have h0 : clip n 0 ≤ 2 := min_le_right ..
    nlinarith only [ht,h0,Nat.zero_le (clip n n),lower_drop hn h,up_bound h,inv_charge h]

  have impossible_budget {n e u d A B : ℕ}
      (hn : 1000000*(e+1) ≤ n) (hs : u+d = n) (hu : 10000*u ≤ 3751*n)
      (ha : 2*10000*13751*A ≤ (3751*n + 13751)^2)
      (hb : 2*3751*10000*B ≤ (3751*d + 10000)^2)
      (hc : d*d ≤ 2*A + 2*B + u*u + 16*e*n + 5*n + 4) : False := by
    have hd : 6249*n ≤ 10000*d := by omega
    have hd' : d ≤ n := by omega
    have hlarge : 1000000 ≤ n := by omega
    have hh : 20000*A ≤ 1025*n*n := by
      nlinarith only [ha,Nat.mul_le_mul_right n hlarge,hlarge]
    have hj : 20000*B ≤ 3751*d*d + 20000*n + 27000 := by
      nlinarith only [hb,hd']
    nlinarith only [hh,hj,hc,hlarge,Nat.mul_le_mul hu hu,
      Nat.mul_le_mul hd hd,Nat.mul_le_mul_right n hn,Nat.mul_le_mul_right n hlarge]

  have not_rec {n e : ℕ} {J : Finset ℕ} (hn : 1000000*(e+1) ≤ n)
      (h : OK n e J) : ¬ RecLow n := by
    intro hr
    have h0 := hr 0 (Nat.zero_le _)
    have hz : U 0 = 0 := by simp [U]
    exact impossible_budget hn (ud n) (by omega) (rise_triangle h hr) (drop_triangle h hr)
      (budget (by omega) h)

  have sign_bound {N : ℕ}
      (h : ∀ n ≥ N, ∃ e J, 1000000*(e+1) ≤ n ∧ OK n e J) (n : ℕ) :
      10000*U n + 3751*N ≥ 3751*n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < N
      · omega
      obtain ⟨e,J,he,hJ⟩ := h n (by omega)
      have hh := not_rec he hJ
      unfold RecLow at hh
      push Not at hh
      obtain ⟨j,hj,hlt⟩ := hh
      have hjn : j < n := by
        rcases hj.eq_or_lt with hje | hjl
        · subst j
          omega
        exact hjl
      have := ih j hjn
      omega

  let tail (n : ℕ) := (range n).filter fun i => 3*n < 2*x i

  have high_holes {n i : ℕ} (hi : i ∈ tail n) :
      3*n/2 + (tail n).card ≤ holes i + n := by
    obtain ⟨hin,hx⟩ := mem_filter.mp hi
    have hin := mem_range.mp hin
    let low := (range n).filter (fun j => ¬ 3*n < 2*x j)
    let V := (range (i+1)).filter (fun j => x j ≤ x i)
    have hl : (tail n).card + low.card = n := by
      exact (card_filter_add_card_filter_not _).trans (card_range _)
    have hsub : V.image x ⊆ low.image x ∪ Ioc (3*n/2) (x i) := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      obtain ⟨hj,hxj⟩ := mem_filter.mp hj
      have := mem_range.mp hj
      by_cases hv : 3*n < 2*x j
      · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hxj⟩)
      exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hv⟩))
    have hb := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_image_of_injective _ inj,card_image_of_injective _ inj,Nat.card_Ioc] at hb
    change below (i+1) (x i) ≤ low.card + (x i - 3*n/2) at hb
    have := holes_eq i
    omega

  have no_adjacent {n i e N : ℕ} (h : Regular e i) (hi : i ∈ tail n)
      (hsize : 10000*e + 3751*N + 10000 ≤ n)
      (hs : 3751*i ≤ 10000*U i + 3751*N)
      (ht : n < 8 * (tail n).card) : i+1 ∉ tail n := by
    intro hj
    have h1 := high_holes hi
    have h2 := high_holes hj
    have h3 := mem_range.mp (mem_filter.mp hi).1
    have h4 := ud i
    by_cases ha : asc i
    · have := (h.1 ha).1
      omega
    have := (h.2 ha).trans (Nat.add_le_add_right (largeD_le i (drop i)) _)
    omega

  have earlier_drops {n e m i : ℕ} {J : Finset ℕ} (h : OK n e J)
      (hm : 2*e ≤ m) (hmn : m ≤ n) (hi : m ≤ i) (hg : 3*m ≤ drop i) :
      largeD i (drop i) + D m ≤ D i + e := by
    let A := (range i).filter fun j => drop i < drop j
    let B := (range m).filter fun j => ¬asc j
    let C := (range m).filter fun j => 3*m < x j
    have hc : C.card ≤ e := big_few hm
      (show OK m e J from ⟨h.1,fun j hj => h.2 j (hj.trans_le hmn)⟩)
    have hsub : A ∪ (B \ C) ⊆ (range i).filter (fun j => ¬ asc j) := by
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · obtain ⟨hj,hlt⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj,not_lt_of_ge (Nat.sub_pos_iff_lt.mp (Nat.zero_lt_of_lt hlt)).le⟩
      · obtain ⟨hj,hna⟩ := mem_filter.mp (mem_sdiff.mp hj).1
        exact mem_filter.mpr ⟨range_mono hi hj,hna⟩
    have dis : Disjoint A (B \ C) := by
      rw [disjoint_left]
      intro j ha hb
      obtain ⟨hj,hc'⟩ := mem_sdiff.mp hb
      have hlt := (mem_filter.mp ha).2
      unfold drop at hlt hg
      exact hc' (mem_filter.mpr ⟨(mem_filter.mp hj).1,by omega⟩)
    have hh := card_le_card hsub
    rw [card_union_of_disjoint dis] at hh
    have hb := card_le_card (show B ⊆ (B \ C) ∪ C from by
      intro j hj
      by_cases h : j ∈ C
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hj,h⟩))
    have := card_union_le (B \ C) C
    change A.card + (B \ C).card ≤ D i at hh
    change A.card + B.card ≤ D i + e
    omega

  /- A high term near the earliest possible position cannot be followed by
  a second such term after just one intervening value. -/
  have no_skip {s i e N : ℕ} {J : Finset ℕ} (hs : 1 ≤ s) (hN : N ≤ s)
      (he : e ≤ 16*s) (h : OK (16000000*s) e J)
      (h1 : Regular e i) (h2 : Regular e (i+1))
      (ht : 14000000*s < 8*(tail (14000000*s)).card)
      (hb : 3751*i ≤ 10000*U i + 3751*N)
      (hi : 11999980*s ≤ i) (hi' : i < 12020000*s)
      (hx : i ∈ tail (16000000*s)) :
      i+2 ∉ tail (16000000*s) := by
    intro hh
    have hy := (mem_filter.mp hx).2
    have hz := (mem_filter.mp hh).2
    have hm : i ∈ tail (14000000*s) := mem_filter.mpr
      ⟨mem_range.mpr (by omega),by omega⟩
    have hnot := no_adjacent h1 hm (by omega : 10000*e+3751*N+10000 ≤ 14000000*s) hb ht
    have hlow : 2*x (i+1) ≤ 3*(14000000*s) := by
      by_contra! hev
      exact hnot (mem_filter.mpr ⟨mem_range.mpr (by omega),hev⟩)
    have ha : ¬ asc i := by unfold asc; omega
    have hr : asc (i+1) := by change x (i+1) < x (i+2); omega
    have hg : 3*(1000000*s) ≤ drop i := by unfold drop; omega
    have hd := earlier_drops h (by omega : 2*e ≤ 1000000*s)
      (by omega) (by omega) hg
    have hsmall : OK (1000000*s) e J :=
      ⟨h.1,fun j hj => h.2 j (by omega)⟩
    have hds := enough_drops (by omega : 100*(e+1) ≤ 1000000*s) hsmall
    have hhp := h1.2 ha
    have hhr := (h2.1 hr).2
    change holes (i+2) ≤ holes (i+1) + U (i+1) + e at hhr
    have h0 := ud (i+1)
    have hl := dstep ha
    have hbal := balance (i+2)
    omega

  have packing_contra {s e N : ℕ} {J : Finset ℕ} (hs : 1 ≤ s) (hN : N ≤ s)
      (he : e ≤ 16*s) (h : OK (16000000*s) e J)
      (ht : 14000000*s < 8*(tail (14000000*s)).card)
      (ht' : 16000000*s < 8*(tail (16000000*s)).card)
      (hb : ∀ i, 3751*i ≤ 10000*U i + 3751*N) : False := by
    let W := (J ∪ J.image (fun i => i+1)) ∪ J.image (fun i => i-1)
    have hW : W.card ≤ 3*e := by
      have := card_union_le (J ∪ J.image (fun i => i+1)) (J.image (fun i => i-1))
      have := card_union_le J (J.image (fun i => i+1))
      have h1 : (J.image (fun i => i+1)).card ≤ J.card := card_image_le
      have h2 : (J.image (fun i => i-1)).card ≤ J.card := card_image_le
      have := h.1
      unfold W
      omega
    let T := tail (16000000*s)
    let V := T \ W
    have hV := card_le_card (show T ⊆ V ∪ W from by
      intro i hi
      by_cases hw : i ∈ W
      · exact mem_union_right _ hw
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hw⟩))
    have hu := card_union_le V W
    have data (i : ℕ) (hi : i ∈ V) :
        i ∈ T ∧ 11999980*s ≤ i ∧ i < 16000000*s ∧ Regular e i ∧ i+1 ∉ T := by
      obtain ⟨hit,hw⟩ := mem_sdiff.mp hi
      have hh := mem_range.mp (mem_filter.mp hit).1
      have hx := (mem_filter.mp hit).2
      have hr := h.2 i hh (fun hj => hw (mem_union_left _ (mem_union_left _ hj)))
      refine ⟨hit,?_,hh,hr,no_adjacent hr hit (by omega) (hb i) ht'⟩
      cases i with
      | zero =>
        have h0 : x 0 = 2 := rfl
        omega
      | succ j =>
        have hJ : j ∉ J := fun hj => hw (mem_union_left _
          (mem_union_right _ (mem_image.mpr ⟨j,hj,rfl⟩)))
        have := reg_bound (h.2 j (by omega) hJ)
        omega
    let A := V.filter (fun i => i < 12020000*s)
    let B := V.filter (fun i => ¬i < 12020000*s)
    have hA : 3*A.card ≤ 12020000*s+2-11999980*s := by
      apply pack3
      · intro i hi
        obtain ⟨hi,he⟩ := mem_filter.mp hi
        exact ⟨(data i hi).2.1,he⟩
      · intro i hi hj
        exact (data i (mem_filter.mp hi).1).2.2.2.2 (mem_sdiff.mp (mem_filter.mp hj).1).1
      · intro i hi hj
        obtain ⟨hi,hlt⟩ := mem_filter.mp hi
        obtain ⟨hit,hge,_,hr,_⟩ := data i hi
        have hJ : i+1 ∉ J := fun hj => (mem_sdiff.mp hi).2
          (mem_union_right _ (mem_image.mpr ⟨i+1,hj,by omega⟩))
        exact no_skip hs hN he h hr (h.2 (i+1) (by omega) hJ) ht (hb i) hge hlt hit
          (mem_sdiff.mp (mem_filter.mp hj).1).1
    have hB : 2*B.card ≤ 16000000*s+1-12020000*s := by
      apply pack2
      · intro i hi
        obtain ⟨hi,he⟩ := mem_filter.mp hi
        exact ⟨le_of_not_gt he,(data i hi).2.2.1⟩
      · intro i hi hj
        exact (data i (mem_filter.mp hi).1).2.2.2.2 (mem_sdiff.mp (mem_filter.mp hj).1).1
    have hp : A.card+B.card=V.card := card_filter_add_card_filter_not _
    change 16000000*s < 8*T.card at ht'
    omega

  have sufficient (h : ∃ N : ℕ, ∀ n ≥ N,
      ∃ e J, 1000000*(e+1) ≤ n ∧ OK n e J) : H3 := by
    obtain ⟨N,hN⟩ := h
    have hs := sign_bound hN
    intro B
    by_contra! h
    have fail (n : ℕ) (hn : B ≤ n) : n < 8*(tail n).card := by
      have := h n hn
      simp only [x_eq] at this
      exact this
    let s := B+N+1
    have h1 : 1 ≤ s := by unfold s; omega
    have h2 : N ≤ s := by unfold s; omega
    have h3 : B ≤ s := by unfold s; omega
    obtain ⟨e,J,he,hj⟩ := hN (16000000*s) (by omega)
    exact packing_contra h1 h2 (by omega : e ≤ 16*s) hj
      (fail _ (by omega)) (fail _ (by omega)) hs

  apply sufficient
  simp only [H1,x_eq] at hNeg
  simp only [H2,x_eq] at hPos
  obtain ⟨P,hP⟩ := hNeg 4000000
  obtain ⟨Q,hQ⟩ := hPos 4000000
  refine ⟨P+Q+4000000, ?_⟩
  intro n hn
  let A := (range n).filter (fun i =>
    4000000 * largeD i (drop i) + n <
      4000000 * (if asc i then holes i else holes (i+1)))
  let B := (range n).filter (fun i =>
    asc i ∧ 4000000 * (holes i + U i) + n < 4000000 * holes (i+1))
  have hA : 4000000*A.card ≤ n := hP n (by omega)
  have hB : 4000000*B.card ≤ n := hQ n (by omega)
  have hu := card_union_le A B
  refine ⟨n/2000000,A ∪ B,by omega,by omega,?_⟩
  intro i hi hJ
  have ha : 4000000 * (if asc i then holes i else holes (i+1)) ≤
      4000000 * largeD i (drop i) + n := by
    by_contra! hev
    exact hJ (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hi,hev⟩))
  constructor
  · intro hr
    rw [if_pos hr] at ha
    have hb : 4000000 * holes (i+1) ≤ 4000000 * (holes i + U i) + n := by
      by_contra! hev
      exact hJ (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hi,hr,hev⟩))
    have := largeD_le i (drop i)
    constructor <;> omega
  · intro hd
    rw [if_neg hd] at ha
    omega

end OMA.R_oeis_a354727_c2_R2_H3_R1
