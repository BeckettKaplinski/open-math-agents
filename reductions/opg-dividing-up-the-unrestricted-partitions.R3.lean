import OMAStatements.S_opg_dividing_up_the_unrestricted_partitions

/-!
# Newman's conjecture, reduction opg-dividing-up-the-unrestricted-partitions.R3

Credit: @PythonProgrammer77
Source: https://www.openproblemgarden.org/op/dividing_up_the_unrestricted_partitions

At cutoff N remove the last sign of each row k, at weight J(k) = k floor(N/k).
Call the remaining coefficient sequence C. Then all completions are precisely
C(n) + sum_{j ≤ n} b(j) C(n-j), with |b(j)| ≤ d(j) and b(j) = d(j) mod 2,
where d(j) counts rows with J(k) = j. Indeed J(k) > N/2 and N-J(k) < k.
No two removed terms interact, and all lower coefficients multiplying them
are unrestricted by the removed row. The proof below uses a partition bijection.

H1 asks for integer feasibility after dropping the congruences, retaining the
zeros at even partition counts. H2 asks for one further nonzero output at an
odd partition count. Both may change the core signing. Triangularity and C(0) = 1
recover all discarded congruences from the output magnitudes. The reduction
is reversible at each cutoff, as shown by project and exactLift.

The compactness argument at the end and the part bound adapt ideas from
para1lel's PR 256448. The two finite problems here concern different variables.
-/
namespace OMA.R_opg_dividing_up_the_unrestricted_partitions_R3
open OMA.S_opg_dividing_up_the_unrestricted_partitions

/-- Starting with feasibility through the preceding degree, meet the integer bounds
including all forced zeros. No parity constraint on the aggregate variables. -/
def H1 : Prop :=
  ∀ N : ℕ, 0 < N →
    (∃ y : ℕ → ℕ → ℤ, (∀ k m, y k m = 1 ∨ y k m = -1) ∧
      ∀ n ≤ N-1, |signedCoeff y n| ≤ 1) →
    ∃ (x : ℕ → ℕ → ℤ) (b : ℕ → ℤ),
      (∀ k m, x k m = 1 ∨ x k m = -1) ∧
      (∀ j ≤ N, |b j| ≤ (((Finset.Icc 1 N).filter (fun k => k*(N/k) = j)).card : ℤ)) ∧
      let C := signedCoeff (fun k m => if k ∈ Finset.Icc 1 N ∧ m = N/k then 0 else x k m)
      ∀ n ≤ N, |C n + ∑ j ∈ Finset.range (n+1), b j * C (n-j)| ≤
        (Fintype.card (Nat.Partition n) : ℤ) % 2

/-- Restore one missing nonzero coefficient, preserving all magnitude tests
at lower degrees and all upper bounds through N. The signs can be reselected. -/
def H2 : Prop :=
  ∀ N : ℕ, 0 < N →
    let fits := fun t : ℕ =>
      ∃ (x : ℕ → ℕ → ℤ) (b : ℕ → ℤ),
        (∀ k m, x k m = 1 ∨ x k m = -1) ∧
        (∀ j ≤ N, |b j| ≤ (((Finset.Icc 1 N).filter (fun k => k*(N/k) = j)).card : ℤ)) ∧
        let C := signedCoeff (fun k m => if k ∈ Finset.Icc 1 N ∧ m = N/k then 0 else x k m)
        ∀ n ≤ N, let e := |C n + ∑ j ∈ Finset.range (n+1), b j * C (n-j)|
                 e ≤ (Fintype.card (Nat.Partition n) : ℤ) % 2 ∧
                 (n < t → e = (Fintype.card (Nat.Partition n) : ℤ) % 2)
    ∀ j < N, N < j+j → (Fintype.card (Nat.Partition j) : ℤ) % 2 = 1 →
      fits j → fits (j+1)
lemma part_bound {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    k * p.parts.count k ≤ n := by
  have h : Multiset.replicate (p.parts.count k) k ≤ p.parts :=
    Multiset.le_count_iff_replicate_le.mp le_rfl
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp h
  have hs := p.parts_sum
  rw [hr,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,mul_comm] at hs
  omega

private lemma slot {n k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hcut : n < k*m+k)
    (x y : ℕ → ℕ → ℤ) (same : ∀ a b, ¬ (a = k ∧ b = m) → y a b = x a b) :
    signedCoeff y n - signedCoeff x n =
      if k*m ≤ n then (y k m - x k m) * signedCoeff x (n-k*m) else 0 := by
  let w := fun (z : ℕ → ℕ → ℤ) (p : Nat.Partition n) =>
    ∏ a ∈ p.parts.toFinset, z a (p.parts.count a)
  have hout (p : Nat.Partition n) (hp : p.parts.count k ≠ m) : w y p = w x p := by
    refine Finset.prod_congr rfl fun a _ => same _ _ ?_
    rintro ⟨rfl,h⟩
    exact hp h
  change (∑ p, w y p) - (∑ p, w x p) = _
  rw [← Finset.sum_sub_distrib]
  split_ifs with h
  · have hsmall : n-k*m < k := by omega
    let addCopies : Nat.Partition (n-k*m) → Nat.Partition n := fun p =>
      ⟨Multiset.replicate m k + p.parts, by
        intro a ha
        rcases Multiset.mem_add.mp ha with ha | ha
        · rwa [(Multiset.mem_replicate.mp ha).2]
        · exact p.parts_pos ha, by
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum, mul_comm]
        omega⟩
    have hfree (p : Nat.Partition (n-k*m)) : k ∉ p.parts :=
      fun he => (p.le_of_mem_parts he).not_gt hsmall
    have hc (p : Nat.Partition (n-k*m)) : (addCopies p).parts.count k = m := by
      simp [addCopies, Multiset.count_eq_zero.mpr (hfree p)]
    have hw (p : Nat.Partition (n-k*m)) (z : ℕ → ℕ → ℤ)
        (hz : ∀ a b, a ≠ k → z a b = x a b) :
        w z (addCopies p) = z k m * ∏ a ∈ p.parts.toFinset, x a (p.parts.count a) := by
      have hparts : (addCopies p).parts.toFinset = insert k p.parts.toFinset := by
        ext a
        simp [addCopies,hm.ne']
      unfold w
      rw [hparts,Finset.prod_insert (by simpa using hfree p),hc]
      congr 1
      refine Finset.prod_congr rfl fun a ha => ?_
      have hne : a ≠ k := by
        rintro rfl
        exact hfree p (Multiset.mem_toFinset.mp ha)
      rw [hz _ _ hne]
      simp [addCopies,Multiset.count_replicate,Ne.symm hne]
    have hf : ∑ p : Nat.Partition n, (w y p - w x p) =
        ∑ p : Nat.Partition n with p.parts.count k = m, (w y p - w x p) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs with hp
      · rfl
      · exact sub_eq_zero.mpr (hout p hp)
    rw [hf,signedCoeff,Finset.mul_sum]
    symm
    apply Finset.sum_bij (fun p _ => addCopies p)
    · exact fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc p⟩
    · intro p _ q _ hpq
      exact Nat.Partition.ext (add_left_cancel (show Multiset.replicate m k + p.parts =
          Multiset.replicate m k + q.parts from congrArg Nat.Partition.parts hpq))
    · intro p hp
      have hrep : Multiset.replicate m k ≤ p.parts :=
        Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hp).2.ge
      obtain ⟨r,hr⟩ := Multiset.le_iff_exists_add.mp hrep
      have hsum := p.parts_sum
      rw [hr, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_comm] at hsum
      let q : Nat.Partition (n-k*m) := ⟨r, fun {a} ha =>
        p.parts_pos (by rw [hr]; exact Multiset.mem_add.mpr (Or.inr ha)), by omega⟩
      exact ⟨q,Finset.mem_univ _, Nat.Partition.ext hr.symm⟩
    · intro p _
      rw [hw p y (fun a b hne => same a b (fun h => hne h.1)),hw p x (fun _ _ _ => rfl),sub_mul]
  · apply Finset.sum_eq_zero
    intro p _
    apply sub_eq_zero.mpr (hout p ?_)
    intro hh
    exact h (hh ▸ part_bound p k)

private lemma high {k N : ℕ} (hk : k ∈ Finset.Icc 1 N) :
    N < k * (N/k) + k * (N/k) := by
  obtain ⟨hpos,hsmall⟩ := Finset.mem_Icc.mp hk
  have hd := Nat.div_pos hsmall hpos
  have h := Nat.lt_mul_div_succ N hpos
  rw [mul_add,mul_one] at h
  have : k ≤ k * (N/k) := Nat.le_mul_of_pos_right _ hd
  omega

private lemma simultaneous (N : ℕ) (x : ℕ → ℕ → ℤ) (s : ℕ → ℤ)
    (zero : ∀ k ∈ Finset.Icc 1 N, x k (N/k) = 0) (K : Finset ℕ) (hK : K ⊆ Finset.Icc 1 N) :
    ∀ n ≤ N, signedCoeff (fun a b => if a ∈ K ∧ b = N/a then s a else x a b) n =
      signedCoeff x n + ∑ k ∈ K, if k * (N/k) ≤ n then
        s k * signedCoeff x (n - k * (N/k)) else 0 := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert k K hmem ih =>
    intro n hn
    have hk := hK (Finset.mem_insert_self k K)
    have hsub : K ⊆ Finset.Icc 1 N := (Finset.subset_insert k K).trans hK
    obtain ⟨hk1,hkN⟩ := Finset.mem_Icc.mp hk
    let y := fun a b => if a ∈ K ∧ b = N/a then s a else x a b
    let z := fun a b => if a ∈ insert k K ∧ b = N/a then s a else x a b
    have hcut := Nat.lt_mul_div_succ N hk1
    rw [mul_add, mul_one] at hcut
    have hz := slot hk1 (Nat.div_pos hkN hk1) (hn.trans_lt hcut) y z (by
      intro a b hab
      by_cases ha : a = k
      · subst a
        have hne : b ≠ N/k := fun h => hab ⟨rfl,h⟩
        simp [y,z,hne]
      · simp [y,z,ha])
    have hz1 : z k (N/k) - y k (N/k) = s k := by simp [y,z,hmem,zero k hk]
    have hlo : signedCoeff y (n-k*(N/k)) = signedCoeff x (n-k*(N/k)) := by
      rw [show signedCoeff y (n-k*(N/k)) = _ from ih hsub _ (by omega : n-k*(N/k) ≤ N)]
      rw [Finset.sum_eq_zero,add_zero]
      intro a ha
      rw [if_neg]
      have ha' := high (hsub ha)
      have hk' := high hk
      have hpos : 0 < a * (N/a) := by omega
      omega
    rw [hz1,hlo] at hz
    have hi : signedCoeff y n = _ := ih hsub n hn
    rw [Finset.sum_insert hmem]
    change signedCoeff z n = _
    omega

private lemma realize (K : Finset ℕ) (z : ℤ)
    (hb : |z| ≤ (K.card : ℤ)) (he : Even (z + K.card)) :
    ∃ s : ℕ → ℤ, (∀ a, s a = 1 ∨ s a = -1) ∧ ∑ a ∈ K, s a = z := by
  obtain ⟨v,hv⟩ := he
  rw [abs_le] at hb
  obtain ⟨A,hA,hc⟩ := Finset.exists_subset_card_eq (show v.toNat ≤ K.card by omega)
  refine ⟨fun a => if a ∈ A then 1 else -1, fun a => by by_cases h : a ∈ A <;> simp [h], ?_⟩
  rw [← Finset.sum_sdiff hA]
  have ha : ∑ a ∈ A, (if a ∈ A then (1:ℤ) else -1) = (A.card : ℤ) := by
    calc
      _ = ∑ _a ∈ A, (1:ℤ) := Finset.sum_congr rfl fun _ h => if_pos h
      _ = _ := by simp
  have hd : ∑ a ∈ K \ A, (if a ∈ A then (1:ℤ) else -1) = -((K \ A).card : ℤ) := by
    calc
      _ = ∑ _a ∈ K \ A, (-1:ℤ) := Finset.sum_congr rfl fun _ h => if_neg (Finset.mem_sdiff.mp h).2
      _ = _ := by simp
  rw [ha,hd,Finset.card_sdiff_of_subset hA]
  omega

private lemma mergeSlots (N : ℕ) (x : ℕ → ℕ → ℤ) (s : ℕ → ℤ) (b : ℕ → ℤ)
    (hs : ∀ j ≤ N, (∑ k ∈ Finset.Icc 1 N with k*(N/k) = j, s k) = b j)
    (n : ℕ) (hn : n ≤ N) :
    (∑ k ∈ Finset.Icc 1 N, if k*(N/k) ≤ n then
      s k * signedCoeff x (n-k*(N/k)) else 0) =
    ∑ j ∈ Finset.range (n+1), b j * signedCoeff x (n-j) := by
  rw [← Finset.sum_filter]
  have hg : ∀ k ∈ (Finset.Icc 1 N).filter (fun k => k*(N/k) ≤ n),
      k*(N/k) ∈ Finset.range (n+1) :=
    fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => k*(N/k)) hg]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [← hs j (hj'.trans hn), Finset.sum_mul]
  apply Finset.sum_congr
  · ext a
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,h.2.le.trans hj'⟩,h.2⟩
  · intro a ha
    rw [(Finset.mem_filter.mp ha).2]

private lemma lift (N : ℕ) (x : ℕ → ℕ → ℤ) (hx : ∀ k m, x k m = 1 ∨ x k m = -1)
    (b : ℕ → ℤ)
    (hb : ∀ j ≤ N, let d := ((Finset.Icc 1 N).filter (fun k => k*(N/k) = j)).card
                   |b j| ≤ (d : ℤ) ∧ Even (b j + d))
    (hflat : let z := fun k m => if k ∈ Finset.Icc 1 N ∧ m = N/k then 0 else x k m
             ∀ n ≤ N, |signedCoeff z n +
               ∑ j ∈ Finset.range (n+1), b j * signedCoeff z (n-j)| ≤ 1) :
    ∃ y : ℕ → ℕ → ℤ, (∀ k m, y k m = 1 ∨ y k m = -1) ∧ ∀ n ≤ N, |signedCoeff y n| ≤ 1 := by
  let z := fun k m => if k ∈ Finset.Icc 1 N ∧ m = N/k then 0 else x k m
  let J := fun k : ℕ => k*(N/k)
  let A := fun j => (Finset.Icc 1 N).filter (fun k => J k = j)
  have hr : ∀ j, ∃ s : ℕ → ℤ, (∀ a, s a = 1 ∨ s a = -1) ∧
      (j ≤ N → ∑ a ∈ A j, s a = b j) := by
    intro j
    by_cases hj : j ≤ N
    · obtain ⟨s,hs,h⟩ := realize (A j) (b j) (hb j hj).1 (hb j hj).2
      exact ⟨s,hs,fun _ => h⟩
    · exact ⟨fun _ => 1,fun _ => Or.inl rfl,fun h => False.elim (hj h)⟩
  choose s hs he using hr
  let u := fun k => s (J k) k
  have hu (j : ℕ) (hj : j ≤ N) : ∑ k ∈ A j, u k = b j := by
    rw [← he j hj]
    refine Finset.sum_congr rfl fun a ha => ?_
    exact congrArg (fun i => s i a) (Finset.mem_filter.mp ha).2
  refine ⟨fun k m => if k ∈ Finset.Icc 1 N ∧ m = N/k then u k else z k m, ?_, ?_⟩
  · intro k m
    by_cases h : k ∈ Finset.Icc 1 N ∧ m = N/k
    · simpa only [if_pos h,u] using hs (J k) k
    · simpa only [if_neg h,z] using hx k m
  · intro n hn
    have hz : ∀ k ∈ Finset.Icc 1 N, z k (N/k) = 0 := by intro k hk; exact if_pos ⟨hk,rfl⟩
    rw [simultaneous N z u hz _ (Finset.Subset.refl _) n hn, mergeSlots N z u b hu n hn]
    exact hflat n hn

private lemma signedParity (y : ℕ → ℕ → ℤ) (hy : ∀ k m, y k m = 1 ∨ y k m = -1)
    (n : ℕ) : signedCoeff y n ≡ (Fintype.card (Nat.Partition n) : ℤ) [ZMOD 2] := by
  have hs : ∀ k m, y k m ≡ 1 [ZMOD 2] := by
    intro k m
    rcases hy k m with h | h
    · rw [h]
    · rw [h]
      decide
  unfold signedCoeff
  calc
    _ ≡ ∑ p : Nat.Partition n, ∏ _a ∈ p.parts.toFinset, (1 : ℤ) [ZMOD 2] :=
      Int.ModEq.sum fun p _ => Int.ModEq.prod fun k _ => hs k _
    _ = _ := by simp

private lemma zeroCoeff (z : ℕ → ℕ → ℤ) : signedCoeff z 0 = 1 := by
  simp [signedCoeff]

private lemma exactLift (N : ℕ) (x : ℕ → ℕ → ℤ) (hx : ∀ k m, x k m = 1 ∨ x k m = -1)
    (b : ℕ → ℤ)
    (hb : ∀ j ≤ N, |b j| ≤ (((Finset.Icc 1 N).filter (fun k => k*(N/k) = j)).card : ℤ))
    (he : let z := fun k m => if k ∈ Finset.Icc 1 N ∧ m = N/k then 0 else x k m
          ∀ n ≤ N, |signedCoeff z n +
            ∑ j ∈ Finset.range (n+1), b j * signedCoeff z (n-j)| =
              (Fintype.card (Nat.Partition n) : ℤ) % 2) :
    ∃ y : ℕ → ℕ → ℤ, (∀ k m, y k m = 1 ∨ y k m = -1) ∧ ∀ n ≤ N, |signedCoeff y n| ≤ 1 := by
  let z := fun k m => if k ∈ Finset.Icc 1 N ∧ m = N/k then 0 else x k m
  let C := signedCoeff z
  let d := fun j => (((Finset.Icc 1 N).filter (fun k => k*(N/k) = j)).card : ℤ)
  let f := fun (a : ℕ → ℤ) (n : ℕ) =>
    C n + ∑ j ∈ Finset.range (n+1), a j * C (n-j)
  have heq (n : ℕ) (hn : n ≤ N) :
      |f b n| = (Fintype.card (Nat.Partition n) : ℤ) % 2 := he n hn
  let y := fun k m => if k ∈ Finset.Icc 1 N ∧ m = N/k then (1:ℤ) else z k m
  have hy (k m : ℕ) : y k m = 1 ∨ y k m = -1 := by
    by_cases h : k ∈ Finset.Icc 1 N ∧ m = N/k
    · exact Or.inl (if_pos h)
    · simpa only [y,z,if_neg h] using hx k m
  have hzero : ∀ k ∈ Finset.Icc 1 N, z k (N/k) = 0 :=
    fun k hk => if_pos ⟨hk,rfl⟩
  have one (n : ℕ) (hn : n ≤ N) : signedCoeff y n = f d n := by
    have hsum : ∀ j ≤ N, (∑ k ∈ Finset.Icc 1 N with k*(N/k) = j, (1:ℤ)) = d j :=
      fun j _ => by simp [d]
    exact (simultaneous N z (fun _ => 1) hzero _ (Finset.Subset.refl _) n hn).trans
      (congrArg (C n + ·) (mergeSlots N z (fun _ => 1) d hsum n hn))
  have hpar : ∀ n ≤ N, b n ≡ d n [ZMOD 2] := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hfull : f b n ≡ f d n [ZMOD 2] := by
        rw [← one n hn]
        apply Int.ModEq.trans _ (signedParity y hy n).symm
        have := heq n hn
        unfold Int.ModEq
        rcases le_total 0 (f b n) with h | h
        · rw [abs_of_nonneg h] at this
          omega
        · rw [abs_of_nonpos h] at this
          omega
      have hsm : (∑ j ∈ Finset.range n, b j * C (n-j)) ≡
          (∑ j ∈ Finset.range n, d j * C (n-j)) [ZMOD 2] :=
        Int.ModEq.sum fun j hj =>
          (ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).le.trans hn)).mul (Int.ModEq.refl _)
      have h0 : C 0 = 1 := zeroCoeff z
      simp only [f, Finset.sum_range_succ, Nat.sub_self, h0, mul_one] at hfull
      exact hsm.add_left_cancel ((Int.ModEq.refl _).add_left_cancel hfull)
  apply lift N x hx b
  · intro j hj
    refine ⟨hb j hj, ?_⟩
    change Even (b j + d j)
    have hh := hpar j hj
    unfold Int.ModEq at hh
    rw [Int.even_iff]
    omega
  · intro _ n hn
    change |f b n| ≤ 1
    rw [heq n hn]
    omega

/-- Once the smaller degrees are exact, the top coefficient needs no further
hypothesis. There is at least one row of weight N, and a unit change suffices. -/
private lemma finishLast (N : ℕ) (hN : 0 < N)
    (x : ℕ → ℕ → ℤ) (hx : ∀ k m, x k m = 1 ∨ x k m = -1)
    (b : ℕ → ℤ)
    (hb : ∀ j ≤ N, |b j| ≤ (((Finset.Icc 1 N).filter (fun k => k*(N/k) = j)).card : ℤ))
    (hc : let C := signedCoeff (fun k m => if k ∈ Finset.Icc 1 N ∧ m = N/k then 0 else x k m)
          ∀ n ≤ N, let e := |C n + ∑ j ∈ Finset.range (n+1), b j * C (n-j)|
                   e ≤ (Fintype.card (Nat.Partition n) : ℤ) % 2 ∧
                   (n < N → e = (Fintype.card (Nat.Partition n) : ℤ) % 2)) :
    ∃ y : ℕ → ℕ → ℤ, (∀ k m, y k m = 1 ∨ y k m = -1) ∧ ∀ n ≤ N, |signedCoeff y n| ≤ 1 := by
  let C := signedCoeff (fun k m => if k ∈ Finset.Icc 1 N ∧ m = N/k then 0 else x k m)
  let t := C N + ∑ j ∈ Finset.range N, b j * C (N-j)
  let D := (Finset.Icc 1 N).filter (fun k => k*(N/k) = N)
  have hd : 0 < D.card := by
    apply Finset.card_pos.mpr
    exact ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hN,le_rfl⟩, by rw [Nat.div_self hN,mul_one]⟩⟩
  let p := (Fintype.card (Nat.Partition N) : ℤ) % 2
  have hp : p = 0 ∨ p = 1 := by unfold p; omega
  have h0 : C 0 = 1 := zeroCoeff _
  have ht : |t + b N| ≤ p := by
    have h := (hc N le_rfl).1
    change |C N + ∑ j ∈ Finset.range (N+1), b j * C (N-j)| ≤ p at h
    rwa [Finset.sum_range_succ,Nat.sub_self,h0,mul_one,← add_assoc] at h
  have hbn : |b N| ≤ (D.card : ℤ) := hb N le_rfl
  obtain ⟨a,ha,heq⟩ : ∃ a : ℤ, |a| ≤ (D.card : ℤ) ∧ |t+a| = p := by
    by_cases h : |t+b N| = p
    · exact ⟨b N,hbn,h⟩
    have hz : t+b N = 0 := by
      have := abs_nonneg (t+b N)
      have : |t+b N| = 0 := by omega
      exact abs_eq_zero.mp this
    have hone : p = 1 := by rw [hz,abs_zero] at h; omega
    rw [abs_le] at hbn
    by_cases hsign : 0 < b N
    · refine ⟨b N - 1, abs_le.mpr (by omega), ?_⟩
      rw [show t + (b N - 1) = -1 by omega,hone]
      norm_num
    · refine ⟨b N + 1, abs_le.mpr (by omega), ?_⟩
      rw [show t + (b N + 1) = 1 by omega,hone,abs_one]
  let b' := fun j => if j = N then a else b j
  have hsum : ∀ l ≤ N, (∑ j ∈ Finset.range l, b' j * C (l-1-j)) =
      ∑ j ∈ Finset.range l, b j * C (l-1-j) := by
    intro l hl
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    simp only [b',if_neg (show j ≠ N by omega)]
  apply exactLift N x hx b'
  · intro j hj
    by_cases h : j = N
    · subst j
      simpa only [b',if_pos rfl] using ha
    · simpa only [b',if_neg h] using hb j hj
  · intro _ n hn
    change |C n + ∑ j ∈ Finset.range (n+1), b' j * C (n-j)| = _
    rcases hn.lt_or_eq with hn' | rfl
    · have ht' := hsum (n+1) hn'
      rw [Nat.add_sub_cancel] at ht'
      rw [ht']
      exact (hc n hn).2 hn'
    · rw [Finset.sum_range_succ, Nat.sub_self,h0,mul_one,← add_assoc]
      have hch : ∑ j ∈ Finset.range n, b' j * C (n-j) =
          ∑ j ∈ Finset.range n, b j * C (n-j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [b',if_neg (Finset.mem_range.mp hj).ne]
      rw [hch]
      simpa only [b',if_pos rfl] using heq

/-- Necessity of the exact finite test. -/
lemma project (N : ℕ) (x : ℕ → ℕ → ℤ) (hx : ∀ k m, x k m = 1 ∨ x k m = -1)
    (hflat : ∀ n ≤ N, |signedCoeff x n| ≤ 1) :
    ∃ b : ℕ → ℤ,
      (∀ j ≤ N, |b j| ≤ (((Finset.Icc 1 N).filter (fun k => k*(N/k) = j)).card : ℤ)) ∧
      let C := signedCoeff (fun k m => if k ∈ Finset.Icc 1 N ∧ m = N/k then 0 else x k m)
      ∀ n ≤ N, |C n + ∑ j ∈ Finset.range (n+1), b j * C (n-j)| =
        (Fintype.card (Nat.Partition n) : ℤ) % 2 := by
  let z := fun k m => if k ∈ Finset.Icc 1 N ∧ m = N/k then 0 else x k m
  let s := fun k => x k (N/k)
  let A := fun j => (Finset.Icc 1 N).filter (fun k => k*(N/k) = j)
  let b := fun j => ∑ k ∈ A j, s k
  refine ⟨b, ?_, ?_⟩
  · intro j _
    have h : ∀ k, |s k| = 1 := by
      intro k
      unfold s
      rcases hx k (N/k) with h | h <;> simp [h]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (by simp [h,A])
  intro _ n hn
  have hr : (fun k m => if k ∈ Finset.Icc 1 N ∧ m = N/k then s k else z k m) = x := by
    funext k m
    by_cases h : k ∈ Finset.Icc 1 N ∧ m = N/k
    · rw [if_pos h,h.2]
    · simp only [if_neg h,z]
  have hs := simultaneous N z s (fun k hk => if_pos ⟨hk,rfl⟩)
    (Finset.Icc 1 N) (Finset.Subset.refl _) n hn
  rw [hr,mergeSlots N z s b (fun _ _ => rfl) n hn] at hs
  change |signedCoeff z n + _| = _
  rw [← hs]
  have h := signedParity x hx n
  unfold Int.ModEq at h
  have hf := abs_le.mp (hflat n hn)
  rcases le_total 0 (signedCoeff x n) with h' | h'
  · rw [abs_of_nonneg h']
    omega
  · rw [abs_of_nonpos h']
    omega

private lemma finiteStep (h1 : H1) (h2 : H2) (N : ℕ) (hN : 0 < N)
    (h : ∃ y : ℕ → ℕ → ℤ, (∀ k m, y k m = 1 ∨ y k m = -1) ∧ ∀ n ≤ N-1, |signedCoeff y n| ≤ 1) :
    ∃ y : ℕ → ℕ → ℤ, (∀ k m, y k m = 1 ∨ y k m = -1) ∧ ∀ n ≤ N, |signedCoeff y n| ≤ 1 := by
  let fits := fun t : ℕ =>
    ∃ (x : ℕ → ℕ → ℤ) (b : ℕ → ℤ),
      (∀ k m, x k m = 1 ∨ x k m = -1) ∧
      (∀ j ≤ N, |b j| ≤ (((Finset.Icc 1 N).filter (fun k => k*(N/k) = j)).card : ℤ)) ∧
      let C := signedCoeff (fun k m => if k ∈ Finset.Icc 1 N ∧ m = N/k then 0 else x k m)
      ∀ n ≤ N, let e := |C n + ∑ j ∈ Finset.range (n+1), b j * C (n-j)|
               e ≤ (Fintype.card (Nat.Partition n) : ℤ) % 2 ∧
               (n < t → e = (Fintype.card (Nat.Partition n) : ℤ) % 2)
  have hf : ∀ t ≤ N, fits t := by
    intro t
    induction t with
    | zero =>
      obtain ⟨x,b,hx,hb,hc⟩ := h1 N hN h
      exact fun _ => ⟨x,b,hx,hb,fun n hn => ⟨hc n hn,fun h => False.elim (Nat.not_lt_zero _ h)⟩⟩
    | succ t ih =>
      intro ht
      have ht' : t ≤ N := by omega
      have hi := ih (by omega)
      by_cases hrestore : N < t+t ∧ (Fintype.card (Nat.Partition t) : ℤ) % 2 = 1
      · exact h2 N hN t ht hrestore.1 hrestore.2 hi
      obtain ⟨x,b,hx,hb,hc⟩ := hi
      refine ⟨x,b,hx,hb,?_⟩
      intro C n hn e
      refine ⟨(hc n hn).1, fun hlt => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | rfl
      · exact (hc n hn).2 hlt'
      have he := (hc n hn).1
      change e ≤ _ at he
      have hnonneg : 0 ≤ e := abs_nonneg _
      by_cases hpar : (Fintype.card (Nat.Partition n) : ℤ) % 2 = 1
      · have low : n+n ≤ N := le_of_not_gt fun ha => hrestore ⟨ha,hpar⟩
        have hzero (j : ℕ) (hj : j ≤ n) : b j = 0 := by
          have ha : (Finset.Icc 1 N).filter (fun k => k*(N/k) = j) = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro k hk
            obtain ⟨hk,hj'⟩ := Finset.mem_filter.mp hk
            have := high hk
            omega
          have := hb j (hj.trans hn)
          rw [ha,Finset.card_empty,Nat.cast_zero,abs_nonpos_iff] at this
          exact this
        have hsum : (∑ j ∈ Finset.range (n+1), b j * C (n-j)) = 0 := by
          exact Finset.sum_eq_zero fun j hj =>
            by rw [hzero j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),zero_mul]
        have hcx : C n = signedCoeff x n := by
          unfold C signedCoeff
          refine Finset.sum_congr rfl fun p _ => Finset.prod_congr rfl fun k _ => if_neg ?_
          rintro ⟨hk,hkm⟩
          have := part_bound p k
          rw [hkm] at this
          have := high hk
          omega
        have hnz : signedCoeff x n ≠ 0 := by
          have := signedParity x hx n
          unfold Int.ModEq at this
          omega
        have heq : e = |signedCoeff x n| := by simp only [e,hsum,add_zero,hcx]
        have hpos := abs_pos.mpr hnz
        omega
      · omega
  obtain ⟨x,b,hx,hb,hc⟩ := hf N le_rfl
  exact finishLast N hN x hx b hb hc

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_dividing_up_the_unrestricted_partitions.main := by
  intro h1 h2
  have hall : ∀ N : ℕ, ∃ y : ℕ → ℕ → ℤ, (∀ k m, y k m = 1 ∨ y k m = -1) ∧
      ∀ n ≤ N, |signedCoeff y n| ≤ 1 := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · refine ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, ?_⟩
        intro n hn
        rw [Nat.eq_zero_of_le_zero hn,zeroCoeff]
        simp
      · exact finiteStep h1 h2 N hN (ih (N-1) (by omega))
  let sign := fun b : Bool => if b then (-1:ℤ) else 1
  let A := fun N : ℕ => {s : ℕ → ℕ → Bool |
    ∀ n ≤ N, |signedCoeff (fun k m => sign (s k m)) n| ≤ 1}
  have hclosed (N : ℕ) : IsClosed (A N) := by
    have hct (n : ℕ) :
        Continuous (fun s : ℕ → ℕ → Bool => signedCoeff (fun k m => sign (s k m)) n) := by
      unfold signedCoeff
      refine continuous_finsetSum _ fun p _ => continuous_finsetProd _ fun k _ => ?_
      have hr : Continuous (fun s : ℕ → ℕ → Bool => s k) := continuous_apply k
      have hm : Continuous (fun r : ℕ → Bool => r (p.parts.count k)) := continuous_apply _
      exact (continuous_of_discreteTopology (f := sign)).comp (hm.comp hr)
    have hset : A N = ⋂ n, ⋂ (_ : n ≤ N),
        (fun s : ℕ → ℕ → Bool => signedCoeff (fun k m => sign (s k m)) n) ⁻¹' {z | |z| ≤ 1} := by
      ext s
      simp [A]
    rw [hset]
    exact isClosed_iInter fun n => isClosed_iInter fun _ => (isClosed_discrete _).preimage (hct n)
  have hne (N : ℕ) : (A N).Nonempty := by
    obtain ⟨x,hx,hs⟩ := hall N
    let s := fun k m => decide (x k m = -1)
    have heq : (fun k m => sign (s k m)) = x := by
      funext k m
      rcases hx k m with h | h <;> simp [s,sign,h]
    refine ⟨s,fun n hn => ?_⟩
    rw [heq]
    exact hs n hn
  obtain ⟨s,hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    A (fun N _ h n hn => h n (hn.trans (Nat.le_succ N))) hne ((hclosed 0).isCompact) hclosed
  refine ⟨fun k m => sign (s k m),fun k m => ?_,fun n => Set.mem_iInter.mp hs n n le_rfl⟩
  cases h : s k m <;> simp [sign,h]

end OMA.R_opg_dividing_up_the_unrestricted_partitions_R3
