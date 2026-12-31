import OMAReductions.R_mo_249345_c2_R1

-- Step mo-249345-c2.R1.H4, hypothesis H4 of reduction mo-249345-c2.R1
-- Credit: @nikcron
-- Source: https://www.alphaxiv.org/pdf/2612.makespan-quadratic-load-minimizers
-- The gap argument and the light-row count adapt Sections 2, 3 and 7.

/-
Write the peak as 7k. A column is a bin of capacity strictly
below 6k. Assume that no assignment of cells has lower cost.
Any nonnegative price function with bounded column total that
overcharges the marked row forces a deficit on another row.
We exclude these deficits by exchanging packets of jobs.

The six-job case uses a rounded score and subset gaps.
The five-job case distinguishes the size of the largest packet
and uses a common light row. The lemma only_four combines them.
For four jobs sorted as a ≤ b ≤ c ≤ d, the main implications are
  balance_done   b+k < c or c+k < d
  unit_result    c ≤ b+k and 7d < 22k
  middle_done    contradiction in the remaining region.
In this last part the assignments act on the peak, a deficient
row and a light row. The lemma restore_tail handles small jobs.
Every price table and every reassignment is checked below.
-/

open Finset
namespace PeakRows

lemma crossing_gain (H U t x z : ℤ)
    (hx : 0 < x) (hxz : x ≤ z) (hz : t + z < H) (hu : t ≤ U + x - z) :
    (H-x)^2 + (U+x-z)^2 + (t+z)^2 < H^2 + U^2 + t^2 := by
  have a : 0 < x * (H-(t+z)) := mul_pos hx (sub_pos.mpr hz)
  have b : 0 ≤ (z-x) * (U+x-z-t) :=
    mul_nonneg (sub_nonneg.mpr hxz) (sub_nonneg.mpr hu)
  linarith only [a,b]

lemma price_contradiction {ι : Type} [Fintype ι] (A : ι → ι → ℕ)
    (p : ℕ → ℕ) (v : ℕ) (b : ι)
    (hc : ∀ j, (∑ i, p (A i j)) ≤ v)
    (hr : ∀ i, v ≤ ∑ j, p (A i j)) (hb : v < ∑ j, p (A b j)) : False := by
  have h := sum_lt_sum (s:=univ) (fun i _ => hr i) ⟨b,mem_univ _,hb⟩
  rw [sum_comm] at h
  exact not_lt_of_ge (sum_le_sum (fun j _ => hc j)) h

/-- Exchange a packet P from b for a packet Q from u and send a
disjoint packet Z from u to the third machine w. -/
lemma reroute {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    {b u w : ι} (hbu : b ≠ u) (hbw : b ≠ w) (huw : u ≠ w)
    (P Q Z : Finset ι) (hd : Disjoint Q Z) :
    let R i := ∑ t, A i t
    let p := ∑ t ∈ P, A b t
    let q := ∑ t ∈ Q, A u t
    let z := ∑ t ∈ Z, A u t
    R b ^ 2 + R u ^ 2 + R w ^ 2 ≤
      (R b - p + q)^2 + (R u - (q + z) + p)^2 + (R w + z)^2 := by
  intro R p q z
  let f (i j : ι) := if i = b then (if j ∈ P then u else b) else
    if i = u then (if j ∈ Q then b else if j ∈ Z then w else u) else i
  let G (i y) := ∑ j, if f i j = y then A i j else 0
  let V (y) := ∑ i, G i y
  have E (y : ι) : V y = G b y + G u y + if y ≠ b ∧ y ≠ u then R y else 0 := by
    unfold V
    rw [← add_sum_erase _ _ (mem_univ b),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hbu.symm,mem_univ _⟩), ← add_assoc]
    congr 1
    calc
      _ = ∑ i ∈ (univ.erase b).erase u, if i = y then R i else 0 := by
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨iu,ib⟩ := mem_erase.mp hi
        simp [G,f,iu,(mem_erase.mp ib).1,R,sum_ite_irrel]
      _ = _ := by simp [and_comm]
  have p' : p = ∑ j, if j ∈ P then A b j else 0 := by
    rw [← sum_filter]; simp [p]
  have q' : q = ∑ j, if j ∈ Q then A u j else 0 := by
    rw [← sum_filter]; simp [q]
  have z' : z = ∑ j, if j ∈ Z then A u j else 0 := by
    rw [← sum_filter]; simp [z]
  have gbb : G b b + p = R b := by
    unfold G R
    rw [p',← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j ∈ P <;> simp [f,h,hbu.symm]
  have gbu : G b u = p := by
    unfold G
    rw [p']
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j ∈ P <;> simp [f,h,hbu]
  have gub : G u b = q := by
    unfold G
    rw [q']
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j ∈ Q <;> by_cases ht : j ∈ Z <;> simp [f,h,ht,hbu.symm,hbw.symm]
  have guu : G u u + (q + z) = R u := by
    unfold G R
    rw [q',z',← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j ∈ Q
    · have hnot := disjoint_left.mp hd h
      simp [f,h,hnot,hbu.symm,hbu]
    · by_cases ht : j ∈ Z <;> simp [f,h,ht,hbu.symm,huw.symm]
  have gbw : G b w = 0 := by
    exact sum_eq_zero fun j _ => by by_cases h : j ∈ P <;> simp [f,h,hbw,huw]
  have guw : G u w = z := by
    unfold G
    rw [z']
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j ∈ Q
    · have hnot := disjoint_left.mp hd h
      simp [f,h,hnot,hbu.symm,hbw]
    · by_cases ht : j ∈ Z <;> simp [f,h,ht,hbu.symm,huw]
  have vb : V b = R b - p + q := by rw [E,gub]; simp; omega
  have vu : V u = R u - (q + z) + p := by rw [E,gbu]; simp; omega
  have vw : V w = R w + z := by simp [E,hbw.symm,huw.symm,gbw,guw,add_comm]
  have other : (∑ i ∈ ((univ.erase b).erase u).erase w, (V i)^2) =
      ∑ i ∈ ((univ.erase b).erase u).erase w, (R i)^2 := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨iw,iu,ib,_⟩ := (show i ≠ w ∧ i ≠ u ∧ i ≠ b ∧ i ∈ univ by
      simpa only [mem_erase] using hi)
    have h1 : G b i = 0 := sum_eq_zero fun j _ => by
      by_cases h : j ∈ P <;> simp [f,h,iu.symm,ib.symm]
    have h2 : G u i = 0 := sum_eq_zero fun j _ => by
      by_cases h : j ∈ Q <;> by_cases ht : j ∈ Z <;>
        simp [f,h,ht,iu.symm,ib.symm,iw.symm,hbu.symm]
    simp [E,ib,iu,h1,h2]
  have opt : (∑ i, (R i)^2) ≤ ∑ y, (V y)^2 := ho f
  have um : u ∈ univ.erase b := mem_erase.mpr ⟨hbu.symm,mem_univ _⟩
  have wm : w ∈ (univ.erase b).erase u :=
    mem_erase.mpr ⟨huw.symm,mem_erase.mpr ⟨hbw.symm,mem_univ _⟩⟩
  rw [← add_sum_erase _ _ (mem_univ b), ← add_sum_erase _ _ um, ← add_sum_erase _ _ wm,
    ← add_sum_erase _ (fun i => (V i)^2) (mem_univ b),
    ← add_sum_erase _ (fun i => (V i)^2) um,
    ← add_sum_erase _ (fun i => (V i)^2) wm, other,vb,vu,vw] at opt
  omega

lemma no_pair_gain {H U t p q : ℕ} (hp : p ≤ H) (hq : q ≤ U) (hlt : q < p)
    (ho : H^2 + U^2 + t^2 ≤ (H-p+q)^2 + (U-(q+0)+p)^2 + (t+0)^2) :
    H + q ≤ U + p := by
  simp only [add_zero] at ho
  by_contra! h
  zify [hp,hq] at h ho hlt
  nlinarith only [ho,mul_pos (sub_pos.mpr hlt) (sub_pos.mpr h)]

lemma third_gain {H U t p q z : ℕ} (hp : p ≤ H) (hq : q+z ≤ U)
    (hlt : q < p) (hstop : H + q ≤ U + p) (hz : t+z < H) (hcross : p ≤ q+z)
    (ho : H^2 + U^2 + t^2 ≤ (H-p+q)^2 + (U-(q+z)+p)^2 + (t+z)^2) : False := by
  zify [hp,hq] at hlt hstop hz hcross ho
  have g := crossing_gain H U t ((p:ℤ)-q) z (by omega) (by omega) hz (by omega)
  linarith only [g,ho]

/-- The gap argument works for any two rows when all omitted
jobs fit strictly inside the difference from a third row. -/
lemma core_gap_above {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (A : ι → ι → ℕ)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    {b u w v : ι} (hbu : b ≠ u) (hbv : b ≠ v) (huv : u ≠ v)
    (hg : (∑ j, A w j) + k < ∑ j, A b j)
    (P X : Finset ι) (hX : X ⊆ univ.filter (fun j => k < A u j))
    (hsmall : (∑ t ∈ X, A u t) < ∑ t ∈ P, A b t) :
    (∑ t, A b t) + (∑ t ∈ X, A u t) ≤
      (∑ t ∈ univ.filter (fun j => k < A u j), A u t) + ∑ t ∈ P, A b t := by
  classical
  let R (i) := ∑ t, A i t
  change R w + k < R b at hg
  let p := ∑ t ∈ P, A b t
  let C := univ.filter (fun j => k < A u j)
  let F := (univ : Finset (Finset ι)).filter
    (fun Y => X ⊆ Y ∧ (∑ t ∈ Y, A u t) < p)
  have ex : X ∈ F := mem_filter.mpr ⟨mem_univ _,Subset.rfl,hsmall⟩
  obtain ⟨Q,hQ,best⟩ := exists_max_image F Finset.card ⟨X,ex⟩
  obtain ⟨hx,hq⟩ := (mem_filter.mp hQ).2
  let q := ∑ t ∈ Q, A u t
  change q < p at hq
  have le (i : ι) (Z : Finset ι) : (∑ j ∈ Z, A i j) ≤ R i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  have stop : R b + q ≤ R u + p := by
    have h := reroute A ho hbu hbv huv P Q ∅ (disjoint_empty_right _)
    simp only [sum_empty] at h
    exact no_pair_gain (le b P) (le u Q) hq h
  by_cases cover : univ \ C ⊆ Q
  · have dis : Disjoint X (univ \ C) := disjoint_left.mpr fun t ht h =>
      (mem_sdiff.mp h).2 (hX ht)
    have below : (∑ t ∈ X, A u t) + (∑ t ∈ univ \ C, A u t) ≤ q := by
      rw [← sum_union dis]
      exact sum_le_sum_of_subset_of_nonneg (union_subset hx cover) fun _ _ _ => Nat.zero_le _
    have eq : (∑ t ∈ univ \ C, A u t) + (∑ t ∈ C, A u t) = R u :=
      sum_sdiff (subset_univ _)
    change R b + _ ≤ (∑ t ∈ C, A u t) + p
    omega
  · obtain ⟨a,ha,haq⟩ := not_subset.mp cover
    have small : A u a ≤ k := by
      have := (mem_sdiff.mp ha).2
      simpa [C] using this
    have full : p ≤ q + A u a := by
      by_contra! h
      have mem : insert a Q ∈ F := by
        refine mem_filter.mpr ⟨mem_univ _,hx.trans (subset_insert _ _),?_⟩
        rw [sum_insert haq,add_comm]
        exact h
      have plus := best _ mem
      rw [card_insert_of_notMem haq] at plus
      omega
    have hbw : b ≠ w := by intro e; subst w; omega
    have huw : u ≠ w := by
      intro e
      rw [← e] at hg
      omega
    have dis : Disjoint Q {a} := disjoint_singleton_right.mpr haq
    have add : q + A u a ≤ R u := by
      have := le u (insert a Q)
      rw [sum_insert haq,add_comm] at this
      exact this
    have h := reroute A ho hbu hbw huw P Q {a} dis
    simp only [sum_singleton] at h
    exact False.elim (third_gain (t:=R w) (le b P) add hq stop
      (by omega) full h)

/-- Retain just the jobs larger than k. If two complementary marked
packets strictly dominate a split of this core, transfer jobs until one
further job crosses the marked load. A minimum machine can absorb that job.
This is the core argument of Section 2 in the 29/24 makespan paper. -/
lemma core_gap {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (A : ι → ι → ℕ)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    {b u w v : ι} (hbu : b ≠ u) (hbv : b ≠ v) (huv : u ≠ v)
    (hb : (∑ j, A b j) = 7*k) (hw : (∑ j, A w j) < 6*k)
    (P X : Finset ι) (hX : X ⊆ univ.filter (fun j => k < A u j))
    (hsmall : (∑ t ∈ X, A u t) < ∑ t ∈ P, A b t) :
    (∑ t, A b t) + (∑ t ∈ X, A u t) ≤
      (∑ t ∈ univ.filter (fun j => k < A u j), A u t) + ∑ t ∈ P, A b t := by
  exact core_gap_above A ho hbu hbv huv (k:=k) (w:=w) (by omega) P X hX hsmall

-- The six-job case.

/-- Dual-feasible rounding at capacity 6k. For an item x choose one
of the two integers on either side of 6x/(7k). The two linear upper
bounds on the resulting score suffice for *every* column. -/
lemma scores_exist (k : ℕ) (hk : 0 < k) :
    ∃ p : ℕ → ℕ, (∀ x ≤ k, p x = 0) ∧
      (∀ x, ∃ a : ℕ, p x ≤ 6*(k*a) ∧ p x + k*a ≤ 6*x) ∧
      ∀ x, k < x → ∀ r : ℕ, 6*(k*r) ≤ p x ∨ 6*x ≤ p x + k*r := by
  let f (x : ℕ) := 6*x / (7*k)
  let d (x : ℕ) := 6*x % (7*k)
  let p (x : ℕ) := if k < x then 6*(k*f x) + (d x-k) else 0
  have E (x) : d x + 7*(k*f x) = 6*x := by
    simpa only [f,d,mul_assoc] using Nat.mod_add_div (6*x) (7*k)
  refine ⟨p,fun x hx => if_neg (not_lt.mpr hx),?_,?_⟩
  · intro x
    by_cases h : k < x
    · have hmod : d x < 7*k := Nat.mod_lt _ (by omega)
      have := E x
      simp only [p,if_pos h]
      by_cases e : d x ≤ k
      · exact ⟨f x,by omega,by omega⟩
      · refine ⟨f x + 1,?_⟩
        rw [Nat.mul_succ]
        omega
    · exact ⟨0,by simp [p,h]⟩
  · intro x h r
    simp only [p,if_pos h]
    rcases le_or_gt r (f x) with hr | hr
    · left
      have := Nat.mul_le_mul_left k hr
      omega
    · right
      have he := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hr)
      rw [Nat.mul_succ] at he
      have := E x
      omega

lemma bin_score {ι : Type} [Fintype ι] {k : ℕ} (p : ℕ → ℕ)
    (hu : ∀ x, ∃ a : ℕ, p x ≤ 6*(k*a) ∧ p x + k*a ≤ 6*x)
    (x : ι → ℕ) (h : (∑ i, x i) < 6*k) : (∑ i, p (x i)) ≤ 30*k := by
  choose a ha hb using fun i => hu (x i)
  have f := sum_le_sum (s:=univ) (fun i _ => ha i)
  have g := sum_le_sum (s:=univ) (fun i _ => hb i)
  rw [← mul_sum, ← mul_sum] at f
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at g
  rcases le_or_gt (∑ i, a i) 5 with e | e
  · have := Nat.mul_le_mul_left k e
    omega
  · have := Nat.mul_le_mul_left k (show 6 ≤ ∑ i, a i from e)
    omega

lemma cell_bounds {k x : ℕ} (hk : 0 < k) (p : ℕ → ℕ)
    (hl : ∀ x, k < x → ∀ r : ℕ, 6*(k*r) ≤ p x ∨ 6*x ≤ p x + k*r)
    (hx : k < x) :
    5*k < p x ∧ 6*(k*(6*x/(7*k))) ≤ p x ∧
    6*x ≤ p x + k*(6*x/(7*k)) + k ∧ 5*(k*(x/k)) ≤ p x := by
  let r := 6*x/(7*k)
  have e : 7*(k*r) ≤ 6*x := by
    rw [← mul_assoc]
    exact Nat.mul_div_le _ _
  have f : 6*x < 7*(k*r) + 7*k := by
    have := Nat.mod_add_div (6*x) (7*k)
    have := Nat.mod_lt (6*x) (show 0 < 7*k by omega)
    rw [← mul_assoc]
    unfold r
    omega
  refine ⟨?_,?_,?_,?_⟩
  · have := hl x hx 1
    omega
  · change 6*(k*r) ≤ p x
    have := hl x hx r
    omega
  · change 6*x ≤ p x + k*r + k
    have h := hl x hx (r+1)
    rw [Nat.mul_succ] at h
    omega
  · have := Nat.mul_div_le x k
    have := hl x hx (x/k)
    omega

/-- If every partial sum stays g below the next multiple of h, and
two such remainders cannot carry, rounding down is additive. -/
lemma no_carry {ι : Type} [DecidableEq ι] (s : Finset ι) (x : ι → ℕ)
    {g h N : ℕ} (hh : 0 < h) (hg : h < 2*g)
    (ht : (∑ i ∈ s, x i) + g = h*N)
    (avoid : ∀ t ⊆ s, ∀ a : ℕ, (∑ i ∈ t, x i) < h*a → (∑ i ∈ t, x i) + g ≤ h*a) :
    N ≤ (∑ i ∈ s, x i / h) + 1 := by
  have bound (t : Finset ι) (sub : t ⊆ s) :
      (∑ i ∈ t, x i) + g ≤ h*((∑ i ∈ t, x i / h)+1) := by
    induction t using Finset.induction_on with
    | empty => apply avoid _ sub; simp [hh]
    | @insert a t ha ih =>
      have hsub := insert_subset_iff.mp sub
      have one : x a + g ≤ h*(x a/h+1) := by
        have hnext : x a < h*(x a/h+1) := by
          rw [Nat.mul_succ]
          have := Nat.mod_add_div (x a) h
          have := Nat.mod_lt (x a) hh
          omega
        simpa using avoid {a} (singleton_subset_iff.mpr hsub.1) (x a/h+1) (by simpa using hnext)
      have e := ih hsub.2
      apply avoid _ sub
      rw [sum_insert ha,sum_insert ha,Nat.mul_succ,mul_add]
      rw [Nat.mul_succ] at e one
      omega
  have h := bound s Subset.rfl
  rw [ht] at h
  exact Nat.le_of_mul_le_mul_left h hh

/-- A deficient score forces a large gap below the marked row.
The only profiles near the borderline have exactly five small entries. -/
lemma deficient {ι : Type} [DecidableEq ι] (S : Finset ι) (x : ι → ℕ)
    {k g : ℕ} (hk : 0 < k) (p : ℕ → ℕ)
    (hl : ∀ a, k < a → ∀ r : ℕ, 6*(k*r) ≤ p a ∨ 6*a ≤ p a + k*r)
    (hx : ∀ i ∈ S, k < x i)
    (ht : (∑ i ∈ S, x i) + g = 7*k)
    (bad : (∑ i ∈ S, p (x i)) < 30*k) :
    k < 2*g ∧ (2*k < 3*g ∨
      S.card = 5 ∧ (∀ i ∈ S, 2*x i < 3*k) ∧ ∃ i ∈ S, 6*x i < 7*k) := by
  let f (i : ι) := 6*x i/(7*k)
  have bd (i) (hi : i ∈ S) := cell_bounds hk p hl (hx i hi)
  have cnt : S.card ≤ 5 := by
    have le : (∑ _i ∈ S, 5*k) ≤ ∑ i ∈ S, p (x i) :=
      sum_le_sum fun i hi => (bd i hi).1.le
    rw [sum_const,smul_eq_mul] at le
    by_contra! h
    have := Nat.mul_le_mul_right (5*k) (show 6 ≤ S.card from h)
    omega
  have rank : (∑ i ∈ S, f i) ≤ 4 := by
    have le : (∑ i ∈ S, 6*(k*f i)) ≤ ∑ i ∈ S, p (x i) :=
      sum_le_sum fun i hi => (bd i hi).2.1
    rw [← mul_sum, ← mul_sum] at le
    by_contra! h
    have := Nat.mul_le_mul_left k (show 5 ≤ ∑ i ∈ S, f i from h)
    omega
  have gross : (∑ i ∈ S, 6*x i) ≤ ∑ i ∈ S, (p (x i) + k*f i + k) :=
    sum_le_sum fun i hi => (bd i hi).2.2.1
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at gross
  have l1 := Nat.mul_le_mul_left k rank
  have l2 := Nat.mul_le_mul_right k cnt
  refine ⟨by omega,?_⟩
  by_cases large : 2*k < 3*g
  · exact Or.inl large
  have five : S.card = 5 := by
    by_contra h
    have := Nat.mul_le_mul_right k (show S.card ≤ 4 by omega)
    omega
  have four : (∑ i ∈ S, f i) = 4 := by
    by_contra h
    have := Nat.mul_le_mul_left k (show (∑ i ∈ S, f i) ≤ 3 by omega)
    omega
  refine Or.inr ⟨five,?_,?_⟩
  · let base (i) := 5*k+k*f i
    have lower (i) (hi : i ∈ S) : base i ≤ p (x i) := by
      have one := (bd i hi).1
      have two : 6*(k*f i) ≤ p (x i) := (bd i hi).2.1
      unfold base
      by_cases h : f i = 0
      · rw [h]; omega
      · have := Nat.mul_le_mul_left k (show 1 ≤ f i by omega)
        omega
    have total : ∑ i ∈ S, base i = 29*k := by
      unfold base
      rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, five, four]
      ring
    intro i hi
    have cost : p (x i) < 6*k + k*f i := by
      have rest : (∑ j ∈ S.erase i, base j) ≤ ∑ j ∈ S.erase i, p (x j) :=
        sum_le_sum fun j hj => lower j (mem_erase.mp hj).2
      rw [← add_sum_erase _ _ hi] at total bad
      change 5*k + k*f i + _ = _ at total
      omega
    have a : 6*(k*f i) ≤ p (x i) := (bd i hi).2.1
    have b : 6*x i ≤ p (x i) + k*f i + k := (bd i hi).2.2.1
    have one : f i ≤ 1 := by
      by_contra! h
      have := Nat.mul_le_mul_left k (show 2 ≤ f i from h)
      omega
    have := Nat.mul_le_mul_left k one
    omega
  · by_contra! h
    have le : (∑ _i ∈ S, 1) ≤ ∑ i ∈ S, f i :=
      sum_le_sum fun i hi => (Nat.le_div_iff_mul_le (by omega : 0 < 7*k)).mpr
        (by simpa using h i hi)
    simp [four,five] at le

lemma mean_order {ι : Type} [DecidableEq ι] (P U : Finset ι) (p : ι → ℕ)
    (hu : U ⊆ P) (h : ∀ i ∈ U, ∀ j ∈ P \ U, p i ≤ p j) :
    P.card * (∑ i ∈ U, p i) ≤ U.card * (∑ j ∈ P, p j) := by
  have cmp : (∑ i ∈ U, ∑ _j ∈ P \ U, p i) ≤ ∑ _i ∈ U, ∑ j ∈ P \ U, p j :=
    sum_le_sum fun i hi => sum_le_sum fun j hj => h i hi j hj
  simp only [sum_const, smul_eq_mul, ← mul_sum] at cmp
  have size := card_le_card hu
  have hcard : (P \ U).card + U.card = P.card := by
    rw [card_sdiff_of_subset hu]; omega
  have hs : (∑ j ∈ P \ U, p j) + ∑ j ∈ U, p j = ∑ j ∈ P, p j := sum_sdiff hu
  rw [← hcard, ← hs, add_mul, mul_add]
  omega

lemma switch {ι : Type} [DecidableEq ι] {P U : Finset ι} (p : ι → ℕ)
    (hu : U ⊆ P) {i j : ι} (hi : i ∈ U) (hj : j ∈ P \ U) :
    ∃ V ⊆ P, V.card = U.card ∧ (∑ t ∈ V, p t) + p i = (∑ t ∈ U, p t) + p j := by
  obtain ⟨jp,ju⟩ := mem_sdiff.mp hj
  have out : j ∉ U.erase i := fun h => ju (mem_erase.mp h).2
  refine ⟨insert j (U.erase i),insert_subset jp ((erase_subset i U).trans hu),?_,?_⟩
  · rw [card_insert_of_notMem out,card_erase_of_mem hi]
    have := card_pos.mpr ⟨i,hi⟩
    omega
  · rw [sum_insert out, ← add_sum_erase _ p hi]
    omega

/-- All exchanges of a fixed number of marked items change their total
by less than the forbidden gap. The arithmetic mean of those totals
therefore avoids the same open interval. -/
lemma mean_gap {ι : Type} [DecidableEq ι] {P : Finset ι} (p : ι → ℕ)
    {g x a : ℕ} (step : ∀ i ∈ P, ∀ j ∈ P, p j < p i + g)
    (avoid : ∀ U ⊆ P, x < (∑ i ∈ U, p i) → x + g ≤ ∑ i ∈ U, p i)
    (ha : a ≤ P.card)
    (low : P.card * x < a * (∑ i ∈ P, p i)) :
    P.card * (x+g) ≤ a * (∑ i ∈ P, p i) := by
  let L := P.powersetCard a
  let F := L.filter fun s => (∑ i ∈ s, p i) ≤ x
  have none : ¬ F.Nonempty := by
    intro ne
    obtain ⟨U,hu,best⟩ := exists_max_image F (fun s => ∑ i ∈ s, p i) ne
    obtain ⟨hu',hx⟩ := mem_filter.mp hu
    obtain ⟨sub,size⟩ := mem_powersetCard.mp hu'
    have rev (i) (hi : i ∈ U) (j) (hj : j ∈ P \ U) : p j ≤ p i := by
      obtain ⟨V,hv,hcard,eq⟩ := switch p sub hi hj
      have close := step i (sub hi) j (mem_sdiff.mp hj).1
      have bound : (∑ t ∈ V, p t) ≤ x := by
        by_contra! h
        have := avoid V hv h
        omega
      have good : V ∈ F := mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨hv,hcard.trans size⟩,bound⟩
      have compare : (∑ t ∈ V, p t) ≤ ∑ t ∈ U, p t := best V good
      omega
    have le : P.card * (∑ i ∈ P \ U, p i) ≤ (P \ U).card * (∑ i ∈ P, p i) := by
      refine mean_order P _ p sdiff_subset (fun j hj i hi => rev i ?_ j hj)
      by_contra h
      exact (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
    have card : (P \ U).card + a = P.card := by
      rw [card_sdiff_of_subset sub,size]; omega
    have eq : (∑ i ∈ P \ U, p i) + (∑ i ∈ U, p i) = ∑ i ∈ P, p i := sum_sdiff sub
    have eq' := congrArg (fun z => P.card * z) eq
    have card' := congrArg (fun z => z * (∑ i ∈ P, p i)) card
    rw [mul_add] at eq'
    rw [add_mul] at card'
    have := Nat.mul_le_mul_left P.card hx
    omega
  have high (U) (hu : U ∈ L) : x < ∑ i ∈ U, p i :=
    lt_of_not_ge fun h => none ⟨U,mem_filter.mpr ⟨hu,h⟩⟩
  obtain ⟨T,ts,tc⟩ := exists_subset_card_eq ha
  obtain ⟨U,hu,best⟩ := exists_min_image L (fun s => ∑ i ∈ s, p i)
    ⟨T, mem_powersetCard.mpr ⟨ts,tc⟩⟩
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hu
  rw [← size]
  refine le_trans (Nat.mul_le_mul_left _ (avoid U sub (high U hu))) (mean_order P U p sub ?_)
  intro i hi j hj
  obtain ⟨V,hv,hcard,eq⟩ := switch p sub hi hj
  have compare : (∑ i ∈ U, p i) ≤ ∑ i ∈ V, p i :=
    best V (mem_powersetCard.mpr ⟨hv,hcard.trans size⟩)
  omega

lemma light_sum {ι : Type} [DecidableEq ι] (p : ι → ℕ) {k : ℕ}
    (L : Finset ι) (hL : L.card = 5) (big : ℕ)
    (ht : (∑ i ∈ L, p i) + big = 7*k) (hp : ∀ i ∈ L, k < p i)
    {A : Finset ι} (ha : A ⊆ L) :
    A.card*k ≤ (∑ i ∈ A, p i) ∧ (∑ i ∈ A, p i) + big ≤ A.card*k + 2*k := by
  have bound (T : Finset ι) (sub : T ⊆ L) : T.card*k ≤ ∑ i ∈ T, p i := by
    simpa only [sum_const,smul_eq_mul] using
      sum_le_sum (s:=T) (fun i hi => (hp i (sub hi)).le)
  refine ⟨bound A ha,?_⟩
  have e : (∑ i ∈ L \ A, p i) + (∑ i ∈ A, p i) = ∑ i ∈ L, p i := sum_sdiff ha
  have card : (L \ A).card + A.card = 5 := by
    rw [card_sdiff_of_subset ha]
    have := card_le_card ha
    omega
  have le := bound (L \ A) sdiff_subset
  have h : (L \ A).card*k + A.card*k = 5*k := by rw [← add_mul,card]
  omega

/-- If one peak entry is near 2k, split the other five around
each intermediate multiple of k. The two bracketing subset sums
are closer together than the forbidden gap. -/
lemma skew_gap {ι : Type} [DecidableEq ι] (P S : Finset ι) (p x : ι → ℕ)
    {k g : ℕ} (card : P.card = 6) (hp : ∀ i ∈ P, k < p i)
    (hx : ∀ i ∈ S, k < x i) (tot : ∑ i ∈ P, p i = 7*k)
    (ht : (∑ i ∈ S, x i) + g = 7*k)
    (avoid : ∀ T ⊆ S, ∀ U ⊆ P, (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
      (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j)
    (l : ι) (hl : l ∈ P) (hbig : k + g ≤ p l) (hclose : 4*k < 2*p l + g)
    (T : Finset ι) (sub : T ⊆ S) (a : ℕ) (below : (∑ i ∈ T, x i) < k*a) :
    (∑ i ∈ T, x i) + g ≤ k*a := by
  let L := P.erase l
  have size : L.card = 5 := by simp [L,card_erase_of_mem hl,card]
  have E : (∑ i ∈ L, p i) + p l = 7*k := by rw [sum_erase_add _ _ hl,tot]
  have lower (i) (hi : i ∈ L) := hp i (mem_erase.mp hi).2
  have gk : g ≤ k := by
    have := (light_sum p L size (p l) E lower (Subset.rfl : L ⊆ L)).1
    rw [size] at this
    omega
  have le : (∑ i ∈ T, x i) ≤ ∑ i ∈ S, x i :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _
  by_cases high : 7 ≤ a
  · have := Nat.mul_le_mul_left k high
    omega
  by_cases endpt : a = 6
  · rw [endpt,mul_comm k 6] at below ⊢
    have miss : ¬ S ⊆ T := by
      intro hi
      have := sum_le_sum_of_subset_of_nonneg (f:=x) hi (fun _ _ _ => Nat.zero_le _)
      omega
    obtain ⟨i,hi,hout⟩ := not_subset.mp miss
    have h : (∑ t ∈ insert i T, x t) ≤ ∑ t ∈ S, x t :=
      sum_le_sum_of_subset_of_nonneg (insert_subset hi sub) fun _ _ _ => Nat.zero_le _
    rw [sum_insert hout] at h
    have := hx i hi
    omega
  by_cases first : a < 2
  · have ne : a = 1 := by
      by_contra hn
      rw [show a = 0 by omega,mul_zero] at below
      omega
    rw [ne,mul_one] at below ⊢
    rcases T.eq_empty_or_nonempty with h|⟨t,ht'⟩
    · simpa [h] using gk
    · have h : x t ≤ ∑ i ∈ T, x i :=
        single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) ht'
      have := hx t (sub ht')
      omega
  obtain ⟨A,hA,hca⟩ := exists_subset_card_eq (show a ≤ L.card by omega)
  obtain ⟨B,hB,hcb⟩ := exists_subset_card_eq (show a-2 ≤ L.card by omega)
  have no : l ∉ B := fun h => (mem_erase.mp (hB h)).1 rfl
  have boundA := light_sum p L size (p l) E lower hA
  have boundB := light_sum p L size (p l) E lower hB
  have rel : B.card*k + 2*k = k*a := by
    rw [← add_mul, show B.card+2 = a by omega, mul_comm]
  rw [hca, mul_comm a k] at boundA
  have hP : L ⊆ P := erase_subset _ _
  have gapA := avoid T sub A (hA.trans hP) (below.trans_le boundA.1)
  have hb : (∑ i ∈ T, x i) < ∑ i ∈ insert l B, p i := by rw [sum_insert no]; omega
  have gapB := avoid T sub (insert l B) (insert_subset hl (hB.trans hP)) hb
  rw [sum_insert no] at gapB
  omega

/-- Every possible retained row against six peak packets has score
at least 30k. In the first case round in units of k. In the second,
replace each fixed-size subset sum of the peak by its mean. -/
lemma six_score {ι : Type} [DecidableEq ι] (P S : Finset ι) (p x : ι → ℕ)
    {k g : ℕ} (hk : 0 < k) (card : P.card = 6) (hp : ∀ i ∈ P, k < p i)
    (hx : ∀ i ∈ S, k < x i) (tot : ∑ i ∈ P, p i = 7*k)
    (ht : (∑ i ∈ S, x i) + g = 7*k)
    (avoid : ∀ T ⊆ S, ∀ U ⊆ P, (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
      (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j)
    (v : ℕ → ℕ) (hl : ∀ a, k < a → ∀ r : ℕ, 6*(k*r) ≤ v a ∨ 6*a ≤ v a + k*r) :
    30*k ≤ ∑ i ∈ S, v (x i) := by
  by_contra! hbad
  obtain ⟨hg,hcases⟩ := deficient S x hk v hl hx ht hbad
  by_cases skew : ∃ l ∈ P, k+g ≤ p l
  · obtain ⟨l,hmem,hbig⟩ := skew
    have hclose : 4*k < 2*p l + g := by
      rcases hcases with h | ⟨five,small,_⟩
      · omega
      · have comp (i) (hi : i ∈ S) : x i + g ≤ p l := by
          have lt : x i < p l := by have := small i hi; omega
          simpa using avoid {i} (singleton_subset_iff.mpr hi) {l}
            (singleton_subset_iff.mpr hmem) (by simpa using lt)
        have lower := sum_le_sum (s:=S) comp
        rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, five] at lower
        omega
    have le := no_carry S x hk hg (N:=7) (by rw [ht, mul_comm])
      (skew_gap P S p x card hp hx tot ht avoid l hmem hbig hclose)
    have cost := sum_le_sum (s:=S) fun i hi => (cell_bounds hk v hl (hx i hi)).2.2.2
    rw [← mul_sum, ← mul_sum] at cost
    have := Nat.mul_le_mul_left k (show 6 ≤ ∑ i ∈ S, x i/k by omega)
    omega
  · push Not at skew
    have big : 2*k < 3*g := by
      rcases hcases with h | ⟨_,_,a,ha,small⟩
      · exact h
      · have below (i) (hi : i ∈ P) : p i ≤ x a := by
          by_contra! h
          have le : x a + g ≤ p i := by
            simpa using avoid {a} (singleton_subset_iff.mpr ha) {i}
              (singleton_subset_iff.mpr hi) (by simpa using h)
          have := hx a ha
          have := skew i hi
          omega
        have h := sum_le_sum (s:=P) below
        rw [tot,sum_const,smul_eq_mul,card] at h
        omega
    have step : ∀ i ∈ P, ∀ j ∈ P, p j < p i + g := by
      intro i hi j hj
      have := hp i hi
      have := skew j hj
      omega
    have grid (T : Finset ι) (hT : T ⊆ S) (a : ℕ)
        (lt : (∑ i ∈ T, 6*x i) < 7*k*a) :
        (∑ i ∈ T, 6*x i) + 6*g ≤ 7*k*a := by
      rw [← mul_sum] at lt ⊢
      by_cases h : a ≤ P.card
      · have low : P.card * (∑ i ∈ T, x i) < a * (∑ i ∈ P, p i) := by
          rw [card,tot,mul_comm a]; exact lt
        have bound := mean_gap p step (avoid T hT) h low
        rw [card,tot,mul_comm a,mul_add] at bound
        exact bound
      · have le : (∑ i ∈ T, x i) ≤ ∑ i ∈ S, x i :=
          sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => Nat.zero_le _
        have := Nat.mul_le_mul_left (7*k) (show 6 ≤ a by omega)
        omega
    have le := no_carry S (fun i => 6*x i) (h:=7*k) (g:=6*g) (N:=6)
      (by omega) (by omega) (by rw [← mul_sum]; omega) grid
    have cost := sum_le_sum (s:=S) fun i hi => (cell_bounds hk v hl (hx i hi)).2.1
    rw [← mul_sum, ← mul_sum] at cost
    have := Nat.mul_le_mul_left k (show 5 ≤ ∑ i ∈ S, 6*x i/(7*k) by omega)
    omega

/-- The entire six-entry case of the peak bound. -/
lemma no_six {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    (b : ι) {k : ℕ} (hk : 0 < k)
    (hc : ∀ j, (∑ i, A i j) < 6*k)
    (hm : ∀ i, (∑ j, A i j) ≤ 7*k)
    (hb : (∑ j, A b j) = 7*k)
    (hp : ∀ j, 0 < A b j → k < A b j)
    (num : (univ.filter fun j => 0 < A b j).card = 6)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2) : False := by
  let P := univ.filter (fun j => 0 < A b j)
  have size : P.card = 6 := num
  have heavy (i) (hi : i ∈ P) : k < A b i := hp i (mem_filter.mp hi).2
  have total : ∑ i ∈ P, A b i = 7*k := by
    rw [← hb]
    exact sum_subset (subset_univ _) fun j _ hj =>
      Nat.eq_zero_of_not_pos fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨w,hw⟩ : ∃ w, (∑ j, A w j) < 6*k := by
    by_contra! h
    have low := sum_le_sum (s:=univ) (fun i _ => h i)
    have high := sum_lt_sum (s:=univ) (fun j _ => (hc j).le) ⟨b,mem_univ _,hc b⟩
    rw [sum_comm] at high
    exact (not_lt.mpr low) high
  obtain ⟨v,_,hu,hl⟩ := scores_exist k hk
  have peak : 30*k < ∑ j, v (A b j) := by
    have le : (∑ _j ∈ P, (5*k+1)) ≤ ∑ j ∈ P, v (A b j) :=
      sum_le_sum fun i hi => Nat.succ_le_of_lt (cell_bounds hk v hl (heavy i hi)).1
    rw [sum_const,smul_eq_mul,size] at le
    exact lt_of_lt_of_le (by omega : 30*k < ∑ j ∈ P, v (A b j))
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))
  refine price_contradiction A v (30*k) b (fun j => bin_score v hu (fun i => A i j) (hc j))
    ?_ peak
  intro u
  by_cases hu' : b = u
  · subst u; exact peak.le
  obtain ⟨c,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b,u} : Finset ι).card < P.card by
      have := card_le_two (a:=b) (b:=u)
      omega)
  simp only [mem_insert,mem_singleton,not_or] at out
  let S := univ.filter fun j => k < A u j
  let g := 7*k - ∑ j ∈ S, A u j
  have ht : (∑ j ∈ S, A u j) + g = 7*k := by
    have le : (∑ j ∈ S, A u j) ≤ ∑ j, A u j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    exact Nat.add_sub_of_le (le.trans (hm u))
  refine le_trans (six_score P S (A b) (A u) hk size heavy
    (fun i hi => (mem_filter.mp hi).2) total ht ?_ v hl)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _)
  intro T hT U _ smaller
  have h := core_gap A ho hu' (Ne.symm out.1) (Ne.symm out.2) hb hw U T hT smaller
  change _ ≤ (∑ i ∈ S, A u i) + _ at h
  omega

/-- Large jobs take a full column in the accounting. No other job
above the complementary threshold fits with them. This is the clean
row count of Section 7 of the 29/24 paper, for a general threshold. -/
lemma light_row {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    (b : ι) {k h e : ℕ} (hk : 0 < k)
    (hc : ∀ j, (∑ i, A i j) < 6*k)
    (he : h+e = 6*k) (hl : 5*k < h)
    (hb : (∑ j, A b j) = 7*k)
    (hp : ∀ j, 0 < A b j → k < A b j ∧ A b j < h) :
    ∃ i, (∀ j, A i j < h) ∧ (∑ j ∈ univ.filter (fun j => e < A i j), A i j) < 6*k := by
  let v (x : ℕ) := if x ≤ e then 0 else if h ≤ x then 6*k else x
  have peak : 6*k < ∑ j, v (A b j) := by
    have eq (j) : v (A b j) = A b j := by
      unfold v
      by_cases pos : 0 < A b j
      · obtain ⟨le,lt⟩ := hp j pos
        rw [if_neg (by omega),if_neg (by omega)]
      · rw [if_pos (by omega)]; omega
    simp_rw [eq]
    omega
  by_contra! deny
  apply price_contradiction A v (6*k) b _ _ peak
  · intro j
    by_cases large : ∃ i, h ≤ A i j
    · obtain ⟨i,hi⟩ := large
      have alone : ∑ u, v (A u j) = v (A i j) := by
        refine sum_eq_single_of_mem i (mem_univ _) ?_
        intro u _ hu
        have le : (∑ r ∈ ({u,i} : Finset ι), A r j) ≤ ∑ r, A r j :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
        rw [sum_pair hu] at le
        have := hc j
        exact if_pos (by omega)
      rw [alone]
      unfold v
      split_ifs <;> omega
    · push Not at large
      exact le_trans (sum_le_sum (s:=univ) (fun i _ =>
        show v (A i j) ≤ A i j by unfold v; have := large i; split_ifs <;> omega)) (hc j).le
  · intro i
    by_cases large : ∃ j, h ≤ A i j
    · obtain ⟨j,hj⟩ := large
      have eq : v (A i j) = 6*k := by
        unfold v
        rw [if_neg (by omega),if_pos hj]
      exact le_trans eq.ge (single_le_sum (f:=fun a => v (A i a))
        (fun _ _ => Nat.zero_le _) (mem_univ j))
    · push Not at large
      refine le_trans (deny i large) ?_
      rw [sum_filter]
      refine sum_le_sum fun j _ => ?_
      have := large j
      unfold v
      split_ifs <;> omega

-- Ordered packets and integer scores for five jobs.

/-- Order a finite row by load while keeping each index available
for exchange, including when some of its jobs have equal size. -/
lemma slots {ι : Type} (S : Finset ι) (x : ι → ℕ) {n : ℕ} (h : S.card = n) :
    ∃ a : Fin n ↪ ι, univ.map a = S ∧ Monotone (x ∘ a) := by
  classical
  let e : Fin n ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using h :
    Fintype.card ↥S = n)).symm
  let f (i) := x (e i).val
  let q := (Tuple.sort f).trans e
  let a := q.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  refine ⟨a,?_,Tuple.monotone_sort f⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact (q j).property
  · intro hi
    obtain ⟨j,hj⟩ := q.surjective ⟨i,hi⟩
    exact mem_map.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩

lemma sorted_five (p : Fin 5 → ℕ) (mon : Monotone p) :
    p 0 ≤ p 1 ∧ p 1 ≤ p 2 ∧ p 2 ≤ p 3 ∧ p 3 ≤ p 4 :=
  ⟨mon (by decide), mon (by decide), mon (by decide), mon (by decide)⟩

/-- Transfer the subset gap invariant to scaled packets. -/
lemma scaled_gap {ι : Type} [DecidableEq ι]
    {P S : Finset ι} (p x : ι → ℕ)
    (avoid : ∀ T ⊆ S, ∀ U ⊆ P, (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
      (∑ j ∈ P, p j) + (∑ i ∈ T, x i) ≤ (∑ i ∈ S, x i) + ∑ j ∈ U, p j)
    {n : ℕ} (a : Fin n ↪ ι) (ha : univ.map a = P)
    (T : Finset ι) (sub : T ⊆ S) (U : Finset (Fin n))
    (h : (∑ i ∈ T, 5*x i) < ∑ j ∈ U, 5*p (a j)) :
    (∑ j, 5*p (a j)) + (∑ i ∈ T, 5*x i) ≤ (∑ i ∈ S, 5*x i) + ∑ j ∈ U, 5*p (a j) := by
  have su : U.map a ⊆ P := ha ▸ map_subset_map.mpr (subset_univ _)
  have f := avoid T sub (U.map a) su
  rw [← ha, sum_map, sum_map] at f
  simp only [← mul_sum] at h ⊢
  have := f (by omega)
  omega

/-- Work on the scale with capacity 30k and peak 35k. Round each
x down to an integer number of k's, then price seven units at six.
A strict capacity gives a column at most 29 units, hence 24 points. -/
lemma five_prices (k : ℕ) (hk : 0 < k) :
    ∃ (v r : ℕ → ℕ),
      (∀ x, v x * 7 ≤ 6*(x/k)) ∧
      (∀ x, 5*k < x →
        6*r x ≤ v x ∧ 4 + 2*r x ≤ v x ∧
        x < k*(v x + r x + 2) ∧
        (r x = 0 ↔ x < 7*k) ∧
        (r x ≤ 1 ↔ x < 14*k) ∧
        (v x = 4 ↔ x < 6*k) ∧
        (v x ≤ 5 ↔ x < 7*k) ∧
        (v x = 6 ↔ 7*k ≤ x ∧ x < 9*k) ∧
        (v x = 7 ↔ 9*k ≤ x ∧ x < 10*k)) := by
  refine ⟨fun x => (6*(x/k))/7, fun x => x/k/7, fun x => Nat.div_mul_le_self _ _, ?_⟩
  intro x hx
  have E (a : ℕ) : x < a*k ↔ x/k < a := (Nat.div_lt_iff_lt_mul hk).symm
  have t : 5 ≤ x/k := (Nat.le_div_iff_mul_le hk).mpr hx.le
  have h : x < k*((6*(x/k))/7 + x/k/7 + 2) := by
    rw [mul_comm k, E]
    omega
  have b6 := E 6
  have b7 := E 7
  have b9 := E 9
  have b10 := E 10
  have b14 := E 14
  change 6*(x/k/7) ≤ 6*(x/k)/7 ∧ 4 + 2*(x/k/7) ≤ 6*(x/k)/7 ∧ _
  refine ⟨by omega,by omega,h,?_⟩
  simp only
  omega

lemma five_bin {ι : Type} [Fintype ι] {k : ℕ}
    (v : ℕ → ℕ) (hv : ∀ x, v x * 7 ≤ 6*(x/k))
    (x : ι → ℕ) (cap : (∑ i, x i) < 30*k) : (∑ i, v (x i)) ≤ 24 := by
  have le := sum_le_sum (s:=univ) (fun i _ => Nat.div_mul_le_self (x i) k)
  rw [← sum_mul] at le
  have small : (∑ i, x i / k) < 30 :=
    lt_of_mul_lt_mul_right (le.trans_lt cap) (Nat.zero_le _)
  have cost := sum_le_sum (s:=univ) (fun i _ => hv (x i))
  rw [← sum_mul,← mul_sum] at cost
  omega

/-- Constraints on the largest, second smallest, and two largest
marked items in the five-entry case without an isolated large item. -/
lemma near_bounds (p : Fin 5 → ℕ) {k : ℕ} (mon : Monotone p)
    (lo : 5*k < p 0) (tot : ∑ i, p i = 35*k) (close : p 4 + 5*k < p 0 + p 1) :
    7*k ≤ p 4 ∧ 2*p 1 < 15*k ∧ 3*p 4 < 25*k ∧
    2*p 4 < 2*p 0 + 5*k ∧ 2*(p 0 + p 1) + p 4 ≤ 35*k ∧
    35*k ≤ p 0 + 2*(p 3 + p 4) ∧ p 0 ≤ 7*k := by
  obtain ⟨_,_,_,_⟩ := sorted_five p mon
  rw [Fin.sum_univ_five] at tot
  omega

/-- Keep each cell's two integer lower bounds and one upper bound,
so short rows are handled by total weight alone. -/
lemma mass_account {ι : Type} (S : Finset ι) (x v r : ι → ℕ) {k : ℕ}
    (hv : ∀ i ∈ S, 6*r i ≤ v i ∧ 4 + 2*r i ≤ v i ∧ x i < k*(v i + r i + 2)) :
    6*(∑ i ∈ S, r i) ≤ (∑ i ∈ S, v i) ∧
    4*S.card + 2*(∑ i ∈ S, r i) ≤ (∑ i ∈ S, v i) ∧
    (S.Nonempty → (∑ i ∈ S, x i) < k*((∑ i ∈ S, v i) + (∑ i ∈ S, r i) + 2*S.card)) := by
  have f := sum_le_sum (s:=S) fun i hi => (hv i hi).1
  have g := sum_le_sum (s:=S) fun i hi => (hv i hi).2.1
  rw [← mul_sum] at f
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, mul_comm S.card] at g
  refine ⟨f,g,?_⟩
  rintro ⟨j,hj⟩
  have b := sum_lt_sum (s:=S) (fun i hi => (hv i hi).2.2.le) ⟨j,hj,(hv j hj).2.2⟩
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm S.card] at b
  exact b

lemma allowance {ι : Type} [DecidableEq ι] (S : Finset ι) (v b : ι → ℕ)
    (hb : ∀ i ∈ S, b i ≤ v i) (h : (∑ i ∈ S, v i) ≤ (∑ i ∈ S, b i) + 1)
    (i) (hi : i ∈ S) : v i ≤ b i + 1 := by
  have le : (∑ j ∈ S.erase i, b j) ≤ ∑ j ∈ S.erase i, v j :=
    sum_le_sum fun j hj => hb j (mem_erase.mp hj).2
  rw [← add_sum_erase _ v hi, ← add_sum_erase _ b hi] at h
  omega

/-- A deficient row with at most three items would have a gap greater
than 3k. Each individual item therefore clears a whole marked unit.
The next forbidden interval then forces every pair to weigh at least
three units. -/
lemma short_rows {ι : Type} [DecidableEq ι] (S : Finset ι) (x v r : ι → ℕ)
    (p : Fin 5 → ℕ) {k g : ℕ}
    (mon : Monotone p) (lo : 5*k < p 0) (tot : ∑ i, p i = 35*k)
    (close : p 4 + 5*k < p 0 + p 1)
    (hx : ∀ i ∈ S, 5*k < x i)
    (ht : (∑ i ∈ S, x i) + g = 35*k)
    (gap : g ≤ p 0)
    (avoid : ∀ i ∈ S, ∀ U : Finset (Fin 5), x i < ∑ j ∈ U, p j → x i + g ≤ ∑ j ∈ U, p j)
    (hv : ∀ i ∈ S, 6*r i ≤ v i ∧ 4 + 2*r i ≤ v i ∧ x i < k*(v i + r i + 2))
    (hr : ∀ i ∈ S, (r i = 0 ↔ x i < 7*k) ∧ (r i ≤ 1 ↔ x i < 14*k))
    (bad : (∑ i ∈ S, v i) < 24) : 4 ≤ S.card := by
  by_contra! h
  obtain ⟨_,_,_,dist,_,_,small⟩ := near_bounds p mon lo tot close
  have ne : S.Nonempty := by
    by_contra! empty
    rw [empty, sum_empty] at ht
    omega
  obtain ⟨rc,_,upper⟩ := mass_account S x v r hv
  have large : 3*k < g := by
    have := (upper ne).trans_le (Nat.mul_le_mul_left k (show
      (∑ i ∈ S, v i) + (∑ i ∈ S, r i) + 2*S.card ≤ 32 by omega))
    omega
  have step (i : Fin 5) (_ : i ∈ univ) (j : Fin 5) (_ : j ∈ univ) : p j < p i + g := by
    have a := mon (show 0 ≤ i by omega)
    have b := mon (show j ≤ 4 by omega)
    omega
  have block (i) (hi : i ∈ S) (a : ℕ) (ha : a ≤ 2) (lt : x i < a*(7*k)) :
      x i + g ≤ a*(7*k) := by
    have b := mean_gap (P:=univ) p step (fun U _ => avoid i hi U)
      (a:=a) (by simp; omega) (by simp only [card_univ,Fintype.card_fin,tot]; nlinarith)
    simp only [card_univ,Fintype.card_fin,tot] at b
    nlinarith
  have one (i) (hi : i ∈ S) : 1 ≤ r i := by
    by_contra! lt
    have sm := (hr i hi).1.mp (show r i = 0 by omega)
    have := block i hi 1 (by decide) (by omega)
    have := hx i hi
    omega
  have mincard : S.card = 3 := by
    have low := card_pos.mpr ne
    by_cases onecell : S.card = 1
    · have b := (upper ne).trans_le (Nat.mul_le_mul_left k (show
        (∑ i ∈ S, v i) + (∑ i ∈ S, r i) + 2*S.card ≤ 28 by omega))
      omega
    by_contra ng
    have pair : S.card = 2 := by omega
    obtain ⟨i,hi,ri⟩ : ∃ i ∈ S, r i ≤ 1 := by
      by_contra! deny
      have count := sum_le_sum (s:=S) (fun i hi => (show 2 ≤ r i from deny i hi))
      rw [sum_const, smul_eq_mul] at count
      omega
    have sm := (hr i hi).2.mp ri
    have b := block i hi 2 (by decide) (by omega)
    have er := sum_erase_add S r hi
    have ev := sum_erase_add S v hi
    have ex := sum_erase_add S x hi
    have size : (S.erase i).card = 1 := by rw [card_erase_of_mem hi,pair]
    have rest := mass_account (S.erase i) x v r (fun j hj => hv j (mem_erase.mp hj).2)
    have nz := card_pos.mp (show 0 < (S.erase i).card by omega)
    have e := one i hi
    have f := (hv i hi).1
    have cap := (rest.2.2 nz).trans_le (Nat.mul_le_mul_left k (show
      (∑ j ∈ S.erase i, v j) + (∑ j ∈ S.erase i, r j) + 2*(S.erase i).card ≤ 21 by omega))
    omega
  have two (i) (hi : i ∈ S) : r i ≤ 1 := by
    have count := sum_le_sum (s:=S.erase i) fun j hj => one j (mem_erase.mp hj).2
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hi,mincard] at count
    have := sum_erase_add S r hi
    omega
  have cell (i) (hi : i ∈ S) : 8 ≤ v i := by
    have b (j) (hj : j ∈ S) : x j + g ≤ 14*k := by
      have sm := (hr j hj).2.mp (two j hj)
      have := block j hj 2 (by decide) (by omega)
      omega
    by_contra! low
    have u := (hv i hi).2.2.trans_le (Nat.mul_le_mul_left k (show v i + r i + 2 ≤ 10 by
      have := two i hi
      omega))
    have cap := sum_le_sum (s:=S.erase i) (fun j hj => b j (mem_erase.mp hj).2)
    rw [sum_add_distrib, sum_const, smul_eq_mul, sum_const, smul_eq_mul,
      card_erase_of_mem hi,mincard,show 3-1=2 by decide] at cap
    have eq := sum_erase_add S x hi
    omega
  have all := sum_le_sum (s:=S) cell
  rw [sum_const,smul_eq_mul] at all
  omega

/-- Look past one job costing less than six. The other jobs have
less than 28k in total, so that one job plus the gap exceeds 7k.
Its position among the marked jobs sharply restricts the scores
on the rest of the row. -/
lemma probe {k g x c V R W : ℕ} (p : Fin 5 → ℕ)
    (mon : Monotone p) (lo : 5*k < p 0) (tot : ∑ i, p i = 35*k)
    (close : p 4 + 5*k < p 0 + p 1)
    (sm : x < 7*k)
    (avoid : ∀ j, x < p j → x+g ≤ p j)
    (ht : W+x+g = 35*k)
    (sz : 3 ≤ c) (bd : 6*R ≤ V) (bd' : 4*c+2*R ≤ V)
    (low : V ≤ 19) (cut : 6*k ≤ x → V ≤ 18)
    (up : W < k*(V+R+2*c)) :
    (c = 3 ∧ R = 3 ∨ c = 4 ∧ R = 1) ∧
      (x < 6*k ∧ V = 19 ∧ 7*k < x+g ∧ x+g ≤ p 1 ∧ p 0 ≤ x ∧ 55*k < 2*W ∨
       13*k < 2*x ∧ V = 18 ∧ 8*k < p 4 ∧ p 1 ≤ x ∧ 80*k < 3*W) := by
  obtain ⟨le,b1,b4,_,_,_,_⟩ := near_bounds p mon lo tot close
  obtain ⟨o1,_,_,_⟩ := sorted_five p mon
  have top := avoid 4 (by omega)
  have fine : 27 ≤ V+R+2*c := by
    by_contra! h
    have := up.trans_le (Nat.mul_le_mul_left k (show V+R+2*c ≤ 26 by omega))
    omega
  have upper : W < 28*k := by
    have := up.trans_le (Nat.mul_le_mul_left k (show V+R+2*c ≤ 28 by omega))
    omega
  have bottom : p 0 ≤ x := by
    by_contra! h
    have := avoid 0 h
    have := (near_bounds p mon lo tot close).2.2.2.2.2.2
    omega
  have b := avoid 1
  by_cases sm' : x < 6*k
  · have le' := b (by omega)
    have exact_size : 28 = V+R+2*c := by
      by_contra! h
      have := up.trans_le (Nat.mul_le_mul_left k (show V+R+2*c ≤ 27 by omega))
      omega
    exact ⟨by omega,Or.inl (by omega)⟩
  · have cut' := cut (by omega)
    have := up.trans_le (Nat.mul_le_mul_left k (show V+R+2*c ≤ 27 by omega))
    have second : p 1 ≤ x := by
      by_contra! h
      have := b h
      omega
    exact ⟨by omega,Or.inr (by omega)⟩

/-- Only three score patterns can remain. Set aside the indicated
job j. The other jobs are either two sixes or three fours. -/
lemma select_job {ι : Type} [DecidableEq ι] (A : Finset ι) (x v r : ι → ℕ)
    (hv : ∀ i ∈ A, 6*r i ≤ v i ∧ 4 + 2*r i ≤ v i)
    (shape : A.card = 3 ∧ ∑ i ∈ A, r i = 3 ∨ A.card = 4 ∧ ∑ i ∈ A, r i = 1)
    (cost : (∑ i ∈ A, v i) = 19 ∧ (∀ i ∈ A, v i ≠ 5) ∨
      (∑ i ∈ A, v i) = 18 ∧ (∀ i ∈ A, v i ≠ 4)) :
    ∃ j ∈ A, ((∑ i ∈ A, v i) = 19 ∧ v j = 7 ∨
               (∑ i ∈ A, v i) = 18 ∧ v j = 6 ∧ (∀ i ∈ A, x i ≤ x j)) ∧
       (A.card = 3 ∧ (∀ i ∈ A.erase j, v i = 6) ∨
        A.card = 4 ∧ (∀ i ∈ A.erase j, v i = 4)) := by
  rcases shape with ⟨len,rank⟩|⟨len,rank⟩
  · have le : (∑ i ∈ A, v i) ≤ (∑ i ∈ A, 6*r i) + 1 := by
      rw [← mul_sum,rank]
      omega
    have pos (i) (hi : i ∈ A) : 1 ≤ r i := by
      have := allowance A v (fun j => 6*r j) (fun j hj => (hv j hj).1) le i hi
      have := (hv i hi).2
      omega
    have floor (i) (hi : i ∈ A) : 6 ≤ v i := by
      have := pos i hi
      have := (hv i hi).1
      omega
    rcases cost with ⟨c,_⟩|⟨c,_⟩
    · obtain ⟨j,hj,big⟩ : ∃ j ∈ A, 6 < v j := by
        by_contra! h
        have := sum_le_sum (s:=A) fun i hi => h i hi
        rw [sum_const, smul_eq_mul,len,c] at this
        omega
      have other := sum_le_sum (s:=A.erase j) fun i hi => floor i (mem_erase.mp hi).2
      rw [sum_const,smul_eq_mul,card_erase_of_mem hj,len] at other
      have eq := sum_erase_add A v hj
      refine ⟨j,hj,Or.inl ⟨c,by omega⟩,Or.inl ⟨len,?_⟩⟩
      intro i hi
      have low := sum_le_sum (s:=(A.erase j).erase i)
        (fun t ht => floor t (mem_erase.mp (mem_erase.mp ht).2).2)
      rw [sum_const,smul_eq_mul,card_erase_of_mem hi,card_erase_of_mem hj,len] at low
      have := sum_erase_add (A.erase j) v hi
      have := floor i (mem_erase.mp hi).2
      omega
    · have eq (i) (hi : i ∈ A) : v i = 6 := by
        have rest := sum_le_sum (s:=A.erase i) fun j hj => floor j (mem_erase.mp hj).2
        rw [sum_const,smul_eq_mul,card_erase_of_mem hi,len] at rest
        have := sum_erase_add A v hi
        have := floor i hi
        omega
      obtain ⟨j,hj,best⟩ := exists_max_image A x (card_pos.mp (by omega))
      exact ⟨j,hj,Or.inr ⟨c,eq j hj,best⟩,Or.inl ⟨len,fun i hi => eq i (mem_erase.mp hi).2⟩⟩
  · rcases cost with ⟨c,no⟩|⟨c,no⟩
    · obtain ⟨j,hj,pos⟩ : ∃ j ∈ A, 0 < r j := by
        by_contra! h
        have := sum_le_sum (s:=A) fun i hi => h i hi
        rw [sum_const_zero,rank] at this
        omega
      have le : (∑ i ∈ A, v i) ≤ (∑ i ∈ A, (4+2*r i)) + 1 := by
        rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,len,c,rank]
        decide
      have others (i) (hi : i ∈ A.erase j) : v i = 4 := by
        have im := (mem_erase.mp hi).2
        have up := allowance A v (fun t => 4+2*r t) (fun t ht => (hv t ht).2) le i im
        have := single_le_sum (s:=A.erase j) (f:=r) (fun _ _ => Nat.zero_le _) hi
        have := sum_erase_add A r hj
        have := (hv i im).2
        have := no i im
        omega
      have eq : (∑ i ∈ A.erase j, v i) = ∑ _i ∈ A.erase j, 4 :=
        sum_congr rfl others
      rw [sum_const,smul_eq_mul,card_erase_of_mem hj,len] at eq
      have := sum_erase_add A v hj
      exact ⟨j,hj,Or.inl ⟨c,by omega⟩,Or.inr ⟨len,others⟩⟩
    · have f (i) (hi : i ∈ A) : 5 ≤ v i := by
        have := no i hi
        have := (hv i hi).2
        omega
      have e := sum_le_sum (s:=A) f
      rw [sum_const,smul_eq_mul,len,c] at e
      omega

/-- In a long deficient row all cells of price below six fall in
the same one of the two short intervals below a marked unit. -/
lemma probe_all {ι : Type} [DecidableEq ι] (S : Finset ι) (x v r : ι → ℕ)
    (p : Fin 5 → ℕ) {k g : ℕ}
    (mon : Monotone p) (lo : 5*k < p 0) (tot : ∑ i, p i = 35*k)
    (close : p 4 + 5*k < p 0 + p 1) (ht : (∑ i ∈ S, x i) + g = 35*k)
    (avoid : ∀ i ∈ S, ∀ j, x i < p j → x i + g ≤ p j)
    (hv : ∀ i ∈ S, 6*r i ≤ v i ∧ 4 + 2*r i ≤ v i ∧ x i < k*(v i + r i + 2))
    (cheap : ∀ i ∈ S, (v i = 4 ↔ x i < 6*k) ∧ (v i ≤ 5 ↔ x i < 7*k))
    (bad : (∑ i ∈ S, v i) < 24) (long : 4 ≤ S.card)
    (i) (hi : i ∈ S) (sm : v i ≤ 5) :
    let A := S.erase i
    (A.card = 3 ∧ ∑ t ∈ A, r t = 3 ∨ A.card = 4 ∧ ∑ t ∈ A, r t = 1) ∧
    (v i = 4 ∧ (∑ t ∈ A, v t) = 19 ∧ 7*k < x i+g ∧ x i+g ≤ p 1 ∧ p 0 ≤ x i ∧
      55*k < 2*(∑ t ∈ A, x t) ∨
     v i = 5 ∧ 13*k < 2*x i ∧ (∑ t ∈ A, v t) = 18 ∧ 8*k < p 4 ∧ p 1 ≤ x i ∧
      80*k < 3*(∑ t ∈ A, x t)) := by
  intro A
  have card : 3 ≤ A.card := by
    unfold A
    rw [card_erase_of_mem hi]
    omega
  have a : (∑ t ∈ A, v t) + v i = ∑ t ∈ S, v t := sum_erase_add _ _ hi
  have b : (∑ t ∈ A, x t) + x i = ∑ t ∈ S, x t := sum_erase_add _ _ hi
  have f := (hv i hi).2.1
  obtain ⟨step,short⟩ := cheap i hi
  obtain ⟨rc,vc,upper⟩ := mass_account A x v r (fun j hj => hv j (mem_erase.mp hj).2)
  obtain ⟨size,mass⟩ := probe p mon lo tot close (short.mp sm) (avoid i hi) (by rw [b]; exact ht :
    (∑ t ∈ A, x t) + x i + g = 35*k) card rc vc (by omega) (by intro; omega)
    (upper (card_pos.mp (by omega)))
  exact ⟨size,by omega⟩

/-- A deficient row is necessarily high. It contains an item large
enough to displace any small item of the light row. It can also be
split so as to improve both parts of any light row of two medium items. -/
lemma deficit_packet {ι : Type} [DecidableEq ι] (S : Finset ι) (x v r : ι → ℕ)
    (p : Fin 5 → ℕ) {k g : ℕ}
    (mon : Monotone p) (lo : 5*k < p 0) (tot : ∑ i, p i = 35*k)
    (close : p 4 + 5*k < p 0 + p 1) (ht : (∑ i ∈ S, x i) + g = 35*k)
    (avoid : ∀ i ∈ S, ∀ j, x i < p j → x i + g ≤ p j)
    (pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j < p 3 + p 4 → x i + x j + g ≤ p 3 + p 4)
    (hv : ∀ i ∈ S, 6*r i ≤ v i ∧ 4 + 2*r i ≤ v i ∧ x i < k*(v i + r i + 2))
    (cheap : ∀ i ∈ S, (v i = 4 ↔ x i < 6*k) ∧ (v i ≤ 5 ↔ x i < 7*k))
    (band : ∀ i ∈ S, (v i = 6 ↔ 7*k ≤ x i ∧ x i < 9*k) ∧
        (v i = 7 ↔ 9*k ≤ x i ∧ x i < 10*k))
    (bad : (∑ i ∈ S, v i) < 24) (long : 4 ≤ S.card) :
    g < 2*k ∧
    (∃ j ∈ S, x j < 10*k ∧ (9*k ≤ x j ∨ 26*k < 3*x j ∧ 8*k < p 4)) ∧
    (∃ T ⊆ S, 17*k < (∑ t ∈ T, x t) ∧ (∑ t ∈ T, x t) < 18*k) := by
  obtain ⟨i,hi,sm⟩ : ∃ i ∈ S, v i ≤ 5 := by
    by_contra! h
    have le := sum_le_sum (s:=S) (fun j hj => show 6 ≤ v j from h j hj)
    rw [sum_const,smul_eq_mul] at le
    omega
  have inv := probe_all S x v r p mon lo tot close ht avoid hv cheap bad long
  let A := S.erase i
  have sub : A ⊆ S := erase_subset _ _
  obtain ⟨shape,part⟩ := inv i hi sm
  change (A.card = 3 ∧ ∑ t ∈ A, r t = 3 ∨ A.card = 4 ∧ ∑ t ∈ A, r t = 1) at shape
  have same (u) (hu : u ∈ A) (hs : v u ≤ 5) : v u = v i := by
    have both := inv u (sub hu) hs
    dsimp only at both
    have := (cheap i hi).2.mp sm
    have := (cheap u (sub hu)).2.mp hs
    omega
  have form : (∑ t ∈ A, v t) = 19 ∧ (∀ t ∈ A, v t ≠ 5) ∨
      (∑ t ∈ A, v t) = 18 ∧ (∀ t ∈ A, v t ≠ 4) := by
    rcases part with ⟨sc,c,_⟩|⟨sc,_,c,_⟩
    · exact Or.inl ⟨c,fun t h e => by have := same t h (by omega); omega⟩
    · exact Or.inr ⟨c,fun t h e => by have := same t h (by omega); omega⟩
  have lower (u) (hu : u ∈ A) := hv u (sub hu)
  obtain ⟨j,hj,big,tail⟩ := select_job A x v r
    (fun u hu => ⟨(lower u hu).1,(lower u hu).2.1⟩) shape form
  let T := A.erase j
  have ts : T ⊆ S := (erase_subset _ _).trans sub
  have eq : (∑ u ∈ T, x u) + x j = ∑ u ∈ A, x u := sum_erase_add _ _ hj
  have et : (∑ u ∈ A, x u) + x i + g = 35*k := by rw [sum_erase_add _ _ hi,ht]
  have ne : T.Nonempty := by
    apply card_pos.mp
    rw [show T = A.erase j from rfl,card_erase_of_mem hj]
    omega
  have bound : (∑ t ∈ T, x t) < 18*k := by
    obtain ⟨a,ha⟩ := ne
    have card : T.card = A.card-1 := card_erase_of_mem hj
    rcases tail with ⟨num,cells⟩|⟨num,cells⟩
    · have h (u) (hu : u ∈ T) := ((band u (ts hu)).1.mp (cells u hu)).2
      have all := sum_lt_sum (s:=T) (fun u hu => (h u hu).le) ⟨a,ha,h a ha⟩
      rw [sum_const,smul_eq_mul,card,num] at all
      omega
    · have h (u) (hu : u ∈ T) := (cheap u (ts hu)).1.mp (cells u hu)
      have all := sum_lt_sum (s:=T) (fun u hu => (h u hu).le) ⟨a,ha,h a ha⟩
      rw [sum_const,smul_eq_mul,card,num] at all
      omega
  have bj := band j (sub hj)
  have ja : x j < 10*k ∧ (9*k ≤ x j ∨ 26*k < 3*x j ∧ 8*k < p 4) ∧
      17*k < ∑ t ∈ T, x t := by
    rcases big with ⟨amount,score⟩|⟨amount,score,high⟩
    · have z := bj.2.mp score
      change ∑ t ∈ S.erase i, v t = 19 at amount
      change (∑ u ∈ T, x u) + x j = ∑ u ∈ S.erase i, x u at eq
      omega
    · have z := bj.1.mp score
      have all := sum_le_sum (s:=A) high
      rw [sum_const,smul_eq_mul] at all
      have card : A.card = 3 := by
        by_contra neq
        have h (u) (hu : u ∈ A) : 5 ≤ v u := by
          have := (lower u hu).2.1
          have := same u hu
          change ∑ t ∈ S.erase i, v t = 18 at amount
          omega
        have e := sum_le_sum (s:=A) h
        rw [sum_const,smul_eq_mul] at e
        omega
      rw [card] at all
      unfold A at amount all eq
      omega
  refine ⟨?_,⟨j,sub hj,ja.1,ja.2.1⟩,⟨T,ts,ja.2.2,bound⟩⟩
  obtain ⟨_,b1,_,_,_,largest,_⟩ := near_bounds p mon lo tot close
  rcases part with ⟨score,c,lg,mid,base,weight⟩|⟨_,_,_,_,_,weight⟩
  · have all : 7*k < p 1 := by omega
    rcases tail with ⟨num,cells⟩|⟨num,cells⟩
    · obtain ⟨a,ha⟩ := ne
      have ai := (mem_erase.mp (mem_erase.mp ha).2).1
      have lim := ((band a (ts ha)).1.mp (cells a ha)).2
      have heavy : p 3 + p 4 ≤ x i + x a := by
        by_contra! h
        have comp := pair i hi a (ts ha) ai.symm h
        have other := sum_le_sum (s:=T.erase a) (fun u hu =>
          ((band u (ts (mem_erase.mp hu).2)).1.mp (cells u (mem_erase.mp hu).2)).2.le)
        rw [sum_const,smul_eq_mul,card_erase_of_mem ha,show T.card = A.card-1 from
          card_erase_of_mem hj,num] at other
        have re := sum_erase_add T x ha
        obtain ⟨_,_,_,_⟩ := sorted_five p mon
        rw [Fin.sum_univ_five] at tot
        omega
      unfold A at et
      omega
    · have caps (u) (hu : u ∈ T) : x u+g ≤ p 1 := by
        have := (inv u (ts hu) (by have := cells u hu; omega)).2
        have := cells u hu
        omega
      have all' := sum_le_sum (s:=T) caps
      rw [sum_add_distrib,sum_const,smul_eq_mul,sum_const,smul_eq_mul,
        show T.card = A.card-1 from card_erase_of_mem hj,num] at all'
      have := ja.2.2
      omega
  · unfold A at et
    omega

/-- A low ordinary row precludes the packet supplied by deficit_packet. -/
lemma light_exchange {ι : Type} [DecidableEq ι] (S Y : Finset ι) (x y : ι → ℕ)
    (p : Fin 5 → ℕ) {k g : ℕ}
    (mon : Monotone p) (lo : 5*k < p 0) (tot : ∑ i, p i = 35*k)
    (close : p 4 + 5*k < p 0 + p 1) (ht : (∑ i ∈ S, x i) + g = 35*k)
    (hy : ∀ i ∈ Y, 5*k < y i) (yn : 2 ≤ Y.card)
    (low : (∑ i ∈ Y, y i) < 30*k)
    (light : ∀ i ∈ Y, ∀ U : Finset (Fin 5), y i < ∑ j ∈ U, p j →
      35*k + y i ≤ (∑ t ∈ Y, y t) + ∑ j ∈ U, p j)
    (cross : ∀ T ⊆ S, ∀ i ∈ Y, y i < (∑ j ∈ T, x j) →
      (∑ j ∈ S, x j) + y i ≤ (∑ t ∈ Y, y t) + ∑ j ∈ T, x j)
    (high : g < 2*k)
    (heavy : ∃ j ∈ S, x j < 10*k ∧ (9*k ≤ x j ∨ 26*k < 3*x j ∧ 8*k < p 4))
    (pack : ∃ T ⊆ S, 17*k < (∑ t ∈ T, x t) ∧ (∑ t ∈ T, x t) < 18*k) : False := by
  obtain ⟨le,_,_,dist,near,_,_⟩ := near_bounds p mon lo tot close
  let d := 35*k - ∑ i ∈ Y, y i
  have large : 5*k < d := by unfold d; omega
  have step (i : Fin 5) (_ : i ∈ univ) (j : Fin 5) (_ : j ∈ univ) : p j < p i + d := by
    have := mon (show 0 ≤ i by omega)
    have := mon (show j ≤ 4 by omega)
    omega
  have middle (i) (hi : i ∈ Y) : 14*k ≤ y i := by
    by_contra! h
    have no (U : Finset (Fin 5)) (_ : U ⊆ univ) (lt : y i < ∑ j ∈ U, p j) :
        y i + d ≤ ∑ j ∈ U, p j := by
      have := light i hi U lt
      unfold d
      omega
    have block (a : ℕ) (ha : a ≤ 2) (lt : y i < a*(7*k)) : y i + d ≤ a*(7*k) := by
      have b := mean_gap (P:=univ) p step no (a:=a) (by simp; omega)
        (by simp only [card_univ,Fintype.card_fin,tot]; nlinarith)
      simp only [card_univ,Fintype.card_fin,tot] at b
      nlinarith
    have upper := block 2 (by decide) (by omega)
    have lower : 7*k ≤ y i := by
      by_contra! sm
      have := block 1 (by decide) (by omega)
      have := hy i hi
      omega
    have first := no {0,1} (subset_univ _) (by
      rw [sum_pair (by decide : (0 : Fin 5) ≠ 1)]; omega)
    rw [sum_pair (by decide : (0 : Fin 5) ≠ 1)] at first
    obtain ⟨j,hj,bnd,opt⟩ := heavy
    have move := cross {j} (singleton_subset_iff.mpr hj) i hi (by rw [sum_singleton]; omega)
    rw [sum_singleton] at move
    omega
  have card : Y.card = 2 := by
    have f := sum_le_sum (s:=Y) middle
    rw [sum_const,smul_eq_mul] at f
    by_contra! no
    have := Nat.mul_le_mul_right (14*k) (show 3 ≤ Y.card by omega)
    omega
  obtain ⟨i,j,ne,e⟩ := card_eq_two.mp card
  obtain ⟨T,ts,tl,tu⟩ := pack
  have it : i ∈ Y := by rw [e]; simp
  have jt : j ∈ Y := by rw [e]; simp
  have iy := middle i it
  have jy := middle j jt
  have total : (∑ t ∈ Y, y t) = y i + y j := by rw [e,sum_pair ne]
  have ci := cross T ts i it (by omega)
  have cj := cross T ts j jt (by omega)
  omega

lemma near_peak (p : Fin 5 → ℕ) {k : ℕ} (mon : Monotone p)
    (lo : 5*k < p 0) (tot : ∑ i, p i = 35*k) (close : p 4 + 5*k < p 0 + p 1)
    (v r : ℕ → ℕ) (hv : ∀ a, 5*k < a →
        6*r a ≤ v a ∧ 4 + 2*r a ≤ v a ∧
        a < k*(v a + r a + 2) ∧
        (r a = 0 ↔ a < 7*k) ∧
        (r a ≤ 1 ↔ a < 14*k) ∧
        (v a = 4 ↔ a < 6*k) ∧
        (v a ≤ 5 ↔ a < 7*k) ∧
        (v a = 6 ↔ 7*k ≤ a ∧ a < 9*k) ∧
        (v a = 7 ↔ 9*k ≤ a ∧ a < 10*k)) :
    24 < ∑ i, v (p i) := by
  obtain ⟨le,_,_,_,_,_,_⟩ := near_bounds p mon lo tot close
  obtain ⟨_,_,_,_⟩ := sorted_five p mon
  have b (i : Fin 5) : 4 ≤ v (p i) ∧ (v (p i) = 4 ↔ p i < 6*k) ∧
      (v (p i) ≤ 5 ↔ p i < 7*k) := by
    have := mon (show 0 ≤ i by omega)
    obtain ⟨_,cost,_,_,_,four,five,_⟩ := hv _ (show 5*k < p i by omega)
    exact ⟨by omega,four,five⟩
  have := b 0
  have := b 1
  have := b 2
  have := b 3
  have := b 4
  rw [Fin.sum_univ_five]
  omega

lemma near_ordinary {ι : Type} [DecidableEq ι] (S Y : Finset ι) (x y : ι → ℕ)
    (p : Fin 5 → ℕ) {k g : ℕ}
    (mon : Monotone p) (lo : 5*k < p 0) (tot : ∑ i, p i = 35*k)
    (close : p 4 + 5*k < p 0 + p 1)
    (hx : ∀ i ∈ S, 5*k < x i)
    (ht : (∑ i ∈ S, x i) + g = 35*k)
    (gap : g ≤ p 0)
    (avoids : ∀ T ⊆ S, ∀ U : Finset (Fin 5), (∑ t ∈ T, x t) < ∑ j ∈ U, p j →
      (∑ t ∈ T, x t) + g ≤ ∑ j ∈ U, p j)
    (hy : ∀ i ∈ Y, 5*k < y i) (yn : 2 ≤ Y.card)
    (low : (∑ i ∈ Y, y i) < 30*k)
    (light : ∀ i ∈ Y, ∀ U : Finset (Fin 5), y i < ∑ j ∈ U, p j →
      35*k + y i ≤ (∑ t ∈ Y, y t) + ∑ j ∈ U, p j)
    (cross : g < 2*k → ∀ T ⊆ S, ∀ i ∈ Y, y i < (∑ j ∈ T, x j) →
      (∑ j ∈ S, x j) + y i ≤ (∑ t ∈ Y, y t) + ∑ j ∈ T, x j)
    (v r : ℕ → ℕ) (hv : ∀ a, 5*k < a →
        6*r a ≤ v a ∧ 4 + 2*r a ≤ v a ∧
        a < k*(v a + r a + 2) ∧
        (r a = 0 ↔ a < 7*k) ∧
        (r a ≤ 1 ↔ a < 14*k) ∧
        (v a = 4 ↔ a < 6*k) ∧
        (v a ≤ 5 ↔ a < 7*k) ∧
        (v a = 6 ↔ 7*k ≤ a ∧ a < 9*k) ∧
        (v a = 7 ↔ 9*k ≤ a ∧ a < 10*k)) :
    24 ≤ ∑ i ∈ S, v (x i) := by
  by_contra! bad
  have cell (i) (hi : i ∈ S) := hv _ (hx i hi)
  have bd (i) (hi : i ∈ S) : 6*r (x i) ≤ v (x i) ∧ 4+2*r (x i) ≤ v (x i) ∧
      x i < k*(v (x i)+r (x i)+2) := by
    obtain ⟨a,b,c,_⟩ := cell i hi
    exact ⟨a,b,c⟩
  have one (i) (hi : i ∈ S) (U) (h : x i < ∑ j ∈ U, p j) : x i+g ≤ ∑ j ∈ U, p j := by
    simpa only [sum_singleton] using avoids {i} (singleton_subset_iff.mpr hi) U
      (by rw [sum_singleton]; exact h)
  have len := short_rows S x (fun i => v (x i)) (fun i => r (x i)) p mon lo tot close
    hx ht gap one bd (fun i hi => by obtain ⟨_,_,_,a,b,_⟩ := cell i hi; exact ⟨a,b⟩) bad
  have single (i) (hi : i ∈ S) (j) (lt : x i < p j) : x i+g ≤ p j := by
    simpa only [sum_singleton] using one i hi {j} (by rw [sum_singleton]; exact lt)
  have pair (i) (hi : i ∈ S) (j) (hj : j ∈ S) (ne : i ≠ j)
      (lt : x i + x j < p 3 + p 4) : x i + x j + g ≤ p 3 + p 4 := by
    have sub : ({i,j} : Finset ι) ⊆ S := insert_subset hi (singleton_subset_iff.mpr hj)
    have h := avoids {i,j} sub {3,4}
    rw [sum_pair ne,sum_pair (by decide : (3 : Fin 5) ≠ 4)] at h
    exact h lt
  obtain ⟨high,heavy,pack⟩ := deficit_packet S x (fun i => v (x i)) (fun i => r (x i))
    p mon lo tot close ht single pair bd
    (fun i hi => by obtain ⟨_,_,_,_,_,a,b,_⟩ := cell i hi; exact ⟨a,b⟩)
    (fun i hi => (cell i hi).2.2.2.2.2.2.2) bad len
  exact light_exchange S Y x y p mon lo tot close ht hy yn low light (cross high) high heavy pack

-- Separation of the two largest jobs and the common low row.

/-- A row of mass below 30k with at least two retained jobs has
a job below 15k. Unless the largest peak job is isolated, the
individual and two-job marked sums force the near case. -/
lemma five_split {ι : Type} (Y : Finset ι) (y : ι → ℕ)
    (p : Fin 5 → ℕ) {k : ℕ}
    (mon : Monotone p) (lo : 5*k < p 0) (tot : ∑ i, p i = 35*k)
    (hy : ∀ i ∈ Y, 5*k < y i) (yn : 2 ≤ Y.card)
    (low : (∑ i ∈ Y, y i) < 30*k)
    (light : ∀ i ∈ Y, ∀ U : Finset (Fin 5), y i < ∑ j ∈ U, p j →
      35*k + y i ≤ (∑ t ∈ Y, y t) + ∑ j ∈ U, p j) :
    p 4 + 5*k < p 0 + p 1 ∨ p 3 + 5*k < p 4 := by
  obtain ⟨i,hi,small⟩ : ∃ i ∈ Y, y i < 15*k := by
    by_contra! h
    have le := sum_le_sum (s:=Y) h
    rw [sum_const,smul_eq_mul] at le
    have := Nat.mul_le_mul_right (15*k) yn
    omega
  have one (j : Fin 5) : p j ≤ y i ∨ y i+5*k < p j := by
    rcases le_or_gt (p j) (y i) with h|h
    · exact Or.inl h
    · have b := light i hi {j} (by rwa [sum_singleton])
      rw [sum_singleton] at b
      omega
  have pair (j l : Fin 5) (ne : j ≠ l) :
      p j + p l ≤ y i ∨ y i+5*k < p j + p l := by
    rcases le_or_gt (p j + p l) (y i) with h|h
    · exact Or.inl h
    · have b := light i hi {j,l} (by rwa [sum_pair ne])
      rw [sum_pair ne] at b
      omega
  obtain ⟨_,_,_,_⟩ := sorted_five p mon
  rw [Fin.sum_univ_five] at tot
  by_cases isolated : p 3 + 5*k < p 4
  · exact Or.inr isolated
  left
  have base := hy i hi
  have a0 : p 0 ≤ y i := by have := one 0; omega
  have a1 : p 1 ≤ y i := by have := one 1; omega
  have a2 : p 2 ≤ y i := by have := one 2; omega
  have a3 : p 3 ≤ y i := by have := one 3; omega
  have a4 : p 4 ≤ y i := by have := one 4; omega
  by_contra! h
  have b1 : p 0 + p 1 ≤ y i := by have := pair 0 1 (by decide); omega
  have b2 : p 0 + p 2 ≤ y i := by have := pair 0 2 (by decide); omega
  have b3 : p 0 + p 3 ≤ y i := by have := pair 0 3 (by decide); omega
  have b4 : p 0 + p 4 ≤ y i := by have := pair 0 4 (by decide); omega
  have c1 : p 1 + p 4 ≤ y i := by have := pair 1 4 (by decide); omega
  have c2 : p 2 + p 4 ≤ y i := by have := pair 2 4 (by decide); omega
  have c3 : p 3 + p 4 ≤ y i := by have := pair 3 4 (by decide); omega
  omega

lemma third_index {ι : Type} [DecidableEq ι] {P : Finset ι}
    (size : 3 ≤ P.card) (b u : ι) : ∃ c : ι, b ≠ c ∧ u ≠ c := by
  obtain ⟨c,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b,u} : Finset ι).card < P.card by
      have := card_le_two (a:=b) (b:=u)
      omega)
  simp only [mem_insert,mem_singleton,not_or] at out
  exact ⟨c,Ne.symm out.1,Ne.symm out.2⟩

lemma clean_witness {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    (b : ι) {k a : ℕ} (hk : 0 < k)
    (hc : ∀ j, (∑ i, A i j) < 6*k)
    (hb : (∑ j, A b j) = 7*k)
    (hp : ∀ j, 0 < A b j → k < A b j)
    (size : 4 ≤ (univ.filter fun j => 0 < A b j).card)
    (pos : k < a) (min : ∀ j, 0 < A b j → a ≤ A b j)
    (mass : ∀ i, b ≠ i → 7*k ≤ a + ∑ j ∈ univ.filter (fun j => k < A i j), A i j) :
    ∃ u, b ≠ u ∧
      2 ≤ (univ.filter fun j => k < A u j).card ∧
      (∑ j ∈ univ.filter (fun j => k < A u j), A u j) < 6*k ∧
      univ.filter (fun j => a-k < A u j) = univ.filter (fun j => k < A u j) := by
  let P := univ.filter fun j => 0 < A b j
  have card : 4 ≤ P.card := size
  have all : ∑ j ∈ P, A b j = 7*k := by
    rw [← hb]
    exact sum_subset (subset_univ _) fun j _ hj =>
      Nat.eq_zero_of_not_pos fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
  have cut : a < 2*k := by
    have le := sum_le_sum (s:=P) (fun j hj => min j (mem_filter.mp hj).2)
    rw [sum_const,smul_eq_mul,all] at le
    have := Nat.mul_le_mul_right a card
    omega
  have bound (j) (hj : 0 < A b j) : k < A b j ∧ A b j < 7*k-a := by
    have hit : j ∈ P := mem_filter.mpr ⟨mem_univ _,hj⟩
    have le := sum_le_sum (s:=P.erase j)
      (fun t ht => min t (mem_filter.mp (mem_erase.mp ht).2).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hit] at le
    have := sum_erase_add P (A b) hit
    have := Nat.mul_le_mul_right a (show 3 ≤ P.card-1 by omega)
    exact ⟨hp j hj,by omega⟩
  obtain ⟨u,small,light⟩ := light_row A b (h:=7*k-a) (e:=a-k) hk hc
    (by omega) (by omega) hb bound
  let U := univ.filter (fun j => k < A u j)
  let V := univ.filter (fun j => a-k < A u j)
  have ne : b ≠ u := by
    intro e
    subst u
    have sub : P ⊆ univ.filter (fun j => a-k < A b j) := by
      intro j hj
      have := hp j (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    have := sum_le_sum_of_subset_of_nonneg (f:=A b) sub (fun _ _ _ => Nat.zero_le _)
    omega
  have sub : U ⊆ V := by
    intro j hj
    have := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have low : 7*k ≤ a + ∑ j ∈ U, A u j := mass u ne
  have eq : V = U := by
    refine Subset.antisymm ?_ sub
    intro t ht
    by_contra out
    have h : (∑ j ∈ insert t U, A u j) ≤ ∑ j ∈ V, A u j :=
      sum_le_sum_of_subset_of_nonneg (insert_subset ht sub) fun _ _ _ => Nat.zero_le _
    rw [sum_insert out] at h
    have := (mem_filter.mp ht).2
    change (∑ j ∈ V, A u j) < 6*k at light
    omega
  have two : 2 ≤ U.card := by
    by_contra! h
    rcases U.eq_empty_or_nonempty with z|⟨j,hj⟩
    · rw [z,sum_empty] at low; omega
    · have e := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj)
        (show U.card ≤ ({j} : Finset ι).card by rw [card_singleton]; omega)
      rw [← e,sum_singleton] at low
      have := small j
      omega
  exact ⟨u,ne,two,by change (∑ j ∈ U, A u j) < 6*k; rw [← eq]; exact light,eq⟩

/-- All profiles needed below are measured on the scale 35k to 30k.
Any valid price that exceeds budget on the peak must be deficient
on an ordinary row. A sufficiently high deficient row also has to
obey the exchange law with the same clean low row Y. -/
lemma peak_profiles {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    (b : ι) {k n : ℕ} (hk : 0 < k)
    (hc : ∀ j, (∑ i, A i j) < 6*k)
    (hm : ∀ i, (∑ j, A i j) ≤ 7*k)
    (hb : (∑ j, A b j) = 7*k)
    (hp : ∀ j, 0 < A b j → k < A b j)
    (size : 3 ≤ n) (num : (univ.filter fun j => 0 < A b j).card = n+1)
    (pair : ∀ i, b ≠ i → ∀ j l, j ≠ l → A i j + A i l < 6*k)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2) :
    ∃ (p : Fin (n+1) → ℕ) (Y : Finset ι) (y : ι → ℕ),
      Monotone p ∧ 5*k < p 0 ∧ (∑ i, p i) = 35*k ∧
      (∀ i ∈ Y, 5*k < y i) ∧ 2 ≤ Y.card ∧ (∑ i ∈ Y, y i) < 30*k ∧
      (∀ T ⊆ Y, ∀ U : Finset (Fin (n+1)), (∑ i ∈ T, y i) < ∑ j ∈ U, p j →
        35*k + (∑ i ∈ T, y i) ≤ (∑ i ∈ Y, y i) + ∑ j ∈ U, p j) ∧
      ∀ (v : ℕ → ℕ) (d : ℕ), (∀ a : ι → ℕ, (∑ i, a i) < 30*k → (∑ i, v (a i)) ≤ d) →
        d < (∑ j, v (p j)) →
        ∃ (S : Finset ι) (x : ι → ℕ) (g : ℕ),
          (∀ i ∈ S, 5*k < x i) ∧ (∑ i ∈ S, x i) + g = 35*k ∧ g ≤ p 0 ∧
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j < 30*k) ∧
          (∀ T ⊆ S, ∀ U : Finset (Fin (n+1)), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
            (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j) ∧
          (p 0 + g ≤ 10*k → ∀ T ⊆ S, ∀ U ⊆ Y, (∑ i ∈ U, y i) < (∑ j ∈ T, x j) →
            (∑ j ∈ S, x j) + (∑ i ∈ U, y i) ≤ (∑ t ∈ Y, y t) + ∑ j ∈ T, x j) ∧
          (∑ i ∈ S, v (x i)) < d := by
  let P := univ.filter (fun j => 0 < A b j)
  let C (i) := univ.filter (fun j => k < A i j)
  have card : 4 ≤ P.card := by change 4 ≤ (univ.filter _).card; rw [num]; omega
  have third := third_index (P:=P) (by omega)
  obtain ⟨a,ma,order⟩ := slots P (A b) num
  let p (i) := 5*A b (a i)
  have pos (i) : k < A b (a i) := by
    have h : a i ∈ P := ma ▸ mem_map_of_mem a (mem_univ i)
    exact hp _ (mem_filter.mp h).2
  have least (j) (hj : 0 < A b j) : A b (a 0) ≤ A b j := by
    have hit : j ∈ P := mem_filter.mpr ⟨mem_univ _,hj⟩
    rw [← ma] at hit
    obtain ⟨i,_,rfl⟩ := mem_map.mp hit
    exact order (Fin.zero_le i)
  have full : (∑ j ∈ P, A b j) = 7*k := by
    rw [← hb]
    exact sum_subset (subset_univ _) fun j _ hj =>
      Nat.eq_zero_of_not_pos fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
  have total : ∑ i, p i = 35*k := by
    rw [← ma,sum_map] at full
    unfold p
    rw [← mul_sum,full]
    omega
  obtain ⟨w,hw⟩ : ∃ w, (∑ j, A w j) < 6*k := by
    by_contra! h
    have low := sum_le_sum (s:=univ) (fun i _ => h i)
    have high := sum_lt_sum (s:=univ) (fun j _ => (hc j).le) ⟨b,mem_univ _,hc b⟩
    rw [sum_comm] at high
    exact (not_lt.mpr low) high
  have gap (i) (hi : b ≠ i) (T) (sub : T ⊆ C i) (U) (_ : U ⊆ P)
      (sm : (∑ j ∈ T, A i j) < ∑ j ∈ U, A b j) :
      (∑ j ∈ P, A b j) + (∑ j ∈ T, A i j) ≤ (∑ j ∈ C i, A i j) + ∑ j ∈ U, A b j := by
    obtain ⟨c,bc,ic⟩ := third b i
    rw [full,← hb]
    exact core_gap A ho hi bc ic hb hw U T sub sm
  have floor (i) (hi : b ≠ i) : 7*k ≤ A b (a 0) + ∑ j ∈ C i, A i j := by
    have good : a 0 ∈ P := ma ▸ mem_map_of_mem a (mem_univ _)
    have h := gap i hi ∅ (empty_subset _) {a 0} (singleton_subset_iff.mpr good)
      (by rw [sum_empty,sum_singleton]; exact lt_trans hk (pos 0))
    rw [sum_empty,sum_singleton,full] at h
    omega
  obtain ⟨u,bu,yn,low,equ⟩ := clean_witness A b hk hc hb hp card (pos 0) least floor
  let Y := C u
  let y (j) := 5*A u j
  have lowY : (∑ j ∈ Y, y j) < 30*k := by
    change (∑ j ∈ Y, A u j) < 6*k at low
    unfold y
    rw [← mul_sum]
    omega
  refine ⟨p,Y,y,fun i j le => Nat.mul_le_mul_left 5 (order le),Nat.mul_lt_mul_of_pos_left
    (pos 0) (by decide),total,fun j hj => Nat.mul_lt_mul_of_pos_left (mem_filter.mp hj).2
    (by decide),yn,lowY,?_,?_⟩
  · intro T sub U lt
    have := scaled_gap (A b) (A u) (gap u bu) a ma T sub U lt
    rw [show (∑ j, 5*A b (a j)) = 35*k from total] at this
    exact this
  intro v d bin high
  have peak : d < ∑ j, v (5*A b j) := by
    have cut : (∑ j ∈ P, v (5*A b j)) ≤ ∑ j, v (5*A b j) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    rw [← ma,sum_map] at cut
    exact high.trans_le cut
  obtain ⟨i,poor⟩ : ∃ i, (∑ j, v (5*A i j)) < d := by
    by_contra! h
    refine price_contradiction A (fun x => v (5*x)) d b ?_ h peak
    intro j
    apply bin (fun r => 5*A r j)
    rw [← mul_sum]
    have := hc j
    omega
  have bi : b ≠ i := by intro e; subst i; omega
  let S := C i
  let x (j) := 5*A i j
  let g := 35*k - ∑ j ∈ S, x j
  have le : (∑ j ∈ S, A i j) ≤ ∑ j, A i j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  have amount : (∑ j ∈ S, x j) = 5 * ∑ j ∈ S, A i j := by unfold x; rw [← mul_sum]
  have sum : (∑ j ∈ S, x j) + g = 35*k :=
    Nat.add_sub_of_le (by have := hm i; omega)
  have f : 7*k ≤ A b (a 0) + ∑ j ∈ S, A i j := floor i bi
  refine ⟨S,x,g,fun j hj => Nat.mul_lt_mul_of_pos_left (mem_filter.mp hj).2
    (by decide),sum,by unfold p; omega,?_,?_,?_,?_⟩
  · intro j _ l _ ne
    have := pair i bi j l ne
    unfold x
    omega
  · intro T sub U lt
    have h := scaled_gap (A b) (A i) (gap i bi) a ma T sub U lt
    change (∑ j, p j) + (∑ j ∈ T, x j) ≤ (∑ j ∈ S, x j) + ∑ j ∈ U, p j at h
    omega
  · intro high T sub U su lt
    change 5*A b (a 0) + g ≤ 10*k at high
    have above : (∑ j, A w j) + (A b (a 0)-k) < ∑ j, A i j := by
      have := pos 0
      omega
    have iu : i ≠ u := by
      intro h
      have e : (∑ j ∈ S, x j) = ∑ j ∈ Y, y j := by
        unfold S x Y y
        rw [h]
      have := pos 0
      omega
    obtain ⟨c,ic,uc⟩ := third i u
    have ss : U ⊆ univ.filter (fun j => A b (a 0)-k < A u j) := by rw [equ]; exact su
    unfold y x at lt ⊢
    simp only [← mul_sum] at lt ⊢
    have h := core_gap_above A ho iu ic uc above T U ss (by omega)
    rw [equ] at h
    change (∑ j, A i j) + (∑ j ∈ U, A u j) ≤ (∑ j ∈ Y, A u j) + ∑ j ∈ T, A i j at h
    omega
  · exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => Nat.zero_le _)) poor

/-- The remaining five-entry case must contain an isolated large entry. -/
lemma must_isolate {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 0 < k)
    (p : Fin 5 → ℕ) (Y : Finset ι) (y : ι → ℕ)
    (mon : Monotone p) (lo : 5*k < p 0) (tot : ∑ i, p i = 35*k)
    (hy : ∀ i ∈ Y, 5*k < y i) (yn : 2 ≤ Y.card) (low : (∑ i ∈ Y, y i) < 30*k)
    (law : ∀ T ⊆ Y, ∀ U : Finset (Fin 5), (∑ i ∈ T, y i) < ∑ j ∈ U, p j →
        35*k + (∑ i ∈ T, y i) ≤ (∑ i ∈ Y, y i) + ∑ j ∈ U, p j)
    (demand : ∀ (v : ℕ → ℕ) (d : ℕ), (∀ a : ι → ℕ, (∑ i, a i) < 30*k → (∑ i, v (a i)) ≤ d) →
        d < (∑ j, v (p j)) →
        ∃ (S : Finset ι) (x : ι → ℕ) (g : ℕ),
          (∀ i ∈ S, 5*k < x i) ∧ (∑ i ∈ S, x i) + g = 35*k ∧ g ≤ p 0 ∧
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j < 30*k) ∧
          (∀ T ⊆ S, ∀ U : Finset (Fin 5), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
            (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j) ∧
          (p 0 + g ≤ 10*k → ∀ T ⊆ S, ∀ U ⊆ Y, (∑ i ∈ U, y i) < (∑ j ∈ T, x j) →
            (∑ j ∈ S, x j) + (∑ i ∈ U, y i) ≤ (∑ t ∈ Y, y t) + ∑ j ∈ T, x j) ∧
          (∑ i ∈ S, v (x i)) < d) : p 3 + 5*k < p 4 := by
  have one (i) (hi : i ∈ Y) (U) (lt : y i < ∑ j ∈ U, p j) :
      35*k + y i ≤ (∑ t ∈ Y, y t) + ∑ j ∈ U, p j := by
    simpa only [sum_singleton] using law {i} (singleton_subset_iff.mpr hi) U
      (by rw [sum_singleton]; exact lt)
  rcases five_split Y y p mon lo tot hy yn low one with close | done
  · obtain ⟨v,r,upper,lower⟩ := five_prices k hk
    have peak := near_peak p mon lo tot close v r lower
    obtain ⟨S,x,g,hx,ht,gap,_,avoid,compat,bad⟩ :=
      demand v 24 (fun a h => five_bin v upper a h) peak
    have floor := (near_bounds p mon lo tot close).2.2.2.2.2.2
    exfalso
    refine (not_le_of_gt bad) (near_ordinary S Y x y p mon lo tot close hx ht gap avoid
      hy yn low one ?_ v r lower)
    intro high T ts i hi lt
    simpa only [sum_singleton] using compat (by omega) T ts {i}
      (singleton_subset_iff.mpr hi) (by rwa [sum_singleton])
  · exact done

-- The very large isolated job.

/-- At the far end of the isolated case, raise the price of an
almost full column to 50k. There is only space beside it for one
retained entry of price 10k. -/
lemma split_column {ι : Type} [Fintype ι] [DecidableEq ι] (k E : ℕ)
    (wide : 115*k ≤ 9*E) (top : E < 15*k) (v : ℕ → ℕ)
    (form : ∀ a, v a = if a ≤ 5*k then 0 else if 25*k ≤ a then 60*k else
      if 35*k+E ≤ 2*a then 50*k else if 2*a+E < 25*k then 10*k else 2*a)
    (x : ι → ℕ) (cap : (∑ i, x i) < 30*k) : (∑ i, v (x i)) ≤ 60*k := by
  by_cases large : ∃ i, 35*k+E ≤ 2*x i
  · obtain ⟨i,hi⟩ := large
    let B := univ.erase i
    have mass : (∑ j ∈ B, x j) + x i < 30*k := by
      unfold B
      rwa [sum_erase_add _ _ (mem_univ i)]
    rw [← sum_erase_add _ (fun j => v (x j)) (mem_univ i)]
    change (∑ j ∈ B, v (x j)) + v (x i) ≤ 60*k
    by_cases another : ∃ j ∈ B, 5*k < x j
    · obtain ⟨j,hj,big⟩ := another
      have le := single_le_sum (s:=B) (f:=x) (fun _ _ => Nat.zero_le _) hj
      have eq : ∑ l ∈ B, v (x l) = v (x j) := by
        refine sum_eq_single_of_mem j hj ?_
        intro l hl ne
        have pair : (∑ q ∈ ({l,j} : Finset ι), x q) ≤ ∑ q ∈ B, x q :=
          sum_le_sum_of_subset_of_nonneg (insert_subset hl (singleton_subset_iff.mpr hj))
            fun _ _ _ => Nat.zero_le _
        rw [sum_pair ne] at pair
        rw [form,if_pos (by omega)]
      rw [eq,form,form]
      split_ifs <;> omega
    · push Not at another
      have eq : ∑ j ∈ B, v (x j) = 0 := by
        exact sum_eq_zero fun j hj => by rw [form,if_pos (another j hj)]
      rw [eq,form]
      split_ifs <;> omega
  · push Not at large
    have le (i) : v (x i) ≤ 2*x i := by
      have := large i
      rw [form]
      split_ifs <;> omega
    have bound := sum_le_sum (s:=univ) (fun i _ => le i)
    rw [← mul_sum] at bound
    omega

/-- After setting two small jobs aside, even a remainder of price
just under 40k cannot weigh as much as the four light marked jobs. -/
lemma split_mass {ι : Type} [DecidableEq ι] (S : Finset ι) (x v : ι → ℕ)
    (k E : ℕ) (wide : 115*k ≤ 9*E) (top : E < 15*k)
    (base : ∀ i ∈ S, 10*k ≤ v i)
    (raw : ∀ i ∈ S, 25*k ≤ 2*x i + E → 2*x i ≤ v i)
    (cost : (∑ i ∈ S, v i) < 40*k) : (∑ i ∈ S, x i) + E < 35*k := by
  have num : S.card ≤ 3 := by
    have le := sum_le_sum (s:=S) base
    rw [sum_const,smul_eq_mul] at le
    by_contra! h
    have := Nat.mul_le_mul_right (10*k) (show 4 ≤ S.card from h)
    omega
  by_cases large : ∃ i ∈ S, 25*k ≤ 2*x i + E
  · obtain ⟨i,hi,e⟩ := large
    have slack (j) (hj : j ∈ S.erase i) : 2*x j ≤ v j + (15*k-E) := by
      have low := base _ (mem_erase.mp hj).2
      have mid := raw _ (mem_erase.mp hj).2
      omega
    have bound := sum_le_sum (s:=S.erase i) slack
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hi] at bound
    have := Nat.mul_le_mul_right (15*k-E) (show S.card-1 ≤ 2 by omega)
    have := sum_erase_add S x hi
    have := sum_erase_add S v hi
    have := raw _ hi e
    omega
  · push Not at large
    have le := sum_le_sum (s:=S) (fun i hi =>
      show 2*x i ≤ 25*k-E by have := large i hi; omega)
    rw [← mul_sum,sum_const,smul_eq_mul] at le
    have := Nat.mul_le_mul_right (25*k-E) num
    omega

/-- The gap against a marking packet is equivalent to a lower bound
on what remains after removing a lighter packet on the other row. -/
lemma rest_gap {ι : Type} [DecidableEq ι] (S : Finset ι) (x : ι → ℕ)
    (p : Fin 5 → ℕ) {k g : ℕ}
    (ht : (∑ i ∈ S, x i) + g = 35*k)
    (avoid : ∀ T ⊆ S, ∀ U : Finset (Fin 5), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
      (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j)
    (T) (sub : T ⊆ S) (U) (sm : (∑ i ∈ T, x i) < ∑ j ∈ U, p j) :
    35*k ≤ (∑ j ∈ U, p j) + ∑ i ∈ S \ T, x i := by
  have := avoid T sub U sm
  have eq : (∑ i ∈ S \ T, x i) + (∑ i ∈ T, x i) = ∑ i ∈ S, x i := sum_sdiff sub
  omega

lemma split_first_two (p : Fin 5 → ℕ) {k : ℕ}
    (mon : Monotone p) (lo : 5*k < p 0) (tot : ∑ i, p i = 35*k)
    {g z : ℕ} (big : p 4 < 2*g + 5*k)
    (avoid : ∀ U : Finset (Fin 5), z < ∑ j ∈ U, p j → z+g ≤ ∑ j ∈ U, p j)
    (sm : z < p 4) : z+g ≤ p 0 + p 1 ∧ 2*(z+g)+p 4 ≤ 35*k := by
  obtain ⟨_,_,_,_⟩ := sorted_five p mon
  rw [Fin.sum_univ_five] at tot
  have large := avoid {4} (by rwa [sum_singleton])
  rw [sum_singleton] at large
  have first := avoid {0,1} (by rw [sum_pair (by decide : (0 : Fin 5) ≠ 1)]; omega)
  rw [sum_pair (by decide : (0 : Fin 5) ≠ 1)] at first
  omega

lemma split_none {ι : Type} [DecidableEq ι] (S : Finset ι) (x : ι → ℕ)
    (p : Fin 5 → ℕ) {k g : ℕ}
    (mon : Monotone p) (lo : 5*k < p 0) (tot : ∑ i, p i = 35*k)
    (wide : 115*k ≤ 9*p 4)
    (ht : (∑ i ∈ S, x i) + g = 35*k) (gap : g ≤ p 0)
    (avoid : ∀ T ⊆ S, ∀ U : Finset (Fin 5), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
      (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j)
    (raw : ∀ i ∈ S, 25*k ≤ 2*x i + p 4)
    (lim : ∀ i ∈ S, x i < 25*k)
    (small : 5*k < g) : False := by
  have all (i) (hi : i ∈ S) : p 4 ≤ x i := by
    by_contra! h
    have top : p 4 < 15*k := by
      obtain ⟨_,_,_,_⟩ := sorted_five p mon
      rw [Fin.sum_univ_five] at tot
      omega
    have := split_first_two p mon lo tot (z:=x i) (g:=g) (by omega)
      (fun U lt => by
        simpa only [sum_singleton] using avoid {i} (singleton_subset_iff.mpr hi) U
          (by rwa [sum_singleton])) h
    have := raw i hi
    omega
  have num : S.card ≤ 2 := by
    by_contra! many
    have le := sum_le_sum (s:=S) all
    rw [sum_const,smul_eq_mul] at le
    have := Nat.mul_le_mul_right (p 4) (show 3 ≤ S.card from many)
    omega
  have ne : S.Nonempty := by
    by_contra! z
    rw [z,sum_empty] at ht
    rw [Fin.sum_univ_five] at tot
    obtain ⟨_,_,_,_⟩ := sorted_five p mon
    omega
  obtain ⟨i,hi,large⟩ := exists_max_image S x ne
  have size := card_erase_of_mem hi
  have rest := sum_erase_add S x hi
  have lower := all i hi
  have bound := lim i hi
  have minrest : 15*k ≤ ∑ j ∈ S.erase i, x j := by
    have one : (S.erase i).Nonempty := by
      by_contra! z
      rw [z,sum_empty] at rest
      obtain ⟨_,_,_,_⟩ := sorted_five p mon
      rw [Fin.sum_univ_five] at tot
      omega
    obtain ⟨j,hj⟩ := one
    have large' := (all j (mem_erase.mp hj).2).trans
      (single_le_sum (s:=S.erase i) (f:=x) (fun _ _ => Nat.zero_le _) hj)
    have h := avoid {i} (singleton_subset_iff.mpr hi) {4,0} (by
      rw [sum_singleton,sum_pair (by decide : (4 : Fin 5) ≠ 0)]
      omega)
    rw [sum_singleton,sum_pair (by decide : (4 : Fin 5) ≠ 0)] at h
    obtain ⟨_,_,_,_⟩ := sorted_five p mon
    rw [Fin.sum_univ_five] at tot
    omega
  have cap := sum_le_sum (s:=S.erase i) fun j hj => large j (mem_erase.mp hj).2
  rw [sum_const,smul_eq_mul] at cap
  have := Nat.mul_le_mul_right (x i) (show (S.erase i).card ≤ 1 by omega)
  omega

/-- A single discounted item forces a second item below the giant.
Those two together reach the giant but fall short of the lightest
marked triple, which gives incompatible bounds on the remaining mass. -/
lemma split_single {ι : Type} [DecidableEq ι] (S : Finset ι) (x : ι → ℕ)
    (p : Fin 5 → ℕ) {k g : ℕ}
    (mon : Monotone p) (lo : 5*k < p 0) (tot : ∑ i, p i = 35*k)
    (wide : 115*k ≤ 9*p 4)
    (ht : (∑ i ∈ S, x i) + g = 35*k)
    (avoid : ∀ T ⊆ S, ∀ U : Finset (Fin 5), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
      (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j)
    (hx : ∀ i ∈ S, 5*k < x i)
    (i) (hi : i ∈ S) (small : 2*x i + p 4 < 25*k)
    (cheap : (∑ j ∈ S.erase i, x j) < 25*k)
    (lim : ∀ j ∈ S.erase i, 2*x j < 35*k + p 4) : False := by
  obtain ⟨_,_,_,_⟩ := sorted_five p mon
  have total := tot
  rw [Fin.sum_univ_five] at total
  have top : p 4 < 15*k := by omega
  have eq := sum_erase_add S x hi
  have big : p 4 < 2*g + 5*k := by omega
  have one (j) (hj : j ∈ S) (U) (lt : x j < ∑ t ∈ U, p t) : x j+g ≤ ∑ t ∈ U, p t := by
    simpa only [sum_singleton] using avoid {j} (singleton_subset_iff.mpr hj) U
      (by rwa [sum_singleton])
  have b := split_first_two p mon lo tot big (one i hi) (by omega)
  obtain ⟨j,hj,below⟩ : ∃ j ∈ S.erase i, x j < p 4 := by
    by_contra! h
    have le := sum_le_sum (s:=S.erase i) h
    rw [sum_const,smul_eq_mul] at le
    have card : (S.erase i).card ≤ 1 := by
      by_contra! e
      have := Nat.mul_le_mul_right (p 4) (show 2 ≤ (S.erase i).card from e)
      omega
    rcases (S.erase i).eq_empty_or_nonempty with z|⟨j,hj⟩
    · rw [z,sum_empty] at eq
      omega
    · have h' := lim j hj
      have e := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj)
        (show (S.erase i).card ≤ ({j} : Finset ι).card by rw [card_singleton]; omega)
      rw [← e,sum_singleton] at eq
      omega
  obtain ⟨ne,js⟩ := mem_erase.mp hj
  have high := hx j js
  have c := split_first_two p mon lo tot big (one j js) below
  have pair (U) (lt : x j + x i < ∑ t ∈ U, p t) : x j + x i + g ≤ ∑ t ∈ U, p t := by
    have h := avoid {j,i} (insert_subset js (singleton_subset_iff.mpr hi)) U
    rw [sum_pair ne] at h
    exact h lt
  have ge : p 4 ≤ x j + x i := by
    by_contra! h
    have := pair {4} (by rwa [sum_singleton])
    rw [sum_singleton] at this
    omega
  have packet := pair {0,1,2} (by
    simp only [sum_insert (by decide : (0 : Fin 5) ∉ ({1,2} : Finset (Fin 5))),
      sum_pair (by decide : (1 : Fin 5) ≠ 2)]
    omega)
  simp only [sum_insert (by decide : (0 : Fin 5) ∉ ({1,2} : Finset (Fin 5))),
    sum_pair (by decide : (1 : Fin 5) ≠ 2)] at packet
  omega

/-- The isolated peak job cannot reach 23/9 in units with peak 7.
The two cutoff prices match at column capacity. -/
lemma extreme_five {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (p : Fin 5 → ℕ) (Y : Finset ι) (y : ι → ℕ)
    (mon : Monotone p) (lo : 5*k < p 0) (tot : ∑ i, p i = 35*k)
    (demand : ∀ (v : ℕ → ℕ) (d : ℕ), (∀ a : ι → ℕ, (∑ i, a i) < 30*k → (∑ i, v (a i)) ≤ d) →
        d < (∑ j, v (p j)) →
        ∃ (S : Finset ι) (x : ι → ℕ) (g : ℕ),
          (∀ i ∈ S, 5*k < x i) ∧ (∑ i ∈ S, x i) + g = 35*k ∧ g ≤ p 0 ∧
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j < 30*k) ∧
          (∀ T ⊆ S, ∀ U : Finset (Fin 5), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
            (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j) ∧
          (p 0 + g ≤ 10*k → ∀ T ⊆ S, ∀ U ⊆ Y, (∑ i ∈ U, y i) < (∑ j ∈ T, x j) →
            (∑ j ∈ S, x j) + (∑ i ∈ U, y i) ≤ (∑ t ∈ Y, y t) + ∑ j ∈ T, x j) ∧
          (∑ i ∈ S, v (x i)) < d) : 9*p 4 < 115*k := by
  by_contra! wide
  obtain ⟨_,_,_,_⟩ := sorted_five p mon
  have total := tot
  rw [Fin.sum_univ_five] at total
  have top : p 4 < 15*k := by omega
  let v (a : ℕ) := if a ≤ 5*k then 0 else if 25*k ≤ a then 60*k else
    if 35*k+p 4 ≤ 2*a then 50*k else if 2*a+p 4 < 25*k then 10*k else 2*a
  have base (a) (ha : 5*k < a) : 10*k ≤ v a := by
    unfold v
    split_ifs <;> omega
  have peak : 60*k < ∑ j, v (p j) := by
    have := base (p 0) lo
    have := base (p 1) (by omega)
    have := base (p 2) (by omega)
    have := base (p 3) (by omega)
    have : 20*k < v (p 4) := by unfold v; split_ifs <;> omega
    rw [Fin.sum_univ_five]
    omega
  obtain ⟨S,x,g,hx,ht,gap,_,avoid,_,bad⟩ :=
    demand v (60*k) (fun a h => split_column k _ wide top v (fun _ => rfl) a h) peak
  have cheap (i) (hi : i ∈ S) : v (x i) < 60*k :=
    (single_le_sum (s:=S) (f:=fun a => v (x a)) (fun _ _ => Nat.zero_le _) hi).trans_lt bad
  have lim (i) (hi : i ∈ S) : x i < 25*k := by
    have h := cheap i hi
    have := hx i hi
    unfold v at h
    split_ifs at h <;> omega
  have raw (i) (hi : i ∈ S) (mid : 25*k ≤ 2*x i + p 4) : 2*x i ≤ v (x i) := by
    have := hx i hi
    have := lim i hi
    unfold v
    split_ifs <;> omega
  have ten (i) (hi : i ∈ S) (sm : 2*x i + p 4 < 25*k) : v (x i) = 10*k := by
    have := hx i hi
    unfold v
    split_ifs <;> omega
  by_cases small : ∃ i ∈ S, 2*x i + p 4 < 25*k
  · obtain ⟨i,hi,sm⟩ := small
    have vi := ten i hi sm
    have budget : (∑ j ∈ S.erase i, v (x j)) < 50*k := by
      have := sum_erase_add S (fun j => v (x j)) hi
      omega
    have other (j) (hj : j ∈ S.erase i) : 25*k ≤ 2*x j + p 4 := by
      by_contra! tiny
      obtain ⟨ne,sj⟩ := mem_erase.mp hj
      let T : Finset ι := {j,i}
      have ts : T ⊆ S := insert_subset sj (singleton_subset_iff.mpr hi)
      have tv : (∑ t ∈ T, v (x t)) = 20*k := by
        unfold T
        rw [sum_pair ne,ten j sj tiny,vi]
        omega
      have remain : (∑ t ∈ S \ T, v (x t)) < 40*k := by
        have h : (∑ t ∈ S \ T, v (x t)) + (∑ t ∈ T, v (x t)) = ∑ t ∈ S, v (x t) :=
          sum_sdiff ts
        omega
      have low := split_mass (S \ T) x (fun t => v (x t)) k _ wide top
        (fun t ht => base _ (hx t (mem_sdiff.mp ht).1))
        (fun t ht => raw t (mem_sdiff.mp ht).1) remain
      have reach := rest_gap S x p ht avoid T ts {4} (by
        unfold T
        rw [sum_singleton,sum_pair ne]
        omega)
      rw [sum_singleton] at reach
      omega
    have rest := sum_le_sum (s:=S.erase i) (fun j hj => raw j (mem_erase.mp hj).2 (other j hj))
    rw [← mul_sum] at rest
    refine split_single S x p mon lo tot wide ht avoid hx i hi sm (by omega) ?_
    intro j hj
    have h := (single_le_sum (s:=S.erase i) (f:=fun t => v (x t))
      (fun _ _ => Nat.zero_le _) hj).trans_lt budget
    have := hx j (mem_erase.mp hj).2
    unfold v at h
    split_ifs at h <;> omega
  · push Not at small
    have h := sum_le_sum (s:=S) (fun i hi => raw i hi (small i hi))
    rw [← mul_sum] at h
    exact split_none S x p mon lo tot wide ht gap avoid small lim (by omega)

-- An intermediate isolated job.

/-- Only the first four multiples need the gap property here. -/
lemma four_grid {ι : Type} [DecidableEq ι] (s : Finset ι) (x r : ι → ℕ)
    {h g : ℕ} (hh : 0 < h) (hg : h < 2*g)
    (bound : ∀ i ∈ s, x i < h*(r i+1))
    (count : (∑ i ∈ s, r i) ≤ 3)
    (avoid : ∀ t ⊆ s, ∀ b ≤ 4, (∑ i ∈ t, x i) < h*b → (∑ i ∈ t, x i)+g ≤ h*b) :
    (∑ i ∈ s, x i)+g ≤ h*((∑ i ∈ s, r i)+1) := by
  induction s using Finset.induction_on with
  | empty => apply avoid _ (Subset.rfl) _ (by simp); simp [hh]
  | @insert a s ha ih =>
    have sub := subset_insert a s
    have mem := mem_insert_self a s
    have total := count
    rw [sum_insert ha] at total
    have prev := ih (fun i hi => bound i (sub hi)) (by omega)
      (fun t ht => avoid t (ht.trans sub))
    have single := avoid {a} (singleton_subset_iff.mpr mem) (r a+1) (by omega)
      (by rw [sum_singleton]; exact bound a mem)
    rw [sum_singleton] at single
    apply avoid _ Subset.rfl _ (by omega)
    rw [sum_insert ha,sum_insert ha,mul_add h (_ + _), mul_add h (r a)]
    rw [Nat.mul_succ] at prev single
    omega

/-- An adjustable price for the remaining isolated case. One unit
of size L+s earns 6s. The price interpolates on the last 6s of
each unit. An item occupying a column on its own earns full price. -/
lemma ramp_prices (L s : ℕ) (base : 0 < L) (cap : 6*s ≤ L) (ps : 0 < s) :
    ∃ (v r : ℕ → ℕ), (∀ x, x ≤ L → v x = 0) ∧ (∀ x, 5*L ≤ x → v x = 30*s) ∧
      (∀ x, x < 5*L → ∃ q : ℕ, v x ≤ 6*(s*q) ∧ v x + (L-5*s)*q ≤ x) ∧
      ∀ x, L < x → x < 5*L →
        5*s < v x ∧ 6*(s*r x) ≤ v x ∧ x ≤ v x + (L-5*s)*(r x+1) ∧
        (L+s)*r x ≤ x ∧ x < (L+s)*(r x+1) ∧ (2*L ≤ x → 10*s ≤ v x) := by
  let r (x) := x/(L+s)
  let t (x) := x%(L+s)
  let v (x) := if x ≤ L then 0 else if 5*L ≤ x then 30*s else 6*(s*r x)+(t x-(L-5*s))
  have eq (x) : t x + (L-5*s)*r x + 6*(s*r x) = x := by
    rw [add_assoc, ← mul_assoc, ← add_mul,show L-5*s+6*s=L+s by omega]
    exact Nat.mod_add_div x (L+s)
  have rem (x) : t x < L+s := Nat.mod_lt _ (by omega)
  refine ⟨v,r,fun x h => if_pos h,?_,?_,?_⟩
  · intro x h
    unfold v
    rw [if_neg (by omega),if_pos h]
  · intro x h
    by_cases small : x ≤ L
    · exact ⟨0,by simp [v,small]⟩
    have := eq x
    have := rem x
    unfold v
    rw [if_neg small, if_neg (not_le.mpr h)]
    by_cases flat : t x ≤ L-5*s
    · exact ⟨r x,by omega,by omega⟩
    · refine ⟨r x+1,?_⟩
      rw [Nat.mul_succ,Nat.mul_succ]
      omega
  · intro x hx small
    have low (j : ℕ) : 6*(s*j) ≤ v x ∨ x ≤ v x + (L-5*s)*j := by
      unfold v
      rw [if_neg (not_le.mpr hx),if_neg (not_le.mpr small)]
      rcases le_or_gt j (r x) with h|h
      · have := Nat.mul_le_mul_left s h
        omega
      · have e := Nat.mul_le_mul_left (L-5*s) (show r x+1 ≤ j from h)
        rw [Nat.mul_succ] at e
        have := eq x
        omega
    have rank : 6*(s*r x) ≤ v x := by
      unfold v
      rw [if_neg (not_le.mpr hx),if_neg (not_le.mpr small)]
      omega
    have upper : x < (L+s)*(r x+1) := by
      rw [Nat.mul_succ]
      have h : t x+(L+s)*r x=x := Nat.mod_add_div _ _
      have := rem x
      omega
    have linear : x ≤ v x + (L-5*s)*(r x+1) := by
      have e := eq x
      have b := rem x
      unfold v
      rw [if_neg (not_le.mpr hx),if_neg (not_le.mpr small),Nat.mul_succ]
      omega
    refine ⟨?_,rank,linear,Nat.mul_div_le x _,upper,?_⟩
    · have h := low 1
      omega
    · intro le
      have h := low 2
      omega

lemma ramp_column {ι : Type} [Fintype ι] [DecidableEq ι] (L s : ℕ)
    (v : ℕ → ℕ)
    (zero : ∀ x, x ≤ L → v x = 0)
    (solo : ∀ x, 5*L ≤ x → v x = 30*s)
    (upper : ∀ x, x < 5*L → ∃ q : ℕ, v x ≤ 6*(s*q) ∧ v x+(L-5*s)*q ≤ x)
    (x : ι → ℕ) (tot : (∑ i, x i) < 6*L) : (∑ i, v (x i)) ≤ 30*s := by
  by_cases large : ∃ i, 5*L ≤ x i
  · obtain ⟨i,hi⟩ := large
    have eq : ∑ j, v (x j) = v (x i) := by
      refine sum_eq_single_of_mem i (mem_univ _) ?_
      intro j _ ne
      have le : (∑ t ∈ ({j,i} : Finset ι), x t) ≤ ∑ t, x t :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      rw [sum_pair ne] at le
      exact zero _ (by omega)
    rw [eq,solo _ hi]
  · push Not at large
    choose q qa qb using (fun i => upper (x i) (large i))
    have f := sum_le_sum (s:=univ) (fun i _ => qa i)
    have g := sum_le_sum (s:=univ) (fun i _ => qb i)
    rw [← mul_sum, ← mul_sum] at f
    rw [sum_add_distrib,← mul_sum] at g
    rcases le_or_gt (∑ i, q i) 5 with e|e
    · have := Nat.mul_le_mul_left s e
      omega
    · have := Nat.mul_le_mul_left (L-5*s) (show 6 ≤ ∑ i, q i from e)
      omega

lemma isolated_bounds (p : Fin 5 → ℕ) {L h : ℕ}
    (mon : Monotone p) (lo : L < p 0) (tot : ∑ i, p i = 7*L)
    (iso : p 3 + L < p 4) (avg : 4*h + p 4 = 7*L) (minh : 10*L < 9*h) :
    p 0 ≤ h ∧ h ≤ p 3 ∧ 2*p 3 < 3*L ∧ 5*h < 6*L ∧ 2*L < p 4 ∧ p 4 < 3*L := by
  obtain ⟨_,_,_,_⟩ := sorted_five p mon
  rw [Fin.sum_univ_five] at tot
  omega

lemma light_mean (p : Fin 5 → ℕ) {h g z : ℕ}
    (mon : Monotone p) (tight : p 3 < p 0 + g)
    (avg : p 0 + p 1 + p 2 + p 3 = 4*h)
    (avoid : ∀ U : Finset (Fin 5), z < ∑ j ∈ U, p j → z+g ≤ ∑ j ∈ U, p j)
    (b : ℕ) (hb : b ≤ 4) (lt : z < h*b) : z+g ≤ h*b := by
  let Q : Finset (Fin 5) := univ.erase 4
  have num : Q.card = 4 := by decide
  have full : ∑ i ∈ Q, p i = 4*h := by
    have := sum_erase_add univ p (mem_univ (4 : Fin 5))
    rw [Fin.sum_univ_five] at this
    unfold Q
    omega
  have step (i) (_ : i ∈ Q) (j) (hj : j ∈ Q) : p j < p i + g := by
    have := (mem_erase.mp hj).1
    have := mon (show 0 ≤ i by omega)
    have := mon (show j ≤ 3 by omega)
    omega
  have small : Q.card*z < b*(∑ i ∈ Q, p i) := by
    rw [num,full]
    nlinarith
  have f := mean_gap p step (fun U _ => avoid U) (by omega : b ≤ Q.card) small
  rw [num,full] at f
  nlinarith

/-- Above half the mean light job size, the forbidden interval
prevents two remainders from carrying. Apply this to both parts
of a proper split so that a fifth light job is never required. -/
lemma ramp_gap {ι : Type} [DecidableEq ι] (S : Finset ι) (x r : ι → ℕ)
    (p : Fin 5 → ℕ) {L h g : ℕ}
    (mon : Monotone p) (lo : L < p 0) (tot : ∑ i, p i = 7*L)
    (iso : p 3 + L < p 4) (avg : 4*h + p 4 = 7*L) (minh : 10*L < 9*h)
    (hx : ∀ i ∈ S, L < x i ∧ x i < 5*L)
    (ht : (∑ i ∈ S, x i) + g = 7*L) (gap : g ≤ p 0)
    (avoid : ∀ T ⊆ S, ∀ U : Finset (Fin 5), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
      (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j)
    (count : (∑ i ∈ S, r i) ≤ 4)
    (bound : ∀ i ∈ S, x i < h*(r i+1)) : 2*g ≤ h := by
  by_contra! big
  obtain ⟨_,_,_,_,_,_⟩ := isolated_bounds p mon lo tot iso avg minh
  rw [Fin.sum_univ_five] at tot
  have pos (i) (hi : i ∈ S) : 1 ≤ r i := by
    have xi := hx i hi
    have limit : p 3 ≤ x i := by
      by_contra! lt
      have u := avoid {i} (singleton_subset_iff.mpr hi) {3}
        (by rwa [sum_singleton,sum_singleton])
      rw [sum_singleton,sum_singleton] at u
      omega
    by_contra! low
    have f := bound i hi
    rw [show r i = 0 by omega] at f
    omega
  have block (T) (sub : T ⊆ S) (f : (∑ i ∈ T, r i) ≤ 3) :
      (∑ i ∈ T, x i)+g ≤ h*((∑ i ∈ T, r i)+1) := by
    refine four_grid T x r (by omega) big (fun i hi => bound i (sub hi)) f ?_
    intro U us
    exact light_mean (h:=h) p mon (by omega) (by omega) (avoid U (us.trans sub))
  obtain ⟨i,hi⟩ : S.Nonempty := by
    by_contra! empty
    rw [empty,sum_empty] at ht
    omega
  have eq := sum_erase_add S x hi
  obtain ⟨j,hj⟩ : (S.erase i).Nonempty := by
    by_contra! empty
    rw [empty,sum_empty] at eq
    have := hx i hi
    omega
  have rem := sum_erase_add S r hi
  have := pos i hi
  have := (pos j (mem_erase.mp hj).2).trans
    (single_le_sum (s:=S.erase i) (f:=r) (fun _ _ => Nat.zero_le _) hj)
  have f := block (S.erase i) (erase_subset _ _) (by omega)
  have u := block {i} (singleton_subset_iff.mpr hi) (by rw [sum_singleton]; omega)
  rw [sum_singleton,sum_singleton] at u
  have b := add_le_add f u
  rw [← mul_add] at b
  have := Nat.mul_le_mul_left h (show (∑ i' ∈ S.erase i, r i')+1+(r i+1) ≤ 6 by omega)
  omega

/-- Count integer price units and whole jobs at the same time. -/
lemma ramp_totals {ι : Type} (S : Finset ι) (x v r : ι → ℕ) {L s : ℕ}
    (bounds : ∀ i ∈ S, L < x i ∧ x i < 5*L ∧ 5*s < v i ∧ 6*(s*r i) ≤ v i ∧
      x i ≤ v i + (L-5*s)*(r i+1) ∧ (L+s)*r i ≤ x i ∧ x i < (L+s)*(r i+1))
    (bad : (∑ i ∈ S, v i) < 30*s) :
    S.card ≤ 5 ∧ (∑ i ∈ S, r i) ≤ 4 ∧
    (∑ i ∈ S, x i) < 30*s + (L-5*s)*((∑ i ∈ S, r i)+S.card) := by
  have b := sum_le_sum (s:=S) (fun i hi => (bounds i hi).2.2.1.le)
  have c := sum_le_sum (s:=S) (fun i hi => (bounds i hi).2.2.2.1)
  have d := sum_le_sum (s:=S) (fun i hi => (bounds i hi).2.2.2.2.1)
  rw [sum_const,smul_eq_mul] at b
  rw [← mul_sum,← mul_sum] at c
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at d
  refine ⟨?_,?_,by omega⟩
  · by_contra! h
    have := Nat.mul_le_mul_right (5*s) (show 6 ≤ S.card from h)
    omega
  · by_contra! h
    have := Nat.mul_le_mul_left s (show 5 ≤ ∑ i ∈ S, r i from h)
    omega

lemma ramp_length {ι : Type} [DecidableEq ι] (S : Finset ι) (x v r : ι → ℕ)
    (p : Fin 5 → ℕ) {L h g s : ℕ}
    (mon : Monotone p) (lo : L < p 0) (tot : ∑ i, p i = 7*L)
    (iso : p 3 + L < p 4) (avg : 4*h + p 4 = 7*L) (minh : 10*L < 9*h)
    (check : L < 9*s) (cap : 6*s ≤ L)
    (floor : L+s ≤ h) (choice : L+s = h ∨ 6*s = L)
    (ht : (∑ i ∈ S, x i) + g = 7*L) (gap : g ≤ p 0)
    (avoid : ∀ T ⊆ S, ∀ U : Finset (Fin 5), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
      (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j)
    (bounds : ∀ i ∈ S, L < x i ∧ x i < 5*L ∧ 5*s < v i ∧ 6*(s*r i) ≤ v i ∧
      x i ≤ v i + (L-5*s)*(r i+1) ∧ (L+s)*r i ≤ x i ∧ x i < (L+s)*(r i+1))
    (bad : (∑ i ∈ S, v i) < 30*s) :
    2*g ≤ h ∧ L+s = h ∧ 6*s < L ∧ (S.card = 4 ∨ S.card = 5) ∧
      (S.card = 4 → 10*s < L+g) := by
  obtain ⟨card,cnt,wt⟩ := ramp_totals S x v r bounds bad
  obtain ⟨a,b,c,upper,_,_⟩ := isolated_bounds p mon lo tot iso avg minh
  have small := ramp_gap S x r p mon lo tot iso avg minh
    (fun i hi => ⟨(bounds i hi).1,(bounds i hi).2.1⟩) ht gap avoid cnt
    (fun i hi => (bounds i hi).2.2.2.2.2.2.trans_le (Nat.mul_le_mul_right _ floor))
  have four : 4 ≤ S.card := by
    by_contra! low
    have := Nat.mul_le_mul_left (L-5*s) (show (∑ i ∈ S, r i)+S.card ≤ 7 by omega)
    omega
  have delta (size : S.card = 4) : 10*s < L+g := by
    have := Nat.mul_le_mul_left (L-5*s) (show (∑ i ∈ S, r i)+S.card ≤ 8 by omega)
    omega
  have below : 6*s < L := by
    by_contra! hn
    have size : S.card = 5 := by
      by_contra e
      have := delta (by omega)
      omega
    have large : L < 2*g := by
      have := Nat.mul_le_mul_left (L-5*s) (show (∑ i ∈ S, r i)+S.card ≤ 9 by omega)
      omega
    have one (i) (hi : i ∈ S) : 1 ≤ r i := by
      have h := bounds i hi
      have mid : p 3 ≤ x i := by
        by_contra! e
        have f := avoid {i} (singleton_subset_iff.mpr hi) {3}
          (by rwa [sum_singleton,sum_singleton])
        rw [sum_singleton,sum_singleton] at f
        omega
      by_contra! e
      have u := h.2.2.2.2.2.2
      rw [show r i = 0 by omega] at u
      omega
    have le := sum_le_sum (s:=S) one
    rw [sum_const,smul_eq_mul] at le
    omega
  exact ⟨small,by omega,below,by omega,delta⟩

/-- Either there is a small job in the common low row, or it is a
pair of substantial jobs, forcing a larger mean on the peak. -/
lemma low_shapes {ι : Type} [DecidableEq ι] (Y : Finset ι) (y : ι → ℕ)
    (p : Fin 5 → ℕ) {L s : ℕ}
    (mon : Monotone p) (lo : L < p 0) (tot : ∑ i, p i = 7*L)
    (iso : p 3 + L < p 4) (avg : 4*(L+s) + p 4 = 7*L)
    (check : L < 9*s) (cap : 6*s < L)
    (hy : ∀ i ∈ Y, L < y i) (yn : 2 ≤ Y.card) (low : (∑ i ∈ Y, y i) < 6*L)
    (light : ∀ i ∈ Y, ∀ U : Finset (Fin 5), y i < ∑ j ∈ U, p j →
      7*L + y i ≤ (∑ t ∈ Y, y t) + ∑ j ∈ U, p j) :
    p 3 < L+2*s ∧
    ((∃ i ∈ Y, p 3 ≤ y i ∧ y i < L+2*s) ∨
     (L < 7*s ∧ ∃ i ∈ Y, p 4 ≤ y i ∧ y i < 2*L+3*s)) := by
  obtain ⟨_,_,_,_,_,_⟩ := isolated_bounds p mon lo tot iso avg (by omega)
  obtain ⟨_,_,_,_⟩ := sorted_five p mon
  rw [Fin.sum_univ_five] at tot
  have one (i) (hi : i ∈ Y) (j) (sm : y i < p j) : y i + L < p j := by
    have := light i hi {j} (by rwa [sum_singleton])
    rw [sum_singleton] at this
    omega
  by_cases small : ∃ i ∈ Y, y i < 2*L
  · obtain ⟨i,hi,e⟩ := small
    have lower := hy i hi
    have a : p 3 ≤ y i := by
      by_contra! h
      have := one i hi 3 h
      omega
    have b := light i hi {0,1} (by rw [sum_pair (by decide : (0 : Fin 5) ≠ 1)]; omega)
    rw [sum_pair (by decide : (0 : Fin 5) ≠ 1)] at b
    exact ⟨by omega,Or.inl ⟨i,hi,a,by omega⟩⟩
  · push Not at small
    have card : Y.card = 2 := by
      by_contra! ne
      have b := sum_le_sum (s:=Y) small
      rw [sum_const,smul_eq_mul] at b
      have := Nat.mul_le_mul_right (2*L) (show 3 ≤ Y.card by omega)
      omega
    obtain ⟨i,j,ne,e,ord⟩ : ∃ i j, i ≠ j ∧ Y = {i,j} ∧ y i ≤ y j := by
      obtain ⟨i,j,ne,e⟩ := card_eq_two.mp card
      rcases le_total (y i) (y j) with h|h
      · exact ⟨i,j,ne,e,h⟩
      · exact ⟨j,i,ne.symm,e.trans (pair_comm _ _),h⟩
    have hi : i ∈ Y := by rw [e]; simp
    have hj : j ∈ Y := by rw [e]; simp
    have mass : (∑ t ∈ Y, y t) = y i + y j := by rw [e,sum_pair ne]
    have big : p 4 ≤ y i := by
      by_contra! h
      have := one i hi 4 h
      have := small i hi
      omega
    have extra : p 4 + p 0 ≤ y j := by
      by_contra! h
      have := light j hj {4,0} (by rwa [sum_pair (by decide : (4 : Fin 5) ≠ 0)])
      rw [sum_pair (by decide : (4 : Fin 5) ≠ 0)] at this
      omega
    have large : p 4 + p 3 ≤ y j := by
      by_contra! h
      have := light j hj {4,3} (by rwa [sum_pair (by decide : (4 : Fin 5) ≠ 3)])
      rw [sum_pair (by decide : (4 : Fin 5) ≠ 3)] at this
      omega
    exact ⟨by omega,Or.inr ⟨by omega,i,hi,big,by omega⟩⟩

/-- Eliminate variable products before considering rows of four and five. -/
lemma rank_bands {ι : Type} [DecidableEq ι] (S Y : Finset ι) (x v r y : ι → ℕ)
    (p : Fin 5 → ℕ) {L g s : ℕ}
    (mon : Monotone p) (lo : L < p 0) (tot : ∑ i, p i = 7*L)
    (iso : p 3 + L < p 4) (avg : 4*(L+s) + p 4 = 7*L)
    (check : L < 9*s) (cap : 6*s < L)
    (ht : (∑ i ∈ S, x i) + g = 7*L)
    (avoid : ∀ T ⊆ S, ∀ U : Finset (Fin 5), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
      (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j)
    (bounds : ∀ i ∈ S, L < x i ∧ x i < 5*L ∧ 5*s < v i ∧ 6*(s*r i) ≤ v i ∧
      x i ≤ v i + (L-5*s)*(r i+1) ∧ (L+s)*r i ≤ x i ∧ x i < (L+s)*(r i+1))
    (hy : ∀ i ∈ Y, L < y i) (yn : 2 ≤ Y.card) (low : (∑ i ∈ Y, y i) < 6*L)
    (light : ∀ i ∈ Y, ∀ U : Finset (Fin 5), y i < ∑ j ∈ U, p j →
      7*L + y i ≤ (∑ t ∈ Y, y t) + ∑ j ∈ U, p j)
    (cross : ∀ T ⊆ S, ∀ i ∈ Y, y i < (∑ j ∈ T, x j) →
      (∑ j ∈ S, x j) + y i ≤ (∑ t ∈ Y, y t) + ∑ j ∈ T, x j) :
    (∀ i ∈ S, L < x i ∧ 5*s < v i ∧
        (x i < L+s → x i+g < L+2*s ∧ x i ≤ v i+(L-5*s)) ∧
        (L+s ≤ x i → 6*s ≤ v i) ∧
        (v i < 15*s → x i ≤ v i + 3*(L-5*s)) ∧
        (v i < 12*s → x i < 2*(L+s) ∧ x i ≤ v i + 2*(L-5*s))) ∧
    ((∃ t, L+s ≤ t ∧ t < L+2*s ∧
        (∀ i ∈ S, x i < L+s → x i+g ≤ t) ∧
        (∀ i ∈ S, t < x i → L+t < x i+g) ∧ p 3 ≤ t) ∨
      (L < 7*s ∧ ∃ z, p 4 ≤ z ∧ z < 2*L+3*s ∧
        ∀ T ⊆ S, z < (∑ i ∈ T, x i) → L+z < (∑ i ∈ T, x i)+g)) := by
  obtain ⟨_,d,_,_,_,_⟩ := isolated_bounds p mon lo tot iso avg (by omega)
  obtain ⟨upper,which⟩ := low_shapes Y y p mon lo tot iso avg check cap hy yn low light
  have sm (i) (hi : i ∈ S) (lt : x i < L+s) : x i + g ≤ p 3 := by
    have := avoid {i} (singleton_subset_iff.mpr hi) {3} (by
      rw [sum_singleton,sum_singleton]; omega)
    rw [sum_singleton,sum_singleton] at this
    exact this
  have reach (i) (hi : i ∈ Y) (T) (sub : T ⊆ S) (lt : y i < ∑ j ∈ T, x j) :
      L+y i < (∑ j ∈ T, x j) + g := by
    have := cross T sub i hi lt
    omega
  constructor
  · intro i hi
    obtain ⟨xl,_,vl,unit,mass,bot,top⟩ := bounds i hi
    refine ⟨xl,vl,?_,?_,?_,?_⟩
    · intro lt
      have := sm i hi lt
      have rank : r i = 0 := by
        by_contra! h
        have := Nat.mul_le_mul_left (L+s) (show 1 ≤ r i by omega)
        omega
      rw [rank] at mass
      omega
    · intro large
      have rank : 1 ≤ r i := by
        by_contra! h
        rw [show r i = 0 by omega] at top
        omega
      have := Nat.mul_le_mul_left s rank
      omega
    · intro lt
      have b : r i+1 ≤ 3 := by
        by_contra! h
        have := Nat.mul_le_mul_left s (show 3 ≤ r i by omega)
        omega
      have := Nat.mul_le_mul_left (L-5*s) b
      omega
    · intro lt
      have b : r i+1 ≤ 2 := by
        by_contra! h
        have := Nat.mul_le_mul_left s (show 2 ≤ r i by omega)
        omega
      have := Nat.mul_le_mul_left (L-5*s) b
      have := Nat.mul_le_mul_left (L+s) b
      omega
  · rcases which with ⟨i,hi,lower,small⟩|⟨up,i,hi,lower,small⟩
    · refine Or.inl ⟨y i,d.trans lower,small,fun j hj lt => (sm j hj lt).trans lower,?_,lower⟩
      intro j hj lt
      simpa only [sum_singleton] using reach i hi {j} (singleton_subset_iff.mpr hj)
        (by rwa [sum_singleton])
    · exact Or.inr ⟨up,y i,lower,small,reach i hi⟩

/-- On a five-job row one job must lose a point against the basic
unit price. This makes the gap so small that either shape of the
low row supplies an improving exchange. -/
lemma ramp_five (x v : Fin 5 → ℕ) {L g s : ℕ} (check : L < 9*s) (cap : 6*s < L)
    (ord : Monotone x) (total : (∑ i, x i) + g = 7*L) (cost : (∑ i, v i) < 30*s)
    (band : ∀ i, L < x i ∧ 5*s < v i ∧
        (x i < L+s → x i+g < L+2*s ∧ x i ≤ v i+(L-5*s)) ∧
        (L+s ≤ x i → 6*s ≤ v i) ∧
        (v i < 15*s → x i ≤ v i + 3*(L-5*s)) ∧
        (v i < 12*s → x i < 2*(L+s) ∧ x i ≤ v i + 2*(L-5*s)))
    (choice : (∃ t, L+s ≤ t ∧ t < L+2*s ∧ (x 0 < L+s → x 0+g ≤ t) ∧
        (t < x 4 → L+t < x 4+g)) ∨
      (L < 7*s ∧ ∃ z, 3*L ≤ z+4*s ∧ z < 2*L+3*s ∧
        (z < x 3 + x 4 → L+z < x 3 + x 4 + g))) : False := by
  obtain ⟨_,_,_,_⟩ := sorted_five x ord
  rw [Fin.sum_univ_five] at total cost
  obtain ⟨lo,b0,small0,a0,_,u0⟩ := band 0
  obtain ⟨_,b1,small1,a1,_,u1⟩ := band 1
  obtain ⟨_,b2,_,a2,_,u2⟩ := band 2
  obtain ⟨_,b3,_,a3,_,u3⟩ := band 3
  obtain ⟨_,b4,_,a4,_,u4⟩ := band 4
  have sm : x 0 < L+s := by
    by_contra! h
    have := a0 h
    have := a1 (by omega)
    have := a2 (by omega)
    have := a3 (by omega)
    have := a4 (by omega)
    omega
  obtain ⟨gap,disc⟩ := small0 sm
  have up4 := (u4 (by omega)).2
  rcases choice with ⟨t,upper,lower,below,higher⟩|⟨range,z,zl,zu,exchange⟩
  · have := below sm
    have has : t < x 4 := by omega
    have step := higher has
    have expensive : 9*s < v 4 := by omega
    have k1 : x 1 < L+s := by by_contra! h; have := a1 h; omega
    have k2 : x 2 < L+s := by by_contra! h; have := a2 h; omega
    have k3 : x 3 < L+s := by by_contra! h; have := a3 h; omega
    omega
  · have up2 := (u2 (by omega)).2
    have up3 := (u3 (by omega)).2
    have at1 : L+s ≤ x 1 := by
      by_contra! h
      have := (small1 h).2
      omega
    have low1 := a1 at1
    have low2 := a2 (by omega)
    have low3 := a3 (by omega)
    have low4 := a4 (by omega)
    have pair : z < x 3 + x 4 := by omega
    have := exchange pair
    omega

/-- Eliminate a four-job row by comparing its two middle jobs with
a marked two-job sum. The two middle sizes are the smallest pair
among the largest three. -/
lemma ramp_four (x v : Fin 4 → ℕ) (p : Fin 5 → ℕ) {L g s : ℕ}
    (mon : Monotone p) (lo : L < p 0) (tot : ∑ i, p i = 7*L)
    (iso : p 3 + L < p 4) (avg : 4*(L+s) + p 4 = 7*L)
    (check : L < 9*s)
    (ord : Monotone x) (total : (∑ i, x i) + g = 7*L) (cost : (∑ i, v i) < 30*s)
    (small : 2*g ≤ L+s) (large : 10*s < L+g)
    (band : ∀ i, L < x i ∧ 5*s < v i ∧
        (x i < L+s → x i+g < L+2*s ∧ x i ≤ v i+(L-5*s)) ∧
        (L+s ≤ x i → 6*s ≤ v i) ∧
        (v i < 15*s → x i ≤ v i + 3*(L-5*s)) ∧
        (v i < 12*s → x i < 2*(L+s) ∧ x i ≤ v i + 2*(L-5*s)))
    (choice : (∃ t, p 3 ≤ t ∧ t < L+2*s ∧ (x 0 < L+s → x 0+g ≤ t) ∧
        (t < x 1 → L+t < x 1+g)) ∨ L < 7*s)
    (pair1 : ∀ i, (4 : Fin 5) ≠ i → x 1+x 2 < p 4+p i → x 1+x 2+g ≤ p 4+p i)
    (pair2 : ∀ i, (4 : Fin 5) ≠ i → x 0+x 3 < p 4+p i → x 0+x 3+g ≤ p 4+p i)
    (last : p 3 < p 0+g → x 3 < 2*(L+s) → x 3+g ≤ 2*(L+s)) : False := by
  obtain ⟨le,reach,_,_,_,_⟩ := isolated_bounds p mon lo tot iso avg (by omega)
  have f01 := ord (show (0 : Fin 4) ≤ 1 by decide)
  have f12 := ord (show (1 : Fin 4) ≤ 2 by decide)
  have f23 := ord (show (2 : Fin 4) ≤ 3 by decide)
  rw [Fin.sum_univ_four] at total cost
  obtain ⟨lo0,b0,small0,a0,_,u0⟩ := band 0
  obtain ⟨_,b1,_,a1,_,u1⟩ := band 1
  obtain ⟨_,b2,_,a2,m2,u2⟩ := band 2
  obtain ⟨_,b3,_,a3,m3,u3⟩ := band 3
  have full : L+s ≤ x 0 := by
    by_contra! h
    have := (small0 h).1
    rcases choice with ⟨t,upper,lower,below,higher⟩|rang
    · have low := below h
      have exp (j : Fin 4) (hit : L+t < x j+g) : 9*s < v j := by
        by_contra! vlow
        have := ((band j).2.2.2.2.2 (by omega)).2
        omega
      have y : x 1 ≤ t := by
        by_contra! hi
        have := higher hi
        have := exp 1 (by omega)
        have := exp 2 (by omega)
        have := exp 3 (by omega)
        omega
      have high2 := m2 (by omega)
      have high3 := m3 (by omega)
      rcases lt_or_ge (v 2) (12*s) with lt|ge
      · have := (u2 lt).2
        omega
      · have := (u3 (by omega)).2
        omega
    · omega
  have low0 := a0 full
  have low1 := a1 (by omega)
  have low2 := a2 (by omega)
  have low3 := a3 (by omega)
  have up1 := (u1 (by omega)).2
  have up2 := (u2 (by omega)).2
  obtain ⟨lastsmall,up3⟩ := u3 (by omega)
  have middle : x 1+x 2 < p 4+(L+s) := by omega
  have mid := pair1 3 (by decide) (by omega)
  rcases choice with ⟨t,upper,lower,_,higher⟩|rang
  · have hi : t < x 1 := by omega
    have := higher hi
    omega
  · have tight : p 3 < p 0+g := by omega
    have endpt := last tight lastsmall
    have first := pair1 0 (by decide) (by omega)
    have far : p 4+(L+s) ≤ x 0+x 3 := by
      by_contra! h
      have := pair2 3 (by decide) (by omega)
      have := pair2 0 (by decide) (by omega)
      omega
    omega

lemma ramp_lower {ι : Type} [DecidableEq ι] (S Y : Finset ι) (x v r y : ι → ℕ)
    (p : Fin 5 → ℕ) {L h g s : ℕ}
    (mon : Monotone p) (lo : L < p 0) (tot : ∑ i, p i = 7*L)
    (iso : p 3 + L < p 4) (avg : 4*h + p 4 = 7*L) (minh : 10*L < 9*h)
    (check : L < 9*s) (cap : 6*s ≤ L)
    (floor : L+s ≤ h) (choice : L+s = h ∨ 6*s = L)
    (ht : (∑ i ∈ S, x i) + g = 7*L) (gap : g ≤ p 0)
    (avoid : ∀ T ⊆ S, ∀ U : Finset (Fin 5), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
      (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j)
    (bounds : ∀ i ∈ S, L < x i ∧ x i < 5*L ∧ 5*s < v i ∧ 6*(s*r i) ≤ v i ∧
      x i ≤ v i + (L-5*s)*(r i+1) ∧ (L+s)*r i ≤ x i ∧ x i < (L+s)*(r i+1))
    (hy : ∀ i ∈ Y, L < y i) (yn : 2 ≤ Y.card) (low : (∑ i ∈ Y, y i) < 6*L)
    (light : ∀ i ∈ Y, ∀ U : Finset (Fin 5), y i < ∑ j ∈ U, p j →
      7*L + y i ≤ (∑ t ∈ Y, y t) + ∑ j ∈ U, p j)
    (cross : p 0+g ≤ 2*L → ∀ T ⊆ S, ∀ i ∈ Y, y i < (∑ j ∈ T, x j) →
      (∑ j ∈ S, x j) + y i ≤ (∑ t ∈ Y, y t) + ∑ j ∈ T, x j)
    (bad : (∑ i ∈ S, v i) < 30*s) : False := by
  obtain ⟨small,e,strict,num,large⟩ :=
    ramp_length S x v r p mon lo tot iso avg minh check cap floor choice ht gap avoid bounds bad
  obtain ⟨least,_,_,upper,_,_⟩ := isolated_bounds p mon lo tot iso avg minh
  subst h
  obtain ⟨band,which⟩ := rank_bands S Y x v r y p mon lo tot iso avg check strict ht avoid
    bounds hy yn low light (cross (by omega))
  rcases num with four|five
  · obtain ⟨a,ma,ord⟩ := slots S x four
    have mem (i) : a i ∈ S := ma ▸ mem_map_of_mem a (mem_univ i)
    have total := ht
    have cost := bad
    rw [← ma,sum_map] at total cost
    have split (i j : Fin 4) (ne : i ≠ j) (l : Fin 5) (nl : 4 ≠ l)
        (lt : x (a i)+x (a j) < p 4+p l) : x (a i)+x (a j)+g ≤ p 4+p l := by
      have h := avoid {a i,a j} (insert_subset (mem i) (singleton_subset_iff.mpr (mem j))) {4,l}
      rw [sum_pair (a.injective.ne ne),sum_pair nl] at h
      exact h lt
    refine ramp_four (x ∘ a) (v ∘ a) p mon lo tot iso avg check ord total cost small (large four)
      (fun i => band _ (mem i)) ?_ (split 1 2 (by decide)) (split 0 3 (by decide)) ?_
    · rcases which with ⟨t,_,lt,sm,big,d⟩|⟨range,_⟩
      · exact Or.inl ⟨t,d,lt,sm _ (mem 0),big _ (mem 1)⟩
      · exact Or.inr range
    · intro tight lt
      have somegap (U : Finset (Fin 5)) (z : x (a 3) < ∑ j ∈ U, p j) :
          x (a 3)+g ≤ ∑ j ∈ U, p j := by
        simpa only [sum_singleton] using avoid {a 3} (singleton_subset_iff.mpr (mem 3)) U
          (by rwa [sum_singleton])
      rw [Fin.sum_univ_five] at tot
      have b := light_mean (h:=L+s) p mon tight (by omega) somegap 2 (by decide)
        (by simpa only [Function.comp_apply,mul_comm 2] using lt)
      simpa only [Function.comp_apply,mul_comm 2] using b
  · obtain ⟨a,ma,ord⟩ := slots S x five
    have mem (i) : a i ∈ S := ma ▸ mem_map_of_mem a (mem_univ i)
    have total := ht
    have cost := bad
    rw [← ma,sum_map] at total cost
    refine ramp_five (x ∘ a) (v ∘ a) check strict ord total cost (fun i => band _ (mem i)) ?_
    rcases which with ⟨t,base,lt,sm,big,_⟩|⟨range,z,zl,zu,exchange⟩
    · exact Or.inl ⟨t,base,lt,sm _ (mem 0),big _ (mem 4)⟩
    · refine Or.inr ⟨range,z,by omega,zu,?_⟩
      have hit := exchange {a 3,a 4} (insert_subset (mem 3) (singleton_subset_iff.mpr (mem 4)))
      rw [sum_pair (a.injective.ne (by decide : (3 : Fin 5) ≠ 4))] at hit
      exact hit

/-- Eliminate an isolated largest job. Multiplying by twelve clears
both the fourths in the light mean and the sixths in the price cap. -/
lemma no_five_profiles {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 0 < k)
    (p : Fin 5 → ℕ) (Y : Finset ι) (y : ι → ℕ)
    (mon : Monotone p) (lo : 5*k < p 0) (tot : ∑ i, p i = 35*k)
    (hy : ∀ i ∈ Y, 5*k < y i) (yn : 2 ≤ Y.card) (low : (∑ i ∈ Y, y i) < 30*k)
    (law : ∀ T ⊆ Y, ∀ U : Finset (Fin 5), (∑ i ∈ T, y i) < ∑ j ∈ U, p j →
        35*k + (∑ i ∈ T, y i) ≤ (∑ i ∈ Y, y i) + ∑ j ∈ U, p j)
    (demand : ∀ (v : ℕ → ℕ) (d : ℕ), (∀ a : ι → ℕ, (∑ i, a i) < 30*k → (∑ i, v (a i)) ≤ d) →
        d < (∑ j, v (p j)) →
        ∃ (S : Finset ι) (x : ι → ℕ) (g : ℕ),
          (∀ i ∈ S, 5*k < x i) ∧ (∑ i ∈ S, x i) + g = 35*k ∧ g ≤ p 0 ∧
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j < 30*k) ∧
          (∀ T ⊆ S, ∀ U : Finset (Fin 5), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
            (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j) ∧
          (p 0 + g ≤ 10*k → ∀ T ⊆ S, ∀ U ⊆ Y, (∑ i ∈ U, y i) < (∑ j ∈ T, x j) →
            (∑ j ∈ S, x j) + (∑ i ∈ U, y i) ≤ (∑ t ∈ Y, y t) + ∑ j ∈ T, x j) ∧
          (∑ i ∈ S, v (x i)) < d) : False := by
  have isolated := must_isolate hk p Y y mon lo tot hy yn low law demand
  have bound := extreme_five p Y y mon lo tot demand
  let L := 60*k
  let P (i) := 12*p i
  let h := 3*(35*k-p 4)
  let s := min (h-L) (10*k)
  have lower : L < P 0 := by unfold L P; omega
  have scale : ∑ i, P i = 7*L := by unfold P L; rw [← mul_sum,tot]; omega
  have ord : Monotone P := fun i j le => Nat.mul_le_mul_left 12 (mon le)
  have iso : P 3 + L < P 4 := by unfold P L; omega
  have avg : 4*h+P 4=7*L := by unfold h P L; omega
  have ratio : 10*L < 9*h := by unfold h L; omega
  have base : 0 < L := by unfold L; omega
  have check : L < 9*s := by unfold s; have eq : L = 60*k := rfl; omega
  have cap : 6*s ≤ L := by unfold s L; omega
  have floor : L+s ≤ h := by unfold s; omega
  have choice : L+s = h ∨ 6*s = L := by unfold s L; omega
  obtain ⟨v,r,zero,solo,upper,prices⟩ := ramp_prices L s base cap (by omega)
  have price (i : Fin 5) : 5*s < v (P i) ∧ (2*L ≤ P i → 10*s ≤ v (P i)) := by
    have := ord (show 0 ≤ i by omega)
    have := ord (show i ≤ 4 by omega)
    have := isolated_bounds P ord lower scale iso avg ratio
    obtain ⟨v0,_,_,_,_,v2⟩ := prices (P i) (by omega) (by omega)
    exact ⟨v0,v2⟩
  have peak : 30*s < ∑ j, v (12*p j) := by
    change 30*s < ∑ j, v (P j)
    have := isolated_bounds P ord lower scale iso avg ratio
    have := (price 0).1
    have := (price 1).1
    have := (price 2).1
    have := (price 3).1
    have := (price 4).2 (by omega)
    rw [Fin.sum_univ_five]
    omega
  obtain ⟨S,x,g,hx,ht,gap,_,avoid,compat,bad⟩ :=
    demand (fun z => v (12*z)) (30*s) (fun a small =>
      ramp_column L s v zero solo upper (fun j => 12*a j)
        (by rw [← mul_sum]; unfold L; omega)) peak
  let X (i) := 12*x i
  let Z (i) := 12*y i
  have row : (∑ i ∈ S, X i)+12*g=7*L := by unfold X L; rw [← mul_sum]; omega
  refine ramp_lower S Y X (fun i => v (X i)) (fun i => r (X i)) Z P
    ord lower scale iso avg ratio check cap floor choice row
    (by unfold P; omega) ?_ ?_ ?_ yn ?_ ?_ ?_ bad
  · intro T sub U lt
    unfold X P at lt ⊢
    simp only [← mul_sum] at lt ⊢
    have := avoid T sub U (by omega)
    omega
  · intro i hi
    have xl : L < X i := by have := hx i hi; unfold L X; omega
    have xu : X i < 5*L := by
      by_contra! h
      have le := single_le_sum (s:=S) (f:=fun t => v (12*x t)) (fun _ _ => Nat.zero_le _) hi
      have eq : v (12*x i) = 30*s := solo (X i) h
      omega
    obtain ⟨e,f,c,b,d,_⟩ := prices (X i) xl xu
    exact ⟨xl,xu,e,f,c,b,d⟩
  · intro i hi
    have := hy i hi
    unfold L Z
    omega
  · unfold Z L
    rw [← mul_sum]
    omega
  · intro i hi U lt
    unfold Z P at lt ⊢
    unfold L
    simp only [← mul_sum] at lt ⊢
    have z := law {i} (singleton_subset_iff.mpr hi) U (by rw [sum_singleton]; omega)
    rw [sum_singleton] at z
    omega
  · intro high T sub i hi lt
    unfold P L at high
    unfold X Z at lt ⊢
    simp only [← mul_sum] at lt ⊢
    have z := compat (by omega) T sub {i} (singleton_subset_iff.mpr hi)
      (by rw [sum_singleton]; omega)
    rw [sum_singleton] at z
    omega

-- Returning to the scheduling matrix.

/-- A peak of four to six entries in a counterexample must have
exactly four. In fact the conclusions for five and six hold
without any restrictions on the other rows' cardinalities. -/
lemma only_four {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    (b : ι) {k : ℕ} (hk : 0 < k)
    (hc : ∀ j, (∑ i, A i j) < 6*k)
    (hm : ∀ i, (∑ j, A i j) ≤ 7*k)
    (hb : (∑ j, A b j) = 7*k)
    (hp : ∀ j, 0 < A b j → k < A b j)
    (pair : ∀ i, b ≠ i → ∀ j l, j ≠ l → A i j + A i l < 6*k)
    (low : 4 ≤ (univ.filter fun j => 0 < A b j).card)
    (high : (univ.filter fun j => 0 < A b j).card ≤ 6)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2) :
    (univ.filter fun j => 0 < A b j).card = 4 := by
  by_contra! h
  by_cases six : (univ.filter fun j => 0 < A b j).card = 6
  · exact no_six A b hk hc hm hb hp six ho
  obtain ⟨p,Y,y,mon,lo,tot,hy,yn,light,law,demand⟩ :=
    peak_profiles A b (n:=4) hk hc hm hb hp (by decide) (by omega) pair ho
  exact no_five_profiles hk p Y y mon lo tot hy yn light law demand

-- Three-row exchanges with arbitrarily many omitted jobs.

/-- Two bounds on the sum of squares in a tail. For the second,
mass above e earns only the square of that excess. -/
lemma tail_squares {ι : Type} (S : Finset ι) (x : ι → ℕ) {e : ℕ}
    (cap : ∀ i ∈ S, x i ≤ e) :
    (∑ i ∈ S, (x i)^2) ≤ (∑ i ∈ S, x i)^2 ∧
    (e ≤ (∑ i ∈ S, x i) →
      (∑ i ∈ S, (x i)^2) ≤ e^2 + ((∑ i ∈ S, x i)-e)^2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S out ih =>
    obtain ⟨le,upper⟩ := ih (fun j hj => cap j (mem_insert_of_mem hj))
    have xi := cap i (mem_insert_self _ _)
    rw [sum_insert out,sum_insert out]
    constructor
    · nlinarith only [le, Nat.zero_le (x i * ∑ j ∈ S, x j)]
    · intro big
      rcases le_or_gt e (∑ j ∈ S, x j) with l|l
      · have u := upper l
        rw [Nat.add_sub_assoc l]
        nlinarith only [u, Nat.zero_le (x i * ((∑ j ∈ S, x j)-e))]
      · zify [big] at le l xi ⊢
        nlinarith only [le,mul_nonneg (sub_nonneg.mpr xi) (sub_nonneg.mpr l.le)]

/-- Restoring each omitted job on a row of load at most C costs
at most this much. Here C is strictly below the comparison capacity,
so the final estimate is strict even for an empty tail. -/
lemma tail_price {ι : Type} (S : Finset ι) (x : ι → ℕ) {e C W B : ℕ}
    (cap : ∀ i ∈ S, x i ≤ e) (light : W < B) (room : B ≤ W+e) (strict : C < B) :
    W^2 + (∑ i ∈ S, (2*C*x i + (x i)^2)) <
      (W+(∑ i ∈ S, x i))^2 + 2*e*(B-W) := by
  obtain ⟨le,upper⟩ := tail_squares S x cap
  rw [sum_add_distrib,← mul_sum]
  by_cases zero : (∑ i ∈ S, x i) = 0
  · rw [zero] at le ⊢
    have := Nat.mul_pos (show 0 < 2*e by omega) (show 0 < B-W by omega)
    simp only [mul_zero,zero_add,add_zero]
    omega
  have pos : 0 < ∑ i ∈ S, x i := Nat.pos_of_ne_zero zero
  rcases le_or_gt e (∑ i ∈ S, x i) with h|h
  · have u := upper h
    zify [light.le,h] at u light room pos strict ⊢
    zify at h
    nlinarith only [u,mul_pos (sub_pos.mpr strict) pos,
      mul_nonneg (sub_nonneg.mpr room) (sub_nonneg.mpr h)]
  · zify [light.le] at le h light pos strict ⊢
    nlinarith only [le,mul_pos (sub_pos.mpr strict) pos,
      mul_pos (sub_pos.mpr light) (sub_pos.mpr h)]

/-- Reinsert the omitted jobs one at a time on machines below
capacity. The current average always guarantees such a machine.
This implements the tail bound on the original machine set. -/
lemma restore_tail {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    (u : ι) {C : ℕ} (hc : ∀ j, (∑ i, A i j) ≤ C)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    (Q : Finset ι) (f : ι → ι → ι) :
    (∑ i, (∑ j, A i j)^2) ≤
      (∑ y, (∑ i, ∑ j, if i = u ∧ j ∈ Q then 0 else if f i j = y then A i j else 0)^2) +
      (∑ j ∈ Q, (2*C*A u j + (A u j)^2)) := by
  let V (T : Finset ι) (g : ι → ι → ι) (y : ι) :=
    ∑ i, ∑ j, if i = u ∧ j ∈ T then 0 else if g i j = y then A i j else 0
  have free (T : Finset ι) (g : ι → ι → ι) : ∃ w, V T g w ≤ C := by
    have le (i j : ι) :
        (∑ y, if i = u ∧ j ∈ T then 0 else if g i j = y then A i j else 0) ≤ A i j := by
      by_cases h : i = u ∧ j ∈ T <;> simp [h]
    have cap : (∑ y, V T g y) ≤ ∑ j : ι, C := by
      unfold V
      rw [sum_comm]
      calc
        _ ≤ ∑ i, ∑ j, A i j := by
          refine sum_le_sum fun i _ => ?_
          rw [sum_comm]
          exact sum_le_sum fun j _ => le i j
        _ ≤ _ := by rw [sum_comm]; exact sum_le_sum fun j _ => hc j
    by_contra! h
    exact (not_lt.mpr cap) (sum_lt_sum (fun i _ => (h i).le) ⟨u,mem_univ _,h u⟩)
  induction Q using Finset.induction_on generalizing f with
  | empty => simpa using ho f
  | @insert a Q ha ih =>
    obtain ⟨w,hw⟩ := free (insert a Q) f
    let g (i j : ι) := if i = u ∧ j = a then w else f i j
    have eq (y : ι) : V Q g y = V (insert a Q) f y + if w = y then A u a else 0 := by
      have term :
          (if w = y then A u a else 0) =
            ∑ i : ι, ∑ j : ι, if i = u then (if j = a then (if w = y then A u a else 0)
              else 0) else 0 := by simp [sum_ite_irrel]
      unfold V
      rw [term,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases e : i = u
      · subst i
        by_cases t : j = a
        · subst j; simp [g,ha]
        · simp [g,t]
      · simp [g,e]
    have gain : (∑ y, (V Q g y)^2) ≤ (∑ y, (V (insert a Q) f y)^2) +
        (2*C*A u a + (A u a)^2) := by
      have step (y) : (V Q g y)^2 ≤ (V (insert a Q) f y)^2 +
          if w = y then 2*C*A u a + (A u a)^2 else 0 := by
        rw [eq]
        by_cases e : w = y
        · subst y
          simp only [if_true]
          nlinarith only [Nat.mul_le_mul_right (A u a) hw]
        · simp [e]
      have h := sum_le_sum (s:=univ) (fun y _ => step y)
      rw [sum_add_distrib] at h
      simpa using h
    have h := ih g
    rw [sum_insert ha]
    unfold V at gain
    omega

/-- Reassign three rows to three labels. In the third row, route
only the jobs in Y. Charge for the rest by restoring them individually. -/
lemma three_rows {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    {b w u : ι} (bw : b ≠ w) (bu : b ≠ u) (wu : w ≠ u)
    {C : ℕ} (hc : ∀ j, (∑ i, A i j) ≤ C)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    (Y : Finset ι) (p x y : ι → Fin 3) :
    let M (z : Fin 3) := (∑ j, if p j = z then A b j else 0) +
      (∑ j, if x j = z then A w j else 0) + ∑ j ∈ Y, if y j = z then A u j else 0
    (∑ j, A b j)^2 + (∑ j, A w j)^2 + (∑ j, A u j)^2 ≤
      (∑ z, (M z)^2) + ∑ j ∈ univ \ Y, (2*C*A u j + (A u j)^2) := by
  intro M
  let d : Fin 3 ↪ ι :=
    ⟨![b,w,u],by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [bw,bu,wu,bw.symm,bu.symm,wu.symm]⟩
  let B := univ.map d
  let Q := univ \ Y
  let f (i j : ι) := if i = b then d (p j) else if i = w then d (x j)
    else if i = u then d (y j) else i
  let F (i l : ι) := ∑ j, if i = u ∧ j ∈ Q then 0 else if f i j = l then A i j else 0
  let R (i) := ∑ j, A i j
  let N (l) := ∑ i, F i l
  have inside (z) : d z ∈ B := mem_map_of_mem d (mem_univ _)
  have out (i) (hi : i ∉ B) : i ≠ b ∧ i ≠ w ∧ i ≠ u := by
    have ib : b ∈ B := inside 0
    have iw : w ∈ B := inside 1
    have iu : u ∈ B := inside 2
    exact ⟨fun h => hi (h.symm ▸ ib),fun h => hi (h.symm ▸ iw),fun h => hi (h.symm ▸ iu)⟩
  have decomposition (l : ι) :
      N l = (if l ∈ B then 0 else R l) + (F b l + F w l + F u l) := by
    have rest : (∑ i ∈ univ \ B, F i l) = if l ∈ B then 0 else R l := by
      calc
        _ = ∑ i ∈ univ \ B, if i = l then R i else 0 := by
          refine sum_congr rfl fun i hi => ?_
          obtain ⟨ib,iw,iu⟩ := out i (mem_sdiff.mp hi).2
          simp [F,f,ib,iw,iu,R,sum_ite_irrel]
        _ = _ := by by_cases h : l ∈ B <;> simp [h]
    have active : (∑ i ∈ B, F i l) = F b l + F w l + F u l := by
      unfold B
      rw [sum_map,Fin.sum_univ_three]
      rfl
    unfold N
    rw [← sum_sdiff (subset_univ B),rest,active]
  have atBin (z : Fin 3) : N (d z) = M z := by
    rw [decomposition, if_pos (inside z), zero_add]
    have first : F b (d z) = ∑ j, if p j = z then A b j else 0 := by
      simp [F,f,bu,d.injective.eq_iff]
    have second : F w (d z) = ∑ j, if x j = z then A w j else 0 := by
      simp [F,f,bw.symm,wu,d.injective.eq_iff]
    have third : F u (d z) = ∑ j ∈ Y, if y j = z then A u j else 0 := by
      have yy : (∑ j ∈ Y, if y j = z then A u j else 0) =
          ∑ j, if j ∈ Y then (if y j = z then A u j else 0) else 0 := by
        conv_rhs => rw [← sum_filter]
        simp
      rw [yy]
      unfold F
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ Y <;> simp [f,Q,bu.symm,wu.symm,hj,d.injective.eq_iff]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) first second) third
  have away (l : ι) (hl : l ∉ B) : N l = R l := by
    have h (z) : d z ≠ l := fun e => hl (e ▸ inside z)
    rw [decomposition,if_neg hl]
    simp [F,f,h,bw.symm,wu.symm,bu.symm,bu,wu]
  let extra := ∑ j ∈ Q, (2*C*A u j + (A u j)^2)
  have old : (∑ i, (R i)^2) ≤ (∑ l, (N l)^2) + extra := restore_tail A u hc ho Q f
  have rest : (∑ i ∈ univ \ B, (N i)^2) = ∑ i ∈ univ \ B, (R i)^2 := by
    exact sum_congr rfl fun i hi => by rw [away i (mem_sdiff.mp hi).2]
  have before : (∑ i ∈ B, (R i)^2) = (R b)^2 + (R w)^2 + (R u)^2 := by
    unfold B
    rw [sum_map,Fin.sum_univ_three]
    rfl
  have after : (∑ i ∈ B, (N i)^2) = ∑ z, (M z)^2 := by
    unfold B
    rw [sum_map]
    exact sum_congr rfl fun z _ => by rw [atBin]
  rw [← sum_sdiff (subset_univ B),← sum_sdiff (subset_univ B) (f:=fun i => (N i)^2),
      before,after,rest] at old
  change (R b)^2 + (R w)^2 + (R u)^2 ≤ (∑ z, (M z)^2) + extra
  omega

/-- An injective enumeration of the retained jobs lets any labelling
of the ordered tuple be used on the underlying row. -/
lemma label_slots {ι : Type} {n : ℕ} (a : Fin n ↪ ι)
    (w : ι → ℕ) (f : Fin n → Fin 3) :
    ∃ c : ι → Fin 3, ∀ z, (∑ j ∈ univ.map a, if c j = z then w j else 0) =
      ∑ i, if f i = z then w (a i) else 0 := by
  classical
  let c := Function.extend a f (fun _ => 0)
  refine ⟨c,fun z => ?_⟩
  rw [sum_map]
  refine sum_congr rfl fun i _ => ?_
  simp only [c,a.injective.extend_apply]

lemma no_repack {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    {b w u : ι} (bw : b ≠ w) (bu : b ≠ u) (wu : w ≠ u)
    {k e : ℕ} (hk : 0 < k) (hc : ∀ j, (∑ i, A i j) < 6*k)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    (P X Y : Finset ι) (ap : Fin 4 ↪ ι) (ma : univ.map ap = P)
    (bp : ∀ j ∉ P, A b j = 0) (wx : ∀ j ∉ X, A w j = 0)
    (uy : ∀ j ∉ Y, A u j ≤ e)
    (light : (∑ i ∈ Y, A u i) < 6*k) (room : 6*k ≤ (∑ i ∈ Y, A u i)+e)
    (p : Fin 4 → Fin 3) (x y : ι → Fin 3) :
    let M (z : Fin 3) := (∑ j, if p j = z then A b (ap j) else 0) +
      (∑ j ∈ X, if x j = z then A w j else 0) + ∑ j ∈ Y, if y j = z then A u j else 0
    (∑ j, A b j)^2 + (∑ j, A w j)^2 + (∑ j ∈ Y, A u j)^2 <
      (∑ z, (M z)^2) + 2*e*(6*k-∑ j ∈ Y, A u j) := by
  intro M
  obtain ⟨c,labs⟩ := label_slots ap (A b) p
  let Q := univ \ Y
  have lab (z : Fin 3) : (∑ j, if c j = z then A b j else 0) =
      ∑ j, if p j = z then A b (ap j) else 0 := by
    rw [← labs z,ma]
    exact (sum_subset (subset_univ _) fun j _ out => by rw [bp j out]; simp).symm
  have lab' (z : Fin 3) : (∑ j, if x j = z then A w j else 0) =
      ∑ j ∈ X, if x j = z then A w j else 0 :=
    (sum_subset (subset_univ _) fun j _ out => by rw [wx j out]; simp).symm
  have h := three_rows A bw bu wu (C:=6*k-1)
    (fun j => by have := hc j; omega) ho Y c x y
  dsimp only at h
  simp_rw [lab,lab'] at h
  let E := ∑ j ∈ Q, (2*(6*k-1)*A u j + (A u j)^2)
  change _ ≤ (∑ z, (M z)^2) + E at h
  have eq : (∑ j ∈ Q, A u j) + (∑ j ∈ Y, A u j) = ∑ j, A u j := sum_sdiff (subset_univ _)
  have tail := tail_price Q (A u) (e:=e) (fun i hi => uy i (mem_sdiff.mp hi).2) light room
    (C:=6*k-1) (by omega)
  rw [add_comm (∑ j ∈ Y, A u j) (∑ j ∈ Q, A u j),eq] at tail
  change _ + E < _ at tail
  omega

/-- At four marked jobs, keep the full three-row cost bound as well
as the two-row obstructions. -/
lemma profile_four {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    (b : ι) {k : ℕ} (hk : 0 < k)
    (hc : ∀ j, (∑ i, A i j) < 6*k)
    (hm : ∀ i, (∑ j, A i j) ≤ 7*k)
    (hb : (∑ j, A b j) = 7*k)
    (hp : ∀ j, 0 < A b j → k < A b j)
    (num : (univ.filter fun j => 0 < A b j).card = 4)
    (move : ∀ i w j, 0 < A i j → (∑ t, A i t) ≤ (∑ t, A w t) + A i j)
    (pair : ∀ i, b ≠ i → ∀ j l, j ≠ l → A i j + A i l < 6*k)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2) :
    ∃ (p : Fin 4 → ℕ) (Y : Finset ι) (y : ι → ℕ),
      Monotone p ∧ k < p 0 ∧ (∑ i, p i) = 7*k ∧
      (∀ i ∈ Y, k < y i) ∧ 2 ≤ Y.card ∧ (∑ i ∈ Y, y i) < 6*k ∧
      (∀ T ⊆ Y, ∀ U : Finset (Fin 4), (∑ i ∈ T, y i) < ∑ j ∈ U, p j →
        7*k + (∑ i ∈ T, y i) ≤ (∑ i ∈ Y, y i) + ∑ j ∈ U, p j) ∧
      ∀ (v : ℕ → ℕ) (d : ℕ), (∀ a : ι → ℕ, (∑ i, a i) < 6*k → (∑ i, v (a i)) ≤ d) →
        d < (∑ j, v (p j)) →
        ∃ (S : Finset ι) (x : ι → ℕ) (g : ℕ),
          (∀ i ∈ S, k < x i) ∧ (∑ i ∈ S, x i) + g = 7*k ∧ g ≤ p 0 ∧
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j < 6*k) ∧
          (∀ T ⊆ S, ∀ U : Finset (Fin 4), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
            (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j) ∧
          (p 0 + g ≤ 2*k → ∀ T ⊆ S, ∀ U ⊆ Y, (∑ i ∈ U, y i) < (∑ j ∈ T, x j) →
            (∑ j ∈ S, x j) + (∑ i ∈ U, y i) ≤ (∑ t ∈ Y, y t) + ∑ j ∈ T, x j) ∧
          (6*k ≤ ∑ j ∈ S, x j → ∀ (f : Fin 4 → Fin 3) (l m : ι → Fin 3),
            let R (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
              (∑ j ∈ S, if l j = z then x j else 0) + ∑ j ∈ Y, if m j = z then y j else 0
            (7*k)^2 + (∑ j ∈ S, x j)^2 + (∑ j ∈ Y, y j)^2 <
              (∑ z, (R z)^2) + 2*(p 0-k)*(6*k-∑ j ∈ Y, y j)) ∧
          (∑ i ∈ S, v (x i)) < d := by
  let P := univ.filter (fun j => 0 < A b j)
  let C (i) := univ.filter (fun j => k < A i j)
  have card : 4 ≤ P.card := num.ge
  have third := third_index (P:=P) (by omega)
  obtain ⟨a,ma,order⟩ := slots P (A b) num
  let p (i) := A b (a i)
  have pos (i) : k < A b (a i) := by
    have h : a i ∈ P := ma ▸ mem_map_of_mem a (mem_univ i)
    exact hp _ (mem_filter.mp h).2
  have least (j) (hj : 0 < A b j) : A b (a 0) ≤ A b j := by
    have hit : j ∈ P := mem_filter.mpr ⟨mem_univ _,hj⟩
    rw [← ma] at hit
    obtain ⟨i,_,rfl⟩ := mem_map.mp hit
    exact order (Fin.zero_le i)
  have full : (∑ j ∈ P, A b j) = 7*k := by
    rw [← hb]
    exact sum_subset (subset_univ _) fun j _ hj =>
      Nat.eq_zero_of_not_pos fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
  have total : ∑ i, p i = 7*k := by
    rw [← ma,sum_map] at full
    exact full
  obtain ⟨w,hw⟩ : ∃ w, (∑ j, A w j) < 6*k := by
    by_contra! h
    have low := sum_le_sum (s:=univ) (fun i _ => h i)
    have high := sum_lt_sum (s:=univ) (fun j _ => (hc j).le) ⟨b,mem_univ _,hc b⟩
    rw [sum_comm] at high
    exact (not_lt.mpr low) high
  have gap (i) (hi : b ≠ i) (T) (sub : T ⊆ C i) (U) (_ : U ⊆ P)
      (sm : (∑ j ∈ T, A i j) < ∑ j ∈ U, A b j) :
      (∑ j ∈ P, A b j) + (∑ j ∈ T, A i j) ≤ (∑ j ∈ C i, A i j) + ∑ j ∈ U, A b j := by
    obtain ⟨c,bc,ic⟩ := third b i
    rw [full,← hb]
    exact core_gap A ho hi bc ic hb hw U T sub sm
  have floor (i) (hi : b ≠ i) : 7*k ≤ A b (a 0) + ∑ j ∈ C i, A i j := by
    have good : a 0 ∈ P := ma ▸ mem_map_of_mem a (mem_univ _)
    have h := gap i hi ∅ (empty_subset _) {a 0} (singleton_subset_iff.mpr good)
      (by rw [sum_empty,sum_singleton]; exact lt_trans hk (pos 0))
    rw [sum_empty,sum_singleton,full] at h
    omega
  obtain ⟨u,bu,yn,low,equ⟩ := clean_witness A b hk hc hb hp card (pos 0) least floor
  let Y := C u
  let y (j) := A u j
  have lowY : (∑ j ∈ Y, y j) < 6*k := low
  have law (j) (hj : b ≠ j) (T) (sub : T ⊆ C j) (U : Finset (Fin 4))
      (lt : (∑ l ∈ T, A j l) < ∑ t ∈ U, p t) :
      7*k + (∑ l ∈ T, A j l) ≤ (∑ l ∈ C j, A j l) + ∑ t ∈ U, p t := by
    have sa : U.map a ⊆ P := ma ▸ map_subset_map.mpr (subset_univ _)
    have h := gap j hj T sub (U.map a) sa
    rw [full,sum_map] at h
    exact h lt
  refine ⟨p,Y,y,order,pos 0,total,fun j hj => (mem_filter.mp hj).2,yn,lowY,law u bu,?_⟩
  intro v d bin high
  have peak : d < ∑ j, v (A b j) := by
    have cut : (∑ j ∈ P, v (A b j)) ≤ ∑ j, v (A b j) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    rw [← ma,sum_map] at cut
    exact high.trans_le cut
  obtain ⟨i,poor⟩ : ∃ i, (∑ j, v (A i j)) < d := by
    by_contra! h
    exact price_contradiction A v d b (fun j => bin (fun r => A r j) (hc j)) h peak
  have bi : b ≠ i := by intro e; subst i; omega
  let S := C i
  let x (j) := A i j
  let g := 7*k - ∑ j ∈ S, x j
  have le : (∑ j ∈ S, A i j) ≤ ∑ j, A i j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  have sum : (∑ j ∈ S, x j) + g = 7*k := Nat.add_sub_of_le (le.trans (hm i))
  have fl : 7*k ≤ p 0 + ∑ j ∈ S, x j := floor i bi
  refine ⟨S,x,g,fun j hj => (mem_filter.mp hj).2,sum,by omega,
    fun j _ l _ ne => pair i bi j l ne,?_,?_,?_,?_⟩
  · intro T sub U lt
    have h : 7*k + (∑ j ∈ T, x j) ≤ (∑ j ∈ S, x j) + ∑ j ∈ U, p j := law i bi T sub U lt
    omega
  · intro high T sub U su lt
    change A b (a 0)+g ≤ 2*k at high
    change (∑ j ∈ S, A i j) + g = 7*k at sum
    have above : (∑ j, A w j) + (A b (a 0)-k) < ∑ j, A i j := by
      have := pos 0
      omega
    have iu : i ≠ u := by
      intro h
      have e : (∑ j ∈ S, A i j) = ∑ j ∈ Y, y j := by
        unfold S Y y
        rw [h]
      have := pos 0
      omega
    obtain ⟨c,ic,uc⟩ := third i u
    have ss : U ⊆ univ.filter (fun j => A b (a 0)-k < A u j) := by rw [equ]; exact su
    have h := core_gap_above A ho iu ic uc above T U ss lt
    rw [equ] at h
    exact le_trans (Nat.add_le_add_right le _) h
  · intro big π l m
    have iu : i ≠ u := by
      intro h
      have e : (∑ j ∈ S, x j) = ∑ j ∈ Y, y j := by
        unfold S x Y y
        rw [h]
      omega
    have bx (j) (out : j ∉ S) : A i j = 0 := by
      by_contra! h
      have b := move i w j (Nat.pos_of_ne_zero h)
      have val : (∑ t ∈ insert j S, A i t) ≤ ∑ t, A i t :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      rw [sum_insert out] at val
      unfold x at big
      omega
    have bp (j) (out : j ∉ P) : A b j = 0 := by
      exact Nat.eq_zero_of_not_pos fun h => out (mem_filter.mpr ⟨mem_univ _,h⟩)
    have tail (j) (out : j ∉ Y) : A u j ≤ A b (a 0)-k := by
      by_contra! h
      apply out
      change j ∈ univ.filter (fun j => k < A u j)
      rw [← equ]
      exact mem_filter.mpr ⟨mem_univ _,h⟩
    have room : 6*k ≤ (∑ j ∈ Y, A u j) + (A b (a 0)-k) := by
      have h : 7*k ≤ A b (a 0)+(∑ j ∈ Y, A u j) := floor u bu
      omega
    have h := no_repack A bi bu iu hk hc ho P S Y a ma bp bx tail lowY room π l m
    have eq : ∑ j ∈ S, A i j = ∑ j, A i j := sum_subset (subset_univ _) fun j _ hj => bx j hj
    rw [hb,← eq] at h
    exact h
  · exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => Nat.zero_le _)) poor

/-- Order a triple without a distinctness requirement. -/
lemma order_three (a b c : ℤ) :
    let l := min a (min b c)
    let u := max a (max b c)
    ∃ m, l ≤ m ∧ m ≤ u ∧ a+b+c = l+m+u ∧ a^2+b^2+c^2 = l^2+m^2+u^2 := by
  intro l u
  by_cases h : a ≤ b
  · by_cases j : b ≤ c
    · have el : l = a := by unfold l; omega
      have eu : u = c := by unfold u; omega
      exact ⟨b,by omega,by omega,by omega,by rw [el,eu]⟩
    · by_cases k : a ≤ c
      · have el : l = a := by unfold l; omega
        have eu : u = b := by unfold u; omega
        exact ⟨c,by omega,by omega,by omega,by rw [el,eu]; ring⟩
      · have el : l = c := by unfold l; omega
        have eu : u = b := by unfold u; omega
        exact ⟨a,by omega,by omega,by omega,by rw [el,eu]; ring⟩
  · by_cases j : a ≤ c
    · have el : l = b := by unfold l; omega
      have eu : u = c := by unfold u; omega
      exact ⟨a,by omega,by omega,by omega,by rw [el,eu]; ring⟩
    · by_cases k : b ≤ c
      · have el : l = b := by unfold l; omega
        have eu : u = a := by unfold u; omega
        exact ⟨c,by omega,by omega,by omega,by rw [el,eu]; ring⟩
      · have el : l = c := by unfold l; omega
        have eu : u = a := by unfold u; omega
        exact ⟨b,by omega,by omega,by omega,by rw [el,eu]; ring⟩

lemma spread_three (a b c D : ℤ) (bound : max a (max b c) ≤ min a (min b c)+D) :
    3*(a^2+b^2+c^2) ≤ (a+b+c)^2 + 2*D^2 := by
  obtain ⟨m,lo,hi,sum,cost⟩ := order_three a b c
  rw [cost,sum]
  have f := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  have e := mul_nonneg (sub_nonneg.mpr bound)
    (show 0 ≤ D+max a (max b c)-min a (min b c) by omega)
  nlinarith only [f,e]

lemma major_three (a b c x y z : ℤ) (amount : a+b+c = x+y+z)
    (low : min x (min y z) ≤ min a (min b c))
    (high : max a (max b c) ≤ max x (max y z)) :
    a^2+b^2+c^2 ≤ x^2+y^2+z^2 := by
  obtain ⟨m,ml,mu,ms,mc⟩ := order_three a b c
  obtain ⟨n,nl,nu,ns,nc⟩ := order_three x y z
  rw [mc,nc]
  rw [ms,ns] at amount
  have f := mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr (add_le_add ml nl))
  have g := mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr (add_le_add mu nu))
  have e := congrArg (fun r : ℤ => r*(m+n)) amount
  nlinarith only [e,f,g]

set_option maxHeartbeats 1000000 in
/-- Two bounds on the spread and two tests by majorization.
The two spread tests are supporting lines to the same quadratic
bound in the centered row masses. -/
lemma exclusions (k R W e a b c : ℕ)
    (room : 4*e ≤ 3*k) (small : W < 6*k) (minW : 21*k ≤ 4*W) (large : 6*k ≤ R)
    (mass : a+b+c = 7*k+R+W)
    (energy : (7*k)^2+R^2+W^2 < a^2+b^2+c^2+2*e*(6*k-W)) :
    4*min a (min b c) + 3*k < 4*max a (max b c) ∧
    10*min a (min b c) + 6*R < 10*max a (max b c) + 3*W + 15*k ∧
    (min a (min b c) < 6*k ∨ max R (W+k) < max a (max b c)) ∧
    (16*min a (min b c) < min (16*R) (16*W+7*k) ∨
      max (16*R) (105*k) < 16*max a (max b c)) := by
  zify [small.le] at room small minW large mass energy ⊢
  let U := 4*(R:ℤ)-25*k
  let V := 4*(W:ℤ)-22*k
  have loss := mul_nonneg (sub_nonneg.mpr room) (sub_nonneg.mpr small.le)
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have d := spread_three (4*a) (4*b) (4*c) (3*k) (by omega)
    rw [show (4:ℤ)*a+4*b+4*c = 4*(7*k+R+W) by omega] at d
    have a1 := sq_nonneg (2*U-V)
    have a2 := sq_nonneg V
    unfold U V at a1
    unfold V at a2
    nlinarith only [energy,loss,d,a1,a2]
  · by_contra! h
    have d := spread_three (10*a) (10*b) (10*c) (6*R-3*W-15*k) (by omega)
    rw [show (10:ℤ)*a+10*b+10*c = 10*(7*k+R+W) by omega] at d
    have a1 := sq_nonneg (9*(k:ℤ)-4*U+2*V)
    have a2 := sq_nonneg V
    unfold U V at a1
    unfold V at a2
    nlinarith only [energy,loss,d,a1,a2]
  · by_contra! h
    have d := major_three a b c (6*k) ((W:ℤ)+k) R (by omega) (by omega) (by omega)
    nlinarith only [d,energy,loss,mul_nonneg (Int.natCast_nonneg k) (sub_nonneg.mpr small.le)]
  · by_contra! h
    have d := major_three (16*a) (16*b) (16*c) (105*k) (16*W+7*k) (16*R)
      (by omega) (by omega) (by omega)
    nlinarith only [d,energy,loss,mul_nonneg (Int.natCast_nonneg k) (sub_nonneg.mpr minW),
      sq_nonneg (k:ℤ)]

lemma grid_bound {ι : Type} (N : ℕ) (S : Finset ι) (x v : ι → ℕ) (f : ℕ → ℕ)
    (step : ∀ a b, a+b ≤ N → f a + f b ≤ f (a+b))
    (low : ∀ i ∈ S, v i ≤ f (x i)) (cap : (∑ i ∈ S, x i) ≤ N) :
    (∑ i ∈ S, v i) ≤ f (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha] at cap
    rw [sum_insert ha,sum_insert ha]
    exact (Nat.add_le_add (low a (mem_insert_self _ _))
      (ih (fun i hi => low i (mem_insert_of_mem hi)) (by omega))).trans (step _ _ cap)

/- Column budget for the balanced case. The first index rounds a
size down to eighths of k. The second index distinguishes whether
we need to separate the two halves of the interval [3k/2,7k/4).
The finite table majorizes sums by adding one job at a time. -/
set_option maxHeartbeats 4000000 in
lemma prices_four {ι : Type} [Fintype ι] (k q : ℕ) (hk : 0 < k) (hq : q ≤ 1) :
    ∃ v : ℕ → ℕ, (∀ a : ι → ℕ, (∑ i, a i) < 6*k → (∑ i, v (a i)) ≤ 72) ∧
      (∀ x, k < x →
        12 ≤ v x ∧ (3*k ≤ 2*x → 18 ≤ v x + q) ∧ (13*k ≤ 8*x → 18+q ≤ v x) ∧
        (7*k ≤ 4*x → 24 ≤ v x) ∧ (11*k ≤ 4*x → 36 ≤ v x) ∧
        (7*k ≤ 2*x → 48 ≤ v x) ∧ (9*k ≤ 2*x → 60 ≤ v x) ∧
        (5*k ≤ x → 72 ≤ v x)) := by
  let f (u n : ℕ) :=
    if n < 8 then 0 else if n < 12 then 12 else
    if n < 13 then 18-u else if n < 14 then 18+u else
    if n < 20 then 24 else if n < 21 then 30-u else if n < 22 then 30+u else
    if n < 26 then 36 else if n < 27 then 42-u else if n < 28 then 42+u else
    if n < 34 then 48 else if n < 35 then 54-u else if n < 36 then 54+u else
    if n < 40 then 60 else 72
  have levels (n : ℕ) :
      f q n ≤ 72 ∧ (8 ≤ n → 12 ≤ f q n) ∧ (12 ≤ n → 18 ≤ f q n + q) ∧
      (13 ≤ n → 18+q ≤ f q n) ∧ (14 ≤ n → 24 ≤ f q n) ∧
      (22 ≤ n → 36 ≤ f q n) ∧ (28 ≤ n → 48 ≤ f q n) ∧
      (36 ≤ n → 60 ≤ f q n) ∧ (40 ≤ n → 72 ≤ f q n) := by
    have check : ∀ (u : Fin 2) (m : Fin 41),
        f u m ≤ 72 ∧ (8 ≤ m.val → 12 ≤ f u m) ∧ (12 ≤ m.val → 18 ≤ f u m + u.val) ∧
        (13 ≤ m.val → 18+u.val ≤ f u m) ∧ (14 ≤ m.val → 24 ≤ f u m) ∧
        (22 ≤ m.val → 36 ≤ f u m) ∧ (28 ≤ m.val → 48 ≤ f u m) ∧
        (36 ≤ m.val → 60 ≤ f u m) ∧ (40 ≤ m.val → 72 ≤ f u m) := by
      unfold f
      decide +kernel
    by_cases small : n < 41
    · exact check ⟨q,by omega⟩ ⟨n,small⟩
    · have eq : f q n = 72 := by
        unfold f
        repeat' rw [if_neg (by omega)]
      rw [eq]
      omega
  have table : ∀ (u : Fin 2) (a b : Fin 48), a.val+b.val ≤ 47 →
      f u a + f u b ≤ f u (a.val+b.val) := by
    unfold f
    decide +kernel
  have step (a b : ℕ) (h : a+b ≤ 47) : f q a + f q b ≤ f q (a+b) :=
    table ⟨q,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ h
  let v (x : ℕ) := if x ≤ k then 0 else f q (8*x/k)
  refine ⟨v,?_,?_⟩
  · intro a h
    have le := sum_le_sum (s:=univ) (fun i _ => Nat.div_mul_le_self (8*a i) k)
    rw [← sum_mul,← mul_sum] at le
    have c : (∑ i, 8*a i/k) < 48 := lt_of_mul_lt_mul_right
      (le.trans_lt (by omega : 8*(∑ i, a i) < 48*k)) (Nat.zero_le _)
    have z := grid_bound 47 univ (fun i => 8*a i/k) (fun i => v (a i)) (f q) step
      (fun i _ => by unfold v; split <;> omega) (by omega)
    exact z.trans (levels _).1
  · intro x hx
    have a (n : ℕ) : n ≤ 8*x/k ↔ n*k ≤ 8*x := Nat.le_div_iff_mul_le hk
    have := a 8
    have := a 12
    have := a 13
    have := a 14
    have := a 22
    have := a 28
    have := a 36
    have := a 40
    unfold v
    rw [if_neg (not_le.mpr hx)]
    have := levels (8*x/k)
    omega

lemma sorted_four (p : Fin 4 → ℕ) (mon : Monotone p) :
    p 0 ≤ p 1 ∧ p 1 ≤ p 2 ∧ p 2 ≤ p 3 :=
  ⟨mon (by decide), mon (by decide), mon (by decide)⟩

/-- All the jobs of a light core clear the largest marked job.
Its smallest job leaves at least the two largest marks' total. -/
lemma balance_low {ι : Type} [DecidableEq ι] (Y : Finset ι) (y : ι → ℕ)
    (p : Fin 4 → ℕ) {k : ℕ}
    (mon : Monotone p) (lo : k < p 0) (tot : ∑ i, p i = 7*k)
    (close1 : p 3 ≤ p 2 + k) (close2 : p 2 ≤ p 1 + k)
    (hy : ∀ i ∈ Y, k < y i) (yn : 2 ≤ Y.card) (low : (∑ i ∈ Y, y i) < 6*k)
    (law : ∀ T ⊆ Y, ∀ U : Finset (Fin 4), (∑ i ∈ T, y i) < ∑ j ∈ U, p j →
        7*k + (∑ i ∈ T, y i) ≤ (∑ i ∈ Y, y i) + ∑ j ∈ U, p j) :
    p 3 + k < p 0 + p 1 ∧ (∀ i ∈ Y, p 3 ≤ y i) ∧
      ∃ i ∈ Y, y i < 3*k ∧ p 2 + p 3 ≤ ∑ j ∈ Y.erase i, y j := by
  obtain ⟨_,_,_⟩ := sorted_four p mon
  rw [Fin.sum_univ_four] at tot
  have min (i) (hi : i ∈ Y) : p 3 ≤ y i := by
    have one (j : Fin 4) : p j ≤ y i ∨ y i+k < p j := by
      rcases le_or_gt (p j) (y i) with h|h
      · exact Or.inl h
      · have b := law {i} (singleton_subset_iff.mpr hi) {j}
          (by rwa [sum_singleton,sum_singleton])
        rw [sum_singleton,sum_singleton] at b
        omega
    have := hy i hi
    have a0 : p 0 ≤ y i := by have := one 0; omega
    have a1 : p 1 ≤ y i := by have := one 1; omega
    have a2 : p 2 ≤ y i := by have := one 2; omega
    have := one 3
    omega
  obtain ⟨i,hi,small⟩ : ∃ i ∈ Y, y i < 3*k := by
    by_contra! h
    have le := sum_le_sum (s:=Y) h
    rw [sum_const,smul_eq_mul] at le
    have := Nat.mul_le_mul_right (3*k) yn
    omega
  have pair (j l : Fin 4) (ne : j ≠ l) :
      p j + p l ≤ y i ∨ 7*k+y i ≤ (∑ t ∈ Y, y t) + (p j + p l) := by
    rcases le_or_gt (p j + p l) (y i) with h|h
    · exact Or.inl h
    · have b := law {i} (singleton_subset_iff.mpr hi) {j,l}
        (by rwa [sum_singleton,sum_pair ne])
      rw [sum_singleton,sum_pair ne] at b
      exact Or.inr b
  have last : y i < p 2 + p 3 := by omega
  have c2 : y i < p 1+p 3 := by have := pair 2 3 (by decide); omega
  have c1 : y i < p 0+p 3 := by have := pair 1 3 (by decide); omega
  have b2 : y i < p 0+p 2 := by have := pair 0 3 (by decide); omega
  have b1 : y i < p 0+p 1 := by have := pair 0 2 (by decide); omega
  have := pair 0 1 (by decide)
  have := min i hi
  have := sum_erase_add Y y hi
  exact ⟨by omega,min,i,hi,small,by omega⟩

lemma balance_peak (p : Fin 4 → ℕ) {k q : ℕ} (mon : Monotone p)
    (lo : k < p 0) (tot : ∑ i, p i = 7*k) (close : p 3+k < p 0+p 1)
    (tune : (q = 0 ∧ (3*k ≤ 2*p 0 ∨ 7*k ≤ 4*p 2)) ∨
      q = 1 ∧ 2*p 0 < 3*k ∧ 4*p 2 < 7*k)
    (v : ℕ → ℕ) (price : ∀ x, k < x →
        12 ≤ v x ∧ (3*k ≤ 2*x → 18 ≤ v x + q) ∧ (13*k ≤ 8*x → 18+q ≤ v x) ∧
        (7*k ≤ 4*x → 24 ≤ v x) ∧ (11*k ≤ 4*x → 36 ≤ v x) ∧
        (7*k ≤ 2*x → 48 ≤ v x) ∧ (9*k ≤ 2*x → 60 ≤ v x) ∧
        (5*k ≤ x → 72 ≤ v x)) :
    72 < ∑ i, v (p i) := by
  obtain ⟨_,_,_⟩ := sorted_four p mon
  rw [Fin.sum_univ_four] at tot ⊢
  have a : 3*k < 2*p 1 := by omega
  have b : 7*k ≤ 4*p 3 := by omega
  have m0 := price (p 0) lo
  have m1 := price (p 1) (by omega)
  have m2 := price (p 2) (by omega)
  have m3 := price (p 3) (by omega)
  omega

lemma balance_high {ι : Type} [DecidableEq ι] (S : Finset ι) (x : ι → ℕ)
    (p : Fin 4 → ℕ) {k q g : ℕ} (mon : Monotone p) (lo : k < p 0) (tot : ∑ i, p i = 7*k)
    (close1 : p 3 ≤ p 2 + k) (close2 : p 2 ≤ p 1 + k)
    (hx : ∀ i ∈ S, k < x i)
    (ht : (∑ i ∈ S, x i) + g = 7*k) (gap : g ≤ p 0)
    (avoids : ∀ T ⊆ S, ∀ U : Finset (Fin 4), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
      (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j)
    (v : ℕ → ℕ) (price : ∀ x, k < x →
        12 ≤ v x ∧ (3*k ≤ 2*x → 18 ≤ v x + q) ∧ (13*k ≤ 8*x → 18+q ≤ v x) ∧
        (7*k ≤ 4*x → 24 ≤ v x) ∧ (11*k ≤ 4*x → 36 ≤ v x) ∧
        (7*k ≤ 2*x → 48 ≤ v x) ∧ (9*k ≤ 2*x → 60 ≤ v x) ∧
        (5*k ≤ x → 72 ≤ v x))
    (bad : (∑ i ∈ S, v (x i)) < 72) : 6*k ≤ ∑ i ∈ S, x i := by
  by_contra! low
  obtain ⟨_,_,_⟩ := sorted_four p mon
  have total := tot
  rw [Fin.sum_univ_four] at total
  have cell (i) (hi : i ∈ S) := price (x i) (hx i hi)
  have two : 2 ≤ S.card := by
    by_contra! few
    rcases S.eq_empty_or_nonempty with z|⟨i,hi⟩
    · rw [z,sum_empty] at ht
      omega
    · have h := cell i hi
      have e := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
        (show S.card ≤ ({i} : Finset ι).card by rw [card_singleton]; omega)
      rw [← e,sum_singleton] at ht bad
      omega
  obtain ⟨_,all,i,hi,_,big⟩ := balance_low S x p mon lo tot close1 close2 hx two low
    (by intro T sub U lt; have := avoids T sub U lt; omega)
  have cost (j) (hj : j ∈ S) : 24 ≤ v (x j) := by
    have := all j hj
    have := cell j hj
    omega
  have pair : S.card = 2 := by
    have h := sum_le_sum (s:=S) cost
    rw [sum_const,smul_eq_mul] at h
    omega
  have card : (S.erase i).card = 1 := by rw [card_erase_of_mem hi,pair]
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (S.erase i).card by omega)
  have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj)
    (show (S.erase i).card ≤ ({j} : Finset ι).card by simp [card])
  have := cost i hi
  have := cell j (mem_erase.mp hj).2
  rw [← sum_erase_add _ _ hi,← eq,sum_singleton] at bad
  rw [← eq,sum_singleton] at big
  omega

/-- Apply the cost bound to labels on the peak, an ordered high
row and a two-packet split of the light row. -/
lemma move_tests {ι : Type} [DecidableEq ι] {n : ℕ} (S Y : Finset ι) (x y : ι → ℕ)
    (p : Fin 4 → ℕ) {k : ℕ} (mon : Monotone p)
    (tot : ∑ j, p j = 7*k)
    (i : ι) (hi : i ∈ Y)
    (low : (∑ j ∈ Y, y j) < 6*k) (floor : 7*k ≤ p 0 + ∑ j ∈ Y, y j)
    (high : 6*k ≤ ∑ j ∈ S, x j)
    (move : (6*k ≤ ∑ j ∈ S, x j → ∀ (f : Fin 4 → Fin 3) (l m : ι → Fin 3),
            let R (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
              (∑ j ∈ S, if l j = z then x j else 0) + ∑ j ∈ Y, if m j = z then y j else 0
            (7*k)^2 + (∑ j ∈ S, x j)^2 + (∑ j ∈ Y, y j)^2 <
              (∑ z, (R z)^2) + 2*(p 0-k)*(6*k-∑ j ∈ Y, y j)))
    (a : Fin n ↪ ι) (ma : univ.map a = S) :
    let X (j) := x (a j)
    let t := y i
    let w := ∑ j ∈ Y.erase i, y j
    let W := ∑ j ∈ Y, y j
    let R := ∑ j ∈ S, x j
    (∀ (f : Fin 4 → Fin 3) (l : Fin n → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      let a := Z 0
      let b := Z 1
      let c' := Z 2
      4*min a (min b c') + 3*k < 4*max a (max b c') ∧
      10*min a (min b c') + 6*R < 10*max a (max b c') + 3*W + 15*k ∧
      (min a (min b c') < 6*k ∨ max R (W+k) < max a (max b c')) ∧
      (16*min a (min b c') < min (16*R) (16*W+7*k) ∨
        max (16*R) (105*k) < 16*max a (max b c'))) := by
  intro X t w W R f l c d Z A B C
  have room : 4*(p 0-k) ≤ 3*k ∧ 21*k ≤ 4*W := by
    obtain ⟨_,_,_⟩ := sorted_four p mon
    rw [Fin.sum_univ_four] at tot
    unfold W
    omega
  obtain ⟨g,good⟩ := label_slots a x l
  let e (j) := if j = i then c else d
  have formula (z) :
      (∑ j, if f j = z then p j else 0) +
      (∑ j ∈ S, if g j = z then x j else 0) +
      (∑ j ∈ Y, if e j = z then y j else 0) = Z z := by
    have q : (∑ j ∈ Y.erase i, if e j = z then y j else 0) = if d = z then w else 0 := by
      unfold w
      calc
        _ = ∑ j ∈ Y.erase i, if d = z then y j else 0 :=
          sum_congr rfl fun j hj => by rw [show e j = d from if_neg (mem_erase.mp hj).1]
        _ = _ := by by_cases h : d = z <;> simp [h]
    rw [← ma,good z,← add_sum_erase _ (fun j => if e j = z then y j else 0) hi,q]
    simp [e,Z,X,t,add_assoc]
  have cost := move high f g e
  dsimp only at cost
  simp_rw [formula] at cost
  rw [Fin.sum_univ_three] at cost
  have amount : A+B+C = 7*k+R+W := by
    change Z 0+Z 1+Z 2 = _
    rw [← Fin.sum_univ_three Z]
    have pm : (∑ z, ∑ j, if f j = z then p j else 0) = 7*k := by rw [sum_comm]; simpa using tot
    have xm : (∑ z, ∑ j, if l j = z then X j else 0) = R := by
      rw [sum_comm]
      unfold R X
      rw [← ma,sum_map]
      simp
    have tw : t+w = W := add_sum_erase _ _ hi
    unfold Z
    simp only [sum_add_distrib,pm,xm]
    simp
    omega
  exact exclusions k R W (p 0-k) A B C room.1 low room.2 high amount cost

lemma expand_d0 {a b c k : ℕ}
    (h : 4*min a (min b c)+3*k < 4*max a (max b c)) :
    4*a+3*k < 4*b ∨
    4*a+3*k < 4*c ∨
    4*b+3*k < 4*a ∨
    4*b+3*k < 4*c ∨
    4*c+3*k < 4*a ∨
    4*c+3*k < 4*b := by
  omega

lemma expand_d1 {a b c k R W : ℕ} (_low : 6*k ≤ R) (_high : W ≤ 6*k)
    (h : 10*min a (min b c)+6*R < 10*max a (max b c)+3*W+15*k) :
    10*a+6*R < 10*b+3*W+15*k ∨
    10*a+6*R < 10*c+3*W+15*k ∨
    10*b+6*R < 10*a+3*W+15*k ∨
    10*b+6*R < 10*c+3*W+15*k ∨
    10*c+6*R < 10*a+3*W+15*k ∨
    10*c+6*R < 10*b+3*W+15*k := by
  omega

lemma expand_m1 {a b c k R W : ℕ}
    (h : min a (min b c) < 6*k ∨ max R (W+k) < max a (max b c)) :
    a < 6*k ∨
    b < 6*k ∨
    c < 6*k ∨
    R < a ∧ W+k < a ∨
    R < b ∧ W+k < b ∨
    R < c ∧ W+k < c := by
  omega

lemma expand_m2 {a b c k R W : ℕ}
    (h : 16*min a (min b c) < min (16*R) (16*W+7*k) ∨
      max (16*R) (105*k) < 16*max a (max b c)) :
    a < R ∧ 16*a < 16*W+7*k ∨
    b < R ∧ 16*b < 16*W+7*k ∨
    c < R ∧ 16*c < 16*W+7*k ∨
    R < a ∧ 105*k < 16*a ∨
    R < b ∧ 105*k < 16*b ∨
    R < c ∧ 105*k < 16*c := by
  omega

set_option maxHeartbeats 4000000 in
lemma arithmetic3 (p : Fin 4 → ℕ) (x v : Fin 3 → ℕ) (k q t w R W : ℕ)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2 ∧ p 2 ≤ p 3)
    (lo : k < p 0)
    (tot : p 0+p 1+p 2+p 3 = 7*k)
    (close : p 3+k < p 0+p 1)
    (bottom : p 3 ≤ t)
    (top : p 2+p 3 ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2)
    (_pair : x 1+x 2 < 6*k)
    (mass : R = x 0+x 1+x 2)
    (near : 6*k ≤ R ∧ R ≤ 7*k)
    (tune : q = 0 ∨ q = 1 ∧ 2*p 0 < 3*k ∧ 4*p 2 < 7*k)
    (bad : v 0+v 1+v 2 < 72)
    (sc0 : 12 ≤ v 0 ∧ (3*k ≤ 2*x 0 → 18 ≤ v 0 + q) ∧ (13*k ≤ 8*x 0 → 18+q ≤ v 0) ∧
      (7*k ≤ 4*x 0 → 24 ≤ v 0) ∧ (11*k ≤ 4*x 0 → 36 ≤ v 0) ∧
      (7*k ≤ 2*x 0 → 48 ≤ v 0) ∧ (9*k ≤ 2*x 0 → 60 ≤ v 0) ∧ (5*k ≤ x 0 → 72 ≤ v 0))
    (sc1 : 12 ≤ v 1 ∧ (3*k ≤ 2*x 1 → 18 ≤ v 1 + q) ∧ (13*k ≤ 8*x 1 → 18+q ≤ v 1) ∧
      (7*k ≤ 4*x 1 → 24 ≤ v 1) ∧ (11*k ≤ 4*x 1 → 36 ≤ v 1) ∧
      (7*k ≤ 2*x 1 → 48 ≤ v 1) ∧ (9*k ≤ 2*x 1 → 60 ≤ v 1) ∧ (5*k ≤ x 1 → 72 ≤ v 1))
    (sc2 : 12 ≤ v 2 ∧ (3*k ≤ 2*x 2 → 18 ≤ v 2 + q) ∧ (13*k ≤ 8*x 2 → 18+q ≤ v 2) ∧
      (7*k ≤ 4*x 2 → 24 ≤ v 2) ∧ (11*k ≤ 4*x 2 → 36 ≤ v 2) ∧
      (7*k ≤ 2*x 2 → 48 ≤ v 2) ∧ (9*k ≤ 2*x 2 → 60 ≤ v 2) ∧ (5*k ≤ x 2 → 72 ≤ v 2))
    (p3x0 : p 3 ≤ x 0 ∨ x 0+7*k ≤ p 3+R)
    (p1x1 : p 1 ≤ x 1 ∨ x 1+7*k ≤ p 1+R)
    (p1x0 : p 1 ≤ x 0 ∨ x 0+7*k ≤ p 1+R)
    (lx1 : 5*k+p 0 ≤ R → x 1 ≤ t ∨ R+t ≤ W+(x 1))
    (test0 : 4*min (p 0+p 1+p 2+x 0) (min (p 3+x 2+t) (x 1+w))+3*k < 4*max (p 0+p 1+p 2+x 0) (max (p 3+x 2+t) (x 1+w)))
    (test1 : 4*min (p 0+p 1+x 0+t) (min (p 2+p 3+x 1) (x 2+w))+3*k < 4*max (p 0+p 1+x 0+t) (max (p 2+p 3+x 1) (x 2+w)))
    (test2 : 4*min (p 0+p 1+p 2+x 0) (min (p 3+x 1+t) (x 2+w))+3*k < 4*max (p 0+p 1+p 2+x 0) (max (p 3+x 1+t) (x 2+w))) : False := by
  grind (splits := 200) -ring

set_option maxHeartbeats 4000000 in
lemma arithmetic4T (p : Fin 4 → ℕ) (x v : Fin 4 → ℕ) (k q t w R W : ℕ)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2 ∧ p 2 ≤ p 3)
    (lo : k < p 0)
    (tot : p 0+p 1+p 2+p 3 = 7*k)
    (close : p 3+k < p 0+p 1)
    (bottom : p 3 ≤ t)
    (top : p 2+p 3 ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3)
    (_pair : x 2+x 3 < 6*k)
    (mass : R = x 0+x 1+x 2+x 3)
    (near : 6*k ≤ R ∧ R ≤ 7*k)
    (tune : q = 0 ∨ q = 1 ∧ 2*p 0 < 3*k ∧ 4*p 2 < 7*k)
    (bad : v 0+v 1+v 2+v 3 < 72)
    (sc0 : 12 ≤ v 0 ∧ (3*k ≤ 2*x 0 → 18 ≤ v 0 + q) ∧ (13*k ≤ 8*x 0 → 18+q ≤ v 0) ∧
      (7*k ≤ 4*x 0 → 24 ≤ v 0) ∧ (11*k ≤ 4*x 0 → 36 ≤ v 0) ∧
      (7*k ≤ 2*x 0 → 48 ≤ v 0) ∧ (9*k ≤ 2*x 0 → 60 ≤ v 0) ∧ (5*k ≤ x 0 → 72 ≤ v 0))
    (sc1 : 12 ≤ v 1 ∧ (3*k ≤ 2*x 1 → 18 ≤ v 1 + q) ∧ (13*k ≤ 8*x 1 → 18+q ≤ v 1) ∧
      (7*k ≤ 4*x 1 → 24 ≤ v 1) ∧ (11*k ≤ 4*x 1 → 36 ≤ v 1) ∧
      (7*k ≤ 2*x 1 → 48 ≤ v 1) ∧ (9*k ≤ 2*x 1 → 60 ≤ v 1) ∧ (5*k ≤ x 1 → 72 ≤ v 1))
    (sc2 : 12 ≤ v 2 ∧ (3*k ≤ 2*x 2 → 18 ≤ v 2 + q) ∧ (13*k ≤ 8*x 2 → 18+q ≤ v 2) ∧
      (7*k ≤ 4*x 2 → 24 ≤ v 2) ∧ (11*k ≤ 4*x 2 → 36 ≤ v 2) ∧
      (7*k ≤ 2*x 2 → 48 ≤ v 2) ∧ (9*k ≤ 2*x 2 → 60 ≤ v 2) ∧ (5*k ≤ x 2 → 72 ≤ v 2))
    (sc3 : 12 ≤ v 3 ∧ (3*k ≤ 2*x 3 → 18 ≤ v 3 + q) ∧ (13*k ≤ 8*x 3 → 18+q ≤ v 3) ∧
      (7*k ≤ 4*x 3 → 24 ≤ v 3) ∧ (11*k ≤ 4*x 3 → 36 ≤ v 3) ∧
      (7*k ≤ 2*x 3 → 48 ≤ v 3) ∧ (9*k ≤ 2*x 3 → 60 ≤ v 3) ∧ (5*k ≤ x 3 → 72 ≤ v 3))
    (p3x2 : p 3 ≤ x 2 ∨ x 2+7*k ≤ p 3+R)
    (p1x1 : p 1 ≤ x 1 ∨ x 1+7*k ≤ p 1+R)
    (p1x0 : p 1 ≤ x 0 ∨ x 0+7*k ≤ p 1+R)
    (lx3 : 5*k+p 0 ≤ R → x 3 ≤ t ∨ R+t ≤ W+(x 3))
    (test0 : 16*min (p 0+p 1+p 2+x 0) (min (p 3+x 1+x 2+t) (x 3+w)) < min (16*R) (16*W+7*k) ∨
      max (16*R) (105*k) < 16*max (p 0+p 1+p 2+x 0) (max (p 3+x 1+x 2+t) (x 3+w)))
    (test1 : min (p 0+p 1+p 2+x 2) (min (p 3+x 3+t) (x 0+x 1+w)) < 6*k ∨ max R (W+k) < max (p 0+p 1+p 2+x 2) (max (p 3+x 3+t) (x 0+x 1+w)))
    (test2 : 10*min (p 0+p 1+p 2+x 0) (min (p 3+x 3+t) (x 1+x 2+w))+6*R < 10*max (p 0+p 1+p 2+x 0) (max (p 3+x 3+t) (x 1+x 2+w))+3*W+15*k)
    (test3 : 10*min (p 0+p 1+p 2+x 0) (min (p 3+x 1+x 2+t) (x 3+w))+6*R < 10*max (p 0+p 1+p 2+x 0) (max (p 3+x 1+x 2+t) (x 3+w))+3*W+15*k)
    (test4 : 4*min (p 0+p 1+p 2+x 2) (min (p 3+x 0+x 1+t) (x 3+w))+3*k < 4*max (p 0+p 1+p 2+x 2) (max (p 3+x 0+x 1+t) (x 3+w))) : False := by
  have htest0 := expand_m2 test0
  have htest1 := expand_m1 test1
  have htest2 := expand_d1 near.1 light.le test2
  have htest3 := expand_d1 near.1 light.le test3
  have htest4 := expand_d0 test4
  clear test0 test1 test2 test3 test4
  have hk : 0 < k := by linarith only [lo,tot,ord.1,ord.2.1,ord.2.2]
  have cut0 : 8*x 1 < 12*k ∨ 8*x 3 < 14*k ∨ q ≠ 0 := by
    clear ord lo tot close bottom top light init _pair near mass split p3x2 p1x1 p1x0 lx3 htest0 htest1 htest2 htest3 htest4
    by_contra! h
    have h0 := sc0.1
    have h1 := sc1.2.1 (by omega)
    have h2 := sc2.2.1 (by omega)
    have h3 := sc3.2.2.2.1 (by omega)
    omega
  have cut1 : 8*x 0 < 12*k ∨ q ≠ 0 := by
    clear ord lo tot close bottom top light init _pair near mass split p3x2 p1x1 p1x0 lx3 htest0 htest1 htest2 htest3 htest4
    by_contra! h
    have h0 := sc0.2.1 (by omega)
    have h1 := sc1.2.1 (by omega)
    have h2 := sc2.2.1 (by omega)
    have h3 := sc3.2.1 (by omega)
    omega
  have cut2 : 8*x 1 < 12*k ∨ 8*x 2 < 13*k ∨ 8*x 3 < 14*k := by
    clear ord lo tot close bottom top light init _pair near mass split p3x2 p1x1 p1x0 lx3 htest0 htest1 htest2 htest3 htest4
    by_contra! h
    have h0 := sc0.1
    have h1 := sc1.2.1 (by omega)
    have h2 := sc2.2.2.1 (by omega)
    have h3 := sc3.2.2.2.1 (by omega)
    omega
  have cut3 : 8*x 0 < 12*k ∨ 8*x 2 < 13*k := by
    clear ord lo tot close bottom top light init _pair near mass split p3x2 p1x1 p1x0 lx3 htest0 htest1 htest2 htest3 htest4
    by_contra! h
    have h0 := sc0.2.1 (by omega)
    have h1 := sc1.2.1 (by omega)
    have h2 := sc2.2.2.1 (by omega)
    have h3 := sc3.2.2.1 (by omega)
    omega
  have cut4 : 8*x 0 < 12*k ∨ 8*x 3 < 14*k := by
    clear ord lo tot close bottom top light init _pair near mass split p3x2 p1x1 p1x0 lx3 htest0 htest1 htest2 htest3 htest4
    by_contra! h
    have h0 := sc0.2.1 (by omega)
    have h1 := sc1.2.1 (by omega)
    have h2 := sc2.2.1 (by omega)
    have h3 := sc3.2.2.2.1 (by omega)
    omega
  have cut5 : 8*x 2 < 14*k := by
    clear ord lo tot close bottom top light init _pair near mass split p3x2 p1x1 p1x0 lx3 htest0 htest1 htest2 htest3 htest4
    by_contra! h
    have h0 := sc0.1
    have h1 := sc1.1
    have h2 := sc2.2.2.2.1 (by omega)
    have h3 := sc3.2.2.2.1 (by omega)
    omega
  have cut6 : 8*x 3 < 22*k := by
    clear ord lo tot close bottom top light init _pair near mass split p3x2 p1x1 p1x0 lx3 htest0 htest1 htest2 htest3 htest4
    by_contra! h
    have h0 := sc0.1
    have h1 := sc1.1
    have h2 := sc2.1
    have h3 := sc3.2.2.2.2.1 (by omega)
    omega
  clear bad sc0 sc1 sc2 sc3
  have cutB0 : 8*x 1 < 12*k ∨ 8*x 3 < 14*k ∨ 2*p 0 < 3*k ∧ 4*p 2 < 7*k := by
    clear ord lo tot close bottom top light init _pair near mass split p3x2 p1x1 p1x0 lx3 htest0 htest1 htest2 htest3 htest4
    omega
  have cutB1 : 8*x 0 < 12*k ∨ 2*p 0 < 3*k ∧ 4*p 2 < 7*k := by
    clear ord lo tot close bottom top light init _pair near mass split p3x2 p1x1 p1x0 lx3 htest0 htest1 htest2 htest3 htest4
    omega
  have clx3 : R < 5*k+p 0 ∨ x 3 ≤ t ∨ R+t ≤ W+(x 3) :=
    or_iff_not_imp_left.mpr fun h => lx3 (not_lt.mp h)
  rcases p3x2 with b0a|b0b
  · linarith only [hk, mass, split, ord.2.2, ord.1, tot, b0a, cut5, ord.2.1]
  · rcases cutB1 with b1a|b1b
    · rcases p1x0 with b2a|b2b
      · linarith only [hk, mass, split, b2a, b1a, ord.2.2, ord.1, tot, close]
      · rcases p1x1 with b3a|b3b
        · rcases cutB0 with b4a|b4b|b4c
          · linarith only [hk, mass, split, ord.2.2, ord.1, tot, b4a, b3a, close]
          · linarith only [hk, mass, split, b2b, b4b, b3a, cut5, mono.2.1]
          · rcases cut2 with b5a|b5b|b5c
            · linarith only [hk, mass, split, tot, b5a, b3a, close, b4c.1, b4c.2]
            · linarith only [hk, mass, split, tot, b5b, b3a, mono.2.1, close, b4c.1, b4c.2]
            · linarith only [hk, mass, split, b2b, b5c, b3a, cut5, mono.2.1]
        · rcases cutB0 with b4a|b4b|b4c
          · rcases clx3 with b5a|b5b|b5c
            · rcases htest4 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, mono.1, ord.1, b5a, b3b, cut6, mono.2.1, ord.2.1, light, top, b6a]
              · linarith only [hk, mass, split, mono.1, tot, b6b, cut6, mono.2.1, init, light, bottom]
              · linarith only [hk, mass, split, ord.2.2, ord.1, tot, b0b, b6c, b5a, cut6, ord.2.1, bottom]
              · rcases htest1 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, b7a, mono.1, tot, b3b, cut6, mono.2.1, ord.2.1, close]
                · linarith only [hk, mass, split, ord.2.2, ord.1, tot, b7b, b0b, ord.2.1, light, bottom, b6d]
                · linarith only [hk, mass, split, b0b, b7c, cut6, bottom, b6d]
                · linarith only [hk, mass, split, tot, b0b, b7d.1]
                · linarith only [hk, mass, split, b0b, cut6, bottom, b6d, b7e.2]
                · linarith only [hk, mass, split, ord.2.2, ord.1, tot, cut6, ord.2.1, light, bottom, b6d, b7f.2]
              · rcases htest1 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, b7a, mono.1, tot, b3b, cut6, mono.2.1, ord.2.1, close]
                · rcases htest0 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, tot, b7b, b0b, b4a, light, bottom, b8a.2]
                  · linarith only [hk, mass, split, mono.1, ord.2.2, ord.1, tot, b3b, ord.2.1, init, light, bottom, b6e, b8b.2]
                  · rcases htest2 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, b9a, tot, b7b, b0b, b5a, b3b, mono.2.1, ord.2.1, light, bottom, b8c.2]
                    · linarith only [hk, mass, split, ord.2.2, ord.1, tot, b7b, b0b, b5a, b9b, b4a, ord.2.1, light, bottom]
                    · rcases htest3 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, mono.1, ord.1, tot, b0b, b5a, b3b, ord.2.1, light, b10a, b9c, b8c.2]
                      · linarith only [hk, mass, split, mono.1, b0b, b4a, b10b, mono.2.1, light, bottom, b9c, b8c.2]
                      · linarith only [hk, mass, split, b10c, mono.1, ord.2.2, ord.1, tot, b0b, b4a, mono.2.1, ord.2.1, light, b8c.2]
                      · linarith only [hk, mass, split, b1a, mono.1, ord.2.2, ord.1, tot, cut6, mono.2.1, ord.2.1, bottom, b10d, b8c.1]
                      · linarith only [hk, mass, split, b10e, b1a, tot, b0b, b5a, b3b, b4a, mono.2.1, ord.2.1, b9c, b8c.2]
                      · linarith only [hk, mass, split, b1a, tot, b0b, b5a, b3b, b4a, ord.2.1, top, bottom, b9c, b10f]
                    · rcases htest3 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, b1a, tot, b7b, b0b, b4a, cut5, light, bottom, b10a]
                      · linarith only [hk, mass, split, tot, b7b, b0b, b4a, b10b, near.1, light, bottom, b8c.2]
                      · linarith only [hk, mass, split, b10c, b1a, mono.1, ord.2.2, tot, b7b, b0b, b3b, ord.2.1, light, b8c.2]
                      · linarith only [hk, mass, split, b1a, b7b, b0b, b3b, b4a, ord.2.1, top, b10d, b8c.1, b8c.2]
                      · linarith only [hk, mass, split, b10e, b1a, tot, b9d, b0b, b5a, b3b, b4a, ord.2.1, bottom, close]
                      · linarith only [hk, mass, split, b1a, mono.1, ord.1, tot, b9d, b0b, b5a, b3b, ord.2.1, light, b10f]
                    · linarith only [hk, mass, split, b1a, ord.2.2, tot, b7b, b0b, b3b, b4a, ord.2.1, top, b9e, b8c.2]
                    · linarith only [hk, mass, split, b9f, b1a, ord.2.2, ord.1, tot, b7b, ord.2.1, near.1, top, bottom]
                  · linarith only [hk, mass, split, mono.1, tot, b0b, mono.2.1, b8d.1]
                  · linarith only [hk, mass, split, mono.1, ord.1, tot, b7b, b0b, b5a, b3b, ord.2.1, b8e.1]
                  · linarith only [hk, mass, split, tot, b0b, b6e, b8f.1]
                · linarith only [hk, mass, split, ord.1, b0b, b7c, b5a, cut6, ord.2.1, top, b6e]
                · linarith only [hk, mass, split, tot, b0b, b7d.1]
                · linarith only [hk, mass, split, ord.1, b0b, b5a, cut6, ord.2.1, top, b6e, b7e.2]
                · linarith only [hk, mass, split, b1a, ord.1, tot, b0b, b5a, b3b, b4a, ord.2.1, b6e, b7f.1]
              · rcases htest1 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, b7a, mono.1, ord.1, tot, mono.2.1, ord.2.1, near.1, light, top, close, b6f]
                · rcases htest0 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, b1a, mono.1, ord.1, tot, b7b, b0b, b5a, b3b, ord.2.1, b6f, b8a.2]
                  · linarith only [hk, mass, split, ord.2.2, ord.1, tot, b2b, b5a, b3b, ord.2.1, light, top, b6f, b8b.2]
                  · rcases htest2 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, b9a, tot, b7b, b3b, cut5, ord.2.1, near.1, light, top, bottom, b6f]
                    · linarith only [hk, mass, split, ord.1, tot, b7b, b0b, b5a, b9b, b3b, ord.2.1, light, bottom, b8c.2]
                    · linarith only [hk, mass, split, b1a, ord.2.2, tot, b0b, b5a, b3b, b4a, ord.2.1, b9c, b6f, b8c.2]
                    · linarith only [hk, mass, split, b1a, mono.1, ord.1, tot, b9d, b0b, b5a, b3b, ord.2.1, light, b6f]
                    · linarith only [hk, mass, split, ord.2.2, ord.1, tot, b2b, b7b, b5a, ord.2.1, top, bottom, b9e]
                    · linarith only [hk, mass, split, b9f, b1a, ord.2.2, ord.1, tot, b7b, ord.2.1, near.1, top, bottom]
                  · linarith only [hk, mass, split, mono.1, tot, b0b, mono.2.1, b8d.1]
                  · linarith only [hk, mass, split, mono.1, ord.1, tot, b7b, b0b, b5a, b3b, ord.2.1, b8e.1]
                  · linarith only [hk, mass, split, mono.1, ord.1, tot, b7b, b0b, b5a, b3b, mono.2.1, ord.2.1, b6f, b8f.1]
                · linarith only [hk, mass, split, ord.1, tot, b0b, b7c, cut6, ord.2.1, light, top, b6f]
                · linarith only [hk, mass, split, tot, b0b, b7d.1]
                · linarith only [hk, mass, split, b1a, ord.1, tot, b5a, mono.2.1, ord.2.1, light, top, b6f, b7e.2]
                · linarith only [hk, mass, split, b1a, ord.1, tot, b0b, b5a, b3b, b4a, ord.2.1, b6f, b7f.1, b7f.2]
            · rcases htest1 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b5b, b6a, b1a, tot, b3b, ord.2.1, light, top]
              · linarith only [hk, mass, split, b5b, b1a, b6b, b0b, b4a, bottom]
              · linarith only [hk, mass, split, b5b, ord.1, tot, b0b, b6c, cut6, ord.2.1, light, top]
              · linarith only [hk, mass, split, tot, b0b, b6d.1]
              · linarith only [hk, mass, split, b5b, ord.1, tot, cut6, ord.2.1, light, top, b6e.2]
              · linarith only [hk, mass, split, b5b, b1a, b0b, b4a, bottom, b6f.2]
            · rcases htest4 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, mono.1, b5c, b3b, cut6, mono.2.1, ord.2.1, light, close, b6a]
              · linarith only [hk, mass, split, mono.1, tot, b6b, cut6, mono.2.1, init, light, bottom]
              · rcases htest1 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, b7a, b1a, b0b, b6c, b4a, cut6, bottom]
                · linarith only [hk, mass, split, ord.2.2, ord.1, tot, b7b, b0b, b6c, b5c, ord.2.1, light, bottom]
                · linarith only [hk, mass, split, tot, b0b, b7c, b6c, b5c, cut6, bottom]
                · linarith only [hk, mass, split, tot, b0b, b7d.1]
                · linarith only [hk, mass, split, tot, b0b, b6c, b5c, cut6, bottom, b7e.2]
                · linarith only [hk, mass, split, ord.2.2, ord.1, tot, b0b, b6c, ord.2.1, light, bottom, b7f.1]
              · rcases htest1 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, b7a, mono.1, tot, b3b, cut6, mono.2.1, ord.2.1, close]
                · linarith only [hk, mass, split, ord.2.2, ord.1, tot, b7b, b0b, ord.2.1, light, bottom, b6d]
                · linarith only [hk, mass, split, b0b, b7c, cut6, bottom, b6d]
                · linarith only [hk, mass, split, tot, b0b, b7d.1]
                · linarith only [hk, mass, split, b0b, cut6, bottom, b6d, b7e.2]
                · linarith only [hk, mass, split, ord.2.2, ord.1, tot, cut6, ord.2.1, light, bottom, b6d, b7f.2]
              · linarith only [hk, mass, split, tot, b0b, b5c, b6e]
              · linarith only [hk, mass, split, b1a, b5c, b3b, ord.2.1, light, top, b6f]
          · linarith only [hk, mass, split, b1a, ord.2.2, tot, b3b, b4b, cut5, ord.2.1, lo]
          · rcases cut2 with b5a|b5b|b5c
            · rcases htest1 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b6a, mono.1, tot, b3b, cut6, mono.2.1, ord.2.1, close]
              · linarith only [hk, mass, split, b1a, tot, b6b, b3b, cut5, ord.2.1, bottom, b4c.1, b4c.2]
              · rcases htest4 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, tot, b6c, cut6, ord.2.1, near.1, light, top, close, b4c.1, b7a]
                · linarith only [hk, mass, split, tot, b7b, b6c, cut6, ord.2.1, near.1, close, b4c.1]
                · linarith only [hk, mass, split, mono.1, tot, b7c, cut5, ord.2.1, init, bottom, b4c.1, b4c.2]
                · linarith only [hk, mass, split, b0b, b6c, cut6, bottom, b7d]
                · linarith only [hk, mass, split, tot, b0b, b6c, cut6, cut5, ord.2.1, top, b4c.1, b7e]
                · linarith only [hk, mass, split, tot, b0b, b6c, ord.2.1, light, top, b4c.1, b7f]
              · linarith only [hk, mass, split, tot, b0b, b6d.1]
              · rcases htest4 with b7a|b7b|b7c|b7d|b7e|b7f
                · rcases clx3 with b8a|b8b|b8c
                  · linarith only [hk, mass, split, mono.1, b8a, b3b, cut6, ord.2.1, light, top, b4c.1, b7a, b6e.2]
                  · linarith only [hk, mass, split, b8b, tot, ord.2.1, light, top, b4c.1, b6e.2]
                  · linarith only [hk, mass, split, mono.1, b8c, b3b, cut6, mono.2.1, ord.2.1, light, close, b7a]
                · linarith only [hk, mass, split, mono.1, tot, b7b, b3b, cut6, mono.2.1, ord.2.1, light, bottom, b4c.2]
                · linarith only [hk, mass, split, mono.1, tot, b7c, cut6, cut5, ord.2.1, init, top, bottom, b4c.1, b6e.2]
                · linarith only [hk, mass, split, b0b, cut6, bottom, b7d, b6e.2]
                · linarith only [hk, mass, split, tot, cut5, ord.2.1, top, b4c.1, b7e, b4c.2, b6e.2]
                · linarith only [hk, mass, split, b1a, tot, near.2, mono.2.1, ord.2.1, light, top, close, b4c.1, b7f, b6e.2]
              · linarith only [hk, mass, split, b1a, tot, b5a, ord.2.1, bottom, b4c.1, b4c.2, b6f.2]
            · rcases htest4 with b6a|b6b|b6c|b6d|b6e|b6f
              · rcases clx3 with b7a|b7b|b7c
                · linarith only [hk, mass, split, mono.1, b7a, b3b, cut6, ord.2.1, light, top, b4c.1, b6a, b4c.2]
                · rcases htest1 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, b7b, b8a, b1a, tot, b3b, ord.2.1, light, top]
                  · linarith only [hk, mass, split, b7b, b1a, tot, b5b, b8b, b3b, ord.2.1, b4c.1, b4c.2]
                  · linarith only [hk, mass, split, b7b, tot, b0b, b8c, ord.2.1, light, top, b4c.1]
                  · linarith only [hk, mass, split, tot, b0b, b8d.1]
                  · linarith only [hk, mass, split, b7b, tot, ord.2.1, light, top, b4c.1, b8e.2]
                  · linarith only [hk, mass, split, b7b, b1a, b5b, b3b, mono.2.1, ord.2.1, b4c.2, b8f.2]
                · linarith only [hk, mass, split, mono.1, b7c, b3b, cut6, mono.2.1, ord.2.1, light, close, b6a]
              · linarith only [hk, mass, split, mono.1, tot, b6b, b3b, cut6, mono.2.1, ord.2.1, light, bottom, b4c.2]
              · linarith only [hk, mass, split, tot, b5b, b0b, b6c, cut6, ord.2.1, bottom, b4c.1, b4c.2]
              · linarith only [hk, mass, split, tot, b0b, cut6, ord.2.1, light, bottom, b4c.1, b6d, b4c.2]
              · linarith only [hk, mass, split, b1a, tot, b5b, b3b, ord.2.1, top, b4c.1, b6e, b4c.2]
              · rcases clx3 with b7a|b7b|b7c
                · linarith only [hk, mass, split, mono.1, b0b, b7a, b3b, ord.2.1, light, top, b4c.1, b6f, b4c.2]
                · rcases htest1 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, b7b, b8a, mono.1, tot, b5b, b3b, mono.2.1, ord.2.1, light, top]
                  · linarith only [hk, mass, split, b1a, tot, b5b, b8b, b3b, ord.2.1, bottom, b4c.1, b4c.2]
                  · linarith only [hk, mass, split, b7b, tot, b0b, b8c, ord.2.1, light, top, b4c.1]
                  · linarith only [hk, mass, split, tot, b0b, b8d.1]
                  · linarith only [hk, mass, split, b7b, tot, ord.2.1, light, top, b4c.1, b8e.2]
                  · linarith only [hk, mass, split, b7b, b1a, b5b, b3b, mono.2.1, ord.2.1, b4c.2, b8f.2]
                · linarith only [hk, mass, split, b1a, b7c, b3b, ord.2.1, light, top, b6f]
            · linarith only [hk, mass, split, b1a, b3b, b5c, cut5, ord.2.1, b4c.2]
    · rcases cut3 with b2a|b2b
      · rcases p1x0 with b3a|b3b
        · linarith only [hk, mass, split, b3a, b2a, tot, close, b1b.1, b1b.2]
        · rcases p1x1 with b4a|b4b
          · rcases cut2 with b5a|b5b|b5c
            · linarith only [hk, mass, split, tot, b5a, b4a, close, b1b.1, b1b.2]
            · linarith only [hk, mass, split, tot, b5b, b4a, mono.2.1, close, b1b.1, b1b.2]
            · linarith only [hk, mass, split, mono.2.2, b3b, b5c, b4a, mono.2.1]
          · rcases cut2 with b5a|b5b|b5c
            · rcases htest1 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, b6a, mono.1, tot, b4b, cut6, mono.2.1, ord.2.1, close]
              · linarith only [hk, mass, split, b2a, tot, b6b, b4b, cut5, ord.2.1, bottom, b1b.1, b1b.2]
              · rcases htest4 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, b2a, tot, b6c, b4b, cut6, ord.2.1, light, top, close, b1b.1, b7a]
                · linarith only [hk, mass, split, mono.1, tot, b7b, b6c, b4b, cut6, ord.2.1, light, bottom, lo]
                · linarith only [hk, mass, split, tot, b0b, b6c, b7c, cut6, cut5, ord.2.1, top, bottom, b1b.1]
                · linarith only [hk, mass, split, b0b, b6c, cut6, bottom, b7d]
                · linarith only [hk, mass, split, tot, b0b, b6c, cut6, cut5, ord.2.1, top, b1b.1, b7e]
                · linarith only [hk, mass, split, tot, b0b, b6c, ord.2.1, light, top, b1b.1, b7f]
              · linarith only [hk, mass, split, tot, b0b, b6d.1]
              · rcases htest4 with b7a|b7b|b7c|b7d|b7e|b7f
                · rcases clx3 with b8a|b8b|b8c
                  · linarith only [hk, mass, split, mono.1, b8a, b4b, cut6, ord.2.1, light, top, b1b.1, b7a, b6e.2]
                  · linarith only [hk, mass, split, b8b, tot, ord.2.1, light, top, b1b.1, b6e.2]
                  · linarith only [hk, mass, split, mono.1, b8c, b4b, cut6, mono.2.1, ord.2.1, light, close, b7a]
                · linarith only [hk, mass, split, mono.1, tot, b7b, b4b, cut6, mono.2.1, ord.2.1, light, bottom, b1b.2]
                · linarith only [hk, mass, split, mono.1, tot, b7c, cut6, cut5, ord.2.1, init, top, bottom, b1b.1, b6e.2]
                · linarith only [hk, mass, split, b0b, cut6, bottom, b7d, b6e.2]
                · linarith only [hk, mass, split, mono.1, tot, ord.2.1, init, light, top, b1b.1, b7e, b1b.2, b6e.1, b6e.2]
                · linarith only [hk, mass, split, b2a, tot, near.2, mono.2.1, ord.2.1, light, top, close, b1b.1, b7f, b6e.2]
              · linarith only [hk, mass, split, b2a, tot, b5a, ord.2.1, bottom, b1b.1, b1b.2, b6f.2]
            · rcases htest4 with b6a|b6b|b6c|b6d|b6e|b6f
              · rcases clx3 with b7a|b7b|b7c
                · linarith only [hk, mass, split, mono.1, b7a, b4b, cut6, ord.2.1, light, top, b1b.1, b6a, b1b.2]
                · rcases htest1 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, b7b, b8a, mono.1, tot, b5b, b4b, mono.2.1, ord.2.1, light, top]
                  · linarith only [hk, mass, split, b7b, b2a, b5b, b8b, b0b, b4b, mono.2.1, ord.2.1, b1b.2]
                  · linarith only [hk, mass, split, b7b, tot, b0b, b8c, ord.2.1, light, top, b1b.1]
                  · linarith only [hk, mass, split, tot, b0b, b8d.1]
                  · linarith only [hk, mass, split, b7b, tot, ord.2.1, light, top, b1b.1, b8e.2]
                  · linarith only [hk, mass, split, b7b, b2a, b5b, b4b, mono.2.1, ord.2.1, b1b.2, b8f.2]
                · linarith only [hk, mass, split, mono.1, b7c, b4b, cut6, mono.2.1, ord.2.1, light, close, b6a]
              · linarith only [hk, mass, split, mono.1, tot, b6b, b4b, cut6, mono.2.1, ord.2.1, light, bottom, b1b.2]
              · linarith only [hk, mass, split, mono.1, tot, b5b, b6c, ord.2.1, init, bottom, b1b.1, b1b.2]
              · linarith only [hk, mass, split, tot, b0b, cut6, ord.2.1, light, bottom, b1b.1, b6d, b1b.2]
              · linarith only [hk, mass, split, b2a, tot, b5b, b4b, ord.2.1, top, b1b.1, b6e, b1b.2]
              · rcases clx3 with b7a|b7b|b7c
                · linarith only [hk, mass, split, mono.1, b0b, b7a, b4b, ord.2.1, light, top, b1b.1, b6f, b1b.2]
                · rcases htest1 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, b7b, b8a, mono.1, tot, b5b, b4b, mono.2.1, ord.2.1, light, top]
                  · linarith only [hk, mass, split, b7b, b2a, b5b, b8b, b0b, b4b, mono.2.1, ord.2.1, b1b.2]
                  · linarith only [hk, mass, split, b7b, tot, b0b, b8c, ord.2.1, light, top, b1b.1]
                  · linarith only [hk, mass, split, tot, b0b, b8d.1]
                  · linarith only [hk, mass, split, b7b, tot, ord.2.1, light, top, b1b.1, b8e.2]
                  · linarith only [hk, mass, split, b7b, b2a, b5b, b4b, mono.2.1, ord.2.1, b1b.2, b8f.2]
                · linarith only [hk, mass, split, b2a, b7c, b4b, ord.2.1, light, top, b6f]
            · linarith only [hk, mass, split, b2a, b4b, b5c, cut5, ord.2.1, b1b.2]
      · rcases p1x1 with b3a|b3b
        · linarith only [hk, mass, split, tot, b2b, b3a, mono.2.1, close, b1b.1, b1b.2]
        · rcases cut4 with b4a|b4b
          · rcases htest4 with b5a|b5b|b5c|b5d|b5e|b5f
            · rcases clx3 with b6a|b6b|b6c
              · linarith only [hk, mass, split, mono.1, b6a, b3b, cut6, ord.2.1, light, top, b1b.1, b5a, b1b.2]
              · rcases htest1 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, b6b, b7a, b4a, tot, b3b, ord.2.1, light, top]
                · linarith only [hk, mass, split, b6b, b4a, tot, b2b, b7b, b3b, ord.2.1, b1b.1, b1b.2]
                · linarith only [hk, mass, split, b6b, tot, b0b, b7c, ord.2.1, light, top, b1b.1]
                · linarith only [hk, mass, split, tot, b0b, b7d.1]
                · linarith only [hk, mass, split, b6b, tot, ord.2.1, light, top, b1b.1, b7e.2]
                · linarith only [hk, mass, split, b6b, b4a, b2b, b3b, mono.2.1, ord.2.1, b1b.2, b7f.2]
              · linarith only [hk, mass, split, mono.1, b6c, b3b, cut6, mono.2.1, ord.2.1, light, close, b5a]
            · linarith only [hk, mass, split, mono.1, tot, b5b, cut6, mono.2.1, init, light, bottom]
            · linarith only [hk, mass, split, tot, b2b, b0b, b5c, cut6, ord.2.1, bottom, b1b.1, b1b.2]
            · linarith only [hk, mass, split, tot, b0b, cut6, ord.2.1, light, bottom, b1b.1, b5d, b1b.2]
            · linarith only [hk, mass, split, b4a, tot, b2b, b3b, ord.2.1, top, b1b.1, b5e, b1b.2]
            · rcases clx3 with b6a|b6b|b6c
              · linarith only [hk, mass, split, mono.1, b0b, b6a, b3b, ord.2.1, light, top, b1b.1, b5f, b1b.2]
              · rcases htest1 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, b6b, b7a, mono.1, tot, b2b, b3b, mono.2.1, ord.2.1, light, top]
                · linarith only [hk, mass, split, b6b, b4a, tot, b2b, b7b, b3b, ord.2.1, b1b.1, b1b.2]
                · linarith only [hk, mass, split, b6b, tot, b0b, b7c, ord.2.1, light, top, b1b.1]
                · linarith only [hk, mass, split, tot, b0b, b7d.1]
                · linarith only [hk, mass, split, b6b, tot, ord.2.1, light, top, b1b.1, b7e.2]
                · linarith only [hk, mass, split, b6b, b4a, b2b, b3b, mono.2.1, ord.2.1, b1b.2, b7f.2]
              · linarith only [hk, mass, split, b4a, b6c, b3b, ord.2.1, light, top, b5f]
          · linarith only [hk, mass, split, mono.1, near.2, b2b, b3b, b4b, ord.2.1, b1b.2]

set_option maxHeartbeats 4000000 in
lemma arithmetic5 (p : Fin 4 → ℕ) (x v : Fin 5 → ℕ) (k q t w R W : ℕ)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2 ∧ p 2 ≤ p 3)
    (lo : k < p 0)
    (tot : p 0+p 1+p 2+p 3 = 7*k)
    (close : p 3+k < p 0+p 1)
    (bottom : p 3 ≤ t)
    (top : p 2+p 3 ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ x 4)
    (_pair : x 3+x 4 < 6*k)
    (mass : R = x 0+x 1+x 2+x 3+x 4)
    (near : 6*k ≤ R ∧ R ≤ 7*k)
    (tune : q = 0 ∨ q = 1 ∧ 2*p 0 < 3*k ∧ 4*p 2 < 7*k)
    (bad : v 0+v 1+v 2+v 3+v 4 < 72)
    (sc0 : 12 ≤ v 0 ∧ (3*k ≤ 2*x 0 → 18 ≤ v 0 + q) ∧ (13*k ≤ 8*x 0 → 18+q ≤ v 0) ∧
      (7*k ≤ 4*x 0 → 24 ≤ v 0) ∧ (11*k ≤ 4*x 0 → 36 ≤ v 0) ∧
      (7*k ≤ 2*x 0 → 48 ≤ v 0) ∧ (9*k ≤ 2*x 0 → 60 ≤ v 0) ∧ (5*k ≤ x 0 → 72 ≤ v 0))
    (sc1 : 12 ≤ v 1 ∧ (3*k ≤ 2*x 1 → 18 ≤ v 1 + q) ∧ (13*k ≤ 8*x 1 → 18+q ≤ v 1) ∧
      (7*k ≤ 4*x 1 → 24 ≤ v 1) ∧ (11*k ≤ 4*x 1 → 36 ≤ v 1) ∧
      (7*k ≤ 2*x 1 → 48 ≤ v 1) ∧ (9*k ≤ 2*x 1 → 60 ≤ v 1) ∧ (5*k ≤ x 1 → 72 ≤ v 1))
    (sc2 : 12 ≤ v 2 ∧ (3*k ≤ 2*x 2 → 18 ≤ v 2 + q) ∧ (13*k ≤ 8*x 2 → 18+q ≤ v 2) ∧
      (7*k ≤ 4*x 2 → 24 ≤ v 2) ∧ (11*k ≤ 4*x 2 → 36 ≤ v 2) ∧
      (7*k ≤ 2*x 2 → 48 ≤ v 2) ∧ (9*k ≤ 2*x 2 → 60 ≤ v 2) ∧ (5*k ≤ x 2 → 72 ≤ v 2))
    (sc3 : 12 ≤ v 3 ∧ (3*k ≤ 2*x 3 → 18 ≤ v 3 + q) ∧ (13*k ≤ 8*x 3 → 18+q ≤ v 3) ∧
      (7*k ≤ 4*x 3 → 24 ≤ v 3) ∧ (11*k ≤ 4*x 3 → 36 ≤ v 3) ∧
      (7*k ≤ 2*x 3 → 48 ≤ v 3) ∧ (9*k ≤ 2*x 3 → 60 ≤ v 3) ∧ (5*k ≤ x 3 → 72 ≤ v 3))
    (sc4 : 12 ≤ v 4 ∧ (3*k ≤ 2*x 4 → 18 ≤ v 4 + q) ∧ (13*k ≤ 8*x 4 → 18+q ≤ v 4) ∧
      (7*k ≤ 4*x 4 → 24 ≤ v 4) ∧ (11*k ≤ 4*x 4 → 36 ≤ v 4) ∧
      (7*k ≤ 2*x 4 → 48 ≤ v 4) ∧ (9*k ≤ 2*x 4 → 60 ≤ v 4) ∧ (5*k ≤ x 4 → 72 ≤ v 4))
    (p0x3 : p 0 ≤ x 3 ∨ x 3+7*k ≤ p 0+R)
    (p0x0 : p 0 ≤ x 0 ∨ x 0+7*k ≤ p 0+R)
    (lx03 : 5*k+p 0 ≤ R → x 0+x 3 ≤ t ∨ R+t ≤ W+(x 0+x 3))
    (lx02 : 5*k+p 0 ≤ R → x 0+x 2 ≤ t ∨ R+t ≤ W+(x 0+x 2))
    (lx01 : 5*k+p 0 ≤ R → x 0+x 1 ≤ t ∨ R+t ≤ W+(x 0+x 1))
    (test0 : 4*min (p 0+p 1+p 3+x 1) (min (p 2+x 0+x 2+t) (x 3+x 4+w))+3*k < 4*max (p 0+p 1+p 3+x 1) (max (p 2+x 0+x 2+t) (x 3+x 4+w)))
    (test1 : 4*min (p 0+p 1+p 2+x 2) (min (p 3+x 3+x 4+t) (x 0+x 1+w))+3*k < 4*max (p 0+p 1+p 2+x 2) (max (p 3+x 3+x 4+t) (x 0+x 1+w)))
    (test2 : 4*min (p 0+p 1+p 2+x 1) (min (p 3+x 2+x 3+t) (x 0+x 4+w))+3*k < 4*max (p 0+p 1+p 2+x 1) (max (p 3+x 2+x 3+t) (x 0+x 4+w))) : False := by
  grind (splits := 200) -ring

/-- Explicit three-row repartitions for three retained jobs. -/
lemma balance_three (p : Fin 4 → ℕ) {k q t w R W : ℕ} (X v : Fin 3 → ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k) (close : p 3+k < p 0+p 1)
    (bottom : p 3 ≤ t) (top : p 2+p 3 ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 6*k ≤ R ∧ R ≤ 7*k)
    (tune : q = 0 ∨ q = 1 ∧ 2*p 0 < 3*k ∧ 4*p 2 < 7*k)
    (bad : (∑ i, v i) < 72) (cell : ∀ i,
        12 ≤ v i ∧ (3*k ≤ 2*X i → 18 ≤ v i + q) ∧ (13*k ≤ 8*X i → 18+q ≤ v i) ∧
        (7*k ≤ 4*X i → 24 ≤ v i) ∧ (11*k ≤ 4*X i → 36 ≤ v i) ∧
        (7*k ≤ 2*X i → 48 ≤ v i) ∧ (9*k ≤ 2*X i → 60 ≤ v i) ∧
        (5*k ≤ X i → 72 ≤ v i))
    (single : ∀ i j, p j ≤ X i ∨ X i+7*k ≤ p j+R)
    (cross : ∀ T : Finset (Fin 3), 5*k+p 0 ≤ R →
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : (∀ (f : Fin 4 → Fin 3) (l : Fin 3 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      let a := Z 0
      let b := Z 1
      let c' := Z 2
      4*min a (min b c') + 3*k < 4*max a (max b c') ∧
      10*min a (min b c') + 6*R < 10*max a (max b c') + 3*W + 15*k ∧
      (min a (min b c') < 6*k ∨ max R (W+k) < max a (max b c')) ∧
      (16*min a (min b c') < min (16*R) (16*W+7*k) ∨
        max (16*R) (105*k) < 16*max a (max b c')))) : False := by
  rw [Fin.sum_univ_four] at sum
  rw [Fin.sum_univ_three] at mass bad
  refine arithmetic3 p X v k q t w R W (sorted_four p ord) lo sum close
    bottom top light parts (init 0) ⟨mono (by decide : (0 : Fin 3) ≤ 1),mono (by decide : (1 : Fin 3) ≤ 2)⟩
    (pair 1 2 (by decide)) mass near tune bad
    (cell 0) (cell 1) (cell 2) (single 0 3) (single 1 1) (single 0 1) ?_
    ?_ ?_ ?_
  · simpa only [sum_singleton] using cross {1}
  · have h := (tests ![0,0,0,1] ![0,2,1] 1 2).1
    simpa [Fin.sum_univ_four,Fin.sum_univ_three,add_assoc] using h
  · have h := (tests ![0,0,1,1] ![0,1,2] 0 2).1
    simpa [Fin.sum_univ_four,Fin.sum_univ_three,add_assoc] using h
  · have h := (tests ![0,0,0,1] ![0,1,2] 1 2).1
    simpa [Fin.sum_univ_four,Fin.sum_univ_three,add_assoc] using h

/-- Explicit three-row repartitions for four retained jobs. -/
lemma balance_four (p : Fin 4 → ℕ) {k q t w R W : ℕ} (X v : Fin 4 → ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k) (close : p 3+k < p 0+p 1)
    (bottom : p 3 ≤ t) (top : p 2+p 3 ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 6*k ≤ R ∧ R ≤ 7*k)
    (tune : q = 0 ∨ q = 1 ∧ 2*p 0 < 3*k ∧ 4*p 2 < 7*k)
    (bad : (∑ i, v i) < 72) (cell : ∀ i,
        12 ≤ v i ∧ (3*k ≤ 2*X i → 18 ≤ v i + q) ∧ (13*k ≤ 8*X i → 18+q ≤ v i) ∧
        (7*k ≤ 4*X i → 24 ≤ v i) ∧ (11*k ≤ 4*X i → 36 ≤ v i) ∧
        (7*k ≤ 2*X i → 48 ≤ v i) ∧ (9*k ≤ 2*X i → 60 ≤ v i) ∧
        (5*k ≤ X i → 72 ≤ v i))
    (single : ∀ i j, p j ≤ X i ∨ X i+7*k ≤ p j+R)
    (cross : ∀ T : Finset (Fin 4), 5*k+p 0 ≤ R →
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : (∀ (f : Fin 4 → Fin 3) (l : Fin 4 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      let a := Z 0
      let b := Z 1
      let c' := Z 2
      4*min a (min b c') + 3*k < 4*max a (max b c') ∧
      10*min a (min b c') + 6*R < 10*max a (max b c') + 3*W + 15*k ∧
      (min a (min b c') < 6*k ∨ max R (W+k) < max a (max b c')) ∧
      (16*min a (min b c') < min (16*R) (16*W+7*k) ∨
        max (16*R) (105*k) < 16*max a (max b c')))) : False := by
  rw [Fin.sum_univ_four] at sum
  rw [Fin.sum_univ_four] at mass bad
  refine arithmetic4T p X v k q t w R W (sorted_four p ord) lo sum close
    bottom top light parts (init 0) ⟨mono (by decide : (0 : Fin 4) ≤ 1),mono (by decide : (1 : Fin 4) ≤ 2),mono (by decide : (2 : Fin 4) ≤ 3)⟩
    (pair 2 3 (by decide)) mass near tune bad
    (cell 0) (cell 1) (cell 2) (cell 3) (single 2 3) (single 1 1) (single 0 1) ?_
    ?_ ?_ ?_ ?_ ?_
  · simpa only [sum_singleton] using cross {3}
  · have h := (tests ![0,0,0,1] ![0,1,1,2] 1 2).2.2.2
    simpa [Fin.sum_univ_four,add_assoc] using h
  · have h := (tests ![0,0,0,1] ![2,2,0,1] 1 2).2.2.1
    simpa [Fin.sum_univ_four,add_assoc] using h
  · have h := (tests ![0,0,0,1] ![0,2,2,1] 1 2).2.1
    simpa [Fin.sum_univ_four,add_assoc] using h
  · have h := (tests ![0,0,0,1] ![0,1,1,2] 1 2).2.1
    simpa [Fin.sum_univ_four,add_assoc] using h
  · have h := (tests ![0,0,0,1] ![1,1,0,2] 1 2).1
    simpa [Fin.sum_univ_four,add_assoc] using h

/-- Explicit three-row repartitions for five retained jobs. -/
lemma balance_five (p : Fin 4 → ℕ) {k q t w R W : ℕ} (X v : Fin 5 → ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k) (close : p 3+k < p 0+p 1)
    (bottom : p 3 ≤ t) (top : p 2+p 3 ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 6*k ≤ R ∧ R ≤ 7*k)
    (tune : q = 0 ∨ q = 1 ∧ 2*p 0 < 3*k ∧ 4*p 2 < 7*k)
    (bad : (∑ i, v i) < 72) (cell : ∀ i,
        12 ≤ v i ∧ (3*k ≤ 2*X i → 18 ≤ v i + q) ∧ (13*k ≤ 8*X i → 18+q ≤ v i) ∧
        (7*k ≤ 4*X i → 24 ≤ v i) ∧ (11*k ≤ 4*X i → 36 ≤ v i) ∧
        (7*k ≤ 2*X i → 48 ≤ v i) ∧ (9*k ≤ 2*X i → 60 ≤ v i) ∧
        (5*k ≤ X i → 72 ≤ v i))
    (single : ∀ i j, p j ≤ X i ∨ X i+7*k ≤ p j+R)
    (cross : ∀ T : Finset (Fin 5), 5*k+p 0 ≤ R →
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : (∀ (f : Fin 4 → Fin 3) (l : Fin 5 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      let a := Z 0
      let b := Z 1
      let c' := Z 2
      4*min a (min b c') + 3*k < 4*max a (max b c') ∧
      10*min a (min b c') + 6*R < 10*max a (max b c') + 3*W + 15*k ∧
      (min a (min b c') < 6*k ∨ max R (W+k) < max a (max b c')) ∧
      (16*min a (min b c') < min (16*R) (16*W+7*k) ∨
        max (16*R) (105*k) < 16*max a (max b c')))) : False := by
  rw [Fin.sum_univ_four] at sum
  rw [Fin.sum_univ_five] at mass bad
  refine arithmetic5 p X v k q t w R W (sorted_four p ord) lo sum close
    bottom top light parts (init 0) ⟨mono (by decide : (0 : Fin 5) ≤ 1),mono (by decide : (1 : Fin 5) ≤ 2),mono (by decide : (2 : Fin 5) ≤ 3),mono (by decide : (3 : Fin 5) ≤ 4)⟩
    (pair 3 4 (by decide)) mass near tune bad
    (cell 0) (cell 1) (cell 2) (cell 3) (cell 4) (single 3 0) (single 0 0) ?_ ?_ ?_
    ?_ ?_ ?_
  · simpa only [sum_pair (by decide : (0 : Fin 5) ≠ 3)] using cross {0,3}
  · simpa only [sum_pair (by decide : (0 : Fin 5) ≠ 2)] using cross {0,2}
  · simpa only [sum_pair (by decide : (0 : Fin 5) ≠ 1)] using cross {0,1}
  · have h := (tests ![0,0,1,0] ![1,0,1,2,2] 1 2).1
    simpa [Fin.sum_univ_four,Fin.sum_univ_five,add_assoc] using h
  · have h := (tests ![0,0,0,1] ![2,2,0,1,1] 1 2).1
    simpa [Fin.sum_univ_four,Fin.sum_univ_five,add_assoc] using h
  · have h := (tests ![0,0,0,1] ![2,0,1,1,2] 1 2).1
    simpa [Fin.sum_univ_four,Fin.sum_univ_five,add_assoc] using h

lemma dispatch {n : ℕ} (size : 3 ≤ n) (limit : n ≤ 5)
    (p : Fin 4 → ℕ) {k q t w R W : ℕ} (X v : Fin n → ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k) (close : p 3+k < p 0+p 1)
    (bottom : p 3 ≤ t) (top : p 2+p 3 ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 6*k ≤ R ∧ R ≤ 7*k)
    (tune : q = 0 ∨ q = 1 ∧ 2*p 0 < 3*k ∧ 4*p 2 < 7*k)
    (bad : (∑ i, v i) < 72) (cell : ∀ i,
        12 ≤ v i ∧ (3*k ≤ 2*X i → 18 ≤ v i + q) ∧ (13*k ≤ 8*X i → 18+q ≤ v i) ∧
        (7*k ≤ 4*X i → 24 ≤ v i) ∧ (11*k ≤ 4*X i → 36 ≤ v i) ∧
        (7*k ≤ 2*X i → 48 ≤ v i) ∧ (9*k ≤ 2*X i → 60 ≤ v i) ∧
        (5*k ≤ X i → 72 ≤ v i))
    (single : ∀ i j, p j ≤ X i ∨ X i+7*k ≤ p j+R)
    (cross : ∀ T : Finset (Fin n), 5*k+p 0 ≤ R →
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : (∀ (f : Fin 4 → Fin 3) (l : Fin n → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      let a := Z 0
      let b := Z 1
      let c' := Z 2
      4*min a (min b c') + 3*k < 4*max a (max b c') ∧
      10*min a (min b c') + 6*R < 10*max a (max b c') + 3*W + 15*k ∧
      (min a (min b c') < 6*k ∨ max R (W+k) < max a (max b c')) ∧
      (16*min a (min b c') < min (16*R) (16*W+7*k) ∨
        max (16*R) (105*k) < 16*max a (max b c')))) : False := by
  interval_cases n
  · exact balance_three p X v ord lo sum close bottom top light parts init mono pair mass near tune
      bad cell single cross tests
  · exact balance_four p X v ord lo sum close bottom top light parts init mono pair mass near tune
      bad cell single cross tests
  · exact balance_five p X v ord lo sum close bottom top light parts init mono pair mass near tune
      bad cell single cross tests

/-- In a four-job peak, the only remaining possibilities have
a separation by more than k above the second or third job. -/
lemma balance_done {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 0 < k)
    (p : Fin 4 → ℕ) (Y : Finset ι) (y : ι → ℕ)
    (mon : Monotone p) (lo : k < p 0) (tot : ∑ i, p i = 7*k)
    (hy : ∀ i ∈ Y, k < y i) (yn : 2 ≤ Y.card) (low : (∑ i ∈ Y, y i) < 6*k)
    (law : ∀ T ⊆ Y, ∀ U : Finset (Fin 4), (∑ i ∈ T, y i) < ∑ j ∈ U, p j →
        7*k + (∑ i ∈ T, y i) ≤ (∑ i ∈ Y, y i) + ∑ j ∈ U, p j)
    (demand : ∀ (v : ℕ → ℕ) (d : ℕ), (∀ a : ι → ℕ, (∑ i, a i) < 6*k → (∑ i, v (a i)) ≤ d) →
        d < (∑ j, v (p j)) →
        ∃ (S : Finset ι) (x : ι → ℕ) (g : ℕ),
          (∀ i ∈ S, k < x i) ∧ (∑ i ∈ S, x i) + g = 7*k ∧ g ≤ p 0 ∧
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j < 6*k) ∧
          (∀ T ⊆ S, ∀ U : Finset (Fin 4), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
            (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j) ∧
          (p 0 + g ≤ 2*k → ∀ T ⊆ S, ∀ U ⊆ Y, (∑ i ∈ U, y i) < (∑ j ∈ T, x j) →
            (∑ j ∈ S, x j) + (∑ i ∈ U, y i) ≤ (∑ t ∈ Y, y t) + ∑ j ∈ T, x j) ∧
          (6*k ≤ ∑ j ∈ S, x j → ∀ (f : Fin 4 → Fin 3) (l m : ι → Fin 3),
            let R (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
              (∑ j ∈ S, if l j = z then x j else 0) + ∑ j ∈ Y, if m j = z then y j else 0
            (7*k)^2 + (∑ j ∈ S, x j)^2 + (∑ j ∈ Y, y j)^2 <
              (∑ z, (R z)^2) + 2*(p 0-k)*(6*k-∑ j ∈ Y, y j)) ∧
          (∑ i ∈ S, v (x i)) < d) :
    p 1+k < p 2 ∨ p 2+k < p 3 := by
  by_contra! h
  obtain ⟨close,heavy,i,hi,_,top⟩ := balance_low Y y p mon lo tot h.2 h.1 hy yn low law
  let q := if 2*p 0 < 3*k ∧ 4*p 2 < 7*k then 1 else 0
  have tune : (q = 0 ∧ (3*k ≤ 2*p 0 ∨ 7*k ≤ 4*p 2)) ∨
      q = 1 ∧ 2*p 0 < 3*k ∧ 4*p 2 < 7*k := by unfold q; split <;> omega
  obtain ⟨v,col,price⟩ := prices_four (ι:=ι) k q hk (by omega)
  have paid := balance_peak p mon lo tot close tune v price
  obtain ⟨S,x,g,hx,ht,gap,pair,avoid,cross,move,bad⟩ := demand v 72 col paid
  have high := balance_high S x p mon lo tot h.2 h.1 hx ht gap avoid v price bad
  have floor : 7*k ≤ p 0 + ∑ j ∈ Y, y j := by
    have := law ∅ (empty_subset _) {0} (by rw [sum_empty,sum_singleton]; omega)
    rw [sum_empty,sum_singleton] at this
    omega
  have ne : S.Nonempty := by
    by_contra! z
    rw [z,sum_empty] at high
    omega
  have size : 3 ≤ S.card := by
    by_contra! few
    have pos := card_pos.mpr ne
    by_cases one : S.card = 1
    · obtain ⟨j,hj⟩ := ne
      have b := price _ (hx j hj)
      have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj)
        (show S.card ≤ ({j} : Finset ι).card by rw [card_singleton]; omega)
      rw [← eq, sum_singleton] at high bad
      omega
    · obtain ⟨j,l,jl,eq⟩ := card_eq_two.mp (show S.card = 2 by omega)
      have := pair j (by rw [eq];simp) l (by rw [eq];simp) jl
      rw [eq,sum_pair jl] at high
      omega
  have limit : S.card ≤ 5 := by
    have le := sum_le_sum (s:=S) (fun j hj => (price _ (hx j hj)).1)
    rw [sum_const,smul_eq_mul] at le
    omega
  generalize eqn : S.card = n at size limit
  obtain ⟨a,ma,order⟩ := slots S x eqn
  let X (j) := x (a j)
  let W := ∑ j ∈ Y, y j
  let R := ∑ j ∈ S, x j
  have mem (j) : a j ∈ S := ma ▸ mem_map_of_mem a (mem_univ j)
  have pay : (∑ j, v (X j)) < 72 := by rw [← ma,sum_map] at bad; exact bad
  have sum : R = ∑ j, X j := by unfold R; rw [← ma,sum_map]
  have upper : R ≤ 7*k := by unfold R; omega
  have use := move_tests S Y x y p mon tot i hi low floor high move a ma
  refine dispatch size limit p (k:=k) (q:=q) (t:=y i) (w:=∑ j ∈ Y.erase i, y j)
    (R:=R) (W:=W) X (fun j => v (X j)) mon lo tot close (heavy i hi) top low
    (add_sum_erase _ _ hi).symm (fun j => hx _ (mem j)) order
    (fun j l ne => pair _ (mem j) _ (mem l) (a.injective.ne ne)) sum ⟨high,upper⟩
    (by omega) pay (fun j => price _ (hx _ (mem j))) ?_ ?_ use
  · intro j l
    rcases le_or_gt (p l) (X j) with h'|h'
    · exact Or.inl h'
    have h' := avoid {a j} (singleton_subset_iff.mpr (mem j)) {l}
      (by rw [sum_singleton,sum_singleton]; exact h')
    rw [sum_singleton,sum_singleton] at h'
    unfold X R
    omega
  · intro T bound
    have ts : T.map a ⊆ S := ma ▸ map_subset_map.mpr (subset_univ _)
    rcases le_or_gt (∑ j ∈ T, X j) (y i) with h'|h'
    · exact Or.inl h'
    have sm : p 0 + g ≤ 2*k := by unfold R at bound; omega
    have e := cross sm (T.map a) ts {i} (singleton_subset_iff.mpr hi)
      (by rw [sum_singleton,sum_map]; exact h')
    rw [sum_singleton,sum_map] at e
    exact Or.inr e

-- The integer price excludes c > b+k and d ≥ 22k/7.

/- In the integer price argument, there are only two deficient
lengths. The inequalities indexed by p compare a marked packet
with a packet on the other row. Those indexed by l compare the
two ordinary rows. Each test is an explicit reassignment. -/
set_option maxHeartbeats 4000000 in
lemma unit_arithmetic_3 (p : Fin 4 → ℕ) (x : Fin 3 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2 ∧ p 2 ≤ p 3)
    (lo : k < p 0)
    (tot : p 0+p 1+p 2+p 3 = 7*k)
    (bottom : k < t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (_init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2)
    (_pair : x 1+x 2 < 6*k)
    (mass : R = x 0+x 1+x 2)
    (_near : 6*k ≤ R ∧ R ≤ 7*k)
    (skew : p 1+k < p 2 ∨ 22*k ≤ 7*p 3)
    (small1 : x 1 < 2*k)
    (small2 : x 2 < 3*k)
    (p01x1 : (p 0+p 1) ≤ (x 1) ∨ (x 1)+7*k ≤ (p 0+p 1)+R)
    (p3x2 : (p 3) ≤ (x 2) ∨ (x 2)+7*k ≤ (p 3)+R)
    (p02t : (p 0+p 2) ≤ t ∨ 7*k+t ≤ W+(p 0+p 2))
    (p3t : (p 3) ≤ t ∨ 7*k+t ≤ W+(p 3))
    (p0t : (p 0) ≤ t ∨ 7*k+t ≤ W+(p 0))
    (lx0 : R < 5*k+p 0 ∨ (x 0) ≤ t ∨ R+t ≤ W+(x 0))
    (test0 : min (p 0+p 1+x 0+t) (min (p 2+p 3+x 1) (x 2+w)) < 6*k ∨ max R (W+k) < max (p 0+p 1+x 0+t) (max (p 2+p 3+x 1) (x 2+w)))
    (test1 : min (p 0+p 1+p 2+x 2) (min (p 3+x 1+t) (x 0+w)) < 6*k ∨ max R (W+k) < max (p 0+p 1+p 2+x 2) (max (p 3+x 1+t) (x 0+w)))
    (test2 : min (p 0+p 1+p 2+x 0) (min (p 3+x 2+t) (x 1+w)) < 6*k ∨ max R (W+k) < max (p 0+p 1+p 2+x 0) (max (p 3+x 2+t) (x 1+w))) : False := by
  have htest0 := expand_m1 test0
  have htest1 := expand_m1 test1
  have htest2 := expand_m1 test2
  rcases p01x1 with b0a|b0b
  · linarith only [hk, mass, split, lo, small1, ord.1, b0a]
  · rcases p0t with b1a|b1b
    · rcases skew with b2a|b2b
      · rcases p02t with b3a|b3b
        · linarith only [hk, mass, split, lo, light, top, ord.1, b3a, b2a]
        · rcases p3t with b4a|b4b
          · rcases htest0 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, tot, ord.2.2, small2, ord.1, b4a, b0b, b2a, b5a]
            · linarith only [hk, mass, split, ord.2.2, small2, mono.1, ord.1, b5b, b0b, b2a]
            · linarith only [hk, mass, split, tot, ord.2.2, small1, mono.1, ord.1, b5c, b3b, b0b, b2a]
            · linarith only [hk, mass, split, tot, ord.2.2, small1, mono.1, ord.1, b3b, b2a, b5d.2]
            · linarith only [hk, mass, split, tot, b0b, b5e.1]
            · linarith only [hk, mass, split, tot, ord.2.2, small2, ord.1, b4a, b2a, b5f.2]
          · rcases htest2 with b5a|b5b|b5c|b5d|b5e|b5f
            · linarith only [hk, mass, split, lo, small2, ord.1, b0b, b2a, b5a]
            · linarith only [hk, mass, split, ord.2.2, small1, mono.1, b1a, b0b, b2a, b5b]
            · linarith only [hk, mass, split, tot, lo, b4b, small2, mono.1, ord.1, b0b, b2a, b5c]
            · linarith only [hk, mass, split, tot, b4b, small1, mono.1, bottom, b5d.2]
            · rcases lx0 with b6a|b6b|b6c
              · linarith only [hk, mass, split, tot, b6a, b4b, small2, mono.1, ord.1, b0b, b2a, b5e.2]
              · linarith only [hk, mass, split, tot, lo, b4b, small2, light, ord.1, b6b, b0b, b2a]
              · linarith only [hk, mass, split, tot, lo, b6c, small2, mono.1, ord.1, b0b, b2a, b5e.2]
            · linarith only [hk, mass, split, small1, bottom, b5f.2]
      · rcases p3x2 with b3a|b3b
        · linarith only [hk, mass, split, small2, b3a, b2b]
        · rcases p3t with b4a|b4b
          · linarith only [hk, mass, split, light, top, b4a, b2b]
          · rcases p02t with b5a|b5b
            · rcases htest0 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, lo, small2, ord.1, ord.2.1, b5a, b0b, b6a]
              · linarith only [hk, mass, split, tot, b4b, small2, mono.1, light, ord.1, ord.2.1, b6b, b5a, b0b]
              · linarith only [hk, mass, split, tot, lo, b4b, small1, mono.1, ord.1, ord.2.1, b6c, b0b]
              · linarith only [hk, mass, split, tot, lo, b4b, small1, mono.1, ord.1, ord.2.1, b6d.2]
              · linarith only [hk, mass, split, tot, b0b, b6e.1]
              · linarith only [hk, mass, split, small2, mono.1, light, ord.2.1, b5a, b0b, b6f.1, b6f.2]
            · rcases htest1 with b6a|b6b|b6c|b6d|b6e|b6f
              · linarith only [hk, mass, split, lo, small1, mono.1, ord.1, ord.2.1, b0b, b6a]
              · linarith only [hk, mass, split, b6b, mono.1, bottom, b3b, b2b]
              · linarith only [hk, mass, split, tot, lo, b6c, small1, ord.1, b5b, b3b]
              · linarith only [hk, mass, split, tot, b3b, b6d.1]
              · linarith only [hk, mass, split, tot, lo, small1, ord.1, b5b, b6e.2]
              · linarith only [hk, mass, split, small1, mono.1, bottom, b6f.2]
    · linarith only [hk, mass, split, tot, ord.2.2, light, bottom, ord.1, ord.2.1, b1b]

set_option maxHeartbeats 4000000 in
lemma unit_arithmetic_4 (p : Fin 4 → ℕ) (x : Fin 4 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2 ∧ p 2 ≤ p 3)
    (lo : k < p 0)
    (tot : p 0+p 1+p 2+p 3 = 7*k)
    (bottom : k < t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3)
    (_pair : x 2+x 3 < 6*k)
    (mass : R = x 0+x 1+x 2+x 3)
    (near : 6*k ≤ R ∧ R ≤ 7*k)
    (skew : p 1+k < p 2 ∨ 22*k ≤ 7*p 3)
    (small1 : x 3 < 2*k)
    (p3x01 : (p 3) ≤ (x 0+x 1) ∨ (x 0+x 1)+7*k ≤ (p 3)+R)
    (p01x2 : (p 0+p 1) ≤ (x 2) ∨ (x 2)+7*k ≤ (p 0+p 1)+R)
    (p2x3 : (p 2) ≤ (x 3) ∨ (x 3)+7*k ≤ (p 2)+R)
    (p03w : (p 0+p 3) ≤ w ∨ 7*k+w ≤ W+(p 0+p 3))
    (p01t : (p 0+p 1) ≤ t ∨ 7*k+t ≤ W+(p 0+p 1))
    (lx01 : R < 5*k+p 0 ∨ (x 0+x 1) ≤ t ∨ R+t ≤ W+(x 0+x 1))
    (p3w : (p 3) ≤ w ∨ 7*k+w ≤ W+(p 3))
    (p3t : (p 3) ≤ t ∨ 7*k+t ≤ W+(p 3))
    (p2t : (p 2) ≤ t ∨ 7*k+t ≤ W+(p 2))
    (lx1 : R < 5*k+p 0 ∨ (x 1) ≤ t ∨ R+t ≤ W+(x 1))
    (lx0 : R < 5*k+p 0 ∨ (x 0) ≤ t ∨ R+t ≤ W+(x 0))
    (test0 : min (p 0+p 1+p 2+x 0+x 1) (min (p 3+x 2+t) (x 3+w)) < 6*k ∨ max R (W+k) < max (p 0+p 1+p 2+x 0+x 1) (max (p 3+x 2+t) (x 3+w)))
    (test1 : min (p 0+p 3+x 2) (min (p 1+x 0+x 3+t) (p 2+x 1+w)) < 6*k ∨ max R (W+k) < max (p 0+p 3+x 2) (max (p 1+x 0+x 3+t) (p 2+x 1+w)))
    (test2 : min (p 0+p 1+p 2+x 1) (min (p 3+x 0+x 2+t) (x 3+w)) < 6*k ∨ max R (W+k) < max (p 0+p 1+p 2+x 1) (max (p 3+x 0+x 2+t) (x 3+w)))
    (test3 : 4*min (p 0+p 1+x 3+t) (min (p 2+p 3+x 0) (x 1+x 2+w))+3*k < 4*max (p 0+p 1+x 3+t) (max (p 2+p 3+x 0) (x 1+x 2+w)))
    (test4 : 4*min (p 0+p 3+x 2) (min (p 1+x 0+x 3+t) (p 2+x 1+w))+3*k < 4*max (p 0+p 3+x 2) (max (p 1+x 0+x 3+t) (p 2+x 1+w)))
    (test5 : 4*min (p 0+p 1+x 1+t) (min (p 2+x 2+w) (p 3+x 0+x 3))+3*k < 4*max (p 0+p 1+x 1+t) (max (p 2+x 2+w) (p 3+x 0+x 3)))
    (test6 : 4*min (p 0+p 1+p 3+x 3) (min (p 2+x 0+x 1+t) (x 2+w))+3*k < 4*max (p 0+p 1+p 3+x 3) (max (p 2+x 0+x 1+t) (x 2+w)))
    (test7 : 4*min (p 0+p 2+x 0+x 1) (min (p 1+x 3+w) (p 3+x 2+t))+3*k < 4*max (p 0+p 2+x 0+x 1) (max (p 1+x 3+w) (p 3+x 2+t))) : False := by
  have htest0 := expand_m1 test0
  have htest1 := expand_m1 test1
  have htest2 := expand_m1 test2
  have htest3 := expand_d0 test3
  have htest4 := expand_d0 test4
  have htest5 := expand_d0 test5
  have htest6 := expand_d0 test6
  have htest7 := expand_d0 test7
  rcases p01x2 with b0a|b0b
  · linarith only [hk, mass, split, b0a, lo, ord.1, mono.2.2, small1]
  · rcases p3w with b1a|b1b
    · rcases skew with b2a|b2b
      · rcases p2x3 with b3a|b3b
        · linarith only [hk, mass, split, lo, b2a, ord.1, small1, b3a]
        · rcases p03w with b4a|b4b
          · rcases lx01 with b5a|b5b|b5c
            · linarith only [hk, mass, split, ord.2.2, tot, b3b, mono.2.1, lo, mono.1, ord.1, mono.2.2, b5a]
            · linarith only [hk, mass, split, ord.2.2, b3b, b5b, lo, light, mono.2.2, small1, b4a]
            · rcases p01t with b6a|b6b
              · rcases p3t with b7a|b7b
                · rcases htest7 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, ord.2.2, tot, b3b, b5c, lo, b2a, light, b7a, b8a]
                  · linarith only [hk, mass, split, tot, b3b, b5c, mono.2.1, b0b, lo, light, mono.1, mono.2.2, b7a, b8b]
                  · linarith only [hk, mass, split, ord.2.2, mono.2.1, lo, mono.1, ord.1, mono.2.2, near.2, b4a, b8c]
                  · linarith only [hk, mass, split, ord.2.2, tot, lo, light, ord.1, mono.2.2, b4a, b8d]
                  · linarith only [hk, mass, split, ord.2.2, mono.2.1, lo, mono.1, ord.1, mono.2.2, near.2, b6a, b8e]
                  · rcases htest3 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, ord.2.2, tot, mono.2.1, b9a, lo, mono.1, ord.1, mono.2.2, b7a]
                    · linarith only [hk, mass, split, ord.2.2, tot, b9b, b5c, mono.2.1, b2a, light, ord.1, b7a, b8f]
                    · linarith only [hk, mass, split, ord.2.2, tot, b3b, mono.2.1, lo, b2a, light, small1, b9c, b6a, b8f]
                    · linarith only [hk, mass, split, ord.2.2, tot, b3b, mono.2.1, lo, light, small1, b7a, b6a, b9d, b8f]
                    · linarith only [hk, mass, split, ord.2.2, tot, b3b, mono.2.1, lo, b2a, light, mono.1, small1, b4a, b9e]
                    · linarith only [hk, mass, split, ord.2.2, tot, b3b, mono.2.1, lo, mono.1, ord.1, b4a, b9f]
                · linarith only [hk, mass, split, tot, lo, b2a, light, ord.1, b7b, b6a]
              · rcases p3t with b7a|b7b
                · linarith only [hk, mass, split, ord.2.2, tot, b2a, light, ord.1, b7a, b6b]
                · rcases lx1 with b8a|b8b|b8c
                  · linarith only [hk, mass, split, ord.2.2, tot, b3b, mono.2.1, lo, mono.1, ord.1, mono.2.2, b8a]
                  · linarith only [hk, mass, split, tot, b3b, light, mono.1, b7b, mono.2.2, small1, b8b, b6b]
                  · rcases lx0 with b9a|b9b|b9c
                    · linarith only [hk, mass, split, ord.2.2, tot, b3b, mono.2.1, b0b, mono.1, ord.1, mono.2.2, b9a]
                    · rcases htest2 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, b3b, light, mono.2.2, small1, b10a, b9b, b6b]
                      · linarith only [hk, mass, split, ord.2.2, tot, init, b3b, mono.2.1, b2a, ord.1, bottom, b10b]
                      · linarith only [hk, mass, split, ord.2.2, tot, b3b, mono.2.1, b2a, mono.1, ord.1, mono.2.2, b10c, b6b]
                      · linarith only [hk, mass, split, ord.2.2, tot, b3b, mono.2.1, mono.2.2, b10d.1]
                      · linarith only [hk, mass, split, tot, b3b, mono.2.1, b8c, light, mono.2.2, small1, b9b, b6b, b10e.2]
                      · linarith only [hk, mass, split, bottom, small1, b10f.2]
                    · rcases htest6 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, ord.2.2, b9c, mono.2.1, b0b, lo, light, mono.1, ord.1, mono.2.2, b10a]
                      · linarith only [hk, mass, split, ord.2.2, tot, lo, light, ord.1, bottom, mono.2.2, b10b]
                      · linarith only [hk, mass, split, b9c, tot, b3b, b0b, b2a, light, mono.1, ord.1, bottom, b10c]
                      · linarith only [hk, mass, split, ord.2.2, b9c, tot, b3b, b0b, light, mono.1, bottom, mono.2.2, b10d]
                      · linarith only [hk, mass, split, tot, b3b, mono.2.1, b8c, b10e]
                      · linarith only [hk, mass, split, ord.2.2, tot, b3b, mono.2.1, b0b, b8c, light, mono.1, mono.2.2, b10f]
          · linarith only [hk, mass, split, tot, top, lo, b2a, light, ord.1, b4b]
      · rcases p3t with b3a|b3b
        · linarith only [hk, mass, split, b2b, top, light, b3a]
        · rcases p2t with b4a|b4b
          · rcases p3x01 with b5a|b5b
            · rcases lx1 with b6a|b6b|b6c
              · linarith only [hk, mass, split, tot, b2b, mono.2.1, mono.1, ord.2.1, ord.1, mono.2.2, b5a, b6a]
              · rcases p01t with b7a|b7b
                · rcases p03w with b8a|b8b
                  · linarith only [hk, mass, split, b2b, lo, light, ord.1, b8a, b7a]
                  · rcases htest5 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, tot, lo, light, mono.1, ord.1, mono.2.2, b8b, near.2, b5a, b9a]
                    · linarith only [hk, mass, split, mono.2.1, lo, mono.1, ord.1, mono.2.2, b8b, near.2, b5a, b9b]
                    · linarith only [hk, mass, split, tot, mono.2.1, light, mono.1, ord.2.1, ord.1, b3b, mono.2.2, near.2, b5a, b9c]
                    · linarith only [hk, mass, split, tot, mono.2.1, mono.1, ord.2.1, ord.1, b3b, mono.2.2, near.2, b5a, b9d]
                    · linarith only [hk, mass, split, tot, init, b2b, mono.2.1, light, ord.2.1, ord.1, b3b, mono.2.2, b9e]
                    · linarith only [hk, mass, split, tot, init, lo, light, ord.1, b3b, mono.2.2, b8b, b9f]
                · linarith only [hk, mass, split, tot, b2b, light, mono.1, ord.2.1, ord.1, b5a, b6b, b7b]
              · linarith only [hk, mass, split, tot, b2b, mono.2.1, b6c, light, mono.1, ord.2.1, ord.1, mono.2.2, b5a, b4a]
            · rcases lx01 with b6a|b6b|b6c
              · linarith only [hk, mass, split, b5b, tot, b0b, ord.2.1, ord.1, small1, b6a]
              · linarith only [hk, mass, split, tot, b6b, b0b, lo, light, ord.2.1, ord.1, b3b, small1]
              · rcases p03w with b7a|b7b
                · rcases htest0 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, b8a, b0b, lo, ord.2.1, ord.1, small1]
                  · linarith only [hk, mass, split, b5b, bottom, small1, b8b]
                  · linarith only [hk, mass, split, b5b, lo, mono.2.2, small1, b7a, b8c]
                  · linarith only [hk, mass, split, b5b, tot, b8d.1]
                  · linarith only [hk, mass, split, lo, mono.2.2, small1, b7a, b8e.2]
                  · linarith only [hk, mass, split, bottom, small1, b8f.2]
                · rcases htest1 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, b5b, lo, small1, b8a]
                  · linarith only [hk, mass, split, tot, init, mono.2.1, b0b, lo, ord.2.1, ord.1, mono.2.2, b7b, b8b]
                  · linarith only [hk, mass, split, b5b, b6c, b0b, mono.1, ord.2.1, ord.1, b1a, small1, b8c]
                  · linarith only [hk, mass, split, tot, b0b, ord.2.1, ord.1, b8d.1]
                  · rcases htest4 with b9a|b9b|b9c|b9d|b9e|b9f
                    · rcases htest3 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, b5b, tot, b6c, mono.2.1, b10a, lo, light, mono.1, b7b, b9a]
                      · linarith only [hk, mass, split, b10b, mono.2.1, lo, light, mono.1, mono.2.2, b7b, near.2, b9a]
                      · rcases htest5 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, tot, b6c, lo, mono.1, ord.1, b7b, near.2, small1, b11a, b8e.2]
                        · linarith only [hk, mass, split, b0b, mono.1, ord.2.1, ord.1, small1, b10c, b11b]
                        · linarith only [hk, mass, split, b5b, tot, b6c, mono.2.1, b0b, light, mono.1, ord.2.1, ord.1, mono.2.2, b11c]
                        · linarith only [hk, mass, split, b5b, b6c, light, ord.2.1, ord.1, b1a, small1, b10c, b11d]
                        · linarith only [hk, mass, split, b5b, tot, b2b, b6c, mono.2.1, light, ord.2.1, ord.1, b10c, b11e, b8e.2]
                        · linarith only [hk, mass, split, b5b, tot, b6c, light, ord.2.1, ord.1, b7b, b10c, b11f, b8e.2]
                      · rcases htest5 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, tot, b6c, lo, light, ord.2.1, ord.1, b7b, b10d, b9a, b11a]
                        · linarith only [hk, mass, split, b6c, mono.2.1, light, ord.2.1, ord.1, b7b, b10d, b9a, b11b]
                        · linarith only [hk, mass, split, b5b, tot, b6c, mono.2.1, near.1, lo, light, mono.1, ord.2.1, b9a, b11c]
                        · linarith only [hk, mass, split, tot, mono.2.1, light, ord.2.1, ord.1, b1a, small1, b10d, b11d, b8e.1]
                        · linarith only [hk, mass, split, b5b, tot, b6c, mono.2.1, light, ord.2.1, b7b, b10d, b9a, b11e]
                        · linarith only [hk, mass, split, b5b, tot, b6c, mono.2.1, light, ord.2.1, b7b, b10d, b9a, b11f]
                      · linarith only [hk, mass, split, b5b, tot, b6c, light, mono.1, ord.2.1, b1a, small1, b10e, b8e.2]
                      · linarith only [hk, mass, split, b5b, tot, lo, mono.1, ord.1, b1a, small1, b10f]
                    · linarith only [hk, mass, split, b5b, tot, b6c, mono.2.1, lo, light, ord.1, b7b, b9b]
                    · linarith only [hk, mass, split, tot, b0b, ord.2.1, ord.1, b9c, b8e.1]
                    · linarith only [hk, mass, split, b5b, tot, b6c, mono.2.1, lo, light, ord.1, b7b, b9d, b8e.1, b8e.2]
                    · linarith only [hk, mass, split, tot, b6c, mono.2.1, b0b, lo, mono.1, ord.2.1, ord.1, mono.2.2, b9e]
                    · rcases htest3 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, b5b, tot, mono.2.1, b0b, b10a, lo, light, mono.1, b1a, b8e.1]
                      · linarith only [hk, mass, split, tot, b10b, b6c, mono.2.1, lo, light, mono.1, ord.2.1, b1a, mono.2.2, b9f]
                      · rcases htest5 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, b5b, tot, b6c, light, mono.1, ord.2.1, ord.1, small1, b10c, b11a, b8e.2]
                        · linarith only [hk, mass, split, b0b, mono.1, ord.2.1, ord.1, small1, b10c, b11b]
                        · linarith only [hk, mass, split, b5b, tot, b6c, mono.2.1, light, ord.2.1, ord.1, b1a, b11c]
                        · linarith only [hk, mass, split, b5b, b6c, light, ord.2.1, ord.1, b1a, small1, b10c, b11d]
                        · linarith only [hk, mass, split, b5b, tot, b6c, top, light, ord.2.1, ord.1, b9f, b11e]
                        · linarith only [hk, mass, split, tot, b2b, b6c, lo, light, ord.2.1, b10c, b11f, b8e.2]
                      · linarith only [hk, mass, split, b5b, tot, b6c, light, ord.2.1, ord.1, b7b, b10d, b9f]
                      · linarith only [hk, mass, split, b5b, tot, b6c, near.1, light, mono.1, ord.2.1, ord.1, b1a, small1, b10e]
                      · linarith only [hk, mass, split, b5b, tot, lo, mono.1, ord.1, b1a, small1, b10f]
                  · linarith only [hk, mass, split, tot, b6c, mono.2.1, b0b, light, ord.2.1, ord.1, mono.2.2, b7b, b8f.1, b8f.2]
          · linarith only [hk, mass, split, b4b, tot, b2b, lo, light, ord.1, bottom]
    · linarith only [hk, mass, split, tot, b1b, top, lo, light, ord.2.1, ord.1]

/-- Order a deficient core and split the light core at its smallest
item. All subsequent tests concern packets of these two rows. -/
lemma deficit_row {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (p : Fin 4 → ℕ) (Y : Finset ι) (y : ι → ℕ)
    (mon : Monotone p) (lo : k < p 0) (tot : ∑ i, p i = 7*k)
    (hy : ∀ i ∈ Y, k < y i) (yn : 2 ≤ Y.card) (low : (∑ i ∈ Y, y i) < 6*k)
    (law : ∀ T ⊆ Y, ∀ U : Finset (Fin 4), (∑ i ∈ T, y i) < ∑ j ∈ U, p j →
        7*k + (∑ i ∈ T, y i) ≤ (∑ i ∈ Y, y i) + ∑ j ∈ U, p j)
    (demand : ∀ (v : ℕ → ℕ) (d : ℕ), (∀ a : ι → ℕ, (∑ i, a i) < 6*k → (∑ i, v (a i)) ≤ d) →
        d < (∑ j, v (p j)) →
        ∃ (S : Finset ι) (x : ι → ℕ) (g : ℕ),
          (∀ i ∈ S, k < x i) ∧ (∑ i ∈ S, x i) + g = 7*k ∧ g ≤ p 0 ∧
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j < 6*k) ∧
          (∀ T ⊆ S, ∀ U : Finset (Fin 4), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
            (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j) ∧
          (p 0 + g ≤ 2*k → ∀ T ⊆ S, ∀ U ⊆ Y, (∑ i ∈ U, y i) < (∑ j ∈ T, x j) →
            (∑ j ∈ S, x j) + (∑ i ∈ U, y i) ≤ (∑ t ∈ Y, y t) + ∑ j ∈ T, x j) ∧
          (6*k ≤ ∑ j ∈ S, x j → ∀ (f : Fin 4 → Fin 3) (l m : ι → Fin 3),
            let R (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
              (∑ j ∈ S, if l j = z then x j else 0) + ∑ j ∈ Y, if m j = z then y j else 0
            (7*k)^2 + (∑ j ∈ S, x j)^2 + (∑ j ∈ Y, y j)^2 <
              (∑ z, (R z)^2) + 2*(p 0-k)*(6*k-∑ j ∈ Y, y j)) ∧
          (∑ i ∈ S, v (x i)) < d)
    (v : ℕ → ℕ) (d : ℕ)
    (bin : ∀ a : ι → ℕ, (∑ i, a i) < 6*k → (∑ i, v (a i)) ≤ d)
    (peak : d < ∑ i, v (p i)) :
    ∃ (n : ℕ) (X : Fin n → ℕ) (R W t w : ℕ),
      k < t ∧ t ≤ w ∧ W < 6*k ∧ W = t+w ∧
      (∀ i, k < X i) ∧ Monotone X ∧ (∀ i j, i ≠ j → X i + X j < 6*k) ∧
      R = (∑ i, X i) ∧ (7*k ≤ R+p 0 ∧ R ≤ 7*k) ∧
      (∀ U : Finset (Fin 4),
        ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
        ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j))) ∧
      (∀ (T : Finset (Fin n)) (U : Finset (Fin 4)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
        (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R) ∧
      (∀ T : Finset (Fin n), R < 5*k+p 0 ∨
        (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i)) ∧
      (6*k ≤ R → (∀ (f : Fin 4 → Fin 3) (l : Fin n → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      let a := Z 0
      let b := Z 1
      let c' := Z 2
      4*min a (min b c') + 3*k < 4*max a (max b c') ∧
      10*min a (min b c') + 6*R < 10*max a (max b c') + 3*W + 15*k ∧
      (min a (min b c') < 6*k ∨ max R (W+k) < max a (max b c')) ∧
      (16*min a (min b c') < min (16*R) (16*W+7*k) ∨
        max (16*R) (105*k) < 16*max a (max b c')))) ∧
      (∑ i, v (X i)) < d := by
  obtain ⟨S,x,g,hx,ht,gap,pair,avoid,cross,move,bad⟩ := demand v d bin peak
  have floor : 7*k ≤ p 0 + ∑ j ∈ Y, y j := by
    have := law ∅ (empty_subset _) {0} (by rw [sum_empty,sum_singleton]; omega)
    rw [sum_empty,sum_singleton] at this
    omega
  obtain ⟨i,hi,least⟩ := exists_min_image Y y (card_pos.mp (by omega))
  let t := y i
  let w := ∑ j ∈ Y.erase i, y j
  let W := ∑ j ∈ Y, y j
  let R := ∑ j ∈ S, x j
  have top : t ≤ w := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (Y.erase i).card by rw [card_erase_of_mem hi]; omega)
    exact (least j (mem_erase.mp hj).2).trans
      (single_le_sum (f:=y) (fun _ _ => Nat.zero_le _) hj)
  obtain ⟨n,eqn⟩ : ∃ n : ℕ, S.card = n := ⟨_,rfl⟩
  obtain ⟨a,ma,order⟩ := slots S x eqn
  let X (j) := x (a j)
  have mem (j) : a j ∈ S := ma ▸ mem_map_of_mem a (mem_univ j)
  have pay : (∑ j, v (X j)) < d := by rw [← ma,sum_map] at bad; exact bad
  have sum : R = ∑ j, X j := by unfold R; rw [← ma,sum_map]
  have sums (T : Finset (Fin n)) : (∑ j ∈ T.map a, x j) = ∑ j ∈ T, X j := sum_map _ _ _
  have sub (T : Finset (Fin n)) : T.map a ⊆ S := ma ▸ map_subset_map.mpr (subset_univ _)
  refine ⟨n,X,R,W,t,w,hy i hi,top,low,(add_sum_erase _ _ hi).symm,fun j => hx _ (mem j),
    order,fun j l ne => pair _ (mem j) _ (mem l) (a.injective.ne ne),sum,by unfold R; omega,
    ?_,?_,?_,fun high => move_tests S Y x y p mon tot i hi low floor high move a ma,pay⟩
  · intro U
    constructor
    · rcases le_or_gt (∑ j ∈ U, p j) t with le|gt
      · exact Or.inl le
      right
      simpa only [sum_singleton] using law {i} (singleton_subset_iff.mpr hi) U
        (by rw [sum_singleton]; exact gt)
    · rcases le_or_gt (∑ j ∈ U, p j) w with le|gt
      · exact Or.inl le
      exact Or.inr (law _ (erase_subset i Y) U gt)
  · intro T U
    have h := avoid (T.map a) (sub T) U
    rw [sums T] at h
    unfold R
    omega
  · intro T
    have h := cross
    by_cases small : R < 5*k + p 0
    · exact Or.inl small
    have f := h (by unfold R at small; omega) (T.map a) (sub T) {i}
      (singleton_subset_iff.mpr hi)
    rw [sum_singleton,sums T] at f
    unfold R W t
    omega

/-- Two jobs smaller than 2k on a low row leave mass greater than
3k. Either they lie below the largest mark or below the sum of
the smallest and third smallest marks. -/
lemma two_small {k R : ℕ} (p : Fin 4 → ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (skew : p 1+k < p 2 ∨ 22*k ≤ 7*p 3)
    (low : R < 6*k) (a b : ℕ) (f : a < 2*k) (g : b < 2*k)
    (avoid : ∀ z ∈ ({a,b,a+b} : Finset ℕ), ∀ U : Finset (Fin 4),
      (∑ j ∈ U, p j) ≤ z ∨ z + 7*k ≤ (∑ j ∈ U, p j) + R) : 3*k+a+b < R := by
  obtain ⟨_,_,_⟩ := sorted_four p ord
  rw [Fin.sum_univ_four] at sum
  have cmp (z) (hz : z ∈ ({a,b,a+b} : Finset ℕ)) (lt : z < 2*k) :
      z+k < p 0+p 1 ∧ (2*k < p 2 → z+k < p 2) := by
    have u := avoid z hz {0,1}
    have v := avoid z hz {2}
    rw [sum_pair (by decide : (0 : Fin 4) ≠ 1)] at u
    rw [sum_singleton] at v
    omega
  have af := cmp a (by simp) f
  have bg := cmp b (by simp) g
  rcases skew with h|h
  · have u := avoid (a+b) (by simp) {0,2}
    rw [sum_pair (by decide : (0 : Fin 4) ≠ 2)] at u
    omega
  · have u := avoid (a+b) (by simp) {3}
    rw [sum_singleton] at u
    omega

lemma small_pair_rest {n : ℕ} {k R : ℕ} (p : Fin 4 → ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (skew : p 1+k < p 2 ∨ 22*k ≤ 7*p 3)
    (X : Fin n → ℕ) (low : R < 6*k)
    (avoid : ∀ (T : Finset (Fin n)) (U : Finset (Fin 4)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (i j : Fin n) (ne : i ≠ j) (fi : X i < 2*k) (fj : X j < 2*k) :
    3*k + X i + X j < R := by
  apply two_small p ord lo sum skew low _ _ fi fj
  intro z hz U
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with h|h|h
  · simpa only [h,sum_singleton] using avoid {i} U
  · simpa only [h,sum_singleton] using avoid {j} U
  · simpa only [h,sum_pair ne] using avoid {i,j} U

lemma integer_pair {k R : ℕ} (p : Fin 4 → ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (skew : p 1+k < p 2 ∨ 22*k ≤ 7*p 3)
    (hk : 0 < k) (X : Fin 2 → ℕ) (ini : ∀ i, k < X i) (mon : Monotone X)
    (mass : R = ∑ i, X i)
    (avoid : ∀ (T : Finset (Fin 2)) (U : Finset (Fin 4)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (bad : (∑ i, X i / k) < 5) : False := by
  obtain ⟨_,_,_⟩ := sorted_four p ord
  rw [Fin.sum_univ_four] at sum
  rw [Fin.sum_univ_two] at mass bad
  have one : 1 ≤ X 0 / k := (Nat.le_div_iff_mul_le hk).mpr (by have := ini 0; omega)
  have ex (U : Finset (Fin 4)) : (∑ j ∈ U, p j) ≤ X 0 ∨
      X 0 + 7*k ≤ (∑ j ∈ U, p j)+R := by simpa using avoid {0} U
  by_cases sm : X 0 < 2*k
  · have endpt : X 1 < 4*k := (Nat.div_lt_iff_lt_mul hk).mp (by omega)
    have h := ex {0,1}
    rw [sum_pair (by decide : (0 : Fin 4) ≠ 1)] at h
    omega
  · have a := (Nat.le_div_iff_mul_le hk).mpr (not_lt.mp sm)
    have endpt : X 1 < 3*k := (Nat.div_lt_iff_lt_mul hk).mp (by omega)
    have := mon (show (0 : Fin 2) ≤ 1 by decide)
    rcases skew with h|h
    · have e := ex {0,2}
      rw [sum_pair (by decide : (0 : Fin 4) ≠ 2)] at e
      omega
    · have e := ex {3}
      rw [sum_singleton] at e
      omega

lemma unit_case_3 (p : Fin 4 → ℕ) {k : ℕ} (X : Fin 3 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : k < t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (law : ∀ U : Finset (Fin 4),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 3)) (U : Finset (Fin 4)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (cross : ∀ T : Finset (Fin 3), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 4 → Fin 3) (l : Fin 3 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      let a := Z 0
      let b := Z 1
      let c' := Z 2
      4*min a (min b c') + 3*k < 4*max a (max b c') ∧
      10*min a (min b c') + 6*R < 10*max a (max b c') + 3*W + 15*k ∧
      (min a (min b c') < 6*k ∨ max R (W+k) < max a (max b c')) ∧
      (16*min a (min b c') < min (16*R) (16*W+7*k) ∨
        max (16*R) (105*k) < 16*max a (max b c'))))
    (hk : 0 < k) (skew : p 1+k < p 2 ∨ 22*k ≤ 7*p 3) (high : 6*k ≤ R)
    (small1 : X 1 < 2*k) (small2 : X 2 < 3*k) : False := by
  rw [Fin.sum_univ_four] at sum
  rw [Fin.sum_univ_three] at mass
  refine unit_arithmetic_3 p X k t w R W hk (sorted_four p ord) lo sum bottom top light parts
    (init 0) ⟨mono (by decide : (0 : Fin 3) ≤ 1),mono (by decide : (1 : Fin 3) ≤ 2)⟩
    (pair 1 2 (by decide)) mass ⟨high,near.2⟩ skew small1 small2
    ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
  · simpa only [sum_singleton, sum_pair (by decide : (0 : Fin 4) ≠ 1)] using avoid {1} {0,1}
  · simpa only [sum_singleton] using avoid {2} {3}
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 2)] using (law {0,2}).1
  · simpa only [sum_singleton] using (law {3}).1
  · simpa only [sum_singleton] using (law {0}).1
  · simpa only [sum_singleton] using cross {0}
  · have h := (tests high ![0,0,1,1] ![0,1,2] 0 2).2.2.1
    simpa [Fin.sum_univ_four,Fin.sum_univ_three,add_assoc] using h
  · have h := (tests high ![0,0,0,1] ![2,1,0] 1 2).2.2.1
    simpa [Fin.sum_univ_four,Fin.sum_univ_three,add_assoc] using h
  · have h := (tests high ![0,0,0,1] ![0,2,1] 1 2).2.2.1
    simpa [Fin.sum_univ_four,Fin.sum_univ_three,add_assoc] using h

set_option maxHeartbeats 600000 in
lemma unit_case_4 (p : Fin 4 → ℕ) {k : ℕ} (X : Fin 4 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : k < t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (law : ∀ U : Finset (Fin 4),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 4)) (U : Finset (Fin 4)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (cross : ∀ T : Finset (Fin 4), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 4 → Fin 3) (l : Fin 4 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      let a := Z 0
      let b := Z 1
      let c' := Z 2
      4*min a (min b c') + 3*k < 4*max a (max b c') ∧
      10*min a (min b c') + 6*R < 10*max a (max b c') + 3*W + 15*k ∧
      (min a (min b c') < 6*k ∨ max R (W+k) < max a (max b c')) ∧
      (16*min a (min b c') < min (16*R) (16*W+7*k) ∨
        max (16*R) (105*k) < 16*max a (max b c'))))
    (hk : 0 < k) (skew : p 1+k < p 2 ∨ 22*k ≤ 7*p 3) (high : 6*k ≤ R)
    (small1 : X 3 < 2*k) : False := by
  rw [Fin.sum_univ_four] at sum
  rw [Fin.sum_univ_four] at mass
  refine unit_arithmetic_4 p X k t w R W hk (sorted_four p ord) lo sum bottom top light parts
    (init 0) ⟨mono (by decide : (0 : Fin 4) ≤ 1),mono (by decide : (1 : Fin 4) ≤ 2),mono (by decide : (2 : Fin 4) ≤ 3)⟩
    (pair 2 3 (by decide)) mass ⟨high,near.2⟩ skew small1
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 1), sum_singleton] using avoid {0,1} {3}
  · simpa only [sum_singleton, sum_pair (by decide : (0 : Fin 4) ≠ 1)] using avoid {2} {0,1}
  · simpa only [sum_singleton] using avoid {3} {2}
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 3)] using (law {0,3}).2
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 1)] using (law {0,1}).1
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 1)] using cross {0,1}
  · simpa only [sum_singleton] using (law {3}).2
  · simpa only [sum_singleton] using (law {3}).1
  · simpa only [sum_singleton] using (law {2}).1
  · simpa only [sum_singleton] using cross {1}
  · simpa only [sum_singleton] using cross {0}
  · have h := (tests high ![0,0,0,1] ![0,0,1,2] 1 2).2.2.1
    simpa [Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,2,0] ![1,2,0,1] 1 2).2.2.1
    simpa [Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,0,0,1] ![1,0,1,2] 1 2).2.2.1
    simpa [Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,0,1,1] ![1,2,2,0] 0 2).1
    simpa [Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,2,0] ![1,2,0,1] 1 2).1
    simpa [Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,0,1,2] ![2,0,1,2] 0 1).1
    simpa [Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,0,1,0] ![1,1,2,0] 1 2).1
    simpa [Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,0,2] ![0,0,2,1] 2 1).1
    simpa [Fin.sum_univ_four,add_assoc] using h

/-- Dispatch the deficient rows for the integer score. -/
lemma unit_dispatch {n : ℕ} (p : Fin 4 → ℕ) {k : ℕ} (X : Fin n → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : k < t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (law : ∀ U : Finset (Fin 4),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin n)) (U : Finset (Fin 4)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (cross : ∀ T : Finset (Fin n), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 4 → Fin 3) (l : Fin n → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      let a := Z 0
      let b := Z 1
      let c' := Z 2
      4*min a (min b c') + 3*k < 4*max a (max b c') ∧
      10*min a (min b c') + 6*R < 10*max a (max b c') + 3*W + 15*k ∧
      (min a (min b c') < 6*k ∨ max R (W+k) < max a (max b c')) ∧
      (16*min a (min b c') < min (16*R) (16*W+7*k) ∨
        max (16*R) (105*k) < 16*max a (max b c'))))
    (hk : 0 < k) (skew : p 1+k < p 2 ∨ 22*k ≤ 7*p 3)
    (bad : (∑ i, X i/k) < 5) : False := by
  have one (i) : 1 ≤ X i/k := (Nat.le_div_iff_mul_le hk).mpr (by have := init i; omega)
  have size : n ≤ 4 := by
    have le := sum_le_sum (s:=univ) (fun i _ => one i)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at le
    omega
  have lower : 2 ≤ n := by
    by_contra! h
    obtain ⟨_,_,_⟩ := sorted_four p ord
    rw [Fin.sum_univ_four] at sum
    interval_cases n
    · simp at mass
      omega
    · rw [Fin.sum_univ_one] at mass bad
      have := (Nat.div_lt_iff_lt_mul hk).mp bad
      omega
  interval_cases n
  · exact integer_pair p ord lo sum skew hk X init mono mass avoid bad
  · have all := bad
    rw [Fin.sum_univ_three] at all
    have := one 0
    have := one 1
    have := one 2
    have le : X 1/k ≤ X 2/k := Nat.div_le_div_right (mono (by decide : (1 : Fin 3) ≤ 2))
    have small1 : X 1 < 2*k := (Nat.div_lt_iff_lt_mul hk).mp (by omega)
    have small2 : X 2 < 3*k := (Nat.div_lt_iff_lt_mul hk).mp (by omega)
    have high : 6*k ≤ R := by
      by_contra! low
      have := small_pair_rest p ord lo sum skew X low avoid 0 1 (by decide)
        ((mono (by decide : (0 : Fin 3) ≤ 1)).trans_lt small1) small1
      rw [Fin.sum_univ_three] at mass
      omega
    exact unit_case_3 p X R W t w ord lo sum bottom top light parts
      init mono pair mass near law avoid cross tests hk skew high small1 small2
  · have all := bad
    rw [Fin.sum_univ_four] at all
    have := one 0
    have := one 1
    have := one 2
    have small1 : X 3 < 2*k := (Nat.div_lt_iff_lt_mul hk).mp (by omega)
    have f (i) : X i < 2*k := (mono (show i ≤ 3 by omega)).trans_lt small1
    have high : 6*k ≤ R := by
      by_contra! low
      have := small_pair_rest p ord lo sum skew X low avoid 0 1 (by decide) (f 0) (f 1)
      have := small_pair_rest p ord lo sum skew X low avoid 2 3 (by decide) (f 2) (f 3)
      rw [Fin.sum_univ_four] at mass
      omega
    exact unit_case_4 p X R W t w ord lo sum bottom top light parts
      init mono pair mass near law avoid cross tests hk skew high small1

lemma unit_result {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 0 < k)
    (p : Fin 4 → ℕ) (Y : Finset ι) (y : ι → ℕ)
    (mon : Monotone p) (lo : k < p 0) (tot : ∑ i, p i = 7*k)
    (hy : ∀ i ∈ Y, k < y i) (yn : 2 ≤ Y.card) (low : (∑ i ∈ Y, y i) < 6*k)
    (law : ∀ T ⊆ Y, ∀ U : Finset (Fin 4), (∑ i ∈ T, y i) < ∑ j ∈ U, p j →
        7*k + (∑ i ∈ T, y i) ≤ (∑ i ∈ Y, y i) + ∑ j ∈ U, p j)
    (demand : ∀ (v : ℕ → ℕ) (d : ℕ), (∀ a : ι → ℕ, (∑ i, a i) < 6*k → (∑ i, v (a i)) ≤ d) →
        d < (∑ j, v (p j)) →
        ∃ (S : Finset ι) (x : ι → ℕ) (g : ℕ),
          (∀ i ∈ S, k < x i) ∧ (∑ i ∈ S, x i) + g = 7*k ∧ g ≤ p 0 ∧
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j < 6*k) ∧
          (∀ T ⊆ S, ∀ U : Finset (Fin 4), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
            (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j) ∧
          (p 0 + g ≤ 2*k → ∀ T ⊆ S, ∀ U ⊆ Y, (∑ i ∈ U, y i) < (∑ j ∈ T, x j) →
            (∑ j ∈ S, x j) + (∑ i ∈ U, y i) ≤ (∑ t ∈ Y, y t) + ∑ j ∈ T, x j) ∧
          (6*k ≤ ∑ j ∈ S, x j → ∀ (f : Fin 4 → Fin 3) (l m : ι → Fin 3),
            let R (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
              (∑ j ∈ S, if l j = z then x j else 0) + ∑ j ∈ Y, if m j = z then y j else 0
            (7*k)^2 + (∑ j ∈ S, x j)^2 + (∑ j ∈ Y, y j)^2 <
              (∑ z, (R z)^2) + 2*(p 0-k)*(6*k-∑ j ∈ Y, y j)) ∧
          (∑ i ∈ S, v (x i)) < d) :
    p 2 ≤ p 1+k ∧ 7*p 3 < 22*k := by
  by_contra! no
  have skew : p 1+k < p 2 ∨ 22*k ≤ 7*p 3 := by omega
  let v (x : ℕ) := x/k
  have col (a : ι → ℕ) (h : (∑ i, a i) < 6*k) : (∑ i, v (a i)) ≤ 5 := by
    have le := sum_le_sum (s:=univ) (fun i _ => Nat.div_mul_le_self (a i) k)
    rw [← sum_mul] at le
    have := lt_of_mul_lt_mul_right (le.trans_lt h) (Nat.zero_le _)
    unfold v
    omega
  have paid : 5 < ∑ i, v (p i) := by
    obtain ⟨_,_,_⟩ := sorted_four p mon
    have one (i) : 1 ≤ p i/k :=
      (Nat.le_div_iff_mul_le hk).mpr (by have := mon (show 0 ≤ i by omega); omega)
    have := one 0
    have := one 1
    have := one 2
    unfold v
    rw [Fin.sum_univ_four]
    rcases skew with h|h
    · have := (Nat.le_div_iff_mul_le hk).mpr (show 2*k ≤ p 2 by omega)
      have := (Nat.le_div_iff_mul_le hk).mpr (show 2*k ≤ p 3 by omega)
      omega
    · have := (Nat.le_div_iff_mul_le hk).mpr (show 3*k ≤ p 3 by omega)
      omega
  obtain ⟨n,X,R,W,t,w,bt,tp,l,pt,ini,m,pa,amt,rng,ytest,against,comp,tests,bad⟩ :=
    deficit_row p Y y mon lo tot hy yn low law demand v 5 col paid
  exact unit_dispatch p X R W t w mon lo tot bt tp l pt ini m pa amt rng ytest against comp
    tests hk skew bad

/- For c+k < d < 22k/7 use two different tables according
to whether b < 5k/4 (table A) or b ≥ 5k/4 (table B).
The indices are the sizes in thirds and fourteenths of k
respectively, rounded down. The kernel checks superadditivity
below the strict column limit. -/
def tierA (k : ℕ) (v : ℕ → ℕ) : Prop :=
  ∀ x, k < x →
    2 ≤ v x ∧ (4*k ≤ 3*x → 3 ≤ v x) ∧ (6*k ≤ 3*x → 4 ≤ v x) ∧
    (7*k ≤ 3*x → 5 ≤ v x) ∧ (8*k ≤ 3*x → 6 ≤ v x) ∧ (10*k ≤ 3*x → 7 ≤ v x) ∧
    (11*k ≤ 3*x → 8 ≤ v x) ∧ (12*k ≤ 3*x → 9 ≤ v x) ∧ (15*k ≤ 3*x → 12 ≤ v x)

set_option maxHeartbeats 4000000 in
lemma prices_A {ι : Type} [Fintype ι] (k : ℕ) (hk : 0 < k) :
    ∃ v : ℕ → ℕ, (∀ a : ι → ℕ, (∑ i, a i) < 6*k → (∑ i, v (a i)) ≤ 12) ∧ tierA k v := by
  let f (n : ℕ) :=
    if n < 3 then 0 else if n < 4 then 2 else if n < 6 then 3 else
    if n < 7 then 4 else if n < 8 then 5 else if n < 10 then 6 else
    if n < 11 then 7 else if n < 12 then 8 else if n < 14 then 9 else
    if n < 15 then 10 else 12
  have levels (n : ℕ) :
      f n ≤ 12 ∧ (3 ≤ n → 2 ≤ f n) ∧ (4 ≤ n → 3 ≤ f n) ∧
      (6 ≤ n → 4 ≤ f n) ∧ (7 ≤ n → 5 ≤ f n) ∧ (8 ≤ n → 6 ≤ f n) ∧
      (10 ≤ n → 7 ≤ f n) ∧ (11 ≤ n → 8 ≤ f n) ∧ (12 ≤ n → 9 ≤ f n) ∧
      (15 ≤ n → 12 ≤ f n) := by
    have check : ∀ m : Fin 16,
        f m.val ≤ 12 ∧ (3 ≤ m.val → 2 ≤ f m.val) ∧ (4 ≤ m.val → 3 ≤ f m.val) ∧
        (6 ≤ m.val → 4 ≤ f m.val) ∧ (7 ≤ m.val → 5 ≤ f m.val) ∧ (8 ≤ m.val → 6 ≤ f m.val) ∧
        (10 ≤ m.val → 7 ≤ f m.val) ∧ (11 ≤ m.val → 8 ≤ f m.val) ∧ (12 ≤ m.val → 9 ≤ f m.val) ∧
        (15 ≤ m.val → 12 ≤ f m.val) := by
      unfold f
      decide +kernel
    by_cases small : n < 16
    · exact check ⟨n,small⟩
    · have eq : f n = 12 := by
        unfold f
        repeat' rw [if_neg (by omega)]
      rw [eq]
      omega
  have table : ∀ a b : Fin 18, a.val+b.val ≤ 17 →
      f a + f b ≤ f (a.val+b.val) := by
    unfold f
    decide +kernel
  have step (a b : ℕ) (h : a+b ≤ 17) : f a + f b ≤ f (a+b) :=
    table ⟨a,by omega⟩ ⟨b,by omega⟩ h
  let v (x : ℕ) := if x ≤ k then 0 else f (3*x/k)
  refine ⟨v,?_,?_⟩
  · intro a h
    have le := sum_le_sum (s:=univ) (fun i _ => Nat.div_mul_le_self (3*a i) k)
    rw [← sum_mul,← mul_sum] at le
    have c : (∑ i, 3*a i/k) < 18 := lt_of_mul_lt_mul_right
      (le.trans_lt (by omega : 3*(∑ i, a i) < 18*k)) (Nat.zero_le _)
    have z := grid_bound 17 univ (fun i => 3*a i/k) (fun i => v (a i)) f step
      (fun i _ => by unfold v; split <;> omega) (by omega)
    exact z.trans (levels _).1
  · intro x hx
    have a (n : ℕ) : n ≤ 3*x/k ↔ n*k ≤ 3*x := Nat.le_div_iff_mul_le hk
    unfold v
    rw [if_neg (not_le.mpr hx)]
    have b := (levels (3*x/k)).2
    exact ⟨b.1 ((a _).mpr (by omega)),
      fun h => b.2.1 ((a _).mpr h),
      fun h => b.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.2.2.2 ((a _).mpr h)⟩

def tierB (k : ℕ) (v : ℕ → ℕ) : Prop :=
  ∀ x, k < x →
    3 ≤ v x ∧ (16*k ≤ 14*x → 4 ≤ v x) ∧ (17*k ≤ 14*x → 5 ≤ v x) ∧
    (18*k ≤ 14*x → 6 ≤ v x) ∧ (31*k ≤ 14*x → 8 ≤ v x) ∧ (32*k ≤ 14*x → 9 ≤ v x) ∧
    (34*k ≤ 14*x → 10 ≤ v x) ∧ (35*k ≤ 14*x → 11 ≤ v x) ∧ (36*k ≤ 14*x → 12 ≤ v x) ∧
    (50*k ≤ 14*x → 15 ≤ v x) ∧ (54*k ≤ 14*x → 18 ≤ v x) ∧ (70*k ≤ 14*x → 24 ≤ v x)

set_option maxHeartbeats 4000000 in
lemma prices_B {ι : Type} [Fintype ι] (k : ℕ) (hk : 0 < k) :
    ∃ v : ℕ → ℕ, (∀ a : ι → ℕ, (∑ i, a i) < 6*k → (∑ i, v (a i)) ≤ 24) ∧ tierB k v := by
  let f (n : ℕ) :=
    if n < 14 then 0 else if n < 16 then 3 else if n < 17 then 4 else
    if n < 18 then 5 else if n < 30 then 6 else if n < 31 then 7 else
    if n < 32 then 8 else if n < 34 then 9 else if n < 35 then 10 else
    if n < 36 then 11 else if n < 48 then 12 else if n < 49 then 13 else
    if n < 50 then 14 else if n < 52 then 15 else if n < 53 then 16 else
    if n < 54 then 17 else if n < 66 then 18 else if n < 67 then 19 else
    if n < 68 then 20 else if n < 70 then 21 else 24
  have levels (n : ℕ) :
      f n ≤ 24 ∧ (14 ≤ n → 3 ≤ f n) ∧ (16 ≤ n → 4 ≤ f n) ∧
      (17 ≤ n → 5 ≤ f n) ∧ (18 ≤ n → 6 ≤ f n) ∧ (31 ≤ n → 8 ≤ f n) ∧
      (32 ≤ n → 9 ≤ f n) ∧ (34 ≤ n → 10 ≤ f n) ∧ (35 ≤ n → 11 ≤ f n) ∧
      (36 ≤ n → 12 ≤ f n) ∧ (50 ≤ n → 15 ≤ f n) ∧ (54 ≤ n → 18 ≤ f n) ∧
      (70 ≤ n → 24 ≤ f n) := by
    have check : ∀ m : Fin 71,
        f m.val ≤ 24 ∧ (14 ≤ m.val → 3 ≤ f m.val) ∧ (16 ≤ m.val → 4 ≤ f m.val) ∧
        (17 ≤ m.val → 5 ≤ f m.val) ∧ (18 ≤ m.val → 6 ≤ f m.val) ∧ (31 ≤ m.val → 8 ≤ f m.val) ∧
        (32 ≤ m.val → 9 ≤ f m.val) ∧ (34 ≤ m.val → 10 ≤ f m.val) ∧ (35 ≤ m.val → 11 ≤ f m.val) ∧
        (36 ≤ m.val → 12 ≤ f m.val) ∧ (50 ≤ m.val → 15 ≤ f m.val) ∧ (54 ≤ m.val → 18 ≤ f m.val) ∧
        (70 ≤ m.val → 24 ≤ f m.val) := by
      unfold f
      decide +kernel
    by_cases small : n < 71
    · exact check ⟨n,small⟩
    · have eq : f n = 24 := by
        unfold f
        repeat' rw [if_neg (by omega)]
      rw [eq]
      omega
  have table : ∀ a b : Fin 84, a.val+b.val ≤ 83 →
      f a + f b ≤ f (a.val+b.val) := by
    unfold f
    decide +kernel
  have step (a b : ℕ) (h : a+b ≤ 83) : f a + f b ≤ f (a+b) :=
    table ⟨a,by omega⟩ ⟨b,by omega⟩ h
  let v (x : ℕ) := if x ≤ k then 0 else f (14*x/k)
  refine ⟨v,?_,?_⟩
  · intro a h
    have le := sum_le_sum (s:=univ) (fun i _ => Nat.div_mul_le_self (14*a i) k)
    rw [← sum_mul,← mul_sum] at le
    have c : (∑ i, 14*a i/k) < 84 := lt_of_mul_lt_mul_right
      (le.trans_lt (by omega : 14*(∑ i, a i) < 84*k)) (Nat.zero_le _)
    have z := grid_bound 83 univ (fun i => 14*a i/k) (fun i => v (a i)) f step
      (fun i _ => by unfold v; split <;> omega) (by omega)
    exact z.trans (levels _).1
  · intro x hx
    have a (n : ℕ) : n ≤ 14*x/k ↔ n*k ≤ 14*x := Nat.le_div_iff_mul_le hk
    unfold v
    rw [if_neg (not_le.mpr hx)]
    have b := (levels (14*x/k)).2
    exact ⟨b.1 ((a _).mpr (by omega)),
      fun h => b.2.1 ((a _).mpr h),
      fun h => b.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.2.2.2.2.2.1 ((a _).mpr h),
      fun h => b.2.2.2.2.2.2.2.2.2.2.2 ((a _).mpr h)⟩

/-- On a low row the exchange gap exceeds k. Consequently
each retained job pays a quarter of the budget and a job as
large as the last mark pays half. Two or three retained jobs
require separate tests. -/
lemma middle_high {n k R : ℕ} (p : Fin 4 → ℕ) (X : Fin n → ℕ)
    (ord : Monotone p) (lo : k < p 0) (total : ∑ i, p i = 7*k)
    (gap : p 2+k < p 3) (rng : 7*p 3 < 22*k)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0)
    (avoid : ∀ (T : Finset (Fin n)) (U : Finset (Fin 4)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (v : ℕ → ℕ) (q : ℕ)
    (pay : ∀ x, k < x → (p 2 ≤ x → q ≤ v x) ∧
        (p 3 ≤ x → p 1+p 2 ≤ x → 2*q ≤ v x) ∧
        (p 0+p 1+p 2 ≤ x → p 2+p 3 ≤ x → 3*q ≤ v x) ∧
        (5*k ≤ x → 4*q ≤ v x))
    (bad : (∑ i, v (X i)) < 4*q) : 6*k ≤ R := by
  by_contra! low
  obtain ⟨_,_,_⟩ := sorted_four p ord
  rw [Fin.sum_univ_four] at total
  have third : p 2 < 2*k ∧ 9*k < 7*p 2 := by omega
  have one (i) (U : Finset (Fin 4)) : (∑ j ∈ U, p j) ≤ X i ∨
      X i + 7*k ≤ (∑ j ∈ U, p j)+R := by simpa using avoid {i} U
  have quarter (i) : q ≤ v (X i) := by
    have h := one i {2}
    rw [sum_singleton] at h
    have := init i
    exact (pay _ (init i)).1 (by omega)
  have half (i) (big : p 3 ≤ X i) : 2*q ≤ v (X i) := by
    have h := one i {1,2}
    rw [sum_pair (by decide : (1 : Fin 4) ≠ 2)] at h
    exact (pay _ (init i)).2.1 big (by omega)
  have extra (i) (sm : X i < p 3) : X i+k < p 0+p 1 ∧
      p 0+p 1+p 2+X i ≤ R ∧ p 2+p 3+X i ≤ R := by
    have a := one i {3}
    have b := one i {0,2}
    have c := one i {0,1}
    rw [sum_singleton] at a
    rw [sum_pair (by decide : (0 : Fin 4) ≠ 2)] at b
    rw [sum_pair (by decide : (0 : Fin 4) ≠ 1)] at c
    have : X i < p 0+p 2 := by omega
    omega
  have size : n < 4 := by
    by_contra! h
    have le := sum_le_sum (s:=univ) (fun i _ => quarter i)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at le
    exact bad.not_ge ((Nat.mul_le_mul_right q h).trans le)
  interval_cases n
  · simp at mass
    omega
  · rw [Fin.sum_univ_one] at mass bad
    exact bad.not_ge ((pay _ (init 0)).2.2.2 (by omega))
  · rw [Fin.sum_univ_two] at mass bad
    by_cases sm : X 0 < p 3
    · have h := extra 0 sm
      have := (pay _ (init 1)).2.2.1 (by omega) (by omega)
      have := quarter 0
      omega
    · have := half 0 (not_lt.mp sm)
      have := half 1 ((not_lt.mp sm).trans (mono (by decide : (0 : Fin 2) ≤ 1)))
      omega
  · rw [Fin.sum_univ_three] at mass bad
    have big : p 3 ≤ X 2 := by
      by_contra! sm
      have := extra 0 ((mono (by decide : (0 : Fin 3) ≤ 2)).trans_lt sm)
      have := extra 1 ((mono (by decide : (1 : Fin 3) ≤ 2)).trans_lt sm)
      have a := avoid {0,1} {0,1,2}
      rw [sum_pair (by decide : (0 : Fin 3) ≠ 1),
          sum_insert (by decide : (0 : Fin 4) ∉ ({1,2} : Finset (Fin 4))),
          sum_pair (by decide : (1 : Fin 4) ≠ 2)] at a
      omega
    have := quarter 0
    have := quarter 1
    have := half 2 big
    omega

/-- Only three to six retained jobs are possible in a deficit.
The pair bound is used only for the lower bound. -/
lemma middle_size {n k R : ℕ} (X : Fin n → ℕ) (hk : 0 < k)
    (init : ∀ i, k < X i) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (high : 6*k ≤ R) (top : R ≤ 7*k)
    (v : ℕ → ℕ) (Q : ℕ) (full : ∀ x, k < x → 5*k ≤ x → Q ≤ v x)
    (bad : (∑ i, v (X i)) < Q) : 3 ≤ n ∧ n ≤ 6 := by
  constructor
  · by_contra! h
    interval_cases n
    · simp at mass
      omega
    · rw [Fin.sum_univ_one] at mass bad
      exact bad.not_ge (full _ (init 0) (by omega))
    · rw [Fin.sum_univ_two] at mass
      have := pair 0 1 (by decide)
      omega
  · by_contra! h
    have le := sum_le_sum (s:=univ) (fun i _ => (show k+1 ≤ X i from init i))
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at le
    have a := (Nat.mul_le_mul_right (k+1) (show 7 ≤ n by omega)).trans le
    omega

lemma middle_charge_A {k : ℕ} (p : Fin 4 → ℕ)
    (ord : Monotone p) (lo : k < p 0) (total : ∑ i, p i = 7*k)
    (gap : p 2+k < p 3) (rng : 7*p 3 < 22*k) (group : 4*p 1 < 5*k)
    (v : ℕ → ℕ) (score : tierA k v) :
    12 < (∑ i, v (p i)) ∧
    (∀ x, k < x → (p 2 ≤ x → 3 ≤ v x) ∧
        (p 3 ≤ x → p 1+p 2 ≤ x → 2*3 ≤ v x) ∧
        (p 0+p 1+p 2 ≤ x → p 2+p 3 ≤ x → 3*3 ≤ v x) ∧
        (5*k ≤ x → 4*3 ≤ v x)) := by
  obtain ⟨_,_,_⟩ := sorted_four p ord
  rw [Fin.sum_univ_four] at total ⊢
  constructor
  · have := (score _ lo).1
    have := (score (p 1) (by omega)).1
    have := (score (p 2) (by omega)).2.1 (by omega)
    have := (score (p 3) (by omega)).2.2.2.2.1 (by omega)
    omega
  · intro x hx
    refine ⟨fun h => ?_, fun h g => ?_, fun h g => ?_, fun h => ?_⟩
    · exact (score x hx).2.1 (by omega)
    · exact (score x hx).2.2.2.2.1 (by omega)
    · exact (score x hx).2.2.2.2.2.2.2.1 (by omega)
    · exact (score x hx).2.2.2.2.2.2.2.2 (by omega)

lemma middle_charge_B {k : ℕ} (p : Fin 4 → ℕ)
    (ord : Monotone p) (lo : k < p 0) (total : ∑ i, p i = 7*k)
    (gap : p 2+k < p 3) (rng : 7*p 3 < 22*k) (group : 5*k ≤ 4*p 1)
    (v : ℕ → ℕ) (score : tierB k v) :
    24 < (∑ i, v (p i)) ∧
    (∀ x, k < x → (p 2 ≤ x → 6 ≤ v x) ∧
        (p 3 ≤ x → p 1+p 2 ≤ x → 2*6 ≤ v x) ∧
        (p 0+p 1+p 2 ≤ x → p 2+p 3 ≤ x → 3*6 ≤ v x) ∧
        (5*k ≤ x → 4*6 ≤ v x)) := by
  obtain ⟨_,_,_⟩ := sorted_four p ord
  rw [Fin.sum_univ_four] at total ⊢
  constructor
  · have := (score _ lo).1
    have := (score (p 1) (by omega)).2.2.1 (by omega)
    have := (score (p 2) (by omega)).2.2.2.1 (by omega)
    have := (score (p 3) (by omega)).2.2.2.2.2.2.2.1 (by omega)
    omega
  · intro x hx
    refine ⟨fun h => ?_, fun h g => ?_, fun h g => ?_, fun h => ?_⟩
    · exact (score x hx).2.2.2.1 (by omega)
    · exact (score x hx).2.2.2.2.2.2.2.2.1 (by omega)
    · exact (score x hx).2.2.2.2.2.2.2.2.2.2.1 (by omega)
    · exact (score x hx).2.2.2.2.2.2.2.2.2.2.2 (by omega)

/- The remaining linear inequalities are grouped by table and
row length. In a cut, the indices specify price levels at the
successive ordered jobs. A row reaching all those levels would
meet its budget. The p and l hypotheses compare packets on two
rows. Each test is one redistribution of three rows, explicitly
constructed in the corresponding middle_case lemma. -/

set_option maxHeartbeats 4000000 in
lemma middle_arithmetic_A3 (p : Fin 4 → ℕ) (x : Fin 3 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2 ∧ p 2 ≤ p 3)
    (lo : k < p 0)
    (tot : p 0+p 1+p 2+p 3 = 7*k)
    (bottom : k < t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2)
    (_pair : x 1+x 2 < 6*k)
    (mass : R = x 0+x 1+x 2)
    (near : 6*k ≤ R ∧ R ≤ 7*k)
    (gap : p 2+k < p 3)
    (rng : 7*p 3 < 22*k)
    (group : 4*p 1 < 5*k)
    (_noc : p 2 ≤ p 1+k)
    (cut0_0_6 : 3*x 2 < 11*k)
    (cut0_1_5 : 3*x 1 < 4*k ∨ 3*x 2 < 10*k)
    (cut0_2_4 : 3*x 1 < 6*k ∨ 3*x 2 < 8*k)
    (cut1_1_4 : 3*x 0 < 4*k ∨ 3*x 2 < 8*k)
    (cut1_2_3 : 3*x 0 < 4*k ∨ 3*x 1 < 6*k ∨ 3*x 2 < 7*k)
    (cut2_2_2 : 3*x 0 < 6*k)
    (lx01 : R < 5*k+p 0 ∨ (x 0+x 1) ≤ t ∨ R+t ≤ W+(x 0+x 1))
    (p01x0 : (p 0+p 1) ≤ (x 0) ∨ (x 0)+7*k ≤ (p 0+p 1)+R)
    (p01x1 : (p 0+p 1) ≤ (x 1) ∨ (x 1)+7*k ≤ (p 0+p 1)+R)
    (p2x0 : (p 2) ≤ (x 0) ∨ (x 0)+7*k ≤ (p 2)+R)
    (p3x2 : (p 3) ≤ (x 2) ∨ (x 2)+7*k ≤ (p 3)+R)
    (p01t : (p 0+p 1) ≤ t ∨ 7*k+t ≤ W+(p 0+p 1))
    (p2t : (p 2) ≤ t ∨ 7*k+t ≤ W+(p 2))
    (p3t : (p 3) ≤ t ∨ 7*k+t ≤ W+(p 3))
    (test0 : 4*min (p 0+p 1+p 2+x 2) (min (p 3+x 0+t) (x 1+w))+3*k < 4*max (p 0+p 1+p 2+x 2) (max (p 3+x 0+t) (x 1+w))) : False := by
  have htest0 := expand_d0 test0
  rcases p01x0 with b0a|b0b
  · linarith only [hk, mass, split, lo, cut2_2_2, ord.1, b0a]
  · rcases p2t with b1a|b1b
    · rcases p01x1 with b2a|b2b
      · rcases cut0_2_4 with b3a|b3b
        · linarith only [hk, mass, split, lo, ord.1, b2a, b3a]
        · rcases p3x2 with b4a|b4b
          · linarith only [hk, mass, split, b4a, group, gap, tot, ord.1, b3b]
          · rcases cut1_2_3 with b5a|b5b|b5c
            · rcases p2x0 with b6a|b6b
              · linarith only [hk, mass, split, group, rng, tot, ord.1, b6a, b5a]
              · rcases p01t with b7a|b7b
                · rcases p3t with b8a|b8b
                  · linarith only [hk, mass, split, mono.2, light, top, b8a, b4b, b3b, b5a]
                  · rcases htest0 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, rng, near.1, mono.2, light, tot, b8b, b5a, b9a]
                    · linarith only [hk, mass, split, lo, rng, mono.2, light, tot, ord.1, b7a, b9b]
                    · linarith only [hk, mass, split, gap, init, b7a, b3b, b9c]
                    · linarith only [hk, mass, split, lo, mono.2, init, light, ord.1, b8b, b7a, b3b, b9d]
                    · linarith only [hk, mass, split, near.1, tot, b8b, b3b, b5a, b9e]
                    · linarith only [hk, mass, split, rng, light, b8b, b4b, b5a, b9f]
                · linarith only [hk, mass, split, group, mono.2, light, ord.1, b1a, b7b, b6b, b3b]
            · linarith only [hk, mass, split, lo, ord.1, b2a, b5b]
            · linarith only [hk, mass, split, mono.2, b0b, b2a, b5c]
      · rcases p2x0 with b3a|b3b
        · rcases cut1_1_4 with b4a|b4b
          · linarith only [hk, mass, split, group, rng, tot, ord.1, b3a, b4a]
          · rcases p3x2 with b5a|b5b
            · linarith only [hk, mass, split, b5a, group, gap, tot, ord.1, b4b]
            · rcases cut1_2_3 with b6a|b6b|b6c
              · linarith only [hk, mass, split, b2b, group, ord.1, b4b, b6a]
              · rcases p3t with b7a|b7b
                · linarith only [hk, mass, split, cut2_2_2, light, top, b7a, b5b, b6b]
                · rcases p01t with b8a|b8b
                  · linarith only [hk, mass, split, rng, light, b7b, b8a, b0b, b6b, b4b]
                  · rcases htest0 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, cut2_2_2, group, rng, light, tot, ord.1, b8b, b0b, b6b, b9a]
                    · linarith only [hk, mass, split, group, rng, light, tot, ord.1, b1a, b0b, b6b, b9b]
                    · linarith only [hk, mass, split, b2b, group, gap, tot, ord.1, b1a, b4b, b9c]
                    · linarith only [hk, mass, split, b2b, group, light, tot, ord.2.1, ord.1, b1a, b6b, b4b, b9d]
                    · linarith only [hk, mass, split, cut2_2_2, group, tot, ord.1, b5b, b8b, b4b, b9e]
                    · linarith only [hk, mass, split, cut2_2_2, group, rng, light, ord.1, b5b, b8b, b9f]
              · linarith only [hk, mass, split, b2b, cut2_2_2, group, ord.1, b6c]
        · rcases cut0_1_5 with b4a|b4b
          · linarith only [hk, mass, split, lo, cut0_0_6, gap, tot, ord.1, b3b, b4a]
          · rcases cut0_2_4 with b5a|b5b
            · rcases p01t with b6a|b6b
              · rcases cut1_1_4 with b7a|b7b
                · rcases p3t with b8a|b8b
                  · rcases lx01 with b9a|b9b|b9c
                    · linarith only [hk, mass, split, gap, init, tot, ord.1, b9a, b3b]
                    · linarith only [hk, mass, split, b2b, group, gap, light, top, tot, ord.1, b9b, b3b, b4b]
                    · linarith only [hk, mass, split, gap, light, b8a, b9c, b3b, b5a]
                  · linarith only [hk, mass, split, b2b, rng, light, b8b, b6a, b4b, b7a]
                · linarith only [hk, mass, split, rng, gap, b3b, b5a, b7b]
              · linarith only [hk, mass, split, group, light, ord.1, b1a, b6b, b3b, b4b, b5a]
            · linarith only [hk, mass, split, b2b, gap, near.2, mono.2, tot, b3b, b5b]
    · linarith only [hk, mass, split, bottom, lo, gap, light, tot, ord.1, b1b]

set_option maxHeartbeats 4000000 in
lemma middle_arithmetic_A4 (p : Fin 4 → ℕ) (x : Fin 4 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2 ∧ p 2 ≤ p 3)
    (lo : k < p 0)
    (tot : p 0+p 1+p 2+p 3 = 7*k)
    (bottom : k < t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3)
    (_pair : x 2+x 3 < 6*k)
    (mass : R = x 0+x 1+x 2+x 3)
    (_near : 6*k ≤ R ∧ R ≤ 7*k)
    (gap : p 2+k < p 3)
    (rng : 7*p 3 < 22*k)
    (group : 4*p 1 < 5*k)
    (noc : p 2 ≤ p 1+k)
    (cut0_0_0_4 : 3*x 3 < 8*k)
    (cut0_0_1_3 : 3*x 2 < 4*k ∨ 3*x 3 < 7*k)
    (cut0_0_2_2 : 3*x 2 < 6*k)
    (cut0_1_1_2 : 3*x 1 < 4*k ∨ 3*x 3 < 6*k)
    (cut1_1_1_1 : 3*x 0 < 4*k)
    (lx13 : R < 5*k+p 0 ∨ (x 1+x 3) ≤ t ∨ R+t ≤ W+(x 1+x 3))
    (lx2 : R < 5*k+p 0 ∨ (x 2) ≤ t ∨ R+t ≤ W+(x 2))
    (p03x23 : (p 0+p 3) ≤ (x 2+x 3) ∨ (x 2+x 3)+7*k ≤ (p 0+p 3)+R)
    (p01x2 : (p 0+p 1) ≤ (x 2) ∨ (x 2)+7*k ≤ (p 0+p 1)+R)
    (p2x0 : (p 2) ≤ (x 0) ∨ (x 0)+7*k ≤ (p 2)+R)
    (p01t : (p 0+p 1) ≤ t ∨ 7*k+t ≤ W+(p 0+p 1))
    (p03w : (p 0+p 3) ≤ w ∨ 7*k+w ≤ W+(p 0+p 3))
    (p2t : (p 2) ≤ t ∨ 7*k+t ≤ W+(p 2))
    (p3t : (p 3) ≤ t ∨ 7*k+t ≤ W+(p 3))
    (test0 : min (p 0+p 1+x 0+w) (min (p 2+x 1+t) (p 3+x 2+x 3)) < 6*k ∨ max R (W+k) < max (p 0+p 1+x 0+w) (max (p 2+x 1+t) (p 3+x 2+x 3)))
    (test1 : 4*min (p 0+x 0+x 1+t) (min (p 1+x 3+w) (p 2+p 3+x 2))+3*k < 4*max (p 0+x 0+x 1+t) (max (p 1+x 3+w) (p 2+p 3+x 2))) : False := by
  have htest0 := expand_m1 test0
  have htest1 := expand_d0 test1
  rcases p01x2 with b0a|b0b
  · linarith only [hk, mass, split, cut0_0_2_2, lo, ord.1, b0a]
  · rcases p2x0 with b1a|b1b
    · linarith only [hk, mass, split, rng, tot, b1a, group, cut1_1_1_1, ord.1]
    · rcases p2t with b2a|b2b
      · rcases lx13 with b3a|b3b|b3c
        · linarith only [hk, mass, split, gap, b3a, b1b, init, tot, ord.1]
        · linarith only [hk, mass, split, b3b, gap, mono.2.2, b1b, init, tot, light, lo, top, ord.1, mono.1]
        · rcases lx2 with b4a|b4b|b4c
          · linarith only [hk, mass, split, gap, b4a, b1b, init, tot, ord.1]
          · rcases p03x23 with b5a|b5b
            · rcases p01t with b6a|b6b
              · rcases p03w with b7a|b7b
                · linarith only [hk, mass, split, gap, tot, light, lo, b7a, b6a, ord.1]
                · rcases p3t with b8a|b8b
                  · rcases cut0_0_1_3 with b9a|b9b
                    · linarith only [hk, mass, split, b7b, light, top, cut0_0_0_4, b5a, b9a]
                    · rcases cut0_1_1_2 with b10a|b10b
                      · rcases htest1 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, b7b, cut0_0_2_2, b1b, init, tot, light, b9b, group, b0b, b8a, b11a]
                        · linarith only [hk, mass, split, b7b, cut0_0_2_2, tot, lo, b9b, b0b, b8a, b11b]
                        · linarith only [hk, mass, split, b7b, cut0_0_2_2, light, top, b10a, cut1_1_1_1, b5a, ord.1, b11c]
                        · linarith only [hk, mass, split, b7b, tot, light, b9b, b10a, b3c, b5a, b0b, ord.1, b11d]
                        · linarith only [hk, mass, split, b7b, tot, light, top, b9b, group, b10a, b3c, b5a, ord.1, b11e]
                        · linarith only [hk, mass, split, b7b, tot, light, b9b, group, b5a, ord.1, b11f]
                      · linarith only [hk, mass, split, b7b, cut0_0_2_2, light, top, b10b, b5a]
                  · linarith only [hk, mass, split, rng, b7b, light, b8b, group, ord.1]
              · linarith only [hk, mass, split, b6b, tot, light, b2a, group, cut0_0_0_4, b4b, b5a, ord.1]
            · rcases cut0_0_1_3 with b6a|b6b
              · linarith only [hk, mass, split, rng, mono.2.1, b1b, tot, b5b, cut0_0_0_4, cut1_1_1_1, ord.1, b6a]
              · rcases p01t with b7a|b7b
                · rcases p03w with b8a|b8b
                  · linarith only [hk, mass, split, gap, tot, light, lo, b8a, b7a, noc]
                  · rcases p3t with b9a|b9b
                    · rcases cut0_1_1_2 with b10a|b10b
                      · linarith only [hk, mass, split, light, top, group, b10a, b5b, cut1_1_1_1, ord.1, b9a]
                      · rcases htest0 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, b8b, b11a, init, lo, top, ord.1, b9a]
                        · linarith only [hk, mass, split, b8b, b1b, tot, light, group, b10b, b5b, b3c, ord.1, b9a, b11b]
                        · linarith only [hk, mass, split, cut0_0_2_2, gap, mono.2.1, b1b, b11c]
                        · linarith only [hk, mass, split, b8b, group, cut1_1_1_1, ord.1, b9a, b11d.2]
                        · linarith only [hk, mass, split, gap, mono.2.1, init, tot, lo, b3c, ord.1, b11e.2]
                        · linarith only [hk, mass, split, init, b10b, b3c, b9a, b11f.2]
                    · linarith only [hk, mass, split, rng, b8b, light, b9b, group, ord.1]
                · linarith only [hk, mass, split, b7b, mono.2.1, b1b, tot, light, b6b, group, b5b, b4b, cut1_1_1_1, ord.1]
          · linarith only [hk, mass, split, cut0_0_2_2, b4c, b1b, init, light, b2a]
      · linarith only [hk, mass, split, gap, tot, light, lo, bottom, b2b, ord.1]

set_option maxHeartbeats 4000000 in
lemma middle_arithmetic_A5 (p : Fin 4 → ℕ) (x : Fin 5 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2 ∧ p 2 ≤ p 3)
    (lo : k < p 0)
    (tot : p 0+p 1+p 2+p 3 = 7*k)
    (bottom : k < t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ x 4)
    (_pair : x 3+x 4 < 6*k)
    (mass : R = x 0+x 1+x 2+x 3+x 4)
    (_near : 6*k ≤ R ∧ R ≤ 7*k)
    (gap : p 2+k < p 3)
    (rng : 7*p 3 < 22*k)
    (group : 4*p 1 < 5*k)
    (noc : p 2 ≤ p 1+k)
    (cut0_0_0_0_2 : 3*x 4 < 6*k)
    (cut0_0_0_1_1 : 3*x 3 < 4*k)
    (lx24 : R < 5*k+p 0 ∨ (x 2+x 4) ≤ t ∨ R+t ≤ W+(x 2+x 4))
    (lx4 : R < 5*k+p 0 ∨ (x 4) ≤ t ∨ R+t ≤ W+(x 4))
    (p3x04 : (p 3) ≤ (x 0+x 4) ∨ (x 0+x 4)+7*k ≤ (p 3)+R)
    (p3x12 : (p 3) ≤ (x 1+x 2) ∨ (x 1+x 2)+7*k ≤ (p 3)+R)
    (p01x4 : (p 0+p 1) ≤ (x 4) ∨ (x 4)+7*k ≤ (p 0+p 1)+R)
    (p2x1 : (p 2) ≤ (x 1) ∨ (x 1)+7*k ≤ (p 2)+R)
    (p01t : (p 0+p 1) ≤ t ∨ 7*k+t ≤ W+(p 0+p 1))
    (p03w : (p 0+p 3) ≤ w ∨ 7*k+w ≤ W+(p 0+p 3))
    (p2t : (p 2) ≤ t ∨ 7*k+t ≤ W+(p 2))
    (p3t : (p 3) ≤ t ∨ 7*k+t ≤ W+(p 3))
    (test0 : 4*min (p 0+x 2+x 3+t) (min (p 1+p 3+x 0+x 1) (p 2+x 4+w))+3*k < 4*max (p 0+x 2+x 3+t) (max (p 1+p 3+x 0+x 1) (p 2+x 4+w))) : False := by
  have htest0 := expand_d0 test0
  rcases p3x12 with b0a|b0b
  · linarith only [hk, mass, split, ord.1, b0a, cut0_0_0_1_1, group, gap, mono.2.2.1, mono.2.1, tot]
  · rcases p01x4 with b1a|b1b
    · linarith only [hk, mass, split, cut0_0_0_0_2, ord.1, b1a, lo]
    · rcases p2x1 with b2a|b2b
      · linarith only [hk, mass, split, ord.1, b2a, cut0_0_0_1_1, group, rng, mono.2.2.1, mono.2.1, tot]
      · rcases p2t with b3a|b3b
        · rcases lx4 with b4a|b4b|b4c
          · linarith only [hk, mass, split, b2b, ord.1, b4a, gap, mono.1, init, tot]
          · rcases p01t with b5a|b5b
            · rcases p03w with b6a|b6b
              · linarith only [hk, mass, split, ord.1, b6a, b5a, gap, light, tot, lo]
              · rcases p3t with b7a|b7b
                · rcases p3x04 with b8a|b8b
                  · rcases lx24 with b9a|b9b|b9c
                    · linarith only [hk, mass, split, ord.1, b9a, b0b, b1b, b8a, cut0_0_0_1_1, group, mono.2.1, mono.1]
                    · rcases htest0 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, b10a, b2b, b9b, cut0_0_0_1_1, mono.2.2.1, mono.2.1, mono.1, tot, lo]
                      · linarith only [hk, mass, split, b10b, b9b, b1b, b8a, group, gap, mono.2.2.1, mono.2.1, mono.1, light, lo]
                      · linarith only [hk, mass, split, b10c, b9b, ord.1, b0b, cut0_0_0_1_1, mono.1, init, light, top]
                      · linarith only [hk, mass, split, b10d, b9b, ord.1, b1b, cut0_0_0_1_1, group, gap, light]
                      · linarith only [hk, mass, split, ord.1, b10e, b8a, cut0_0_0_1_1, group, mono.2.2.1, mono.2.1, mono.1, top, tot]
                      · linarith only [hk, mass, split, b10f, b9b, ord.1, b8a, cut0_0_0_1_1, group, mono.2.2.1, mono.2.1, mono.1, top, tot]
                    · linarith only [hk, mass, split, cut0_0_0_0_2, b7a, b0b, b9c, mono.1, init, light]
                  · linarith only [hk, mass, split, b8b, b7a, cut0_0_0_1_1, mono.2.2.1, mono.2.1, light, top]
                · linarith only [hk, mass, split, b7b, ord.2.1, ord.1, b6b, rng, light, tot]
            · linarith only [hk, mass, split, b2b, ord.1, b3a, b4b, b5b, cut0_0_0_1_1, group, mono.2.2.1, mono.2.1, mono.1, light]
          · linarith only [hk, mass, split, b2b, cut0_0_0_0_2, b3a, b4c, mono.1, init, light]
        · linarith only [hk, mass, split, noc, b3b, gap, light, bottom, tot, lo]

set_option maxHeartbeats 4000000 in
lemma middle_arithmetic_B6 (p : Fin 4 → ℕ) (x : Fin 6 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2 ∧ p 2 ≤ p 3)
    (lo : k < p 0)
    (tot : p 0+p 1+p 2+p 3 = 7*k)
    (bottom : k < t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ x 4 ∧ x 4 ≤ x 5)
    (_pair : x 4+x 5 < 6*k)
    (mass : R = x 0+x 1+x 2+x 3+x 4+x 5)
    (near : 6*k ≤ R ∧ R ≤ 7*k)
    (gap : p 2+k < p 3)
    (rng : 7*p 3 < 22*k)
    (group : 5*k ≤ 4*p 1)
    (_noc : p 2 ≤ p 1+k)
    (lx012 : R < 5*k+p 0 ∨ (x 0+x 1+x 2) ≤ t ∨ R+t ≤ W+(x 0+x 1+x 2))
    (lx01 : R < 5*k+p 0 ∨ (x 0+x 1) ≤ t ∨ R+t ≤ W+(x 0+x 1))
    (p3x35 : (p 3) ≤ (x 3+x 5) ∨ (x 3+x 5)+7*k ≤ (p 3)+R)
    (p2x5 : (p 2) ≤ (x 5) ∨ (x 5)+7*k ≤ (p 2)+R)
    (p03w : (p 0+p 3) ≤ w ∨ 7*k+w ≤ W+(p 0+p 3))
    (p2t : (p 2) ≤ t ∨ 7*k+t ≤ W+(p 2))
    (p3t : (p 3) ≤ t ∨ 7*k+t ≤ W+(p 3))
    (test0 : 4*min (p 0+p 1+p 2+x 3+t) (min (p 3+x 1+x 4+x 5) (x 0+x 2+w))+3*k < 4*max (p 0+p 1+p 2+x 3+t) (max (p 3+x 1+x 4+x 5) (x 0+x 2+w)))
    (test1 : 4*min (p 0+p 1+x 1+x 5+t) (min (p 2+p 3+x 0+x 4) (x 2+x 3+w))+3*k < 4*max (p 0+p 1+x 1+x 5+t) (max (p 2+p 3+x 0+x 4) (x 2+x 3+w))) : False := by
  have htest0 := expand_d0 test0
  have htest1 := expand_d0 test1
  rcases p2t with b0a|b0b
  · rcases p3x35 with b1a|b1b
    · rcases lx012 with b2a|b2b|b2c
      · linarith only [hk, mass, split, mono.1, gap, mono.2.1, ord.1, b1a, b2a, mono.2.2.2.1, mono.2.2.1, init, ord.2.1]
      · linarith only [hk, mass, split, mono.1, mono.2.1, top, b2b, init, light]
      · rcases p3t with b3a|b3b
        · linarith only [hk, mass, split, mono.1, gap, mono.2.1, tot, ord.1, b1a, b2c, b3a, mono.2.2.2.1, mono.2.2.1, init, light, ord.2.1]
        · rcases lx01 with b4a|b4b|b4c
          · linarith only [hk, mass, split, mono.1, gap, mono.2.1, ord.1, b1a, b4a, mono.2.2.2.1, mono.2.2.1, init, ord.2.1]
          · linarith only [hk, mass, split, mono.1, near.2, mono.2.1, b3b, b1a, b4b, mono.2.2.2.1, mono.2.2.1, init, light]
          · linarith only [hk, mass, split, mono.1, gap, mono.2.1, tot, ord.1, b4c, b1a, b0a, mono.2.2.2.1, mono.2.2.1, init, light, ord.2.1]
    · rcases p2x5 with b2a|b2b
      · rcases lx012 with b3a|b3b|b3c
        · linarith only [hk, mass, split, mono.1, mono.2.1, ord.1, b2a, b3a, mono.2.2.2.1, mono.2.2.1, init, ord.2.1]
        · linarith only [hk, mass, split, mono.1, mono.2.1, top, b3b, init, light]
        · rcases p3t with b4a|b4b
          · linarith only [hk, mass, split, mono.1, gap, mono.2.1, tot, ord.1, b2a, b3c, b4a, mono.2.2.2.1, mono.2.2.1, init, light, ord.2.1]
          · rcases p03w with b5a|b5b
            · rcases lx01 with b6a|b6b|b6c
              · linarith only [hk, mass, split, mono.1, mono.2.1, ord.1, b2a, b6a, mono.2.2.2.1, mono.2.2.1, init, ord.2.1]
              · linarith only [hk, mass, split, mono.1, b4b, b6b, b5a, init, light, lo]
              · rcases htest0 with b7a|b7b|b7c|b7d|b7e|b7f
                · linarith only [hk, mass, split, rng, mono.1, mono.2.1, tot, ord.1, b6c, b0a, b7a, mono.2.2.1, init, light, ord.2.1]
                · linarith only [hk, mass, split, rng, mono.1, mono.2.2.2.2, mono.2.1, tot, ord.1, b6c, b0a, b7b, mono.2.2.2.1, mono.2.2.1, light, ord.2.1]
                · linarith only [hk, mass, split, mono.1, gap, mono.2.1, tot, ord.1, b2a, b6c, b1b, b7c, mono.2.2.2.1, mono.2.2.1, light, ord.2.1]
                · linarith only [hk, mass, split, mono.1, gap, tot, ord.1, b7d, b2a, b0a, mono.2.2.2.1, mono.2.2.1, light, ord.2.1]
                · linarith only [hk, mass, split, mono.1, mono.2.1, tot, b2a, b6c, b1b, b7e, group, mono.2.2.2.1, mono.2.2.1, init, light, ord.2.1]
                · linarith only [hk, mass, split, mono.1, mono.2.1, tot, b7f, b6c, group, mono.2.2.1, init, lo, ord.2.1]
            · linarith only [hk, mass, split, rng, b4b, tot, ord.1, b5b, light, ord.2.1]
      · rcases lx012 with b3a|b3b|b3c
        · linarith only [hk, mass, split, mono.1, gap, mono.2.2.2.2, mono.2.1, tot, ord.1, b3a, b2b, group, mono.2.2.2.1, mono.2.2.1]
        · linarith only [hk, mass, split, mono.1, mono.2.1, top, b3b, init, light]
        · rcases p03w with b4a|b4b
          · rcases p3t with b5a|b5b
            · linarith only [hk, mass, split, gap, tot, b4a, b5a, light, lo, ord.2.1]
            · rcases lx01 with b6a|b6b|b6c
              · linarith only [hk, mass, split, mono.1, gap, mono.2.2.2.2, mono.2.1, tot, ord.1, b6a, b2b, group, mono.2.2.2.1, mono.2.2.1]
              · linarith only [hk, mass, split, mono.1, b5b, b6b, b4a, init, light, lo]
              · rcases htest1 with b7a|b7b|b7c|b7d|b7e|b7f
                · rcases htest0 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, rng, mono.1, mono.2.1, tot, ord.1, b6c, b0a, b8a, mono.2.2.1, init, light, ord.2.1]
                  · linarith only [hk, mass, split, rng, mono.1, mono.2.2.2.2, mono.2.1, tot, ord.1, b6c, b0a, b8b, mono.2.2.2.1, mono.2.2.1, light, ord.2.1]
                  · linarith only [hk, mass, split, mono.1, mono.2.2.2.2, tot, b6c, b0a, b2b, b7a, b8c, group, mono.2.2.2.1, mono.2.2.1, light, lo]
                  · linarith only [hk, mass, split, mono.1, mono.2.2.2.2, mono.2.1, tot, ord.1, b8d, b0a, b2b, b7a, mono.2.2.2.1, mono.2.2.1, light, ord.2.1]
                  · linarith only [hk, mass, split, mono.1, mono.2.2.2.2, mono.2.1, tot, b6c, b0a, b2b, b8e, b7a, group, mono.2.2.2.1, lo]
                  · linarith only [hk, mass, split, mono.2.2.2.2, mono.2.1, tot, b8f, b6c, b0a, b2b, group, mono.2.2.1, light, lo, ord.2.1]
                · rcases htest0 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, rng, mono.1, mono.2.1, tot, ord.1, b6c, b0a, b8a, mono.2.2.1, init, light, ord.2.1]
                  · linarith only [hk, mass, split, rng, mono.1, mono.2.2.2.2, mono.2.1, tot, ord.1, b6c, b0a, b8b, mono.2.2.2.1, mono.2.2.1, light, ord.2.1]
                  · linarith only [hk, mass, split, mono.1, gap, mono.2.2.2.2, tot, ord.1, b7b, b0a, b8c, mono.2.2.2.1, mono.2.2.1, init, light, ord.2.1]
                  · linarith only [hk, mass, split, mono.1, mono.2.2.2.2, mono.2.1, tot, ord.1, b8d, b7b, b0a, mono.2.2.2.1, mono.2.2.1, init, light, ord.2.1]
                  · linarith only [hk, mass, split, mono.1, mono.2.2.2.2, ord.1, b6c, b7b, b0a, b8e, mono.2.2.2.1, init, light, lo]
                  · linarith only [hk, mass, split, rng, mono.2.2.2.2, mono.2.1, tot, b8f, b6c, b7b, b2b, group, init, light, bottom, lo]
                · linarith only [hk, mass, split, gap, mono.2.1, tot, ord.1, b7c, b6c, b1b, mono.2.2.2.1, mono.2.2.1, light, ord.2.1]
                · linarith only [hk, mass, split, gap, mono.2.2.2.2, tot, ord.1, b7d, b6c, b0a, mono.2.2.2.1, mono.2.2.1, init, light, ord.2.1]
                · linarith only [hk, mass, split, b7e, mono.1, mono.2.2.2.2, mono.2.1, tot, ord.1, b6c, b1b, mono.2.2.2.1, mono.2.2.1, init, light, ord.2.1]
                · linarith only [hk, mass, split, mono.1, mono.2.2.2.2, mono.2.1, tot, b7f, b6c, group, mono.2.2.2.1, mono.2.2.1, init, lo]
          · rcases p3t with b5a|b5b
            · linarith only [hk, mass, split, mono.1, mono.2.2.2.2, mono.2.1, tot, ord.1, b3c, b4b, b2b, b5a, group, mono.2.2.2.1, mono.2.2.1, light]
            · linarith only [hk, mass, split, b5b, tot, b4b, group, light, lo, ord.2.1]
  · linarith only [hk, mass, split, gap, tot, b0b, group, light, bottom, lo]

set_option maxHeartbeats 4000000 in
lemma middle_arithmetic_B5 (p : Fin 4 → ℕ) (x : Fin 5 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2 ∧ p 2 ≤ p 3)
    (lo : k < p 0)
    (tot : p 0+p 1+p 2+p 3 = 7*k)
    (bottom : k < t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ x 4)
    (_pair : x 3+x 4 < 6*k)
    (mass : R = x 0+x 1+x 2+x 3+x 4)
    (near : 6*k ≤ R ∧ R ≤ 7*k)
    (gap : p 2+k < p 3)
    (rng : 7*p 3 < 22*k)
    (group : 5*k ≤ 4*p 1)
    (_noc : p 2 ≤ p 1+k)
    (cut0_0_3_3_3 : 14*x 2 < 18*k)
    (cut0_1_1_1_6 : 14*x 1 < 16*k ∨ 14*x 4 < 32*k)
    (cut1_2_2_2_2 : 14*x 0 < 16*k ∨ 14*x 1 < 17*k)
    (lx012 : R < 5*k+p 0 ∨ (x 0+x 1+x 2) ≤ t ∨ R+t ≤ W+(x 0+x 1+x 2))
    (lx02 : R < 5*k+p 0 ∨ (x 0+x 2) ≤ t ∨ R+t ≤ W+(x 0+x 2))
    (lx34 : R < 5*k+p 0 ∨ (x 3+x 4) ≤ t ∨ R+t ≤ W+(x 3+x 4))
    (lx4 : R < 5*k+p 0 ∨ (x 4) ≤ t ∨ R+t ≤ W+(x 4))
    (p1x0 : (p 1) ≤ (x 0) ∨ (x 0)+7*k ≤ (p 1)+R)
    (p1x2 : (p 1) ≤ (x 2) ∨ (x 2)+7*k ≤ (p 1)+R)
    (p03w : (p 0+p 3) ≤ w ∨ 7*k+w ≤ W+(p 0+p 3))
    (p2t : (p 2) ≤ t ∨ 7*k+t ≤ W+(p 2))
    (p3t : (p 3) ≤ t ∨ 7*k+t ≤ W+(p 3))
    (test0 : min (p 0+p 2+p 3+x 2) (min (p 1+x 3+x 4+t) (x 0+x 1+w)) < 6*k ∨ max R (W+k) < max (p 0+p 2+p 3+x 2) (max (p 1+x 3+x 4+t) (x 0+x 1+w)))
    (test1 : 4*min (p 0+p 1+p 2+x 3+t) (min (p 3+x 0+x 1+x 2) (x 4+w))+3*k < 4*max (p 0+p 1+p 2+x 3+t) (max (p 3+x 0+x 1+x 2) (x 4+w))) : False := by
  have htest0 := expand_m1 test0
  have htest1 := expand_d0 test1
  rcases p2t with b0a|b0b
  · rcases p1x0 with b1a|b1b
    · rcases cut1_2_2_2_2 with b2a|b2b
      · linarith only [hk, mass, split, group, b1a, b2a]
      · linarith only [hk, mass, split, b2b, mono.1, group, b1a]
    · rcases lx012 with b2a|b2b|b2c
      · linarith only [hk, mass, split, b2a, gap, ord.2.1, tot, init, b1b, ord.1]
      · linarith only [hk, mass, split, mono.2.1, top, init, mono.1, b2b, light]
      · rcases p1x2 with b3a|b3b
        · rcases p03w with b4a|b4b
          · rcases p3t with b5a|b5b
            · linarith only [hk, mass, split, b5a, gap, tot, cut0_0_3_3_3, b4a, b3a, light]
            · rcases lx02 with b6a|b6b|b6c
              · linarith only [hk, mass, split, b6a, init, cut0_0_3_3_3, b3a, b1b, ord.1]
              · linarith only [hk, mass, split, gap, b6b, lo, tot, init, group, b4a, b3a, light]
              · rcases lx4 with b7a|b7b|b7c
                · linarith only [hk, mass, split, b7a, init, cut0_0_3_3_3, b3a, b1b, ord.1]
                · linarith only [hk, mass, split, mono.2.1, mono.2.2.2, cut0_0_3_3_3, b6c, b7b, b3a, light, b1b]
                · rcases htest1 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, b7c, rng, tot, mono.2.2.1, cut0_0_3_3_3, b3a, b0a, b8a, light, ord.1]
                  · linarith only [hk, mass, split, b8b, rng, tot, init, mono.1, mono.2.2.1, near.2, cut0_0_3_3_3, b3a, b0a, light, ord.1]
                  · linarith only [hk, mass, split, b7c, b8c, tot, init, mono.1, mono.2.2.1, group, b3a, b0a, light, ord.1]
                  · linarith only [hk, mass, split, b8d, ord.2.1, tot, init, mono.1, mono.2.2.1, group, b6c, b3a, b0a, light, ord.1]
                  · linarith only [hk, mass, split, b7c, gap, ord.2.1, tot, init, mono.1, b3a, b8e, light, b1b, ord.1]
                  · linarith only [hk, mass, split, b7c, rng, init, mono.2.2.1, b3a, b8f, light, b1b, bottom]
          · rcases p3t with b5a|b5b
            · linarith only [hk, mass, split, mono.2.1, b5a, b2c, cut0_0_3_3_3, b3a, light, b1b, b4b, ord.1]
            · linarith only [hk, mass, split, rng, cut0_0_3_3_3, b5b, b3a, light, b4b, ord.1]
        · rcases p03w with b4a|b4b
          · rcases p3t with b5a|b5b
            · linarith only [hk, mass, split, b5a, gap, ord.2.1, lo, tot, b4a, light]
            · rcases lx02 with b6a|b6b|b6c
              · linarith only [hk, mass, split, b6a, gap, ord.2.1, tot, init, b1b, ord.1]
              · linarith only [hk, mass, split, mono.2.1, b6b, lo, init, mono.1, b5b, b4a, light]
              · rcases cut0_1_1_1_6 with b7a|b7b
                · rcases htest0 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, mono.2.1, gap, ord.2.1, lo, tot, init, mono.1, b8a]
                  · linarith only [hk, mass, split, b7a, rng, ord.2.1, tot, mono.1, b3b, b8b, b0a, ord.1]
                  · linarith only [hk, mass, split, gap, ord.2.1, lo, tot, mono.1, b3b, b6c, b0a, light, b8c]
                  · linarith only [hk, mass, split, tot, b3b, b8d.1]
                  · linarith only [hk, mass, split, gap, b8e.2, ord.2.1, lo, tot, mono.1, b3b, b6c, b0a, light]
                  · linarith only [hk, mass, split, b7a, b8f.2, rng, ord.2.1, tot, mono.1, b0a, ord.1]
                · rcases cut1_2_2_2_2 with b8a|b8b
                  · rcases lx4 with b9a|b9b|b9c
                    · linarith only [hk, mass, split, mono.2.1, b9a, gap, ord.2.1, tot, init, mono.1, b3b, ord.1]
                    · rcases htest0 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, mono.2.1, gap, ord.2.1, lo, tot, init, mono.1, b10a]
                      · linarith only [hk, mass, split, mono.2.1, ord.2.1, mono.2.2.2, cut0_0_3_3_3, b3b, b10b, b8a, b9b, b0a]
                      · linarith only [hk, mass, split, gap, ord.2.1, lo, tot, init, mono.1, b3b, b6c, b10c]
                      · linarith only [hk, mass, split, tot, b3b, b10d.1]
                      · linarith only [hk, mass, split, gap, b10e.2, ord.2.1, lo, tot, init, mono.1, b6c]
                      · linarith only [hk, mass, split, mono.2.1, b10f.2, ord.2.1, mono.2.2.2, cut0_0_3_3_3, b3b, b8a, b9b, b0a]
                    · rcases htest0 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, mono.2.1, gap, ord.2.1, lo, tot, init, mono.1, b10a]
                      · rcases htest1 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, mono.2.1, b9c, rng, ord.2.1, tot, mono.2.2.1, group, b8a, b0a, b11a, light]
                        · linarith only [hk, mass, split, mono.2.1, b7b, b11b, rng, ord.2.1, tot, mono.2.2.1, b0a, light, b1b, ord.1]
                        · linarith only [hk, mass, split, mono.2.1, b9c, gap, b11c, ord.2.1, tot, b3b, b10b, b8a, b0a, light, ord.1]
                        · linarith only [hk, mass, split, mono.2.1, b11d, rng, ord.2.1, tot, mono.2.2.1, b3b, b10b, b8a, b0a, light, ord.1]
                        · linarith only [hk, mass, split, mono.2.1, b9c, gap, ord.2.1, tot, b3b, b10b, b8a, b0a, b11e, light, ord.1]
                        · linarith only [hk, mass, split, mono.2.1, b9c, rng, ord.2.1, lo, tot, mono.2.2.1, b3b, b8a, b11f, light, bottom]
                      · linarith only [hk, mass, split, mono.2.1, b7b, b9c, gap, ord.2.1, lo, tot, init, mono.1, b3b, b10c]
                      · linarith only [hk, mass, split, tot, b3b, b10d.1]
                      · linarith only [hk, mass, split, mono.2.1, b7b, b9c, gap, b10e.2, ord.2.1, lo, tot, init, mono.1]
                      · rcases htest1 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, mono.2.1, rng, ord.2.1, tot, mono.2.2.1, cut0_0_3_3_3, b8a, b0a, b11a, ord.1]
                        · linarith only [hk, mass, split, mono.2.1, b10f.2, b7b, b11b, rng, ord.2.1, tot, mono.2.2.1, b8a, b0a, light, ord.1]
                        · linarith only [hk, mass, split, mono.2.1, b10f.2, b9c, gap, b11c, ord.2.1, tot, b8a, b0a, light, ord.1]
                        · linarith only [hk, mass, split, mono.2.1, b10f.2, b7b, b11d, ord.2.1, tot, b8a, b0a, light, ord.1]
                        · linarith only [hk, mass, split, mono.2.1, b10f.2, b9c, ord.2.1, mono.2.2.1, b3b, b8a, b0a, b11e, light, ord.1]
                        · linarith only [hk, mass, split, mono.2.1, b9c, rng, ord.2.1, lo, tot, cut0_0_3_3_3, b3b, b8a, b11f]
                  · rcases lx4 with b9a|b9b|b9c
                    · linarith only [hk, mass, split, mono.2.1, b9a, gap, ord.2.1, tot, init, mono.1, b3b, ord.1]
                    · rcases htest0 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, mono.2.1, gap, ord.2.1, lo, tot, init, mono.1, b10a]
                      · linarith only [hk, mass, split, b8b, ord.2.1, mono.1, mono.2.2.2, b3b, b10b, b9b, b0a]
                      · linarith only [hk, mass, split, gap, ord.2.1, lo, tot, init, mono.1, b3b, b6c, b10c]
                      · linarith only [hk, mass, split, tot, b3b, b10d.1]
                      · linarith only [hk, mass, split, gap, b10e.2, ord.2.1, lo, tot, init, mono.1, b6c]
                      · linarith only [hk, mass, split, b10f.2, b8b, ord.2.1, mono.1, mono.2.2.2, b3b, b9b, b0a]
                    · rcases htest0 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, mono.2.1, gap, ord.2.1, lo, tot, init, mono.1, b10a]
                      · rcases htest1 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, mono.2.1, b9c, rng, ord.2.1, tot, mono.1, mono.2.2.1, group, b0a, b11a, light]
                        · linarith only [hk, mass, split, b7b, b11b, b8b, rng, ord.2.1, tot, mono.2.2.1, b0a, light, b1b, ord.1]
                        · linarith only [hk, mass, split, mono.2.1, b9c, gap, b11c, ord.2.1, tot, mono.1, b3b, b10b, b0a, light, ord.1]
                        · linarith only [hk, mass, split, mono.2.1, b7b, gap, b11d, ord.2.1, tot, mono.1, b3b, b10b, b0a, light, ord.1]
                        · linarith only [hk, mass, split, mono.2.1, b9c, gap, ord.2.1, tot, mono.1, b3b, b10b, b0a, b11e, light, ord.1]
                        · linarith only [hk, mass, split, mono.2.1, b9c, rng, ord.2.1, lo, tot, mono.2.2.1, b3b, b11f, light, b1b, bottom]
                      · linarith only [hk, mass, split, mono.2.1, b7b, b9c, gap, ord.2.1, lo, tot, init, mono.1, b3b, b10c]
                      · linarith only [hk, mass, split, tot, b3b, b10d.1]
                      · linarith only [hk, mass, split, mono.2.1, b7b, b9c, gap, b10e.2, ord.2.1, lo, tot, init, mono.1]
                      · rcases htest1 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, b8b, rng, ord.2.1, tot, mono.1, mono.2.2.1, b0a, b11a, ord.1]
                        · linarith only [hk, mass, split, mono.2.1, b10f.2, b7b, b11b, rng, ord.2.1, tot, mono.1, mono.2.2.1, b0a, light, ord.1]
                        · linarith only [hk, mass, split, mono.2.1, b10f.2, b9c, gap, b11c, ord.2.1, tot, mono.1, b0a, light, ord.1]
                        · linarith only [hk, mass, split, mono.2.1, b10f.2, b7b, gap, b11d, ord.2.1, tot, mono.1, b0a, light, ord.1]
                        · linarith only [hk, mass, split, mono.2.1, b10f.2, b9c, gap, ord.2.1, tot, mono.1, mono.2.2.2, b3b, b11e, ord.1]
                        · linarith only [hk, mass, split, mono.2.1, b9c, rng, ord.2.1, lo, tot, mono.1, mono.2.2.1, b3b, b0a, b11f, light]
          · rcases lx34 with b5a|b5b|b5c
            · linarith only [hk, mass, split, mono.2.1, b5a, gap, b2c, ord.2.1, tot, mono.1, b3b, light, b4b, ord.1]
            · rcases cut1_2_2_2_2 with b6a|b6b
              · linarith only [hk, mass, split, mono.2.1, b2c, ord.2.1, tot, cut0_0_3_3_3, b3b, b6a, b5b, light, b4b]
              · linarith only [hk, mass, split, b2c, b6b, ord.2.1, tot, mono.1, b3b, b5b, light, b4b]
            · linarith only [hk, mass, split, mono.2.1, b2c, rng, ord.2.1, tot, mono.1, b3b, light, b5c, b4b, ord.1]
  · linarith only [hk, mass, split, gap, lo, tot, group, light, bottom, b0b]

set_option maxHeartbeats 4000000 in
lemma middle_arithmetic_B3 (p : Fin 4 → ℕ) (x : Fin 3 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2 ∧ p 2 ≤ p 3)
    (lo : k < p 0)
    (tot : p 0+p 1+p 2+p 3 = 7*k)
    (bottom : k < t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2)
    (_pair : x 1+x 2 < 6*k)
    (mass : R = x 0+x 1+x 2)
    (near : 6*k ≤ R ∧ R ≤ 7*k)
    (gap : p 2+k < p 3)
    (rng : 7*p 3 < 22*k)
    (group : 5*k ≤ 4*p 1)
    (_noc : p 2 ≤ p 1+k)
    (cut0_0_15 : 14*x 2 < 54*k)
    (cut0_3_12 : 14*x 1 < 18*k ∨ 14*x 2 < 50*k)
    (cut0_6_9 : 14*x 1 < 32*k ∨ 14*x 2 < 36*k)
    (cut2_5_8 : 14*x 0 < 17*k ∨ 14*x 1 < 31*k ∨ 14*x 2 < 35*k)
    (cut3_3_9 : 14*x 0 < 18*k ∨ 14*x 2 < 36*k)
    (cut3_6_6 : 14*x 0 < 18*k ∨ 14*x 1 < 32*k)
    (cut5_5_5 : 14*x 0 < 31*k)
    (lx01 : R < 5*k+p 0 ∨ (x 0+x 1) ≤ t ∨ R+t ≤ W+(x 0+x 1))
    (lx0 : R < 5*k+p 0 ∨ (x 0) ≤ t ∨ R+t ≤ W+(x 0))
    (lx1 : R < 5*k+p 0 ∨ (x 1) ≤ t ∨ R+t ≤ W+(x 1))
    (p3x01 : (p 3) ≤ (x 0+x 1) ∨ (x 0+x 1)+7*k ≤ (p 3)+R)
    (p01x1 : (p 0+p 1) ≤ (x 1) ∨ (x 1)+7*k ≤ (p 0+p 1)+R)
    (p01x2 : (p 0+p 1) ≤ (x 2) ∨ (x 2)+7*k ≤ (p 0+p 1)+R)
    (p1x0 : (p 1) ≤ (x 0) ∨ (x 0)+7*k ≤ (p 1)+R)
    (p3x2 : (p 3) ≤ (x 2) ∨ (x 2)+7*k ≤ (p 3)+R)
    (p01t : (p 0+p 1) ≤ t ∨ 7*k+t ≤ W+(p 0+p 1))
    (p03w : (p 0+p 3) ≤ w ∨ 7*k+w ≤ W+(p 0+p 3))
    (p2t : (p 2) ≤ t ∨ 7*k+t ≤ W+(p 2))
    (p3t : (p 3) ≤ t ∨ 7*k+t ≤ W+(p 3))
    (test0 : min (p 0+x 2+w) (min (p 1+p 3+x 1) (p 2+x 0+t)) < 6*k ∨ max R (W+k) < max (p 0+x 2+w) (max (p 1+p 3+x 1) (p 2+x 0+t)))
    (test1 : min (p 0+p 1+p 2+x 0+t) (min (p 3+x 2) (x 1+w)) < 6*k ∨ max R (W+k) < max (p 0+p 1+p 2+x 0+t) (max (p 3+x 2) (x 1+w)))
    (test2 : min (p 0+p 2+x 2+t) (min (p 1+p 3+x 0) (x 1+w)) < 6*k ∨ max R (W+k) < max (p 0+p 2+x 2+t) (max (p 1+p 3+x 0) (x 1+w)))
    (test3 : 4*min (p 0+p 2+p 3+x 0) (min (p 1+x 2+t) (x 1+w))+3*k < 4*max (p 0+p 2+p 3+x 0) (max (p 1+x 2+t) (x 1+w)))
    (test4 : 4*min (p 0+p 1+p 3+x 0) (min (p 2+x 1+w) (x 2+t))+3*k < 4*max (p 0+p 1+p 3+x 0) (max (p 2+x 1+w) (x 2+t)))
    (test5 : 4*min (p 0+x 0+w) (min (p 1+x 1+t) (p 2+p 3+x 2))+3*k < 4*max (p 0+x 0+w) (max (p 1+x 1+t) (p 2+p 3+x 2))) : False := by
  have htest0 := expand_m1 test0
  have htest1 := expand_m1 test1
  have htest2 := expand_m1 test2
  have htest3 := expand_d0 test3
  have htest4 := expand_d0 test4
  have htest5 := expand_d0 test5
  rcases p3x01 with b0a|b0b
  · rcases p2t with b1a|b1b
    · rcases p01x1 with b2a|b2b
      · rcases p1x0 with b3a|b3b
        · rcases cut2_5_8 with b4a|b4b|b4c
          · linarith only [hk, mass, split, group, b4a, b3a]
          · linarith only [hk, mass, split, lo, b4b, b2a, group]
          · rcases p3x2 with b5a|b5b
            · linarith only [hk, mass, split, mono.2, b2a, tot, b5a, gap, b4c]
            · rcases cut3_6_6 with b6a|b6b
              · linarith only [hk, mass, split, b5b, mono.2, rng, b4c, b6a]
              · rcases p01t with b7a|b7b
                · rcases p03w with b8a|b8b
                  · linarith only [hk, mass, split, lo, light, b7a, tot, group, gap, b8a]
                  · rcases p3t with b9a|b9b
                    · rcases htest0 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, lo, mono.2, top, b2a, tot, b9a, b10a, group, gap]
                      · linarith only [hk, mass, split, lo, b2a, tot, gap, b10b, ord.1]
                      · linarith only [hk, mass, split, b5b, top, light, tot, b9a, ord.2.1, b10c, b6b, ord.1]
                      · linarith only [hk, mass, split, b10d.2, b2a, tot, b9a, group, gap, b6b, b4c]
                      · linarith only [hk, mass, split, lo, top, b2a, tot, b9a, gap, b10e.2, b6b]
                      · linarith only [hk, mass, split, top, tot, group, cut5_5_5, b10f.2, b8b]
                    · linarith only [hk, mass, split, light, tot, ord.2.1, rng, b9b, b8b, ord.1]
                · linarith only [hk, mass, split, light, b1a, b2a, tot, rng, b7b, b6b]
        · rcases cut0_6_9 with b4a|b4b
          · rcases p01t with b5a|b5b
            · rcases p03w with b6a|b6b
              · linarith only [hk, mass, split, lo, light, b5a, tot, group, gap, b6a]
              · rcases lx01 with b7a|b7b|b7c
                · linarith only [hk, mass, split, init, b3b, b2a, b4a, b7a]
                · linarith only [hk, mass, split, lo, top, light, init, b2a, group, b7b]
                · linarith only [hk, mass, split, light, b3b, tot, ord.2.1, rng, b4a, b6b, ord.1, b7c]
            · linarith only [hk, mass, split, light, b1a, b2a, tot, rng, b5b, b4a]
          · linarith only [hk, mass, split, lo, mono.2, b3b, b2a, b4b]
      · rcases p01x2 with b3a|b3b
        · rcases p1x0 with b4a|b4b
          · rcases cut0_3_12 with b5a|b5b
            · linarith only [hk, mass, split, b0a, b5a, tot, mono.1, gap, b4a, ord.1]
            · rcases p3x2 with b6a|b6b
              · rcases cut3_3_9 with b7a|b7b
                · rcases cut2_5_8 with b8a|b8b|b8c
                  · linarith only [hk, mass, split, group, b8a, b4a]
                  · rcases p01t with b9a|b9b
                    · rcases p03w with b10a|b10b
                      · linarith only [hk, mass, split, lo, light, b9a, tot, group, gap, b10a]
                      · rcases p3t with b11a|b11b
                        · rcases htest4 with b12a|b12b|b12c|b12d|b12e|b12f
                          · linarith only [hk, mass, split, top, light, b8b, tot, group, b12a, b10b, b4a]
                          · linarith only [hk, mass, split, top, light, group, b12b, b5b, b10b, b4a]
                          · linarith only [hk, mass, split, top, b0a, tot, b11a, b12c, b7a, b4a, ord.1]
                          · linarith only [hk, mass, split, top, b0a, tot, b12d, b5b, b7a, b4a, ord.1]
                          · linarith only [hk, mass, split, b12e, b11a, b2b, b7a, b4a, ord.1]
                          · rcases lx01 with b13a|b13b|b13c
                            · linarith only [hk, mass, split, light, tot, b11a, b12f, b2b, b7a, b10b, b4a, ord.1, b13a]
                            · linarith only [hk, mass, split, light, tot, b12f, b2b, b7a, b10b, b4a, b13b, ord.1]
                            · linarith only [hk, mass, split, light, b11a, b2b, b7a, b10b, b4a, ord.1, b13c]
                        · linarith only [hk, mass, split, lo, light, b9a, group, rng, b11b]
                    · rcases htest1 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, tot, group, rng, bottom, b4a, b10a]
                      · linarith only [hk, mass, split, light, b1a, tot, b10b, b9b, b2b, b7a, b4a, ord.1]
                      · linarith only [hk, mass, split, light, b0a, b1a, tot, b9b, b7a, b10c, b4a, ord.1]
                      · linarith only [hk, mass, split, b10d.2, light, b1a, b9b, b7a, b4a, ord.1]
                      · linarith only [hk, mass, split, b0a, b10e.1]
                      · linarith only [hk, mass, split, b1a, b8b, group, ord.2.1, b10f.2]
                  · linarith only [hk, mass, split, b2b, b8c, b7a, b4a, ord.1]
                · linarith only [hk, mass, split, tot, b6a, gap, b7b, b3a]
              · rcases cut3_3_9 with b7a|b7b
                · linarith only [hk, mass, split, b6b, tot, near.2, ord.2.1, rng, b2b, b7a, ord.1]
                · rcases p01t with b8a|b8b
                  · rcases p03w with b9a|b9b
                    · linarith only [hk, mass, split, lo, light, b8a, tot, group, gap, b9a]
                    · rcases p3t with b10a|b10b
                      · rcases htest0 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, top, tot, b11a, group, ord.2.1, cut5_5_5, b2b, b9b]
                        · linarith only [hk, mass, split, b6b, tot, group, mono.1, gap, b11b, ord.1]
                        · linarith only [hk, mass, split, tot, b10a, b11c, b2b, b7b, b3a]
                        · linarith only [hk, mass, split, b11d.2, b10a, b9b, ord.1, b7b, b3a]
                        · linarith only [hk, mass, split, tot, ord.2.1, b2b, b11e.1]
                        · linarith only [hk, mass, split, top, tot, group, cut5_5_5, b11f.2, b9b]
                      · linarith only [hk, mass, split, light, tot, group, ord.2.1, rng, b10b, b9b]
                  · rcases lx0 with b9a|b9b|b9c
                    · linarith only [hk, mass, split, mono.1, b2b, ord.1, b9a, b7b, b3a]
                    · linarith only [hk, mass, split, light, b9b, b8b, b2b, b7b, b3a]
                    · rcases htest2 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, light, b10a, b9c, b1a, tot, ord.2.1, rng, mono.1, b2b, b3a]
                      · linarith only [hk, mass, split, b6b, light, b9c, b1a, tot, group, rng, b10b, b3a]
                      · linarith only [hk, mass, split, near.1, b9c, mono.1, b10c]
                      · linarith only [hk, mass, split, b6b, b10d.2, b9c, tot, group, cut5_5_5]
                      · linarith only [hk, mass, split, b1a, tot, group, ord.2.1, cut5_5_5, b10e.2, b8b]
                      · linarith only [hk, mass, split, light, b9c, b1a, tot, group, ord.2.1, rng, b10f.2, b3a]
          · rcases cut0_3_12 with b5a|b5b
            · linarith only [hk, mass, split, lo, b5a, b4b, tot, ord.2.1, cut0_0_15, gap]
            · rcases cut0_6_9 with b6a|b6b
              · rcases p01t with b7a|b7b
                · rcases p03w with b8a|b8b
                  · linarith only [hk, mass, split, lo, light, b7a, tot, group, gap, b8a]
                  · rcases lx01 with b9a|b9b|b9c
                    · linarith only [hk, mass, split, init, b4b, tot, ord.2.1, gap, ord.1, b9a]
                    · rcases htest4 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, top, light, init, b4b, tot, b10a, b5b, b8b, b9b]
                      · linarith only [hk, mass, split, lo, top, light, init, b4b, tot, b10b, b5b, gap, b9b]
                      · linarith only [hk, mass, split, top, b4b, tot, ord.2.1, b10c, b5b, b9b]
                      · linarith only [hk, mass, split, top, b4b, ord.2.1, cut0_0_15, b10d]
                      · linarith only [hk, mass, split, b10e, b4b, tot, ord.2.1, b9b]
                      · linarith only [hk, mass, split, lo, light, init, b4b, tot, ord.2.1, b10f, gap, b9b]
                    · linarith only [hk, mass, split, light, b4b, tot, ord.2.1, rng, b6a, b8b, ord.1, b9c]
                · rcases p3t with b8a|b8b
                  · linarith only [hk, mass, split, light, tot, b8a, ord.2.1, b7b, gap, ord.1]
                  · rcases lx1 with b9a|b9b|b9c
                    · linarith only [hk, mass, split, init, b4b, tot, ord.2.1, gap, ord.1, b9a]
                    · linarith only [hk, mass, split, lo, b9b, light, b4b, tot, ord.2.1, b5b, b7b, b8b]
                    · rcases htest1 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, init, b1a, tot, ord.2.1, rng, ord.1, b10a]
                      · rcases htest3 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, lo, light, init, b9c, tot, ord.2.1, b11a, gap]
                        · linarith only [hk, mass, split, light, init, b1a, tot, ord.2.1, b11b, b6a]
                        · linarith only [hk, mass, split, b11c, light, b4b, b1a, b9c, tot, ord.2.1, b10b, b6a, ord.1]
                        · linarith only [hk, mass, split, light, b4b, b1a, tot, ord.2.1, b10b, b11d, b6a, ord.1]
                        · linarith only [hk, mass, split, b4b, b9c, tot, b11e]
                        · linarith only [hk, mass, split, lo, light, init, b4b, b9c, tot, ord.2.1, b11f, gap]
                      · linarith only [hk, mass, split, near.1, b9c, b10c]
                      · rcases htest3 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, lo, light, init, b9c, tot, ord.2.1, b11a, gap]
                        · linarith only [hk, mass, split, b10d.2, ord.2.1, b11b, gap, b6a]
                        · linarith only [hk, mass, split, b11c, b10d.2, light, b4b, b1a, b9c, tot, ord.2.1, b6a, ord.1]
                        · linarith only [hk, mass, split, b10d.2, light, b4b, b1a, b9c, ord.2.1, b11d, b6a, ord.1]
                        · linarith only [hk, mass, split, b4b, b9c, tot, b11e]
                        · linarith only [hk, mass, split, lo, light, init, b4b, b9c, tot, ord.2.1, b11f, gap]
                      · linarith only [hk, mass, split, b0a, b10e.1]
                      · linarith only [hk, mass, split, b1a, tot, ord.2.1, rng, b10f.2, b6a, ord.1]
              · linarith only [hk, mass, split, lo, mono.2, b4b, b6b, b3a]
        · rcases p3x2 with b4a|b4b
          · rcases lx0 with b5a|b5b|b5c
            · linarith only [hk, mass, split, tot, ord.2.1, b4a, gap, b3b, ord.1, b5a]
            · rcases p01t with b6a|b6b
              · rcases cut0_6_9 with b7a|b7b
                · rcases cut3_3_9 with b8a|b8b
                  · linarith only [hk, mass, split, tot, ord.2.1, gap, b7a, b3b, b8a, ord.1]
                  · rcases htest5 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, top, ord.2.1, b4a, b9a, gap, b7a, b3b, b8b]
                    · linarith only [hk, mass, split, top, b6a, tot, ord.2.1, b4a, gap, b7a, b3b, b9b, b8b]
                    · linarith only [hk, mass, split, light, b6a, tot, b4a, mono.1, gap, b9c, ord.1, b8b]
                    · linarith only [hk, mass, split, near.1, b6a, tot, b4a, mono.1, b9d, gap, ord.1, b8b]
                    · linarith only [hk, mass, split, mono.2, light, b6a, tot, ord.2.1, mono.1, b9e, gap, ord.1]
                    · linarith only [hk, mass, split, mono.2, top, light, tot, ord.2.1, gap, b9f, ord.1]
                · rcases cut2_5_8 with b8a|b8b|b8c
                  · linarith only [hk, mass, split, ord.2.1, b4a, b2b, b8a, gap, ord.1, b7b]
                  · rcases htest5 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, top, b8b, ord.2.1, b4a, b9a, gap, b3b, b7b]
                    · linarith only [hk, mass, split, top, b6a, b8b, tot, ord.2.1, b4a, gap, b3b, b9b, b7b]
                    · linarith only [hk, mass, split, light, b6a, tot, b4a, mono.1, gap, b9c, ord.1, b7b]
                    · linarith only [hk, mass, split, near.1, b6a, tot, b4a, mono.1, b9d, gap, ord.1, b7b]
                    · linarith only [hk, mass, split, mono.2, light, b6a, tot, ord.2.1, mono.1, b9e, gap, ord.1]
                    · linarith only [hk, mass, split, mono.2, top, light, tot, ord.2.1, gap, b9f, ord.1]
                  · linarith only [hk, mass, split, tot, ord.2.1, b4a, gap, b8c, ord.1]
              · rcases lx1 with b7a|b7b|b7c
                · linarith only [hk, mass, split, tot, ord.2.1, b4a, gap, b3b, ord.1, b7a]
                · linarith only [hk, mass, split, b7b, light, tot, ord.2.1, mono.1, b6b, gap, b3b, ord.1]
                · rcases cut2_5_8 with b8a|b8b|b8c
                  · rcases cut0_6_9 with b9a|b9b
                    · linarith only [hk, mass, split, tot, ord.2.1, b8a, gap, b9a, b3b, ord.1]
                    · linarith only [hk, mass, split, mono.2, tot, ord.2.1, b8a, gap, b3b, ord.1, b9b]
                  · linarith only [hk, mass, split, light, b7c, b8b, tot, ord.2.1, b4a, b5b, gap, b3b, ord.1]
                  · linarith only [hk, mass, split, tot, ord.2.1, b4a, gap, b8c, ord.1]
            · linarith only [hk, mass, split, light, b5c, b1a, tot, ord.2.1, b4a, mono.1, gap, b3b, ord.1]
          · rcases cut3_3_9 with b5a|b5b
            · linarith only [hk, mass, split, b4b, tot, near.2, ord.2.1, b2b, b3b, b5a, ord.1]
            · rcases cut3_6_6 with b6a|b6b
              · linarith only [hk, mass, split, b4b, tot, near.2, ord.2.1, b2b, b3b, b6a, ord.1]
              · rcases p01t with b7a|b7b
                · rcases p03w with b8a|b8b
                  · linarith only [hk, mass, split, lo, light, b7a, tot, group, gap, b8a]
                  · rcases p3t with b9a|b9b
                    · rcases htest0 with b10a|b10b|b10c|b10d|b10e|b10f
                      · linarith only [hk, mass, split, lo, mono.2, top, tot, b9a, b10a, ord.2.1, mono.1, b3b, b8b]
                      · linarith only [hk, mass, split, b4b, group, cut5_5_5, b10b]
                      · linarith only [hk, mass, split, b4b, tot, b9a, ord.2.1, rng, b10c, b6b, ord.1]
                      · rcases htest5 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, top, light, tot, ord.2.1, b11a, b6b, b3b, b8b]
                        · linarith only [hk, mass, split, b4b, tot, ord.2.1, b10d.1, b6b, b3b, b11b, ord.1, b5b]
                        · linarith only [hk, mass, split, light, b7a, tot, b9a, mono.1, gap, b11c, ord.1]
                        · linarith only [hk, mass, split, tot, near.2, b9a, ord.2.1, mono.1, b11d, b3b, b8b, ord.1]
                        · linarith only [hk, mass, split, mono.2, light, tot, ord.2.1, mono.1, b11e, gap, b8b, ord.1]
                        · linarith only [hk, mass, split, mono.2, top, light, group, ord.2.1, gap, b11f]
                      · linarith only [hk, mass, split, tot, ord.2.1, b2b, b10e.1]
                      · linarith only [hk, mass, split, top, tot, group, cut5_5_5, b10f.2, b8b]
                    · linarith only [hk, mass, split, light, b7a, near.2, rng, cut5_5_5, b9b, b2b, b3b]
                · rcases htest2 with b8a|b8b|b8c|b8d|b8e|b8f
                  · linarith only [hk, mass, split, b8a, b1a, tot, ord.2.1, rng, mono.1, b2b, b6b, ord.1]
                  · linarith only [hk, mass, split, b4b, tot, b8b, gap, b6b, b3b, ord.1]
                  · linarith only [hk, mass, split, b4b, tot, group, ord.2.1, cut5_5_5, b7b, b8c]
                  · rcases lx1 with b9a|b9b|b9c
                    · linarith only [hk, mass, split, b4b, b8d.2, tot, ord.2.1, b7b, gap, ord.1, b9a]
                    · linarith only [hk, mass, split, b4b, b9b, light, tot, ord.2.1, cut5_5_5, b7b, b3b, ord.1]
                    · linarith only [hk, mass, split, b4b, b8d.2, b9c, tot, gap, b6b, b3b, ord.1]
                  · linarith only [hk, mass, split, tot, ord.2.1, mono.1, b8e.1, b2b]
                  · linarith only [hk, mass, split, b1a, tot, ord.2.1, rng, b8f.2, b6b, ord.1]
    · linarith only [hk, mass, split, lo, light, tot, group, gap, bottom, b1b]
  · linarith only [hk, mass, split, rng, cut0_0_15, b0b]

set_option maxHeartbeats 4000000 in
lemma middle_arithmetic_B4 (p : Fin 4 → ℕ) (x : Fin 4 → ℕ) (k t w R W : ℕ) (hk : 0 < k)
    (ord : p 0 ≤ p 1 ∧ p 1 ≤ p 2 ∧ p 2 ≤ p 3)
    (lo : k < p 0)
    (tot : p 0+p 1+p 2+p 3 = 7*k)
    (bottom : k < t)
    (top : t ≤ w)
    (light : W < 6*k)
    (split : W = t+w)
    (init : k < x 0)
    (mono : x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3)
    (_pair : x 2+x 3 < 6*k)
    (mass : R = x 0+x 1+x 2+x 3)
    (near : 6*k ≤ R ∧ R ≤ 7*k)
    (gap : p 2+k < p 3)
    (rng : 7*p 3 < 22*k)
    (group : 5*k ≤ 4*p 1)
    (noc : p 2 ≤ p 1+k)
    (cut0_0_3_9 : 14*x 2 < 18*k ∨ 14*x 3 < 36*k)
    (cut0_0_6_6 : 14*x 2 < 32*k)
    (cut0_2_2_8 : 14*x 1 < 17*k ∨ 14*x 3 < 35*k)
    (cut0_3_3_6 : 14*x 1 < 18*k ∨ 14*x 3 < 32*k)
    (cut1_1_1_9 : 14*x 0 < 16*k ∨ 14*x 3 < 36*k)
    (cut1_1_3_7 : 14*x 0 < 16*k ∨ 14*x 2 < 18*k ∨ 14*x 3 < 34*k)
    (cut2_2_3_5 : 14*x 0 < 17*k ∨ 14*x 2 < 18*k ∨ 14*x 3 < 31*k)
    (cut3_3_3_3 : 14*x 0 < 18*k)
    (lx012 : R < 5*k+p 0 ∨ (x 0+x 1+x 2) ≤ t ∨ R+t ≤ W+(x 0+x 1+x 2))
    (lx02 : R < 5*k+p 0 ∨ (x 0+x 2) ≤ t ∨ R+t ≤ W+(x 0+x 2))
    (lx03 : R < 5*k+p 0 ∨ (x 0+x 3) ≤ t ∨ R+t ≤ W+(x 0+x 3))
    (lx2 : R < 5*k+p 0 ∨ (x 2) ≤ t ∨ R+t ≤ W+(x 2))
    (p03x012 : (p 0+p 3) ≤ (x 0+x 1+x 2) ∨ (x 0+x 1+x 2)+7*k ≤ (p 0+p 3)+R)
    (p03x23 : (p 0+p 3) ≤ (x 2+x 3) ∨ (x 2+x 3)+7*k ≤ (p 0+p 3)+R)
    (p3x01 : (p 3) ≤ (x 0+x 1) ∨ (x 0+x 1)+7*k ≤ (p 3)+R)
    (p1x0 : (p 1) ≤ (x 0) ∨ (x 0)+7*k ≤ (p 1)+R)
    (p1x1 : (p 1) ≤ (x 1) ∨ (x 1)+7*k ≤ (p 1)+R)
    (p2x0 : (p 2) ≤ (x 0) ∨ (x 0)+7*k ≤ (p 2)+R)
    (p2x2 : (p 2) ≤ (x 2) ∨ (x 2)+7*k ≤ (p 2)+R)
    (p01t : (p 0+p 1) ≤ t ∨ 7*k+t ≤ W+(p 0+p 1))
    (p03w : (p 0+p 3) ≤ w ∨ 7*k+w ≤ W+(p 0+p 3))
    (p2t : (p 2) ≤ t ∨ 7*k+t ≤ W+(p 2))
    (p3t : (p 3) ≤ t ∨ 7*k+t ≤ W+(p 3))
    (test0 : 10*min (p 0+p 1+p 2+x 2+t) (min (p 3+x 3) (x 0+x 1+w))+6*R < 10*max (p 0+p 1+p 2+x 2+t) (max (p 3+x 3) (x 0+x 1+w))+3*W+15*k)
    (test1 : min (p 0+p 1+p 3+x 2) (min (p 2+x 3+t) (x 0+x 1+w)) < 6*k ∨ max R (W+k) < max (p 0+p 1+p 3+x 2) (max (p 2+x 3+t) (x 0+x 1+w)))
    (test2 : min (p 0+p 3+x 3) (min (p 1+p 2+x 0+x 1+t) (x 2+w)) < 6*k ∨ max R (W+k) < max (p 0+p 3+x 3) (max (p 1+p 2+x 0+x 1+t) (x 2+w)))
    (test3 : 4*min (p 0+p 1+p 3+x 0) (min (p 2+x 1+w) (x 2+x 3+t))+3*k < 4*max (p 0+p 1+p 3+x 0) (max (p 2+x 1+w) (x 2+x 3+t)))
    (test4 : 4*min (p 0+p 2+p 3+x 0) (min (p 1+x 1+x 2+t) (x 3+w))+3*k < 4*max (p 0+p 2+p 3+x 0) (max (p 1+x 1+x 2+t) (x 3+w)))
    (test5 : 4*min (p 0+p 2+x 0+t) (min (p 1+x 1+w) (p 3+x 2+x 3))+3*k < 4*max (p 0+p 2+x 0+t) (max (p 1+x 1+w) (p 3+x 2+x 3)))
    (test6 : 4*min (p 0+p 3+x 3) (min (p 1+x 2+t) (p 2+x 0+x 1+w))+3*k < 4*max (p 0+p 3+x 3) (max (p 1+x 2+t) (p 2+x 0+x 1+w))) : False := by
  have htest0 := expand_d1 near.1 light.le test0
  have htest1 := expand_m1 test1
  have htest2 := expand_m1 test2
  have htest3 := expand_d0 test3
  have htest4 := expand_d0 test4
  have htest5 := expand_d0 test5
  have htest6 := expand_d0 test6
  rcases p2x0 with b0a|b0b
  · linarith only [hk, mass, split, rng, ord.2.1, b0a, ord.1, cut3_3_3_3, tot]
  · rcases p2t with b1a|b1b
    · rcases lx012 with b2a|b2b|b2c
      · linarith only [hk, mass, split, init, gap, b0b, ord.1, tot, b2a]
      · linarith only [hk, mass, split, init, mono.2.1, light, mono.1, b2b, top]
      · rcases p03x012 with b3a|b3b
        · rcases p03x23 with b4a|b4b
          · rcases p3x01 with b5a|b5b
            · rcases cut0_2_2_8 with b6a|b6b
              · linarith only [hk, mass, split, ord.2.1, b6a, gap, b5a, mono.1, ord.1, tot]
              · rcases lx2 with b7a|b7b|b7c
                · linarith only [hk, mass, split, ord.2.1, b4a, gap, b5a, ord.1, tot, b7a]
                · rcases p1x0 with b8a|b8b
                  · rcases p01t with b9a|b9b
                    · rcases p03w with b10a|b10b
                      · linarith only [hk, mass, split, lo, group, b9a, gap, b10a, light, tot]
                      · rcases lx02 with b11a|b11b|b11c
                        · linarith only [hk, mass, split, ord.2.1, b4a, gap, b5a, ord.1, tot, b11a]
                        · rcases cut2_2_3_5 with b12a|b12b|b12c
                          · linarith only [hk, mass, split, group, b8a, b12a]
                          · linarith only [hk, mass, split, b8a, gap, b12b, mono.2.1, b5a, ord.1, cut3_3_3_3, tot]
                          · linarith only [hk, mass, split, b12c, b4a, group, b8a, light, b10b, b11b, top]
                        · linarith only [hk, mass, split, ord.2.1, b4a, b11c, gap, mono.2.2, light, b5a, mono.1, ord.1, b10b, tot]
                    · linarith only [hk, mass, split, b8a, b1a, mono.2.1, light, b5a, ord.1, cut3_3_3_3, tot, b7b, b9b]
                  · rcases p01t with b9a|b9b
                    · rcases p03w with b10a|b10b
                      · linarith only [hk, mass, split, lo, group, b9a, gap, b10a, light, tot]
                      · rcases lx02 with b11a|b11b|b11c
                        · linarith only [hk, mass, split, ord.2.1, init, gap, ord.1, tot, b11a, b8b]
                        · rcases lx03 with b12a|b12b|b12c
                          · linarith only [hk, mass, split, ord.2.1, b4a, gap, b5a, ord.1, tot, b12a]
                          · linarith only [hk, mass, split, b4a, init, b12b, mono.2.2, light, b10b, top]
                          · rcases cut0_3_3_6 with b13a|b13b
                            · rcases cut2_2_3_5 with b14a|b14b|b14c
                              · linarith only [hk, mass, split, ord.2.1, b12c, light, b5a, b14a, ord.1, b10b, b13a, tot, b6b, b8b]
                              · linarith only [hk, mass, split, b3a, b14b, light, b10b, b13a, cut3_3_3_3, top]
                              · linarith only [hk, mass, split, ord.2.1, b14c, b4a, b12c, gap, light, b5a, b10b, tot, b11b, top]
                            · linarith only [hk, mass, split, rng, ord.2.1, b13b, b12c, light, ord.1, b10b, tot, b8b]
                        · linarith only [hk, mass, split, ord.2.1, b11c, mono.2.2, light, b5a, ord.1, b10b, cut3_3_3_3, tot, b8b]
                    · rcases p3t with b10a|b10b
                      · linarith only [hk, mass, split, ord.2.1, gap, light, ord.1, tot, b9b, b10a]
                      · rcases cut0_3_3_6 with b11a|b11b
                        · linarith only [hk, mass, split, ord.2.1, gap, light, b5a, b11a, cut3_3_3_3, b6b, b10b, b7b, b8b]
                        · rcases htest4 with b12a|b12b|b12c|b12d|b12e|b12f
                          · linarith only [hk, mass, split, ord.2.1, b12a, init, gap, mono.2.1, light, tot, b10b, b7b, b9b]
                          · linarith only [hk, mass, split, lo, near.1, ord.2.1, b12b, init, b11b, gap, mono.2.1, light, tot, b7b]
                          · linarith only [hk, mass, split, b12c, group, b11b, mono.2.1, cut3_3_3_3, tot, b7b, b8b]
                          · linarith only [hk, mass, split, lo, ord.2.1, b12d, b11b, gap, mono.2.1, light, tot, b7b, b8b]
                          · linarith only [hk, mass, split, b12e, b4a, light, cut3_3_3_3, tot, b10b, b7b, b9b]
                          · linarith only [hk, mass, split, ord.2.1, b12f, b4a, mono.2.2, mono.2.1, light, tot, b10b, b7b, b9b]
                · linarith only [hk, mass, split, ord.2.1, b4a, b1a, b7c, gap, mono.2.2, light, b5a, ord.1, tot]
            · rcases lx03 with b6a|b6b|b6c
              · linarith only [hk, mass, split, init, gap, b0b, ord.1, tot, b6a]
              · linarith only [hk, mass, split, lo, b4a, init, b6b, b5b, mono.2.2, light, top]
              · rcases p1x0 with b7a|b7b
                · rcases cut1_1_1_9 with b8a|b8b
                  · linarith only [hk, mass, split, group, b7a, b8a]
                  · rcases lx2 with b9a|b9b|b9c
                    · linarith only [hk, mass, split, b4a, group, b7a, gap, mono.1, ord.1, tot, b9a]
                    · rcases p01t with b10a|b10b
                      · rcases p03w with b11a|b11b
                        · linarith only [hk, mass, split, lo, group, b10a, gap, b11a, light, tot]
                        · rcases cut2_2_3_5 with b12a|b12b|b12c
                          · linarith only [hk, mass, split, group, b7a, b12a]
                          · linarith only [hk, mass, split, rng, b8b, b12b, b5b]
                          · linarith only [hk, mass, split, b12c, b4a, group, b7a, b6c, light, mono.1, b11b]
                      · linarith only [hk, mass, split, b4a, b8b, b7a, b5b, light, ord.1, cut3_3_3_3, b9b, b10b]
                    · linarith only [hk, mass, split, rng, b4a, group, b7a, b1a, b9c, mono.2.2, light, mono.1, ord.1, tot]
                · rcases p1x1 with b8a|b8b
                  · rcases cut0_2_2_8 with b9a|b9b
                    · linarith only [hk, mass, split, group, b9a, b8a]
                    · rcases p01t with b10a|b10b
                      · rcases p03w with b11a|b11b
                        · linarith only [hk, mass, split, lo, group, b10a, gap, b11a, light, tot]
                        · rcases p3t with b12a|b12b
                          · rcases cut0_3_3_6 with b13a|b13b
                            · linarith only [hk, mass, split, b6c, light, ord.1, b11b, b13a, b8a, b9b, b7b, b12a]
                            · linarith only [hk, mass, split, rng, ord.2.1, b13b, b6c, light, ord.1, b11b, tot, b7b]
                          · linarith only [hk, mass, split, rng, ord.2.1, light, ord.1, b11b, tot, b12b]
                      · rcases cut0_3_3_6 with b11a|b11b
                        · rcases htest2 with b12a|b12b|b12c|b12d|b12e|b12f
                          · linarith only [hk, mass, split, b1a, mono.2.2, b12a, light, ord.1, b11a, tot, b8a, b10b, b7b]
                          · linarith only [hk, mass, split, rng, ord.2.1, b3a, b1a, cut0_0_6_6, ord.1, tot, b12b]
                          · linarith only [hk, mass, split, b3a, b1a, light, ord.1, b11a, cut3_3_3_3, b12c, tot, b8a, b10b]
                          · linarith only [hk, mass, split, b12d.1, b3a]
                          · linarith only [hk, mass, split, b12e.1, b1a, light, ord.1, b11a, b8a, b10b, b7b]
                          · linarith only [hk, mass, split, b12f.2, rng, ord.2.1, b1a, cut0_0_6_6, ord.1, tot]
                        · rcases lx2 with b12a|b12b|b12c
                          · linarith only [hk, mass, split, b4a, group, init, b5b, ord.1, b8a, b12a]
                          · linarith only [hk, mass, split, ord.2.1, b4a, b11b, b5b, light, ord.1, tot, b12b, b10b]
                          · rcases htest2 with b13a|b13b|b13c|b13d|b13e|b13f
                            · linarith only [hk, mass, split, lo, init, b1a, b12c, b5b, mono.2.2, b13a, light, tot, b8a]
                            · linarith only [hk, mass, split, rng, ord.2.1, b3a, b1a, cut0_0_6_6, ord.1, tot, b13b]
                            · linarith only [hk, mass, split, near.1, b12c, b13c]
                            · linarith only [hk, mass, split, b13d.1, b3a]
                            · linarith only [hk, mass, split, b13e.2, b4a, init, b1a, b12c, mono.2.2, light, tot, b8a]
                            · linarith only [hk, mass, split, b13f.2, rng, ord.2.1, b1a, cut0_0_6_6, ord.1, tot]
                  · rcases p01t with b9a|b9b
                    · rcases p03w with b10a|b10b
                      · linarith only [hk, mass, split, lo, b9a, gap, b10a, light, noc, tot]
                      · rcases cut0_0_3_9 with b11a|b11b
                        · linarith only [hk, mass, split, b3a, b11a, mono.2.1, light, b10b, cut3_3_3_3, top]
                        · rcases lx02 with b12a|b12b|b12c
                          · linarith only [hk, mass, split, ord.2.1, init, b5b, mono.1, ord.1, tot, b12a, b7b]
                          · rcases cut1_1_3_7 with b13a|b13b|b13c
                            · rcases htest6 with b14a|b14b|b14c|b14d|b14e|b14f
                              · linarith only [hk, mass, split, ord.2.1, b14a, init, light, b8b, b10b, tot, b12b, top]
                              · linarith only [hk, mass, split, b14b, b6c, light, b8b, b13a, b10b, tot]
                              · linarith only [hk, mass, split, ord.2.1, b14c, b11b, b6c, light, b8b, b13a, tot, b12b, b7b]
                              · linarith only [hk, mass, split, ord.2.1, b14d, b11b, b6c, light, b8b, b13a, b10b, tot, b12b]
                              · linarith only [hk, mass, split, ord.2.1, b14e, b11b, b3a, group, init, b12b, top]
                              · linarith only [hk, mass, split, ord.2.1, b14f, init, light, mono.1, b12b, top]
                            · linarith only [hk, mass, split, rng, b11b, b13b, b5b]
                            · linarith only [hk, mass, split, ord.2.1, b6c, light, b13c, b8b, b10b, tot, b12b, b7b]
                          · linarith only [hk, mass, split, rng, ord.2.1, b12c, cut0_0_6_6, light, mono.1, b8b, ord.1, b10b, tot]
                    · rcases p3t with b10a|b10b
                      · linarith only [hk, mass, split, ord.2.1, gap, light, ord.1, tot, b9b, b10a]
                      · rcases cut0_0_3_9 with b11a|b11b
                        · rcases cut0_2_2_8 with b12a|b12b
                          · rcases cut1_1_1_9 with b13a|b13b
                            · linarith only [hk, mass, split, lo, ord.2.1, b3a, b12a, gap, b11a, b13a, tot]
                            · linarith only [hk, mass, split, rng, b13b, b11a, b5b]
                          · linarith only [hk, mass, split, rng, b11a, b5b, b12b]
                        · rcases lx2 with b12a|b12b|b12c
                          · linarith only [hk, mass, split, ord.2.1, init, gap, mono.1, b8b, ord.1, tot, b12a]
                          · rcases cut1_1_3_7 with b13a|b13b|b13c
                            · linarith only [hk, mass, split, ord.2.1, b11b, b5b, light, b8b, b13a, tot, b10b, b12b, b9b]
                            · linarith only [hk, mass, split, rng, b11b, b13b, b5b]
                            · linarith only [hk, mass, split, ord.2.1, b5b, light, b13c, b8b, cut3_3_3_3, tot, b10b, b12b, b9b]
                          · rcases htest2 with b13a|b13b|b13c|b13d|b13e|b13f
                            · rcases htest4 with b14a|b14b|b14c|b14d|b14e|b14f
                              · linarith only [hk, mass, split, lo, ord.2.1, b14a, init, b12c, gap, mono.2.2, light, tot]
                              · linarith only [hk, mass, split, ord.2.1, b14b, init, b1a, b12c, b13a, light, mono.1, tot]
                              · linarith only [hk, mass, split, b14c, b1a, b13a, cut3_3_3_3, b7b]
                              · linarith only [hk, mass, split, lo, ord.2.1, b14d, b1a, gap, b13a, light, tot, b7b]
                              · linarith only [hk, mass, split, b14e, b12c, mono.2.2, tot, b7b]
                              · linarith only [hk, mass, split, lo, near.1, ord.2.1, b14f, init, b12c, gap, mono.2.2, light, tot]
                            · linarith only [hk, mass, split, rng, ord.2.1, b3a, b1a, cut0_0_6_6, ord.1, tot, b13b]
                            · linarith only [hk, mass, split, near.1, b12c, b13c]
                            · linarith only [hk, mass, split, b13d.1, b3a]
                            · rcases htest4 with b14a|b14b|b14c|b14d|b14e|b14f
                              · linarith only [hk, mass, split, lo, ord.2.1, b14a, init, b12c, gap, mono.2.2, light, tot]
                              · linarith only [hk, mass, split, ord.2.1, b13e.2, b14b, init, b1a, b12c, light, mono.1, tot]
                              · linarith only [hk, mass, split, b13e.2, b14c, b1a, b12c, cut3_3_3_3, tot, b7b]
                              · linarith only [hk, mass, split, lo, ord.2.1, b13e.2, b14d, b1a, b12c, gap, light, tot, b7b]
                              · linarith only [hk, mass, split, b14e, b12c, mono.2.2, tot, b7b]
                              · linarith only [hk, mass, split, ord.2.1, b14f, group, init, b12c, gap, b5b, mono.2.2, light, tot, b9b]
                            · linarith only [hk, mass, split, b13f.2, rng, ord.2.1, b1a, cut0_0_6_6, ord.1, tot]
          · rcases cut0_3_3_6 with b5a|b5b
            · linarith only [hk, mass, split, b4b, rng, ord.2.1, ord.1, b5a, cut3_3_3_3, tot]
            · rcases p3x01 with b6a|b6b
              · rcases lx2 with b7a|b7b|b7c
                · linarith only [hk, mass, split, init, gap, b0b, ord.1, tot, b7a]
                · rcases p1x0 with b8a|b8b
                  · rcases p01t with b9a|b9b
                    · rcases p3t with b10a|b10b
                      · rcases lx03 with b11a|b11b|b11c
                        · linarith only [hk, mass, split, group, b8a, gap, b0b, ord.1, tot, b11a]
                        · linarith only [hk, mass, split, b4b, group, b8a, b11b, mono.2.2, mono.2.1, b0b, light, tot, top]
                        · linarith only [hk, mass, split, b4b, b8a, b11c, mono.2.1, light, b6a, ord.1, cut3_3_3_3, b10a]
                      · linarith only [hk, mass, split, lo, rng, group, b9a, light, b10b]
                    · linarith only [hk, mass, split, b4b, b8a, mono.2.1, light, b6a, ord.1, cut3_3_3_3, b7b, b9b]
                  · rcases p01t with b9a|b9b
                    · rcases p3t with b10a|b10b
                      · rcases lx02 with b11a|b11b|b11c
                        · linarith only [hk, mass, split, ord.2.1, init, gap, ord.1, tot, b11a, b8b]
                        · rcases lx03 with b12a|b12b|b12c
                          · linarith only [hk, mass, split, init, gap, b0b, ord.1, tot, b12a]
                          · rcases htest3 with b13a|b13b|b13c|b13d|b13e|b13f
                            · linarith only [hk, mass, split, lo, b13a, group, init, gap, mono.2.1, light, b11b]
                            · linarith only [hk, mass, split, b4b, b13b, group, init, b12b, mono.2.1, light, b11b, top]
                            · linarith only [hk, mass, split, ord.2.1, b13c, b12b, mono.2.1, light, b6a, ord.1, tot, b11b, b8b, top]
                            · rcases htest5 with b14a|b14b|b14c|b14d|b14e|b14f
                              · linarith only [hk, mass, split, ord.2.1, b14a, b13d, init, b12b, light, b6a, tot, b11b, top]
                              · linarith only [hk, mass, split, ord.2.1, b14b, b13d, init, b12b, light, b6a, tot, b11b, b10a, top]
                              · linarith only [hk, mass, split, b4b, ord.2.1, b14c, b13d, b12b, light, b6a, ord.1, tot, b11b, top]
                              · linarith only [hk, mass, split, b14d, group, init, b12b, light, b6a, b11b, top]
                              · linarith only [hk, mass, split, b4b, ord.2.1, b14e, b13d, group, b12b, mono.2.2, light, ord.1, tot, top]
                              · linarith only [hk, mass, split, b4b, ord.2.1, b14f, b13d, group, b9a, b12b, mono.2.2, mono.2.1, light, top]
                            · linarith only [hk, mass, split, b13e, mono.2.1, b0b, tot, b11b]
                            · linarith only [hk, mass, split, lo, b13f, group, init, gap, mono.2.1, b0b, light, tot, b11b]
                          · linarith only [hk, mass, split, b4b, b5b, b12c, mono.2.1, b0b, light, b6a, ord.1, cut3_3_3_3, tot, b11b]
                        · linarith only [hk, mass, split, lo, b4b, b11c, near.2, b9a, mono.2.2, light, b6a, b8b]
                      · linarith only [hk, mass, split, lo, b4b, near.2, b9a, mono.2.2, mono.2.1, light, b6a, b10b, b8b]
                    · rcases p3t with b10a|b10b
                      · linarith only [hk, mass, split, ord.2.1, gap, light, ord.1, tot, b9b, b10a]
                      · rcases htest4 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, b4b, ord.2.1, b11a, mono.2.1, light, ord.1, tot, b10b, b7b, b9b]
                        · linarith only [hk, mass, split, b4b, ord.2.1, b11b, group, b5b, mono.2.1, light, b7b]
                        · linarith only [hk, mass, split, b11c, b5b, mono.2.1, light, ord.1, cut3_3_3_3, tot, b7b, b9b, b8b]
                        · linarith only [hk, mass, split, lo, ord.2.1, b11d, b5b, gap, mono.2.1, light, tot, b7b, b8b]
                        · linarith only [hk, mass, split, ord.2.1, b11e, mono.2.1, light, ord.1, cut3_3_3_3, tot, b10b, b7b, b9b, b8b]
                        · linarith only [hk, mass, split, ord.2.1, b11f, mono.2.1, light, ord.1, tot, b10b, b7b, b9b, b8b]
                · linarith only [hk, mass, split, ord.2.1, init, b1a, b7c, gap, mono.2.2, b0b, light, b6a, ord.1, tot]
              · rcases p01t with b7a|b7b
                · rcases p3t with b8a|b8b
                  · rcases lx03 with b9a|b9b|b9c
                    · linarith only [hk, mass, split, b4b, ord.2.1, group, b6b, tot, b9a]
                    · linarith only [hk, mass, split, init, b9b, b6b, mono.2.2, light, b8a, top]
                    · linarith only [hk, mass, split, b4b, ord.2.1, b5b, b9c, b6b, light, ord.1, cut3_3_3_3, tot, b8a, top]
                  · linarith only [hk, mass, split, lo, rng, group, b7a, light, b8b]
                · rcases lx2 with b8a|b8b|b8c
                  · linarith only [hk, mass, split, b4b, ord.2.1, group, b6b, tot, b8a]
                  · linarith only [hk, mass, split, ord.2.1, b5b, b6b, mono.2.1, b0b, light, ord.1, tot, b8b, b7b]
                  · rcases htest2 with b9a|b9b|b9c|b9d|b9e|b9f
                    · linarith only [hk, mass, split, b4b, rng, ord.2.1, b1a, b8c, b6b, mono.2.2, b9a, light, tot]
                    · linarith only [hk, mass, split, rng, ord.2.1, b3a, b1a, cut0_0_6_6, ord.1, tot, b9b]
                    · linarith only [hk, mass, split, near.1, b8c, b9c]
                    · linarith only [hk, mass, split, b9d.1, b3a]
                    · linarith only [hk, mass, split, b4b, rng, ord.2.1, b9e.2, b1a, b8c, b6b, mono.2.2, light, tot]
                    · linarith only [hk, mass, split, b9f.2, rng, ord.2.1, b1a, cut0_0_6_6, ord.1, tot]
        · rcases cut0_0_3_9 with b4a|b4b
          · rcases p2x2 with b5a|b5b
            · linarith only [hk, mass, split, rng, ord.2.1, b4a, ord.1, tot, b5a]
            · rcases cut0_2_2_8 with b6a|b6b
              · rcases p1x1 with b7a|b7b
                · linarith only [hk, mass, split, group, b6a, b7a]
                · rcases cut1_1_1_9 with b8a|b8b
                  · rcases p01t with b9a|b9b
                    · rcases p03w with b10a|b10b
                      · linarith only [hk, mass, split, lo, group, b9a, gap, b10a, light, tot]
                      · rcases p3t with b11a|b11b
                        · linarith only [hk, mass, split, b6a, b5b, b2c, b4a, light, b7b, b8a, ord.1, b10b, tot, b11a]
                        · linarith only [hk, mass, split, lo, rng, group, b9a, light, b11b]
                    · rcases lx02 with b10a|b10b|b10c
                      · linarith only [hk, mass, split, ord.2.1, init, gap, mono.1, b7b, ord.1, tot, b10a]
                      · linarith only [hk, mass, split, ord.2.1, init, gap, mono.2.1, light, mono.1, ord.1, tot, b10b, b9b]
                      · rcases htest1 with b11a|b11b|b11c|b11d|b11e|b11f
                        · linarith only [hk, mass, split, lo, b11a, group, init, gap, mono.2.1, mono.1, tot]
                        · rcases htest0 with b12a|b12b|b12c|b12d|b12e|b12f
                          · linarith only [hk, mass, split, rng, b12a, ord.2.1, b1a, b5b, light, b7b, b8a, ord.1, b11b, tot]
                          · linarith only [hk, mass, split, rng, ord.2.1, b6a, b1a, light, b12b, b7b, b8a, ord.1, b11b, tot]
                          · linarith only [hk, mass, split, b12c, ord.2.1, b6a, b1a, b5b, b4a, light, b8a, ord.1, b11b, tot]
                          · linarith only [hk, mass, split, b12d, ord.2.1, b6a, b1a, b5b, mono.2.1, light, b8a, ord.1, b11b, tot]
                          · linarith only [hk, mass, split, ord.2.1, b6a, b1a, b5b, b2c, b4a, b8a, ord.1, b11b, b12e]
                          · linarith only [hk, mass, split, rng, ord.2.1, b10c, b1a, b5b, b12f, mono.2.1, b8a, ord.1, b11b, tot]
                        · linarith only [hk, mass, split, lo, group, b10c, init, b5b, gap, b11c, mono.1, tot]
                        · linarith only [hk, mass, split, b11d.1, b5b, tot]
                        · linarith only [hk, mass, split, lo, b11e.2, group, b10c, init, gap, mono.1, tot]
                        · rcases htest0 with b12a|b12b|b12c|b12d|b12e|b12f
                          · linarith only [hk, mass, split, b11f.2, rng, b12a, ord.2.1, b1a, near.2, mono.2.1, light, b8a, ord.1, tot]
                          · linarith only [hk, mass, split, rng, ord.2.1, b1a, mono.2.1, b0b, light, b12b, b8a, ord.1, tot]
                          · linarith only [hk, mass, split, b11f.1, b11f.2, b12c, ord.2.1, b6a, b1a, b5b, light, b8a, ord.1, tot]
                          · linarith only [hk, mass, split, b11f.2, b12d, ord.2.1, b6a, b1a, b5b, mono.2.1, light, b8a, ord.1, tot]
                          · linarith only [hk, mass, split, b11f.2, ord.2.1, b6a, b1a, b5b, b2c, b4a, b8a, ord.1, b12e]
                          · linarith only [hk, mass, split, b11f.2, rng, ord.2.1, b10c, b1a, b5b, b12f, mono.2.1, b8a, ord.1, tot]
                  · linarith only [hk, mass, split, lo, b8b, group, b6a, b5b, gap, mono.1, tot]
              · linarith only [hk, mass, split, lo, group, b5b, gap, b4a, mono.2.1, mono.1, tot, b6b]
          · linarith only [hk, mass, split, rng, ord.2.1, b3b, b4b, ord.1, tot]
    · linarith only [hk, mass, split, lo, bottom, group, gap, light, b1b, tot]

-- Realize the cuts and the assignments used in the arithmetic lemmas.

lemma middle_cuts_A3 {k : ℕ} (X : Fin 3 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : tierA k v) (bad : (∑ i, v (X i)) < 12) :
    (3*X 2 < 11*k) ∧
    (3*X 1 < 4*k ∨ 3*X 2 < 10*k) ∧
    (3*X 1 < 6*k ∨ 3*X 2 < 8*k) ∧
    (3*X 0 < 4*k ∨ 3*X 2 < 8*k) ∧
    (3*X 0 < 4*k ∨ 3*X 1 < 6*k ∨ 3*X 2 < 7*k) ∧
    (3*X 0 < 6*k) := by
  rw [Fin.sum_univ_three] at bad
  have := mono (by decide : (0 : Fin 3) ≤ 1)
  have := mono (by decide : (1 : Fin 3) ≤ 2)
  have cell (i) := score _ (init i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.2.1 (by omega)
    have := (cell 2).2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.1 (by omega)
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.1 (by omega)
    have := (cell 1).2.2.1 (by omega)
    have := (cell 2).2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.2.1 (by omega)
    have := (cell 1).2.2.1 (by omega)
    have := (cell 2).2.2.1 (by omega)
    omega

lemma middle_case_A3 (p : Fin 4 → ℕ) {k : ℕ} (X : Fin 3 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : k < t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (law : ∀ U : Finset (Fin 4),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 3)) (U : Finset (Fin 4)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (cross : ∀ T : Finset (Fin 3), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 4 → Fin 3) (l : Fin 3 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      let a := Z 0
      let b := Z 1
      let c' := Z 2
      4*min a (min b c') + 3*k < 4*max a (max b c') ∧
      10*min a (min b c') + 6*R < 10*max a (max b c') + 3*W + 15*k ∧
      (min a (min b c') < 6*k ∨ max R (W+k) < max a (max b c')) ∧
      (16*min a (min b c') < min (16*R) (16*W+7*k) ∨
        max (16*R) (105*k) < 16*max a (max b c'))))
    (hk : 0 < k) (gap : p 2+k < p 3) (rng : 7*p 3 < 22*k)
    (group : 4*p 1 < 5*k) (noc : p 2 ≤ p 1+k) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : tierA k v) (bad : (∑ i, v (X i)) < 12) : False := by
  obtain ⟨cut0_0_6,cut0_1_5,cut0_2_4,cut1_1_4,cut1_2_3,cut2_2_2⟩ :=
    middle_cuts_A3 X init mono v score bad
  rw [Fin.sum_univ_four] at sum
  rw [Fin.sum_univ_three] at mass
  refine middle_arithmetic_A3 p X k t w R W hk (sorted_four p ord) lo sum bottom top light parts
    (init 0) ⟨mono (by decide : (0 : Fin 3) ≤ 1),mono (by decide : (1 : Fin 3) ≤ 2)⟩
    (pair 1 2 (by decide)) mass ⟨high,near.2⟩ gap rng group noc
    cut0_0_6 cut0_1_5 cut0_2_4 cut1_1_4 cut1_2_3 cut2_2_2
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_
  · simpa only [sum_pair (by decide : (0 : Fin 3) ≠ 1)] using cross {0,1}
  · simpa only [sum_singleton, sum_pair (by decide : (0 : Fin 4) ≠ 1)] using avoid {0} {0,1}
  · simpa only [sum_singleton, sum_pair (by decide : (0 : Fin 4) ≠ 1)] using avoid {1} {0,1}
  · simpa only [sum_singleton] using avoid {0} {2}
  · simpa only [sum_singleton] using avoid {2} {3}
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 1)] using (law {0,1}).1
  · simpa only [sum_singleton] using (law {2}).1
  · simpa only [sum_singleton] using (law {3}).1
  · have h := (tests high ![0,0,0,1] ![1,2,0] 1 2).1
    simpa [Fin.sum_univ_four,Fin.sum_univ_three,add_assoc] using h

lemma middle_cuts_A4 {k : ℕ} (X : Fin 4 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : tierA k v) (bad : (∑ i, v (X i)) < 12) :
    (3*X 3 < 8*k) ∧
    (3*X 2 < 4*k ∨ 3*X 3 < 7*k) ∧
    (3*X 2 < 6*k) ∧
    (3*X 1 < 4*k ∨ 3*X 3 < 6*k) ∧
    (3*X 0 < 4*k) := by
  rw [Fin.sum_univ_four] at bad
  have := mono (by decide : (0 : Fin 4) ≤ 1)
  have := mono (by decide : (1 : Fin 4) ≤ 2)
  have := mono (by decide : (2 : Fin 4) ≤ 3)
  have cell (i) := score _ (init i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).1
    have := (cell 3).2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.1 (by omega)
    have := (cell 3).2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.2.1 (by omega)
    have := (cell 3).2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.1 (by omega)
    have := (cell 3).2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.1 (by omega)
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.1 (by omega)
    have := (cell 3).2.1 (by omega)
    omega

lemma middle_case_A4 (p : Fin 4 → ℕ) {k : ℕ} (X : Fin 4 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : k < t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (law : ∀ U : Finset (Fin 4),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 4)) (U : Finset (Fin 4)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (cross : ∀ T : Finset (Fin 4), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 4 → Fin 3) (l : Fin 4 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      let a := Z 0
      let b := Z 1
      let c' := Z 2
      4*min a (min b c') + 3*k < 4*max a (max b c') ∧
      10*min a (min b c') + 6*R < 10*max a (max b c') + 3*W + 15*k ∧
      (min a (min b c') < 6*k ∨ max R (W+k) < max a (max b c')) ∧
      (16*min a (min b c') < min (16*R) (16*W+7*k) ∨
        max (16*R) (105*k) < 16*max a (max b c'))))
    (hk : 0 < k) (gap : p 2+k < p 3) (rng : 7*p 3 < 22*k)
    (group : 4*p 1 < 5*k) (noc : p 2 ≤ p 1+k) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : tierA k v) (bad : (∑ i, v (X i)) < 12) : False := by
  obtain ⟨cut0_0_0_4,cut0_0_1_3,cut0_0_2_2,cut0_1_1_2,cut1_1_1_1⟩ :=
    middle_cuts_A4 X init mono v score bad
  rw [Fin.sum_univ_four] at sum
  rw [Fin.sum_univ_four] at mass
  refine middle_arithmetic_A4 p X k t w R W hk (sorted_four p ord) lo sum bottom top light parts
    (init 0) ⟨mono (by decide : (0 : Fin 4) ≤ 1),mono (by decide : (1 : Fin 4) ≤ 2),mono (by decide : (2 : Fin 4) ≤ 3)⟩
    (pair 2 3 (by decide)) mass ⟨high,near.2⟩ gap rng group noc
    cut0_0_0_4 cut0_0_1_3 cut0_0_2_2 cut0_1_1_2 cut1_1_1_1
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  · simpa only [sum_pair (by decide : (1 : Fin 4) ≠ 3)] using cross {1,3}
  · simpa only [sum_singleton] using cross {2}
  · simpa only [sum_pair (by decide : (2 : Fin 4) ≠ 3), sum_pair (by decide : (0 : Fin 4) ≠ 3)] using avoid {2,3} {0,3}
  · simpa only [sum_singleton, sum_pair (by decide : (0 : Fin 4) ≠ 1)] using avoid {2} {0,1}
  · simpa only [sum_singleton] using avoid {0} {2}
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 1)] using (law {0,1}).1
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 3)] using (law {0,3}).2
  · simpa only [sum_singleton] using (law {2}).1
  · simpa only [sum_singleton] using (law {3}).1
  · have h := (tests high ![0,0,1,2] ![0,1,2,2] 1 0).2.2.1
    simpa [Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,2,2] ![0,0,2,1] 0 1).1
    simpa [Fin.sum_univ_four,add_assoc] using h

lemma middle_cuts_A5 {k : ℕ} (X : Fin 5 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : tierA k v) (bad : (∑ i, v (X i)) < 12) :
    (3*X 4 < 6*k) ∧
    (3*X 3 < 4*k) := by
  rw [Fin.sum_univ_five] at bad
  have := mono (by decide : (0 : Fin 5) ≤ 1)
  have := mono (by decide : (1 : Fin 5) ≤ 2)
  have := mono (by decide : (2 : Fin 5) ≤ 3)
  have := mono (by decide : (3 : Fin 5) ≤ 4)
  have cell (i) := score _ (init i)
  refine ⟨?_, ?_⟩
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).1
    have := (cell 3).1
    have := (cell 4).2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).1
    have := (cell 3).2.1 (by omega)
    have := (cell 4).2.1 (by omega)
    omega

lemma middle_case_A5 (p : Fin 4 → ℕ) {k : ℕ} (X : Fin 5 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : k < t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (law : ∀ U : Finset (Fin 4),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 5)) (U : Finset (Fin 4)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (cross : ∀ T : Finset (Fin 5), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 4 → Fin 3) (l : Fin 5 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      let a := Z 0
      let b := Z 1
      let c' := Z 2
      4*min a (min b c') + 3*k < 4*max a (max b c') ∧
      10*min a (min b c') + 6*R < 10*max a (max b c') + 3*W + 15*k ∧
      (min a (min b c') < 6*k ∨ max R (W+k) < max a (max b c')) ∧
      (16*min a (min b c') < min (16*R) (16*W+7*k) ∨
        max (16*R) (105*k) < 16*max a (max b c'))))
    (hk : 0 < k) (gap : p 2+k < p 3) (rng : 7*p 3 < 22*k)
    (group : 4*p 1 < 5*k) (noc : p 2 ≤ p 1+k) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : tierA k v) (bad : (∑ i, v (X i)) < 12) : False := by
  obtain ⟨cut0_0_0_0_2,cut0_0_0_1_1⟩ :=
    middle_cuts_A5 X init mono v score bad
  rw [Fin.sum_univ_four] at sum
  rw [Fin.sum_univ_five] at mass
  refine middle_arithmetic_A5 p X k t w R W hk (sorted_four p ord) lo sum bottom top light parts
    (init 0) ⟨mono (by decide : (0 : Fin 5) ≤ 1),mono (by decide : (1 : Fin 5) ≤ 2),mono (by decide : (2 : Fin 5) ≤ 3),mono (by decide : (3 : Fin 5) ≤ 4)⟩
    (pair 3 4 (by decide)) mass ⟨high,near.2⟩ gap rng group noc
    cut0_0_0_0_2 cut0_0_0_1_1
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_
  · simpa only [sum_pair (by decide : (2 : Fin 5) ≠ 4)] using cross {2,4}
  · simpa only [sum_singleton] using cross {4}
  · simpa only [sum_pair (by decide : (0 : Fin 5) ≠ 4), sum_singleton] using avoid {0,4} {3}
  · simpa only [sum_pair (by decide : (1 : Fin 5) ≠ 2), sum_singleton] using avoid {1,2} {3}
  · simpa only [sum_singleton, sum_pair (by decide : (0 : Fin 4) ≠ 1)] using avoid {4} {0,1}
  · simpa only [sum_singleton] using avoid {1} {2}
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 1)] using (law {0,1}).1
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 3)] using (law {0,3}).2
  · simpa only [sum_singleton] using (law {2}).1
  · simpa only [sum_singleton] using (law {3}).1
  · have h := (tests high ![0,1,2,1] ![1,1,0,0,2] 0 2).1
    simpa [Fin.sum_univ_four,Fin.sum_univ_five,add_assoc] using h

lemma middle_case_B6 (p : Fin 4 → ℕ) {k : ℕ} (X : Fin 6 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : k < t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (law : ∀ U : Finset (Fin 4),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 6)) (U : Finset (Fin 4)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (cross : ∀ T : Finset (Fin 6), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 4 → Fin 3) (l : Fin 6 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      let a := Z 0
      let b := Z 1
      let c' := Z 2
      4*min a (min b c') + 3*k < 4*max a (max b c') ∧
      10*min a (min b c') + 6*R < 10*max a (max b c') + 3*W + 15*k ∧
      (min a (min b c') < 6*k ∨ max R (W+k) < max a (max b c')) ∧
      (16*min a (min b c') < min (16*R) (16*W+7*k) ∨
        max (16*R) (105*k) < 16*max a (max b c'))))
    (hk : 0 < k) (gap : p 2+k < p 3) (rng : 7*p 3 < 22*k)
    (group : 5*k ≤ 4*p 1) (noc : p 2 ≤ p 1+k) (high : 6*k ≤ R) : False := by
  rw [Fin.sum_univ_four] at sum
  rw [Fin.sum_univ_six] at mass
  refine middle_arithmetic_B6 p X k t w R W hk (sorted_four p ord) lo sum bottom top light parts
    (init 0) ⟨mono (by decide : (0 : Fin 6) ≤ 1),mono (by decide : (1 : Fin 6) ≤ 2),mono (by decide : (2 : Fin 6) ≤ 3),mono (by decide : (3 : Fin 6) ≤ 4),mono (by decide : (4 : Fin 6) ≤ 5)⟩
    (pair 4 5 (by decide)) mass ⟨high,near.2⟩ gap rng group noc
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  · simpa only [sum_insert (by decide : (0 : Fin 6) ∉ ({1,2} : Finset (Fin 6))), sum_pair (by decide : (1 : Fin 6) ≠ 2), add_assoc] using cross {0,1,2}
  · simpa only [sum_pair (by decide : (0 : Fin 6) ≠ 1)] using cross {0,1}
  · simpa only [sum_pair (by decide : (3 : Fin 6) ≠ 5), sum_singleton] using avoid {3,5} {3}
  · simpa only [sum_singleton] using avoid {5} {2}
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 3)] using (law {0,3}).2
  · simpa only [sum_singleton] using (law {2}).1
  · simpa only [sum_singleton] using (law {3}).1
  · have h := (tests high ![0,0,0,1] ![2,1,2,0,1,1] 0 2).1
    simpa [Fin.sum_univ_four,Fin.sum_univ_six,add_assoc] using h
  · have h := (tests high ![0,0,1,1] ![1,0,2,2,1,0] 0 2).1
    simpa [Fin.sum_univ_four,Fin.sum_univ_six,add_assoc] using h

lemma middle_cuts_B5 {k : ℕ} (X : Fin 5 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : tierB k v) (bad : (∑ i, v (X i)) < 24) :
    (14*X 2 < 18*k) ∧
    (14*X 1 < 16*k ∨ 14*X 4 < 32*k) ∧
    (14*X 0 < 16*k ∨ 14*X 1 < 17*k) := by
  rw [Fin.sum_univ_five] at bad
  have := mono (by decide : (0 : Fin 5) ≤ 1)
  have := mono (by decide : (1 : Fin 5) ≤ 2)
  have := mono (by decide : (2 : Fin 5) ≤ 3)
  have := mono (by decide : (3 : Fin 5) ≤ 4)
  have cell (i) := score _ (init i)
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.2.2.1 (by omega)
    have := (cell 3).2.2.2.1 (by omega)
    have := (cell 4).2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.1 (by omega)
    have := (cell 3).2.1 (by omega)
    have := (cell 4).2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.1 (by omega)
    have := (cell 1).2.2.1 (by omega)
    have := (cell 2).2.2.1 (by omega)
    have := (cell 3).2.2.1 (by omega)
    have := (cell 4).2.2.1 (by omega)
    omega

lemma middle_case_B5 (p : Fin 4 → ℕ) {k : ℕ} (X : Fin 5 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : k < t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (law : ∀ U : Finset (Fin 4),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 5)) (U : Finset (Fin 4)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (cross : ∀ T : Finset (Fin 5), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 4 → Fin 3) (l : Fin 5 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      let a := Z 0
      let b := Z 1
      let c' := Z 2
      4*min a (min b c') + 3*k < 4*max a (max b c') ∧
      10*min a (min b c') + 6*R < 10*max a (max b c') + 3*W + 15*k ∧
      (min a (min b c') < 6*k ∨ max R (W+k) < max a (max b c')) ∧
      (16*min a (min b c') < min (16*R) (16*W+7*k) ∨
        max (16*R) (105*k) < 16*max a (max b c'))))
    (hk : 0 < k) (gap : p 2+k < p 3) (rng : 7*p 3 < 22*k)
    (group : 5*k ≤ 4*p 1) (noc : p 2 ≤ p 1+k) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : tierB k v) (bad : (∑ i, v (X i)) < 24) : False := by
  obtain ⟨cut0_0_3_3_3,cut0_1_1_1_6,cut1_2_2_2_2⟩ :=
    middle_cuts_B5 X init mono v score bad
  rw [Fin.sum_univ_four] at sum
  rw [Fin.sum_univ_five] at mass
  refine middle_arithmetic_B5 p X k t w R W hk (sorted_four p ord) lo sum bottom top light parts
    (init 0) ⟨mono (by decide : (0 : Fin 5) ≤ 1),mono (by decide : (1 : Fin 5) ≤ 2),mono (by decide : (2 : Fin 5) ≤ 3),mono (by decide : (3 : Fin 5) ≤ 4)⟩
    (pair 3 4 (by decide)) mass ⟨high,near.2⟩ gap rng group noc
    cut0_0_3_3_3 cut0_1_1_1_6 cut1_2_2_2_2
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  · simpa only [sum_insert (by decide : (0 : Fin 5) ∉ ({1,2} : Finset (Fin 5))), sum_pair (by decide : (1 : Fin 5) ≠ 2), add_assoc] using cross {0,1,2}
  · simpa only [sum_pair (by decide : (0 : Fin 5) ≠ 2)] using cross {0,2}
  · simpa only [sum_pair (by decide : (3 : Fin 5) ≠ 4)] using cross {3,4}
  · simpa only [sum_singleton] using cross {4}
  · simpa only [sum_singleton] using avoid {0} {1}
  · simpa only [sum_singleton] using avoid {2} {1}
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 3)] using (law {0,3}).2
  · simpa only [sum_singleton] using (law {2}).1
  · simpa only [sum_singleton] using (law {3}).1
  · have h := (tests high ![0,1,0,0] ![2,2,0,1,1] 1 2).2.2.1
    simpa [Fin.sum_univ_four,Fin.sum_univ_five,add_assoc] using h
  · have h := (tests high ![0,0,0,1] ![1,1,1,0,2] 0 2).1
    simpa [Fin.sum_univ_four,Fin.sum_univ_five,add_assoc] using h

lemma middle_cuts_B3 {k : ℕ} (X : Fin 3 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : tierB k v) (bad : (∑ i, v (X i)) < 24) :
    (14*X 2 < 54*k) ∧
    (14*X 1 < 18*k ∨ 14*X 2 < 50*k) ∧
    (14*X 1 < 32*k ∨ 14*X 2 < 36*k) ∧
    (14*X 0 < 17*k ∨ 14*X 1 < 31*k ∨ 14*X 2 < 35*k) ∧
    (14*X 0 < 18*k ∨ 14*X 2 < 36*k) ∧
    (14*X 0 < 18*k ∨ 14*X 1 < 32*k) ∧
    (14*X 0 < 31*k) := by
  rw [Fin.sum_univ_three] at bad
  have := mono (by decide : (0 : Fin 3) ≤ 1)
  have := mono (by decide : (1 : Fin 3) ≤ 2)
  have cell (i) := score _ (init i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.2.2.2.2.2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.2.2.1 (by omega)
    have := (cell 2).2.2.2.2.2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.2.2.2.2.1 (by omega)
    have := (cell 2).2.2.2.2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.2.1 (by omega)
    have := (cell 1).2.2.2.2.1 (by omega)
    have := (cell 2).2.2.2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.2.2.1 (by omega)
    have := (cell 1).2.2.2.1 (by omega)
    have := (cell 2).2.2.2.2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.2.2.1 (by omega)
    have := (cell 1).2.2.2.2.2.1 (by omega)
    have := (cell 2).2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.2.2.2.1 (by omega)
    have := (cell 1).2.2.2.2.1 (by omega)
    have := (cell 2).2.2.2.2.1 (by omega)
    omega

set_option maxHeartbeats 600000 in
lemma middle_case_B3 (p : Fin 4 → ℕ) {k : ℕ} (X : Fin 3 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : k < t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (law : ∀ U : Finset (Fin 4),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 3)) (U : Finset (Fin 4)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (cross : ∀ T : Finset (Fin 3), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 4 → Fin 3) (l : Fin 3 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      let a := Z 0
      let b := Z 1
      let c' := Z 2
      4*min a (min b c') + 3*k < 4*max a (max b c') ∧
      10*min a (min b c') + 6*R < 10*max a (max b c') + 3*W + 15*k ∧
      (min a (min b c') < 6*k ∨ max R (W+k) < max a (max b c')) ∧
      (16*min a (min b c') < min (16*R) (16*W+7*k) ∨
        max (16*R) (105*k) < 16*max a (max b c'))))
    (hk : 0 < k) (gap : p 2+k < p 3) (rng : 7*p 3 < 22*k)
    (group : 5*k ≤ 4*p 1) (noc : p 2 ≤ p 1+k) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : tierB k v) (bad : (∑ i, v (X i)) < 24) : False := by
  obtain ⟨cut0_0_15,cut0_3_12,cut0_6_9,cut2_5_8,cut3_3_9,cut3_6_6,cut5_5_5⟩ :=
    middle_cuts_B3 X init mono v score bad
  rw [Fin.sum_univ_four] at sum
  rw [Fin.sum_univ_three] at mass
  refine middle_arithmetic_B3 p X k t w R W hk (sorted_four p ord) lo sum bottom top light parts
    (init 0) ⟨mono (by decide : (0 : Fin 3) ≤ 1),mono (by decide : (1 : Fin 3) ≤ 2)⟩
    (pair 1 2 (by decide)) mass ⟨high,near.2⟩ gap rng group noc
    cut0_0_15 cut0_3_12 cut0_6_9 cut2_5_8 cut3_3_9 cut3_6_6 cut5_5_5
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [sum_pair (by decide : (0 : Fin 3) ≠ 1)] using cross {0,1}
  · simpa only [sum_singleton] using cross {0}
  · simpa only [sum_singleton] using cross {1}
  · simpa only [sum_pair (by decide : (0 : Fin 3) ≠ 1), sum_singleton] using avoid {0,1} {3}
  · simpa only [sum_singleton, sum_pair (by decide : (0 : Fin 4) ≠ 1)] using avoid {1} {0,1}
  · simpa only [sum_singleton, sum_pair (by decide : (0 : Fin 4) ≠ 1)] using avoid {2} {0,1}
  · simpa only [sum_singleton] using avoid {0} {1}
  · simpa only [sum_singleton] using avoid {2} {3}
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 1)] using (law {0,1}).1
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 3)] using (law {0,3}).2
  · simpa only [sum_singleton] using (law {2}).1
  · simpa only [sum_singleton] using (law {3}).1
  · have h := (tests high ![0,1,2,1] ![2,1,0] 2 0).2.2.1
    simpa [Fin.sum_univ_four,Fin.sum_univ_three,add_assoc] using h
  · have h := (tests high ![0,0,0,1] ![0,2,1] 0 2).2.2.1
    simpa [Fin.sum_univ_four,Fin.sum_univ_three,add_assoc] using h
  · have h := (tests high ![0,1,0,1] ![1,2,0] 0 2).2.2.1
    simpa [Fin.sum_univ_four,Fin.sum_univ_three,add_assoc] using h
  · have h := (tests high ![0,1,0,0] ![0,2,1] 1 2).1
    simpa [Fin.sum_univ_four,Fin.sum_univ_three,add_assoc] using h
  · have h := (tests high ![0,0,1,0] ![0,1,2] 2 1).1
    simpa [Fin.sum_univ_four,Fin.sum_univ_three,add_assoc] using h
  · have h := (tests high ![0,1,2,2] ![0,1,2] 1 0).1
    simpa [Fin.sum_univ_four,Fin.sum_univ_three,add_assoc] using h

lemma middle_cuts_B4 {k : ℕ} (X : Fin 4 → ℕ)
    (init : ∀ i, k < X i) (mono : Monotone X)
    (v : ℕ → ℕ) (score : tierB k v) (bad : (∑ i, v (X i)) < 24) :
    (14*X 2 < 18*k ∨ 14*X 3 < 36*k) ∧
    (14*X 2 < 32*k) ∧
    (14*X 1 < 17*k ∨ 14*X 3 < 35*k) ∧
    (14*X 1 < 18*k ∨ 14*X 3 < 32*k) ∧
    (14*X 0 < 16*k ∨ 14*X 3 < 36*k) ∧
    (14*X 0 < 16*k ∨ 14*X 2 < 18*k ∨ 14*X 3 < 34*k) ∧
    (14*X 0 < 17*k ∨ 14*X 2 < 18*k ∨ 14*X 3 < 31*k) ∧
    (14*X 0 < 18*k) := by
  rw [Fin.sum_univ_four] at bad
  have := mono (by decide : (0 : Fin 4) ≤ 1)
  have := mono (by decide : (1 : Fin 4) ≤ 2)
  have := mono (by decide : (2 : Fin 4) ≤ 3)
  have cell (i) := score _ (init i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.2.2.1 (by omega)
    have := (cell 3).2.2.2.2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).1
    have := (cell 2).2.2.2.2.2.1 (by omega)
    have := (cell 3).2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.2.1 (by omega)
    have := (cell 2).2.2.1 (by omega)
    have := (cell 3).2.2.2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).1
    have := (cell 1).2.2.2.1 (by omega)
    have := (cell 2).2.2.2.1 (by omega)
    have := (cell 3).2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.1 (by omega)
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.1 (by omega)
    have := (cell 3).2.2.2.2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.1 (by omega)
    have := (cell 1).2.1 (by omega)
    have := (cell 2).2.2.2.1 (by omega)
    have := (cell 3).2.2.2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.2.1 (by omega)
    have := (cell 1).2.2.1 (by omega)
    have := (cell 2).2.2.2.1 (by omega)
    have := (cell 3).2.2.2.2.1 (by omega)
    omega
  · by_contra! h
    have := (cell 0).2.2.2.1 (by omega)
    have := (cell 1).2.2.2.1 (by omega)
    have := (cell 2).2.2.2.1 (by omega)
    have := (cell 3).2.2.2.1 (by omega)
    omega

set_option maxHeartbeats 600000 in
lemma middle_case_B4 (p : Fin 4 → ℕ) {k : ℕ} (X : Fin 4 → ℕ) (R W t w : ℕ)
    (ord : Monotone p) (lo : k < p 0) (sum : ∑ i, p i = 7*k)
    (bottom : k < t) (top : t ≤ w) (light : W < 6*k) (parts : W = t+w)
    (init : ∀ i, k < X i) (mono : Monotone X) (pair : ∀ i j, i ≠ j → X i + X j < 6*k)
    (mass : R = ∑ i, X i) (near : 7*k ≤ R+p 0 ∧ R ≤ 7*k)
    (law : ∀ U : Finset (Fin 4),
      ((∑ j ∈ U, p j) ≤ t ∨ 7*k+t ≤ W+(∑ j ∈ U, p j)) ∧
      ((∑ j ∈ U, p j) ≤ w ∨ 7*k+w ≤ W+(∑ j ∈ U, p j)))
    (avoid : ∀ (T : Finset (Fin 4)) (U : Finset (Fin 4)), (∑ j ∈ U, p j) ≤ (∑ i ∈ T, X i) ∨
      (∑ i ∈ T, X i)+7*k ≤ (∑ j ∈ U, p j)+R)
    (cross : ∀ T : Finset (Fin 4), R < 5*k+p 0 ∨
      (∑ i ∈ T, X i) ≤ t ∨ R+t ≤ W+(∑ i ∈ T, X i))
    (tests : 6*k ≤ R → (∀ (f : Fin 4 → Fin 3) (l : Fin 4 → Fin 3) (c d : Fin 3),
      let Z (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
        (∑ j, if l j = z then X j else 0) + (if c = z then t else 0) + (if d = z then w else 0)
      let a := Z 0
      let b := Z 1
      let c' := Z 2
      4*min a (min b c') + 3*k < 4*max a (max b c') ∧
      10*min a (min b c') + 6*R < 10*max a (max b c') + 3*W + 15*k ∧
      (min a (min b c') < 6*k ∨ max R (W+k) < max a (max b c')) ∧
      (16*min a (min b c') < min (16*R) (16*W+7*k) ∨
        max (16*R) (105*k) < 16*max a (max b c'))))
    (hk : 0 < k) (gap : p 2+k < p 3) (rng : 7*p 3 < 22*k)
    (group : 5*k ≤ 4*p 1) (noc : p 2 ≤ p 1+k) (high : 6*k ≤ R)
    (v : ℕ → ℕ) (score : tierB k v) (bad : (∑ i, v (X i)) < 24) : False := by
  obtain ⟨cut0_0_3_9,cut0_0_6_6,cut0_2_2_8,cut0_3_3_6,cut1_1_1_9,cut1_1_3_7,cut2_2_3_5,cut3_3_3_3⟩ :=
    middle_cuts_B4 X init mono v score bad
  rw [Fin.sum_univ_four] at sum
  rw [Fin.sum_univ_four] at mass
  refine middle_arithmetic_B4 p X k t w R W hk (sorted_four p ord) lo sum bottom top light parts
    (init 0) ⟨mono (by decide : (0 : Fin 4) ≤ 1),mono (by decide : (1 : Fin 4) ≤ 2),mono (by decide : (2 : Fin 4) ≤ 3)⟩
    (pair 2 3 (by decide)) mass ⟨high,near.2⟩ gap rng group noc
    cut0_0_3_9 cut0_0_6_6 cut0_2_2_8 cut0_3_3_6 cut1_1_1_9 cut1_1_3_7 cut2_2_3_5 cut3_3_3_3
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [sum_insert (by decide : (0 : Fin 4) ∉ ({1,2} : Finset (Fin 4))), sum_pair (by decide : (1 : Fin 4) ≠ 2), add_assoc] using cross {0,1,2}
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 2)] using cross {0,2}
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 3)] using cross {0,3}
  · simpa only [sum_singleton] using cross {2}
  · simpa only [sum_insert (by decide : (0 : Fin 4) ∉ ({1,2} : Finset (Fin 4))), sum_pair (by decide : (1 : Fin 4) ≠ 2), sum_pair (by decide : (0 : Fin 4) ≠ 3), add_assoc] using avoid {0,1,2} {0,3}
  · simpa only [sum_pair (by decide : (2 : Fin 4) ≠ 3), sum_pair (by decide : (0 : Fin 4) ≠ 3)] using avoid {2,3} {0,3}
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 1), sum_singleton] using avoid {0,1} {3}
  · simpa only [sum_singleton] using avoid {0} {1}
  · simpa only [sum_singleton] using avoid {1} {1}
  · simpa only [sum_singleton] using avoid {0} {2}
  · simpa only [sum_singleton] using avoid {2} {2}
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 1)] using (law {0,1}).1
  · simpa only [sum_pair (by decide : (0 : Fin 4) ≠ 3)] using (law {0,3}).2
  · simpa only [sum_singleton] using (law {2}).1
  · simpa only [sum_singleton] using (law {3}).1
  · have h := (tests high ![0,0,0,1] ![2,2,0,1] 0 2).2.1
    simpa [Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,0,1,0] ![2,2,0,1] 1 2).2.2.1
    simpa [Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,1,0] ![1,1,2,0] 1 2).2.2.1
    simpa [Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,0,1,0] ![0,1,2,2] 2 1).1
    simpa [Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,0,0] ![0,1,1,2] 1 2).1
    simpa [Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,0,2] ![0,1,2,2] 0 1).1
    simpa [Fin.sum_univ_four,add_assoc] using h
  · have h := (tests high ![0,1,2,0] ![2,2,1,0] 1 2).1
    simpa [Fin.sum_univ_four,add_assoc] using h

/-- Dispatch the two price tables and all seven remaining
combinations of table and row length. -/
lemma middle_done {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 0 < k)
    (p : Fin 4 → ℕ) (Y : Finset ι) (y : ι → ℕ)
    (mon : Monotone p) (lo : k < p 0) (tot : ∑ i, p i = 7*k)
    (hy : ∀ i ∈ Y, k < y i) (yn : 2 ≤ Y.card) (low : (∑ i ∈ Y, y i) < 6*k)
    (law : ∀ T ⊆ Y, ∀ U : Finset (Fin 4), (∑ i ∈ T, y i) < ∑ j ∈ U, p j →
        7*k + (∑ i ∈ T, y i) ≤ (∑ i ∈ Y, y i) + ∑ j ∈ U, p j)
    (demand : ∀ (v : ℕ → ℕ) (d : ℕ), (∀ a : ι → ℕ, (∑ i, a i) < 6*k → (∑ i, v (a i)) ≤ d) →
        d < (∑ j, v (p j)) →
        ∃ (S : Finset ι) (x : ι → ℕ) (g : ℕ),
          (∀ i ∈ S, k < x i) ∧ (∑ i ∈ S, x i) + g = 7*k ∧ g ≤ p 0 ∧
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j < 6*k) ∧
          (∀ T ⊆ S, ∀ U : Finset (Fin 4), (∑ i ∈ T, x i) < ∑ j ∈ U, p j →
            (∑ i ∈ T, x i) + g ≤ ∑ j ∈ U, p j) ∧
          (p 0 + g ≤ 2*k → ∀ T ⊆ S, ∀ U ⊆ Y, (∑ i ∈ U, y i) < (∑ j ∈ T, x j) →
            (∑ j ∈ S, x j) + (∑ i ∈ U, y i) ≤ (∑ t ∈ Y, y t) + ∑ j ∈ T, x j) ∧
          (6*k ≤ ∑ j ∈ S, x j → ∀ (f : Fin 4 → Fin 3) (l m : ι → Fin 3),
            let R (z : Fin 3) := (∑ j, if f j = z then p j else 0) +
              (∑ j ∈ S, if l j = z then x j else 0) + ∑ j ∈ Y, if m j = z then y j else 0
            (7*k)^2 + (∑ j ∈ S, x j)^2 + (∑ j ∈ Y, y j)^2 <
              (∑ z, (R z)^2) + 2*(p 0-k)*(6*k-∑ j ∈ Y, y j)) ∧
          (∑ i ∈ S, v (x i)) < d)
    (gap : p 2+k < p 3) (rng : 7*p 3 < 22*k) (noc : p 2 ≤ p 1+k) : False := by
  rcases lt_or_ge (4*p 1) (5*k) with group|group
  · obtain ⟨v,col,score⟩ := prices_A (ι:=ι) k hk
    obtain ⟨paid,pay⟩ := middle_charge_A p mon lo tot gap rng group v score
    obtain ⟨n,X,R,W,t,w,bt,tp,l,pt,ini,m,pa,amt,near,ytest,against,comp,tests,bad⟩ :=
      deficit_row p Y y mon lo tot hy yn low law demand v 12 col paid
    have high := middle_high p X mon lo tot gap rng ini m amt near.1 against v 3 pay bad
    obtain ⟨lower,upper⟩ := middle_size X hk ini pa amt high near.2 v 12
      (fun x hx => (pay x hx).2.2.2) bad
    have strict : n ≤ 5 := by
      have le := sum_le_sum (s:=univ) (fun i _ => (score _ (ini i)).1)
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at le
      omega
    interval_cases n
    · exact middle_case_A3 p X R W t w mon lo tot bt tp l pt ini m pa amt near
        ytest against comp tests hk gap rng group noc high v score bad
    · exact middle_case_A4 p X R W t w mon lo tot bt tp l pt ini m pa amt near
        ytest against comp tests hk gap rng group noc high v score bad
    · exact middle_case_A5 p X R W t w mon lo tot bt tp l pt ini m pa amt near
        ytest against comp tests hk gap rng group noc high v score bad
  · obtain ⟨v,col,score⟩ := prices_B (ι:=ι) k hk
    obtain ⟨paid,pay⟩ := middle_charge_B p mon lo tot gap rng group v score
    obtain ⟨n,X,R,W,t,w,bt,tp,l,pt,ini,m,pa,amt,near,ytest,against,comp,tests,bad⟩ :=
      deficit_row p Y y mon lo tot hy yn low law demand v 24 col paid
    have high := middle_high p X mon lo tot gap rng ini m amt near.1 against v 6 pay bad
    obtain ⟨lower,upper⟩ := middle_size X hk ini pa amt high near.2 v 24
      (fun x hx => (pay x hx).2.2.2) bad
    interval_cases n
    · exact middle_case_B3 p X R W t w mon lo tot bt tp l pt ini m pa amt near
        ytest against comp tests hk gap rng group noc high v score bad
    · exact middle_case_B4 p X R W t w mon lo tot bt tp l pt ini m pa amt near
        ytest against comp tests hk gap rng group noc high v score bad
    · exact middle_case_B5 p X R W t w mon lo tot bt tp l pt ini m pa amt near
        ytest against comp tests hk gap rng group noc high v score bad
    · exact middle_case_B6 p X R W t w mon lo tot bt tp l pt ini m pa amt near
        ytest against comp tests hk gap rng group noc high

end PeakRows

theorem OMA.solution : OMA.R_mo_249345_c2_R1.H4 := by
  intro m k b A R C S hk hc hm hb _ _ pr move _ hp _ lo hi
  by_contra! ho
  have pair : ∀ i, b ≠ i → ∀ j l, j ≠ l → A i j + A i l < 6*k := by
    intro i ne j l jl
    have := pr i ne j l jl
    have := hc j
    have := hc l
    omega
  have num := PeakRows.only_four A b hk hc hm hb hp pair lo hi ho
  obtain ⟨p,Y,y,mon,gt,tot,hy,yn,low,law,demand⟩ :=
    PeakRows.profile_four A b hk hc hm hb hp num move pair ho
  have dis := PeakRows.balance_done hk p Y y mon gt tot hy yn low law demand
  obtain ⟨noc,rng⟩ := PeakRows.unit_result hk p Y y mon gt tot hy yn low law demand
  exact PeakRows.middle_done hk p Y y mon gt tot hy yn low law demand (by omega) rng noc
