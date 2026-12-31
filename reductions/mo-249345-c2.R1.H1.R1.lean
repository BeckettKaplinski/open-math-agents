import OMAReductions.R_mo_249345_c2_R1

-- Credit: @PythonProgrammer77
-- Source: https://mathoverflow.net/questions/249345
-- Source: https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers
-- for the core idea of retaining jobs at least the load spread.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7add731f5e23f2ed39020f0a85b0074bdc9d056/reductions/mo-249345-c2.R1.lean
-- for @nikcron's common refinement and exchange framework.

/-!
# The small job of a peak pair

Work in the parent normalization with capacity strictly below 6k.
In any counterexample the peak row consists of a job of size s ≤ 2k
and the rest h ≥ 5k. Write D for the difference between 7k and the
least row load. Remove all jobs strictly smaller than D from each row.

The proof first rules out a split of any remaining row into parts
strictly below s and h. If a split exists, put back removed jobs
while respecting the strict bounds. At most one positive job can be
left over, and a three-machine exchange disposes of it.

Count a job of size at least h four times, one in [s,h) twice, and
one in [D,s) once. Every row contributes at least four units, the
peak at least six. A column with more than four units cannot contain
an h-job, so its counts at thresholds D and s add up to at least five.
This forces three retained jobs in some column and D < 2k.

If there is no column with three s-jobs, repeat the count with the
lower threshold raised from D to s. Some row necessarily falls below
four units. This row has at most one s-job, at least two jobs in [D,s)
and retained mass at least h+D > 6k. The two remaining hypotheses
separate this obstruction from a column containing three s-jobs.
-/

open Finset
namespace OMA.R_mo_249345_c2_R1_H1_R1
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A small partition and any remaining work can be routed to three rows.
The other rows retain their assignments. -/
lemma three_cost (A : ι → ι → ℕ)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    (b u w j : ι) (bu : b ≠ u) (bw : b ≠ w)
    {s h : ℕ} (sj : A b j = s) (hb : ∑ l, A b l = h+s)
    (P Q T : Finset ι) (dp : Disjoint P Q) (dt : Disjoint (P ∪ Q) T)
    (all : P ∪ Q ∪ T = univ)
    (same : u = w → ∑ l ∈ T, A u l = 0) :
    (h+s)^2 + (∑ l, A u l)^2 + (∑ l, A w l)^2 ≤
      (h+∑ l ∈ P, A u l)^2 + (s+∑ l ∈ Q, A u l)^2 +
      ((∑ l, A w l)+∑ l ∈ T, A u l)^2 := by
  let g (l : ι) := if l ∈ P then b else if l ∈ Q then u else w
  let f (i l : ι) := if i = b then (if l = j then u else b) else
    if i = u then g l else i
  let R (i : ι) := ∑ l, A i l
  let V (y : ι) := ∑ i, ∑ l, if f i l = y then A i l else 0
  let x := ∑ l ∈ P, A u l
  let z := ∑ l ∈ Q, A u l
  let e := ∑ l ∈ T, A u l
  have rb (y : ι) : (∑ l, if f b l = y then A b l else 0) =
      (if u = y then s else 0) + (if b = y then h else 0) := by
    have hh : ∑ l ∈ univ.erase j, A b l = h := by
      rw [← add_sum_erase _ _ (mem_univ j),sj] at hb
      omega
    rw [← add_sum_erase _ _ (mem_univ j),sj]
    simp only [f,if_pos rfl]
    congr 1
    by_cases a : b = y
    · rw [if_pos a,← hh]
      exact sum_congr rfl fun l hl => by simp [(mem_erase.mp hl).1,a]
    · rw [if_neg a]
      exact sum_eq_zero fun l hl => by simp [(mem_erase.mp hl).1,a]
  have ru (y : ι) : (∑ l, if f u l = y then A u l else 0) =
      (if b = y then x else 0) + (if u = y then z else 0) +
        (if w = y then e else 0) := by
    rw [← all,sum_union dt,sum_union dp]
    unfold x z e
    have part (S : Finset ι) (a : ι) (hs : ∀ l ∈ S, g l = a) :
        (∑ l ∈ S, if f u l = y then A u l else 0) =
        (if a = y then ∑ l ∈ S, A u l else 0) := by
      by_cases h : a = y
      · rw [if_pos h]
        exact sum_congr rfl fun l hl => by simp [f,bu.symm,hs l hl,h]
      · rw [if_neg h]
        exact sum_eq_zero fun l hl => by simp [f,bu.symm,hs l hl,h]
    rw [part P b (fun l hl => by simp [g,hl]),
      part Q u (fun l hl => by simp [g,hl,disjoint_left.mp dp.symm hl]),
      part T w (fun l hl => by
        have ht := disjoint_left.mp dt.symm hl
        simp only [mem_union,not_or] at ht
        simp [g,ht.1,ht.2])]
  have vu (y : ι) : V y =
      (if u = y then s else 0) + (if b = y then h else 0) +
        ((if b = y then x else 0) + (if u = y then z else 0) + (if w = y then e else 0)) +
        (if y ≠ b ∧ y ≠ u then R y else 0) := by
    unfold V
    rw [← add_sum_erase _ _ (mem_univ b),rb,
      ← add_sum_erase _ _ (mem_erase.mpr ⟨bu.symm,mem_univ _⟩),ru,← add_assoc]
    congr 1
    calc
      _ = ∑ i ∈ (univ.erase b).erase u, if i = y then R i else 0 := by
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨iu,ib⟩ := mem_erase.mp hi
        simp [f,iu,(mem_erase.mp ib).1,R,sum_ite_irrel]
      _ = _ := by simp [sum_ite_eq', and_comm]
  have point (y : ι) :
      V y ^ 2 + (if b = y then (h+s)^2 else 0) + (if u = y then R u ^2 else 0) +
      (if w = y then R w ^2 else 0) =
      R y ^2 + (if b = y then (h+x)^2 else 0) + (if u = y then (s+z)^2 else 0) +
      (if w = y then (R w + e)^2 else 0) := by
    have r : R b = h+s := hb
    rw [vu]
    by_cases a : b = y
    · subst y
      simp [bu.symm,bw.symm,r,add_comm]
    by_cases c : u = y
    · subst y
      by_cases d : w = u
      · have ee : e = 0 := same d.symm
        subst w
        simp [bu,ee,add_comm]
      · simp [bu,d,add_comm]
    by_cases d : w = y
    · subst y
      simp [a,c,Ne.symm a,Ne.symm c,add_comm]
    · simp [a,c,d,Ne.symm a,Ne.symm c]
  have eq := sum_congr (s₁ := univ) rfl (fun i _ => point i)
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true] at eq
  have opt : (∑ i, R i ^2) ≤ ∑ i, V i ^2 := ho f
  change (h+s)^2 + R u ^2 + R w ^2 ≤ (h+x)^2 + (s+z)^2 + (R w + e)^2
  omega

/-- Restore as many small jobs as possible, keeping each bin strictly below
its budget. The remainder no longer fits on either side. -/
lemma fill (a : ι → ℕ) (s h : ℕ) (T : Finset ι) :
    ∀ P Q : Finset ι, Disjoint P Q → Disjoint (P ∪ Q) T → P ∪ Q ∪ T = univ →
    (∑ l ∈ P, a l) < s → (∑ l ∈ Q, a l) < h →
    ∃ U V E : Finset ι, E ⊆ T ∧ Disjoint U V ∧ Disjoint (U ∪ V) E ∧ U ∪ V ∪ E = univ ∧
      (∑ l ∈ U, a l) < s ∧ (∑ l ∈ V, a l) < h ∧
      ∀ l ∈ E, s ≤ (∑ l ∈ U, a l) + a l ∧ h ≤ (∑ l ∈ V, a l) + a l := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro P Q dp dt all xp yq
    by_cases fit : ∀ l ∈ T, s ≤ (∑ l ∈ P, a l) + a l ∧ h ≤ (∑ l ∈ Q, a l) + a l
    · exact ⟨P,Q,T,Subset.rfl,dp,dt,all,xp,yq,fit⟩
    push Not at fit
    obtain ⟨l,hl,bad⟩ := fit
    have step := ih (T.erase l) (erase_ssubset hl)
    obtain ⟨hp,hq⟩ : l ∉ P ∧ l ∉ Q := by
      simpa using disjoint_left.mp dt.symm hl
    have ex : ∀ a : ι, a ∈ P ∨ a ∈ Q ∨ a ∈ T := by
      intro a
      have mem : a ∈ P ∪ Q ∪ T := all.symm ▸ mem_univ a
      simpa [or_assoc] using mem
    by_cases c : (∑ r ∈ P, a r) + a l < s
    · obtain ⟨U,V,E,sub,ans⟩ := step (insert l P) Q
        (by simp [hq,dp]) (by simp only [disjoint_left] at *; grind)
        (by ext; grind) (by rw [sum_insert hp,add_comm]; exact c) yq
      exact ⟨U,V,E,sub.trans (erase_subset _ _),ans⟩
    · obtain ⟨U,V,E,sub,ans⟩ := step P (insert l Q)
        (by simp [hp,dp]) (by simp only [disjoint_left] at *; grind)
        (by ext; grind) xp (by rw [sum_insert hq,add_comm]; omega)
      exact ⟨U,V,E,sub.trans (erase_subset _ _),ans⟩

omit [Fintype ι] in
lemma two_entries (a : ι → ℕ) (S : Finset ι) {i j : ι}
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    a i + a j ≤ ∑ l ∈ S, a l := by
  have hh : ({i,j} : Finset ι) ⊆ S := by intro v hv; simp only [mem_insert,mem_singleton] at hv; rcases hv with rfl|rfl <;> assumption
  simpa [hne] using Finset.sum_le_sum_of_subset (f := a) hh

/-- If the retained jobs fit into the two open budgets, we can strictly
reduce the objective by exchanging with the peak row and the lightest row. -/
lemma core (A : ι → ι → ℕ)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    (b u w j : ι) (bu : b ≠ u) (bw : b ≠ w)
    {s h D : ℕ} (sj : A b j = s) (hb : ∑ l, A b l = h+s)
    (spread : (∑ l, A w l)+D = h+s)
    (mv : ∀ l, 0 < A u l → (∑ r, A u r) ≤ (∑ r, A w r) + A u l)
    (F : Finset ι) (sub : F ⊆ univ.filter fun l => D ≤ A u l)
    (lt : (∑ l ∈ F, A u l) < s) :
    h ≤ ∑ l ∈ (univ.filter fun l => D ≤ A u l) \ F, A u l := by
  by_contra! too
  let S := univ.filter fun l => D ≤ A u l
  have ss : F ∪ (S \ F) = S := union_sdiff_of_subset sub
  obtain ⟨P,Q,T,tt,dp,dt,all,xs,yh,stuck⟩ :=
    fill (A u) s h (univ \ S) F (S \ F) (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi)
      (by rw [ss]; exact (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi)) (by rw [ss]; simp) lt too
  let x := ∑ l ∈ P, A u l
  let y := ∑ l ∈ Q, A u l
  let e := ∑ l ∈ T, A u l
  let L := ∑ l, A w l
  have mass : (∑ l, A u l) = x+y+e := by
    rw [← all,sum_union dt,sum_union dp]
  have rem : e = 0 ∨ (0 < e ∧ L+e < h+s ∧ s ≤ x+e ∧ h ≤ y+e) := by
    rcases T.eq_empty_or_nonempty with emp|⟨l,hl⟩
    · left; simp [e,emp]
    have al : A u l < D := by simpa [S] using (mem_sdiff.mp (tt hl)).2
    obtain ⟨xl,yl⟩ := stuck l hl
    have pos : 0 < A u l := by omega
    have small := mv l pos
    have sing : T = {l} := by
      ext r
      rw [mem_singleton]
      refine ⟨fun hr => ?_,fun eq => eq.symm ▸ hl⟩
      by_contra ne
      have bd : A u r + A u l ≤ e := two_entries (A u) T hr hl ne
      have yr := (stuck r hr).2
      unfold x y at mass
      omega
    right
    have et : e = A u l := by simp [e,sing]
    unfold x y L
    omega
  have same : u = w → e = 0 := by
    intro eq
    have ul : (∑ l, A u l) = L := by rw [eq]
    omega
  have opt := three_cost A ho b u w j bu bw sj hb P Q T dp dt all same
  rw [mass] at opt
  change (h+s)^2 + (x+y+e)^2 + L^2 ≤ (h+x)^2 + (s+y)^2 + (L+e)^2 at opt
  change x < s at xs
  change y < h at yh
  rcases rem with z|⟨pos,low,hx,hy⟩
  · rw [z] at opt
    zify at opt xs yh
    nlinarith only [opt,mul_pos (sub_pos.mpr xs) (sub_pos.mpr yh)]
  · zify at opt pos low hx hy
    nlinarith only [opt,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
      mul_pos pos (sub_pos.mpr low)]

omit [DecidableEq ι] in
/-- Simple lower and upper estimates for thresholded rows. -/
lemma threshold (a : ι → ℕ) (d : ℕ) :
    (univ.filter fun t => d ≤ a t).card * d ≤ ∑ t, a t := by
  let S := univ.filter fun t => d ≤ a t
  calc
    _ = ∑ _t ∈ S, d := by simp [S]
    _ ≤ ∑ t ∈ S, a t := sum_le_sum fun t ht => (mem_filter.mp ht).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ S)

/-- Give four units to a job at least h, two to a job in [s,h),
one to a job in [D,s), and none to smaller jobs. -/
lemma row_credit (a : ι → ℕ) (D s h : ℕ) (ds : D ≤ s) (sh : 2*s < h)
    (hs : 0 < s)
    (nosp : ∀ F : Finset ι, F ⊆ univ.filter (fun l => D ≤ a l) →
      (∑ l ∈ F, a l) < s → h ≤ ∑ l ∈ (univ.filter fun r => D ≤ a r) \ F, a l) :
    4 ≤ (univ.filter fun l => D ≤ a l).card + (univ.filter fun l => s ≤ a l).card +
      2*(univ.filter fun l => h ≤ a l).card := by
  let P := univ.filter fun l => D ≤ a l
  let Q := univ.filter fun l => s ≤ a l
  let U := univ.filter fun l => h ≤ a l
  change 4 ≤ P.card + Q.card + 2*U.card
  have qp : Q ⊆ P := fun l hl =>
    mem_filter.mpr ⟨mem_univ l,ds.trans (mem_filter.mp hl).2⟩
  have uq : U ⊆ Q := fun l hl =>
    mem_filter.mpr ⟨mem_univ l,le_trans (by omega : s ≤ h) (mem_filter.mp hl).2⟩
  have m : h ≤ ∑ l ∈ P, a l := by
    simpa [P] using nosp ∅ (empty_subset _) (by simpa)
  by_contra! low
  have u0 : U.card = 0 := by
    have := card_le_card qp
    have := card_le_card uq
    omega
  have need (S : Finset ι) (ms : h ≤ ∑ l ∈ S, a l) : 2 ≤ S.card := by
    by_contra! few
    have small : ∀ l, a l < h := by
      intro l
      by_contra! hh
      exact (by omega : ¬ 0 < U.card) (card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)
    rcases S.eq_empty_or_nonempty with he|⟨l,hl⟩
    · simp [he] at ms; omega
    · have he : S = {l} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hl)
        (by simp; omega) |>.symm
      simp [he] at ms
      exact (small l).not_ge ms
  have pc := need P m
  have pn : ¬ P ⊆ Q := fun sub => by have := card_le_card sub; omega
  obtain ⟨l,lp,lq⟩ := not_subset.mp pn
  have ls : a l < s := by simpa [Q] using lq
  have rem : h ≤ ∑ r ∈ P \ {l}, a r :=
    nosp {l} (singleton_subset_iff.mpr lp) (by simpa)
  have nr := need _ rem
  have card : (P \ {l}).card + 1 = P.card := by
    simpa using card_sdiff_add_card_eq_card (singleton_subset_iff.mpr lp)
  have q0 : Q.card = 0 := by omega
  have small : ∀ r, a r < s := by
    intro r
    by_contra! hh
    exact (by omega : ¬ 0 < Q.card) (card_pos.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)
  have bd : (∑ r ∈ P \ {l}, a r) ≤ 2*s := by
    have eq : (P \ {l}).card = 2 := by omega
    exact (sum_le_sum (s := P \ {l}) (fun r _ => (small r).le)).trans_eq
      (by simp [eq])
  omega

omit [DecidableEq ι] in
lemma double_cards (A : ι → ι → ℕ) (d : ℕ) :
    (∑ i, (univ.filter fun j => d ≤ A i j).card) =
    ∑ j, (univ.filter fun i => d ≤ A i j).card := by
  simp only [card_filter]
  rw [sum_comm]

lemma crowded (a : ι → ℕ) (k D s h : ℕ)
    (cap : (∑ l, a l) < 6*k) (d : k < D) (ds : D ≤ s) (sh : s ≤ h) (hk : 5*k ≤ h)
    (credit : 5 ≤ (univ.filter fun l => D ≤ a l).card +
      (univ.filter fun l => s ≤ a l).card + 2*(univ.filter fun l => h ≤ a l).card) :
    5 ≤ (univ.filter fun l => D ≤ a l).card + (univ.filter fun l => s ≤ a l).card := by
  let P := univ.filter fun l => D ≤ a l
  let Q := univ.filter fun l => s ≤ a l
  let U := univ.filter fun l => h ≤ a l
  change 5 ≤ P.card + Q.card + 2*U.card at credit
  have qp : Q ⊆ P := fun l hl =>
    mem_filter.mpr ⟨mem_univ l,ds.trans (mem_filter.mp hl).2⟩
  have uq : U ⊆ Q := fun l hl =>
    mem_filter.mpr ⟨mem_univ l,sh.trans (mem_filter.mp hl).2⟩
  rcases U.eq_empty_or_nonempty with empty|⟨i,hi⟩
  · change 5 ≤ P.card + Q.card
    simp only [empty,card_empty] at credit
    omega
  have hh : h ≤ a i := (mem_filter.mp hi).2
  have single : P ⊆ {i} := by
    intro r hr
    rw [mem_singleton]
    by_contra ne
    have rr : D ≤ a r := (mem_filter.mp hr).2
    have ub := two_entries a univ (mem_univ r) (mem_univ i) ne
    omega
  have pc := card_le_card single
  rw [card_singleton] at pc
  have := card_le_card qp
  have := card_le_card uq
  omega

/-- Double count the credits. The strict surplus of the peak row forces
excess in at least one column, which then cannot contain any h-job. -/
lemma excess (A : ι → ι → ℕ) (b : ι) (k D s h : ℕ)
    (cap : ∀ j, (∑ i, A i j) < 6*k) (d : k < D) (ds : D ≤ s)
    (sh : s ≤ h) (hk : 5*k ≤ h)
    (rows : ∀ i, 4 ≤ (univ.filter fun l => D ≤ A i l).card +
      (univ.filter fun l => s ≤ A i l).card + 2*(univ.filter fun l => h ≤ A i l).card)
    (peak : 4 < (univ.filter fun l => D ≤ A b l).card +
      (univ.filter fun l => s ≤ A b l).card + 2*(univ.filter fun l => h ≤ A b l).card) :
    ∃ j, 5 ≤ (univ.filter fun i => D ≤ A i j).card +
      (univ.filter fun i => s ≤ A i j).card := by
  have more := sum_lt_sum (s := univ) (f := fun _ => (4:ℕ))
    (fun i _ => rows i) ⟨b,mem_univ b,peak⟩
  simp only [sum_add_distrib,← mul_sum,double_cards A] at more
  by_contra! bad
  have le (j : ι) :
      (univ.filter fun i => D ≤ A i j).card + (univ.filter fun i => s ≤ A i j).card +
        2*(univ.filter fun i => h ≤ A i j).card ≤ 4 := by
    by_contra! n
    exact (bad j).not_ge (crowded (fun i => A i j) k D s h (cap j) d ds sh hk n)
  have back := sum_le_sum (s := univ) (fun i _ => le i)
  simp only [sum_add_distrib,← mul_sum] at back
  exact more.not_ge back

/-- A row with too few s-jobs necessarily has at least two retained
jobs strictly below s, and retains more mass than a whole column. -/
lemma exceptional (a : ι → ℕ) (D s h : ℕ) (ds : D ≤ s) (sh : 2*s < h)
    (hs : 0 < s)
    (nosp : ∀ F : Finset ι, F ⊆ univ.filter (fun l => D ≤ a l) →
      (∑ l ∈ F, a l) < s → h ≤ ∑ l ∈ (univ.filter fun r => D ≤ a r) \ F, a l)
    (low : (univ.filter fun l => s ≤ a l).card + (univ.filter fun l => s ≤ a l).card +
      2*(univ.filter fun l => h ≤ a l).card < 4) :
    (univ.filter fun l => s ≤ a l).card ≤ 1 ∧ (∀ l, a l < h) ∧
    2 + (univ.filter fun l => s ≤ a l).card ≤ (univ.filter fun l => D ≤ a l).card ∧
    h+D ≤ (∑ l ∈ univ.filter (fun r => D ≤ a r), a l) ∧ D < s := by
  let P := univ.filter fun l => D ≤ a l
  let Q := univ.filter fun l => s ≤ a l
  let U := univ.filter fun l => h ≤ a l
  have uq : U ⊆ Q := fun l hl =>
    mem_filter.mpr ⟨mem_univ l,le_trans (by omega : s ≤ h) (mem_filter.mp hl).2⟩
  have many := row_credit a D s h ds sh hs nosp
  change Q.card + Q.card + 2*U.card < 4 at low
  change 4 ≤ P.card + Q.card + 2*U.card at many
  have := card_le_card uq
  have few : ∀ l, a l < h := by
    intro l
    by_contra! hh
    exact (by omega : ¬ 0 < U.card) (card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)
  have pn : ¬ P ⊆ Q := fun sub => by have := card_le_card sub; omega
  obtain ⟨l,lp,lq⟩ := not_subset.mp pn
  have ls : a l < s := by simpa [Q] using lq
  have ld : D ≤ a l := (mem_filter.mp lp).2
  have rem : h ≤ ∑ r ∈ P \ {l}, a r :=
    nosp {l} (singleton_subset_iff.mpr lp) (by simpa)
  refine ⟨show Q.card ≤ 1 by omega,few,show 2 + Q.card ≤ P.card by omega,?_,by omega⟩
  change h+D ≤ ∑ r ∈ P, a r
  rw [← sum_sdiff (singleton_subset_iff.mpr lp),sum_singleton]
  omega

/-- At least three jobs of size ≥ s share one comparison column. -/
def H1 : Prop :=
  ∀ (m k : ℕ) (b : Fin (m+1)) (A : Fin (m+1) → Fin (m+1) → ℕ),
    let R i := ∑ j, A i j
    let C j := ∑ i, A i j
    let S i := univ.filter fun j => 0 < A i j
    0 < k → (∀ j, C j < 6*k) → (∀ i, R i ≤ 7*k) → R b = 7*k →
    (∀ i j l, j ≠ l → 0 < A i j → 0 < A i l → 6*k ≤ C l + A i j) →
    (∀ u, b ≠ u → ∀ g : Fin m → Fin (m+1) → Fin m,
      ∃ y, 6*k ≤ ∑ i, ∑ j, if g i j = y then A (u.succAbove i) j else 0) →
    (∀ i, b ≠ i → ∀ j l, j ≠ l →
      A i j + A i l + (6*k - C j) + (6*k - C l) ≤ 6*k) →
    (∀ i u j, 0 < A i j → R i ≤ R u + A i j) →
    (∀ i u, i ≠ u → ∀ j l, A u l < A i j → R i + A u l ≤ R u + A i j) →
    (∀ j, 0 < A b j → k < A b j) → (∃ i, b ≠ i ∧ 3 ≤ (S i).card) →
    (S b).card = 2 → (∃ j, 0 < A b j ∧ A b j ≤ 2*k) →
    ∀ (s h D : ℕ) (w j : Fin (m+1)),
    let P i := univ.filter fun t => D ≤ A i t
    let _Q i := univ.filter fun t => s ≤ A i t
    let B t := univ.filter fun i => D ≤ A i t
    let G t := univ.filter fun i => s ≤ A i t
    A b j = s → h + s = 7*k → s ≤ 2*k → k < D → D ≤ s → D < 2*k →
    R w + D = 7*k → (∀ i, R w ≤ R i) →
    (∀ i, b ≠ i → ∀ F : Finset (Fin (m+1)), F ⊆ P i → (∑ l ∈ F, A i l) < s →
      h ≤ ∑ l ∈ P i \ F, A i l) →
    (∀ i, (P i).card ≤ 6) → (∀ t, (B t).card ≤ 5) →
    s < 2*k → (∃ t, 3 ≤ (G t).card) →
    ∃ f : Fin (m+1) → Fin (m+1) → Fin (m+1),
      (∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2) < ∑ i, (R i)^2

/-- At most two such jobs fit together. A row with very few of them has retained
mass exceeding the column capacity, and a column has excess threshold counts. -/
def H2 : Prop :=
  ∀ (m k : ℕ) (b : Fin (m+1)) (A : Fin (m+1) → Fin (m+1) → ℕ),
    let R i := ∑ j, A i j
    let C j := ∑ i, A i j
    let S i := univ.filter fun j => 0 < A i j
    0 < k → (∀ j, C j < 6*k) → (∀ i, R i ≤ 7*k) → R b = 7*k →
    (∀ i j l, j ≠ l → 0 < A i j → 0 < A i l → 6*k ≤ C l + A i j) →
    (∀ u, b ≠ u → ∀ g : Fin m → Fin (m+1) → Fin m,
      ∃ y, 6*k ≤ ∑ i, ∑ j, if g i j = y then A (u.succAbove i) j else 0) →
    (∀ i, b ≠ i → ∀ j l, j ≠ l →
      A i j + A i l + (6*k - C j) + (6*k - C l) ≤ 6*k) →
    (∀ i u j, 0 < A i j → R i ≤ R u + A i j) →
    (∀ i u, i ≠ u → ∀ j l, A u l < A i j → R i + A u l ≤ R u + A i j) →
    (∀ j, 0 < A b j → k < A b j) → (∃ i, b ≠ i ∧ 3 ≤ (S i).card) →
    (S b).card = 2 → (∃ j, 0 < A b j ∧ A b j ≤ 2*k) →
    ∀ (s h D : ℕ) (w j : Fin (m+1)),
    let P i := univ.filter fun t => D ≤ A i t
    let Q i := univ.filter fun t => s ≤ A i t
    let B t := univ.filter fun i => D ≤ A i t
    let G t := univ.filter fun i => s ≤ A i t
    A b j = s → h + s = 7*k → s ≤ 2*k → k < D → D ≤ s → D < 2*k →
    R w + D = 7*k → (∀ i, R w ≤ R i) →
    (∀ i, b ≠ i → ∀ F : Finset (Fin (m+1)), F ⊆ P i → (∑ l ∈ F, A i l) < s →
      h ≤ ∑ l ∈ P i \ F, A i l) →
    (∀ i, (P i).card ≤ 6) → (∀ t, (B t).card ≤ 5) →
    D < s → (∀ t, (G t).card ≤ 2) →
    (∃ t, 5 ≤ (B t).card + (G t).card) →
    (∃ i, b ≠ i ∧ (Q i).card ≤ 1 ∧ (∀ l, A i l < h) ∧
      2 + (Q i).card ≤ (P i).card ∧ h+D ≤ ∑ l ∈ P i, A i l) →
    ∃ f : Fin (m+1) → Fin (m+1) → Fin (m+1),
      (∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2) < ∑ i, (R i)^2

lemma peak_other (a : ι → ℕ) (j : ι) (pos : 0 < a j)
    (pair : (univ.filter fun l => 0 < a l).card = 2) :
    ∃ l, l ≠ j ∧ ∑ r, a r = a l + a j := by
  obtain ⟨p,q,pq,h⟩ := card_eq_two.mp pair
  have m : j ∈ ({p,q} : Finset ι) := h ▸ mem_filter.mpr ⟨mem_univ j,pos⟩
  have e := OMA.R_mo_249345_c2_R1.sum_two a pq (le_of_eq h)
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · exact ⟨q,pq.symm,by rw [e,add_comm]⟩
  · exact ⟨p,pq,e⟩

theorem main : H1 → H2 → OMA.R_mo_249345_c2_R1.H1 := by
  intro tr ex m k b A R C S hk hc hr hb comp erase cols mv sw big mix hp small
  change ∀ j, C j < 6*k at hc
  change ∀ i, R i ≤ 7*k at hr
  change R b = 7*k at hb
  obtain ⟨j,spos,smax⟩ := small
  obtain ⟨l,ne,tot⟩ := peak_other (A b) j spos hp
  let s := A b j
  let h := A b l
  change R b = h+s at tot
  change s ≤ 2*k at smax
  change 0 < s at spos
  have hs : h+s = 7*k := tot.symm.trans hb
  have hlarge : 5*k ≤ h := by omega
  have sh : 2*s < h := by omega
  obtain ⟨w,_,minimum⟩ := exists_min_image univ R univ_nonempty
  have hmin (i) : R w ≤ R i := minimum i (mem_univ _)
  have lw : R w < 6*k := by
    by_contra! ge
    have u := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => (hc i).trans_le (ge.trans (hmin i)))
    unfold C R at u
    exact u.ne (sum_comm)
  let D := 7*k - R w
  have kd : k < D := by unfold D; omega
  have ws : R w + D = 7*k := by unfold D; omega
  have bw : b ≠ w := by rintro rfl; omega
  have ds : D ≤ s := by
    have x : R b ≤ R w + s := mv b w j spos
    omega
  let P (i : Fin (m+1)) := univ.filter fun t => D ≤ A i t
  let Q (i : Fin (m+1)) := univ.filter fun t => s ≤ A i t
  let U (i : Fin (m+1)) := univ.filter fun t => h ≤ A i t
  let B (t : Fin (m+1)) := univ.filter fun i => D ≤ A i t
  let G (t : Fin (m+1)) := univ.filter fun i => s ≤ A i t
  have pq : 2 ≤ (Q b).card := by
    have sub : ({l,j} : Finset (Fin (m+1))) ⊆ Q b := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases ht with rfl|rfl
      · exact show s ≤ h by omega
      · exact le_rfl
    simpa [ne] using card_le_card sub
  have pp : (Q b).card ≤ (P b).card := card_le_card fun t ht =>
    mem_filter.mpr ⟨mem_univ t,ds.trans (mem_filter.mp ht).2⟩
  have pu : 0 < (U b).card := card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_univ l,le_rfl⟩⟩
  by_contra! ho
  have nosp (i : Fin (m+1)) (bi : b ≠ i) (F : Finset (Fin (m+1))) (sub : F ⊆ P i)
      (lt : (∑ t ∈ F, A i t) < s) : h ≤ ∑ t ∈ P i \ F, A i t :=
    core A ho b i w j bi bw rfl tot (ws.trans hs.symm) (mv i w) F sub lt
  have credit (i : Fin (m+1)) : 4 ≤ (P i).card + (Q i).card + 2*(U i).card := by
    by_cases bi : b = i
    · subst i; omega
    · exact row_credit (A i) D s h ds sh spos (nosp i bi)
  have ab : 4 < (P b).card + (Q b).card + 2*(U b).card := by omega
  have col : ∃ t, 5 ≤ (B t).card + (G t).card :=
    excess A b k D s h hc kd ds (by omega) hlarge credit ab
  have du : D < 2*k := by
    obtain ⟨t,ct⟩ := col
    have le : (G t).card ≤ (B t).card := card_le_card fun i hi =>
      mem_filter.mpr ⟨mem_univ i,ds.trans (mem_filter.mp hi).2⟩
    have lb := Nat.mul_le_mul_right D (show 3 ≤ (B t).card by omega)
    have ub : (B t).card * D < 6*k := (threshold (fun i => A i t) D).trans_lt (hc t)
    omega
  have ps (i) : (P i).card ≤ 6 := by
    by_contra! large
    have lb := Nat.mul_le_mul_right D (show 7 ≤ (P i).card from large)
    have ub : (P i).card * D ≤ 7*k := (threshold (A i) D).trans (hr i)
    omega
  have bs (t) : (B t).card ≤ 5 := by
    by_contra! large
    have lb := Nat.mul_le_mul_right D (show 6 ≤ (B t).card from large)
    have ub : (B t).card * D < 6*k := (threshold (fun i => A i t) D).trans_lt (hc t)
    omega
  have small : ∃ j, 0 < A b j ∧ A b j ≤ 2*k := ⟨j,spos,smax⟩
  by_cases triple : ∃ t, 3 ≤ (G t).card
  · have su : s < 2*k := by
      obtain ⟨t,ht⟩ := triple
      have lb := Nat.mul_le_mul_right s ht
      have ub : (G t).card * s < 6*k := (threshold (fun i => A i t) s).trans_lt (hc t)
      omega
    obtain ⟨f,lt⟩ := tr m k b A hk hc hr hb comp erase cols mv sw big mix hp small
      s h D w j rfl hs smax kd ds du ws hmin nosp ps bs su triple
    exact (ho f).not_gt lt
  push Not at triple
  have gc (t) : (G t).card ≤ 2 := by have := triple t; omega
  have low : ∃ i, (Q i).card + (Q i).card + 2*(U i).card < 4 := by
    by_contra! high
    have peak : 4 < (Q b).card + (Q b).card + 2*(U b).card := by omega
    obtain ⟨t,ht⟩ := excess A b k s s h hc (by omega) le_rfl (by omega) hlarge high peak
    change 5 ≤ (G t).card + (G t).card at ht
    have := gc t
    omega
  obtain ⟨i,lo⟩ := low
  have bi : b ≠ i := by rintro rfl; omega
  obtain ⟨few,sm,many,mass,ds'⟩ := exceptional (A i) D s h ds sh spos (nosp i bi) lo
  obtain ⟨f,lt⟩ := ex m k b A hk hc hr hb comp erase cols mv sw big mix hp small
    s h D w j rfl hs smax kd ds du ws hmin nosp ps bs ds' gc col ⟨i,bi,few,sm,many,mass⟩
  exact (ho f).not_gt lt

end OMA.R_mo_249345_c2_R1_H1_R1
