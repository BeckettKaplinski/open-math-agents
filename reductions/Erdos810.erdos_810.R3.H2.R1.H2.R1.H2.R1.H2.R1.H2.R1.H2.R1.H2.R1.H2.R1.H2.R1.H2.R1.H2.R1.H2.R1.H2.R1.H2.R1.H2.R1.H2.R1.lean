import OMAReductions.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @surjray
/-
# Erdős 810 by bounded alternating searches

Use two copies of the marks. A right mark is linked to a left mark if
the two form a forbidden diagonal crossing the column cut. Match any
subset D of the right copy injectively into the left copy along links.

Start at all unmatched left marks. In each round follow links to the
right, then matching edges back to the left. A free right mark is lost
the first time it is reached. Count each free right mark once at the
start and once for each round in which it remains unreached.

H1 gives a finite bound for an arbitrary search. It is proved below.
H2 asks for a lower bound on total survival through 2*K-1 rounds.
It remains open. The converse keeps the board and even works at all
depths with the same matching, using the earlier partial Hall lemma.
-/

namespace OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- One of the first h layers controls the entire survival sum.
Here E lists neighbors on the opposite copy and Z consists of free
right marks having no neighbor yet in the current left layer. -/
def H1 : Prop :=
  ∀ (X : Type) [DecidableEq X] (T : Finset X) (E : X → Finset X)
    (D : Finset X) (f : X → X) (h : ℕ),
    0 < h → D ⊆ T → Set.InjOn f ↑D → D.image f ⊆ T →
    (∀ x ∈ T, E x ⊆ T) →
    let step := fun S : Finset X => S ∪ (D ∩ S.biUnion E).image f
    let R := fun i : ℕ => step^[i] (T \ D.image f)
    let Z := fun i => T \ (D ∪ (R i).biUnion E)
    ∃ i < h, R i ⊆ T ∧
      (T \ D).card + (∑ j ∈ range h, (Z j).card) + h*((R i).biUnion E).card ≤ h*(R i).card + T.card

/-- All counts are integral. The matching may depend on the common
column cut and need not be maximum. A mark may be used once per copy. -/
def H2 : Prop :=
  ∃ K k : ℕ, 0 < K ∧ 0 < k ∧
    ∀ q : ℕ, k ≤ q →
    let n := 2*q
    ∃ (L : Fin n → Fin n → Fin n) (T : Finset (Fin n × Fin n))
      (D : (Fin n → Bool) → Finset (Fin n × Fin n))
      (f : (Fin n → Bool) → (Fin n × Fin n) → Fin n × Fin n),
      (∀ i, Function.Injective (L i)) ∧ (∀ j, Function.Injective (fun i => L i j)) ∧
      let E := fun (s : Fin n → Bool) (x : Fin n × Fin n) =>
        T.filter fun y => L x.1 x.2 = L y.1 y.2 ∧
          (x.1,y.2) ∈ T ∧ (y.1,x.2) ∈ T ∧ s x.2 ≠ s y.2
      (∀ s, D s ⊆ T ∧ Set.InjOn (f s) ↑(D s) ∧ ∀ x ∈ D s, f s x ∈ E s x) ∧
      let step := fun s (S : Finset (Fin n × Fin n)) =>
        S ∪ (D s ∩ S.biUnion (E s)).image (f s)
      let R := fun s (i : ℕ) => (step s)^[i] (T \ (D s).image (f s))
      2 * (Fintype.card (Fin n → Bool) * n^2) ≤
        ∑ s, ((T \ D s).card + ∑ i ∈ range (2*K-1), (T \ (D s ∪ (R s i).biUnion (E s))).card)

variable {X : Type} [DecidableEq X]

/-- Charge each first entry only once, even when searches overlap. -/
theorem account (r b z : ℕ → ℕ) (h t : ℕ) (pos : 0 < h)
    (stop : r h ≤ t) (gain : ∀ i < h, z i + b i ≤ r (i+1)) :
    ∃ i < h, r 0 + (∑ j ∈ range h, z j) + h*b i ≤ h*r i + t := by
  obtain ⟨j,hj,best⟩ := exists_max_image (range h)
    (fun i => (r i : ℤ) - b i) ⟨0,mem_range.mpr pos⟩
  have bound (m : ℕ) (hm : m ≤ h) :
      r 0 + (∑ i ∈ range m, z i) + m*b j ≤ m*r j + r m := by
    induction m with
    | zero => simp
    | succ i ih =>
      have e : i < h := hm
      have p := best i (mem_range.mpr e)
      have a := gain i e
      have b' := ih e.le
      rw [sum_range_succ,Nat.succ_mul,Nat.succ_mul]
      omega
  refine ⟨j,mem_range.mp hj,?_⟩
  have final := bound h le_rfl
  omega

theorem search : H1 := by
  intro X _ T E D f h pos sub inj inside host step R Z
  have inc (i : ℕ) : R (i+1) = R i ∪ (D ∩ (R i).biUnion E).image f :=
    Function.iterate_succ_apply' step i _
  have mono : Monotone R :=
    monotone_nat_of_le_succ fun i => by rw [inc]; exact subset_union_left
  have within (i : ℕ) : R i ⊆ T := by
    induction i with
    | zero => exact sdiff_subset
    | succ i ih =>
      rw [inc]
      exact union_subset ih ((image_mono f inter_subset_left).trans inside)
  have seeds : R 0 = T \ D.image f := rfl
  have balance : (R 0).card + D.card = T.card := by
    rw [seeds,← card_image_iff.mpr inj]
    exact card_sdiff_add_card_eq_card inside
  have start : (R 0).card = (T \ D).card := by
    have u := card_sdiff_add_card_eq_card sub
    omega
  have gain (i : ℕ) (_hi : i < h) :
      (Z i).card + ((R i).biUnion E).card ≤ (R (i+1)).card := by
    let B := (R i).biUnion E
    have bt : B ⊆ T := by
      intro y hy
      obtain ⟨x,hx,mem⟩ := mem_biUnion.mp hy
      exact host x (within i hx) mem
    have all : (Z i).card + (D ∪ B).card = T.card :=
      card_sdiff_add_card_eq_card (union_subset sub bt)
    have split := card_union_add_card_inter D B
    have part : (D ∩ B).image f ⊆ D.image f := image_mono f inter_subset_left
    have disj : Disjoint (R 0) ((D ∩ B).image f) := by
      rw [seeds]
      exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (part b)
    have next : R 0 ∪ (D ∩ B).image f ⊆ R (i+1) := by
      rw [inc]
      exact union_subset_union (mono (Nat.zero_le i)) (Subset.refl _)
    have low := card_le_card next
    rw [card_union_of_disjoint disj,card_image_iff.mpr
      (inj.mono (show (↑(D ∩ B) : Set X) ⊆ ↑D from fun _ a => (mem_inter.mp a).1))] at low
    change (Z i).card + B.card ≤ _
    omega
  obtain ⟨i,hi,v⟩ := account (fun i => (R i).card) (fun i => ((R i).biUnion E).card)
    (fun j => (Z j).card) h T.card pos (card_le_card (within h)) gain
  rw [start] at v
  exact ⟨i,hi,within i,v⟩

/-- Subtract the indicator of the neighborhood from the indicator
of the selected layer. A vertex in both contributes zero. -/
theorem layer_score (take : H1) (T : Finset X) (E : X → Finset X)
    (host : ∀ x ∈ T, E x ⊆ T)
    (sym : ∀ x ∈ T, ∀ y ∈ E x, x ∈ E y)
    (D : Finset X) (f : X → X) (h : ℕ) (pos : 0 < h)
    (sub : D ⊆ T) (inj : Set.InjOn f ↑D) (legal : ∀ x ∈ D, f x ∈ E x) :
    let step := fun S : Finset X => S ∪ (D ∩ S.biUnion E).image f
    let R := fun i : ℕ => step^[i] (T \ D.image f)
    let Z := fun i => T \ (D ∪ (R i).biUnion E)
    ∃ w : X → ℝ, (∀ x ∈ T, w x ≤ 1) ∧ (∀ x ∈ T, ∀ y ∈ E x, w x + w y ≤ 0) ∧
      (↑((T \ D).card + ∑ j ∈ range h, (Z j).card) : ℝ) ≤ h*(∑ x ∈ T, w x) + T.card := by
  intro step R Z
  have inside : D.image f ⊆ T := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact host y (sub hy) (legal y hy)
  obtain ⟨i,_,st,sz⟩ := take X T E D f h pos sub inj inside host
  let S := step^[i] (T \ D.image f)
  let B := S.biUnion E
  change S ⊆ T at st
  change (T \ D).card + (∑ j ∈ range h, (Z j).card) + h*B.card ≤ h*S.card + T.card at sz
  have bt : B ⊆ T := by
    intro y hy
    obtain ⟨x,hx,xy⟩ := mem_biUnion.mp hy
    exact host x (st hx) xy
  let I (A : Finset X) (x : X) : ℝ := if x ∈ A then 1 else 0
  have weight (A : Finset X) (subA : A ⊆ T) : ∑ x ∈ T, I A x = (A.card : ℝ) := by
    have eq : T.filter (· ∈ A) = A := by ext x; simp [and_iff_right_of_imp (fun e => subA e)]
    unfold I
    rw [← sum_filter,eq]
    simp
  have cmp (x y : X) (xy : y ∈ E x) : I S x ≤ I B y := by
    by_cases a : x ∈ S
    · have b : y ∈ B := mem_biUnion.mpr ⟨x,a,xy⟩
      simp [I,a,b]
    · simp only [I,if_neg a]
      split <;> norm_num
  refine ⟨fun x => I S x - I B x,?_,?_,?_⟩
  · intro x _
    simp only [I]
    split_ifs <;> norm_num
  · intro x hx y hy
    linarith only [cmp x y hy,cmp y x (sym x hx y hy)]
  · rw [sum_sub_distrib,weight S st,weight B bt]
    have bound : (↑((T \ D).card + ∑ j ∈ range h, (Z j).card) : ℝ) + (h : ℝ)*B.card ≤ h*S.card + T.card := by
      exact_mod_cast sz
    linarith only [bound]

set_option maxHeartbeats 800000 in
/-- The average initial board cost is at most one board area. -/
theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro take ⟨K,k,hK,hk,boards⟩
  refine ⟨2*K-1,k,by omega,hk,?_⟩
  intro q hq
  let n := 2*q
  obtain ⟨L,T,D,f,lr,lc,matching,big⟩ := boards q hq
  let E := fun (s : Fin n → Bool) (x : Fin n × Fin n) =>
    T.filter fun y => L x.1 x.2 = L y.1 y.2 ∧
      (x.1,y.2) ∈ T ∧ (y.1,x.2) ∈ T ∧ s x.2 ≠ s y.2
  let step := fun s (S : Finset (Fin n × Fin n)) =>
    S ∪ (D s ∩ S.biUnion (E s)).image (f s)
  let R := fun s (i : ℕ) => (step s)^[i] (T \ (D s).image (f s))
  let P := fun s => (T \ D s).card +
    ∑ i ∈ range (2*K-1), (T \ (D s ∪ (R s i).biUnion (E s))).card
  have host (s) (x) (_ : x ∈ T) : E s x ⊆ T := filter_subset _ _
  have sym (s) (x) (hx : x ∈ T) (y) (hy : y ∈ E s x) : x ∈ E s y := by
    obtain ⟨_,a,b,c,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hx,a.symm,c,b,e.symm⟩
  choose w one cancel pay using fun s =>
    layer_score take T (E s) (host s) (sym s) (D s) (f s) (2*K-1) (by omega)
      (matching s).1 (matching s).2.1 (matching s).2.2
  refine ⟨L,T,w,lr,lc,one,?_,?_⟩
  · intro s x hx y hy eq a b diff
    exact cancel s x hx y (mem_filter.mpr ⟨hy,eq,a,b,diff⟩)
  let m := Fintype.card (Fin n → Bool)
  have budget : 2 * ((m : ℝ) * (n : ℝ)^2) ≤ ∑ s, (P s : ℝ) := by
    change 2 * (m*n^2) ≤ ∑ s, P s at big
    exact_mod_cast big
  have cost : (T.card : ℝ) ≤ (n : ℝ)^2 := by
    exact_mod_cast (show T.card ≤ n^2 by simpa [sq] using card_le_univ T)
  have pay' (s) : (P s : ℝ) ≤ (↑(2*K-1 : ℕ) : ℝ)*(∑ x ∈ T, w s x) + T.card :=
    pay s
  have total := sum_le_sum (s := univ) fun s _ => pay' s
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at total
  change (m : ℝ) * (n : ℝ)^2 ≤ (↑(2*K-1 : ℕ) : ℝ) * ∑ s, ∑ x ∈ T, w s x
  linarith only [budget,total,mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg m)]

/-- On the doubled graph every matching bounds every feasible score.
Only the two unmatched complements leave terms after cancellation. -/
theorem weak_dual (T D : Finset X) (f : X → X) (w : X → ℝ)
    (sub : D ⊆ T) (inj : Set.InjOn f ↑D) (inside : D.image f ⊆ T)
    (one : ∀ x ∈ T, w x ≤ 1) (pair : ∀ x ∈ D, w x + w (f x) ≤ 0) :
    ∑ x ∈ T, w x ≤ ((T \ D).card : ℝ) := by
  have bound (A : Finset X) (a : A ⊆ T) :
      ∑ x ∈ T, w x ≤ (↑(T \ A).card : ℝ) + ∑ x ∈ A, w x := by
    have h : ∑ x ∈ T \ A, w x ≤ ∑ _x ∈ T \ A, (1 : ℝ) :=
      sum_le_sum fun x hx => one x (mem_sdiff.mp hx).1
    simp only [sum_const,nsmul_eq_mul,mul_one] at h
    rw [← sum_sdiff a]
    exact add_le_add h le_rfl
  have right := bound D sub
  have left := bound _ inside
  have eq : (T \ D.image f).card = (T \ D).card := by
    rw [card_sdiff_of_subset inside,card_sdiff_of_subset sub,card_image_iff.mpr inj]
  rw [eq,sum_image inj] at left
  have cancel := sum_le_sum (s := D) pair
  rw [sum_add_distrib,sum_const_zero] at cancel
  linarith only [right,left,cancel]

/-- A minimum cover A on the right and C on the left, together with
a matching of its size, confines the entire search to the complement
of C. Every unmatched right vertex then survives forever. -/
theorem confinement (T : Finset X) (E : X → Finset X)
    (host : ∀ x ∈ T, E x ⊆ T)
    (sym : ∀ x ∈ T, ∀ y ∈ E x, x ∈ E y)
    (A D : Finset X) (f : X → X)
    (size : A.card + ((T \ A).biUnion E).card ≤ D.card)
    (sub : D ⊆ T) (inj : Set.InjOn f ↑D) (legal : ∀ x ∈ D, f x ∈ E x) :
    let step := fun S : Finset X => S ∪ (D ∩ S.biUnion E).image f
    ∀ h : ℕ, T \ (D ∪ (step^[h] (T \ D.image f)).biUnion E) = T \ D := by
  intro step
  let C := (T \ A).biUnion E
  have covered : (D \ A).image f ⊆ C := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨xd,xa⟩ := mem_sdiff.mp hx
    exact mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨sub xd,xa⟩,legal x xd⟩
  have split := card_sdiff_add_card D A
  have cap := card_le_card covered
  have exactCard : ((D \ A).image f).card = (D \ A).card :=
    card_image_iff.mpr (inj.mono (show (↑(D \ A) : Set X) ⊆ ↑D from
      fun _ a => (mem_sdiff.mp a).1))
  change A.card + C.card ≤ D.card at size
  have le : D.card ≤ (D ∪ A).card := card_le_card subset_union_left
  have ad : A ⊆ D := by
    have eq : D = D ∪ A :=
      eq_of_subset_of_card_le subset_union_left (by omega)
    have ha : A ⊆ D ∪ A := subset_union_right
    rwa [← eq] at ha
  have sat : (D \ A).image f = C := eq_of_subset_of_card_le covered (by omega)
  have fence (S : Finset X) (safe : S ⊆ T \ C) : S.biUnion E ⊆ A := by
    intro x hx
    obtain ⟨y,hy,yx⟩ := mem_biUnion.mp hx
    obtain ⟨yt,yc⟩ := mem_sdiff.mp (safe hy)
    by_contra xa
    have xy := sym y yt x yx
    have xt : x ∈ T := host y yt yx
    exact yc (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨xt,xa⟩,xy⟩)
  have closed (h : ℕ) : step^[h] (T \ D.image f) ⊆ T \ C := by
    induction h with
    | zero =>
      have csub : C ⊆ D.image f := by
        rw [← sat]
        exact image_mono f sdiff_subset
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun a => (mem_sdiff.mp hx).2 (csub a)⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      refine union_subset ih ?_
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨xd,xn⟩ := mem_inter.mp hx
      refine mem_sdiff.mpr ⟨host x (sub xd) (legal x xd),?_⟩
      rw [← sat]
      intro mem
      obtain ⟨z,hz,eq⟩ := mem_image.mp mem
      obtain ⟨zd,za⟩ := mem_sdiff.mp hz
      have zx := inj zd xd eq
      exact za (zx.symm ▸ (fence _ ih xn))
  intro h
  rw [union_eq_left.mpr ((fence _ (closed h)).trans ad)]

variable [Fintype X] [Nonempty X]

/-- Partial Hall on the doubled graph turns real-valued scores into
a single matching certifying at least their total at every horizon. -/
theorem permanent (T : Finset X) (E : X → Finset X) (w : X → ℝ)
    (host : ∀ x ∈ T, E x ⊆ T)
    (sym : ∀ x ∈ T, ∀ y ∈ E x, x ∈ E y)
    (one : ∀ x ∈ T, w x ≤ 1) (pair : ∀ x ∈ T, ∀ y ∈ E x, w x + w y ≤ 0) :
    ∃ (D : Finset X) (f : X → X), D ⊆ T ∧ Set.InjOn f ↑D ∧ (∀ x ∈ D, f x ∈ E x) ∧
      let step := fun S : Finset X => S ∪ (D ∩ S.biUnion E).image f
      (∑ x ∈ T, w x ≤ (↑(T \ D).card : ℝ)) ∧
        ∀ h : ℕ, T \ (D ∪ (step^[h] (T \ D.image f)).biUnion E) = T \ D := by
  let cost := fun A : Finset X => A.card + ((T \ A).biUnion E).card
  obtain ⟨A,_,best⟩ := exists_min_image T.powerset cost
    ⟨T,mem_powerset.mpr (Subset.refl _)⟩
  obtain ⟨D,sub,sz,f,inj,legal⟩ := OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.partial_hall
    X X T E 1 (cost A) (fun U hu => by simpa [cost] using best U (mem_powerset.mpr hu))
  rw [one_mul] at sz
  have inside : D.image f ⊆ T := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact host y (sub hy) (legal y hy)
  refine ⟨D,f,sub,inj,legal,?_⟩
  intro step
  exact ⟨weak_dual T D f w sub inj inside one (fun x hx => pair x (sub hx) _ (legal x hx)),
    confinement T E host sym A D f sz sub inj legal⟩

omit [Fintype X] [Nonempty X] in
/-- Initial plus subsequent survivors count the lifetime up to first
failure, stopped at h. A permanent survivor contributes h+1. -/
theorem lifetime (T D : Finset X) (f : X → X) (E : X → Finset X) (K : ℕ)
    (pos : 0 < K) (w : X → ℝ) (credit : ∑ x ∈ T, w x ≤ (↑(T \ D).card : ℝ))
    (safe : ∀ i : ℕ, T \ (D ∪ (((fun S : Finset X => S ∪ (D ∩ S.biUnion E).image f)^[i])
      (T \ D.image f)).biUnion E) = T \ D) :
    let step := fun S : Finset X => S ∪ (D ∩ S.biUnion E).image f
    let R := fun i : ℕ => step^[i] (T \ D.image f)
    (2*(K : ℝ)) * ∑ x ∈ T, w x ≤
      (↑((T \ D).card + ∑ i ∈ range (2*K-1), (T \ (D ∪ (R i).biUnion E)).card) : ℝ) := by
  intro step R
  have eq (i : ℕ) : T \ (D ∪ (R i).biUnion E) = T \ D := safe i
  have calcN (a : ℕ) : a + (∑ _i ∈ range (2*K-1), a) = 2*K*a := by
    rw [sum_const,card_range,smul_eq_mul,← one_add_mul,show 1+(2*K-1) = 2*K by omega]
  simp_rw [eq]
  rw [calcN,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left credit (by positivity)

set_option maxHeartbeats 800000 in
/-- The converse keeps the board, the constant, and the column cuts. -/
theorem converse : OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 → H2 := by
  rintro ⟨K,k,hK,hk,boards⟩
  refine ⟨K,k,hK,hk,?_⟩
  intro q hq
  let n := 2*q
  have npos : 0 < n := Nat.mul_pos (by decide) (hk.trans_le hq)
  let _ : Nonempty (Fin n) := ⟨⟨0,npos⟩⟩
  obtain ⟨L,T,w,lr,lc,one,cancel,budget⟩ := boards q hq
  let E := fun (s : Fin n → Bool) (x : Fin n × Fin n) =>
    T.filter fun y => L x.1 x.2 = L y.1 y.2 ∧
      (x.1,y.2) ∈ T ∧ (y.1,x.2) ∈ T ∧ s x.2 ≠ s y.2
  have host (s) (x) (_ : x ∈ T) : E s x ⊆ T := filter_subset _ _
  have sym (s) (x) (hx : x ∈ T) (y) (hy : y ∈ E s x) : x ∈ E s y := by
    obtain ⟨_,a,b,c,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hx,a.symm,c,b,e.symm⟩
  have pair (s) (x) (hx : x ∈ T) (y) (hy : y ∈ E s x) :
      w s x + w s y ≤ 0 := by
    obtain ⟨yt,a,b,c,e⟩ := mem_filter.mp hy
    exact cancel s x hx y yt a b c e
  choose D f sub inj legal ok using fun s =>
    permanent T (E s) (w s) (host s) (sym s) (one s) (pair s)
  refine ⟨L,T,D,f,lr,lc,fun s => ⟨sub s,inj s,legal s⟩,?_⟩
  let step := fun s (S : Finset (Fin n × Fin n)) =>
    S ∪ (D s ∩ S.biUnion (E s)).image (f s)
  let R := fun s (i : ℕ) => (step s)^[i] (T \ (D s).image (f s))
  let P := fun s => (T \ D s).card +
    ∑ i ∈ range (2*K-1), (T \ (D s ∪ (R s i).biUnion (E s))).card
  have pay (s) : (2*(K : ℝ)) * ∑ x ∈ T, w s x ≤ (P s : ℝ) :=
    lifetime T (D s) (f s) (E s) K hK (w s) (ok s).1 (ok s).2
  have total := sum_le_sum (s := univ) fun s _ => pay s
  rw [← mul_sum,mul_assoc] at total
  have final := le_trans (mul_le_mul_of_nonneg_left budget (show (0 : ℝ) ≤ 2 by norm_num)) total
  change 2 * (Fintype.card (Fin n → Bool) * n^2) ≤ ∑ s, P s
  exact_mod_cast final

end OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
