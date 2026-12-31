import OMAStatements.S_oeis_a360931_c2

-- Credit: @al5ar8

/-!
A prime-counting reduction for OEIS A360931.
Let E(t) count even entries in the first t positions, D(t) = t - 2 E(t)
in the integers, and P(n) count primes in (n,2n]. We prove that absence
of consecutive evens from index B onwards implies

    P(n) ≤ 12 D(n) + 15 D(2n) + 54 B + 48
         ≤ 27 D(2n) + 54 B + 60     for n ≥ max B 2.

A prime between two isolated evens forces a later upward jump. Charging
these jumps at the two cutoffs n and 2n gives the first inequality.
The second follows by pairing adjacent positions in the second half.
Thus a single parity bound along any unbounded subsequence suffices,
with a tolerance of order n / log n.

Source: https://oeis.org/A360931, Sudharsan Rajendiran.
The centers, unused-odd estimate, orbit and coverage arguments use
@PythonProgrammer77's corrected R1, adapting @samyycX's earlier reduction.
@DoyeonKim3604 observed the power-of-two obstruction used in R1.
-/

namespace OMA.R_oeis_a360931_c2_R2
open OMA.S_oeis_a360931_c2 Finset Filter

/-- A standalone lower estimate on primes in a dyadic interval.
The excess above n / (4 (1 + floor(log₂ n))) tends to infinity. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    n / (4 * (Nat.log 2 n + 1)) + b ≤ ((Ioc n (2*n)).filter Nat.Prime).card

/-- A one-sided bound on odd minus even counts at arbitrarily large
even prefix lengths. No restrictions on the sizes of individual entries. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ n ≥ b,
    2*n ≤ 2 * ((range (2*n)).filter fun i => Even (a (i+1))).card
      + n / (128 * (Nat.log 2 n + 1))

-- Credit: @PythonProgrammer77 and @samyycX.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/97a0be64aefb6606384ea395e3e1f898b482fd9a/reductions/oeis-a360931.R2.lean (via LTS Wiki)
-- The following two lemmas are copied from the checked reduction.
-- Source https://github.com/lefttosolve2/open-math-agents/blob/0cf1d8705f5e6ca9f4590a2c8bbdb9365cd6cc78/reductions/oeis-a360931-c2.R1.lean
-- With no two selected indices adjacent, count the three-term progressions
-- of step two by intersecting the set with its translate twice.
theorem centers (A : Finset ℕ) (N : ℕ) (hs : A ⊆ range N)
    (hsep : ∀ i ∈ A, i+1 ∉ A) :
    2*A.card ≤ N+1 ∧ ∃ C : Finset ℕ, 5*A.card ≤ 2*N+4+C.card ∧
      ∀ i ∈ C, i ∈ A ∧ i+2 ∈ A ∧ i+4 ∈ A := by
  let F := A.image (fun i => i+1)
  let G := A.image (fun i => i+2)
  have hF : F.card = A.card := card_image_of_injective _ (by intro i j h; dsimp only at h; omega)
  have hG : G.card = A.card := card_image_of_injective _ (by intro i j h; dsimp only at h; omega)
  have hAF : Disjoint A F := by
    refine disjoint_left.mpr ?_
    intro i hi h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact hsep j hj hi
  have hGF : Disjoint G F := by
    refine disjoint_left.mpr ?_
    intro i hi h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨l,hl,he⟩ := mem_image.mp hi
    exact hsep l hl (by rwa [show l+1 = j by omega])
  have hU : A ∪ F ⊆ range (N+1) := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact mem_range.mpr (by have := mem_range.mp (hs h); omega)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (by have := mem_range.mp (hs hj); omega)
  have hu := card_le_card hU
  rw [card_union_of_disjoint hAF, hF, card_range] at hu
  refine ⟨by omega,?_⟩
  have hV : (A ∪ G) ∪ F ⊆ range (N+2) := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · rcases mem_union.mp h with h | h
      · exact mem_range.mpr (by have := mem_range.mp (hs h); omega)
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact mem_range.mpr (by have := mem_range.mp (hs hj); omega)
    · exact mem_range.mpr (by have := mem_range.mp (hU (mem_union_right _ h)); omega)
  have hv := card_le_card hV
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hAF,hGF⟩), hF, card_range] at hv
  let T := A.filter fun i => i+2 ∈ A
  have ht : T.image (fun i => i+2) = A ∩ G := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨h1,h2⟩ := mem_filter.mp hj
      exact mem_inter.mpr ⟨h2,mem_image.mpr ⟨j,h1,rfl⟩⟩
    · intro h
      obtain ⟨ha,hg⟩ := mem_inter.mp h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,ha⟩,rfl⟩
  have hT := card_union_add_card_inter A G
  rw [← ht, card_image_of_injective _ (by intro i j h; dsimp only at h; omega),hG] at hT
  let V := A.filter fun i => i+2 ∈ T
  have hV' : V.image (fun i => i+2) = T ∩ G := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨h1,h2⟩ := mem_filter.mp hj
      exact mem_inter.mpr ⟨h2,mem_image.mpr ⟨j,h1,rfl⟩⟩
    · intro h
      obtain ⟨ha,hg⟩ := mem_inter.mp h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,ha⟩,rfl⟩
  have hv' := card_union_add_card_inter T G
  rw [← hV', card_image_of_injective _ (by intro i j h; dsimp only at h; omega), hG] at hv'
  have hsub : T ∪ G ⊆ A ∪ G := union_subset_union (filter_subset _ _) (Subset.refl _)
  have hle := card_le_card hsub
  refine ⟨V,by omega,?_⟩
  intro i hi
  obtain ⟨hi',ht'⟩ := mem_filter.mp hi
  exact ⟨hi',(mem_filter.mp ht').1,(mem_filter.mp ht').2⟩

-- There is still an unused odd integer at most twice the available
-- non-selected positions plus three.
theorem unusedOdd (f : ℕ → ℕ) (A : Finset ℕ) (N : ℕ) (hs : A ⊆ range N)
    (hev : ∀ i ∈ A, Even (f i)) :
    ∃ m : ℕ, 3 ≤ m ∧ m ≤ 2*(N-A.card)+3 ∧ Odd m ∧ ∀ j < N, f j ≠ m := by
  let W := (range (N-A.card+1)).image (fun j => 2*j+3)
  have hw : W.card = N-A.card+1 := by
    unfold W
    rw [card_image_of_injective _ (by intro i j h; dsimp only at h; omega),card_range]
  have hu : ¬ W ⊆ ((range N) \ A).image f := by
    intro sub
    have h := (card_le_card sub).trans card_image_le
    rw [hw,card_sdiff_of_subset hs,card_range] at h
    omega
  obtain ⟨m,hm,hno⟩ := not_subset.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  have hj' := mem_range.mp hj
  refine ⟨2*j+3,by omega,by omega,⟨j+1,by omega⟩,?_⟩
  intro i hi he
  apply hno
  refine mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_range.mpr hi,?_⟩,he⟩
  intro h
  have := Nat.even_iff.mp (hev i h)
  omega

/- The two-cutoff count and a single-prefix consequence for any
injective sequence satisfying the indicated parts of the recurrence. -/
set_option maxHeartbeats 4200000 in
theorem prime_bound {f : ℕ → ℕ} (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
    (offer : ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      Even (f i) → Odd (f (i+1)) → Odd z → f (i+2) ≤ z)
    (change_ok : ∀ i, ∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ f (i+2) [MOD p])
    {B : ℕ} (no_pair : ∀ i ≥ B, Even (f i) → ¬ Even (f (i+1)))
    (n : ℕ) (hn : 2 ≤ n) (hb : B ≤ n) :
    let E := fun t => ((range t).filter fun i => Even (f i)).card
    let P := ((Ioc n (2*n)).filter Nat.Prime).card
    P + 24 * E n + 30 * E (2*n) ≤ 42*n + 54*B + 48 ∧
      P + 54 * E (2*n) ≤ 54*n + 54*B + 60 := by
  let labels (f : ℕ → ℕ) (N : ℕ) := (range N).image f
  let holes (f : ℕ → ℕ) (N : ℕ) := Icc 1 N \ labels f N
  let high (f : ℕ → ℕ) (N : ℕ) := labels f N \ Icc 1 N
  let active (f : ℕ → ℕ) (B N : ℕ) :=
    (range N).filter fun i => B ≤ i ∧ Even (f i)

  have sameCount {f : ℕ → ℕ} (hf : Function.Injective f) (N : ℕ) :
      (high f N).card = (holes f N).card := by
    have hc : (labels f N).card = N := by
      unfold labels
      rw [card_image_of_injective _ hf, card_range]
    unfold high holes
    rw [card_sdiff, card_sdiff, inter_comm (labels f N)]
    simp [hc]

  let OddOffer (f : ℕ → ℕ) : Prop :=
    ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      Even (f i) → Odd (f (i+1)) → Odd z → f (i+2) ≤ z

  let Gap (f : ℕ → ℕ) (B : ℕ) : Prop :=
    ∀ i ≥ B, Even (f i) → ¬ Even (f (i+1))

  let Center (f : ℕ → ℕ) (B N i : ℕ) : Prop :=
    i ∈ active f B N ∧ i+2 ∈ active f B N ∧ i+4 ∈ active f B N

  have fromCenter {f : ℕ → ℕ} {N B i : ℕ} (sep : Gap f B) (h : Center f B N i) :
      i+4 < N ∧ Even (f i) ∧ Odd (f (i+1)) ∧ Even (f (i+2)) ∧ Odd (f (i+3)) := by
    obtain ⟨a,b,c⟩ := h
    simp only [active, mem_filter, mem_range] at a b c
    exact ⟨c.1,a.2.2,Nat.not_even_iff_odd.mp (sep i a.2.1 a.2.2),b.2.2,
      Nat.not_even_iff_odd.mp (sep (i+2) b.2.1 b.2.2)⟩

  have pack {f : ℕ → ℕ} (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
      (hg : OddOffer f) {B : ℕ} (sep : Gap f B) (N : ℕ) :
      ∃ C : Finset ℕ, (∀ i ∈ C, Center f B N i) ∧
        5*(active f B N).card ≤ 2*N+4+C.card ∧
        (holes f N).card + 2*C.card + 2*(active f B N).card ≤ 2*N+3 := by
    let A := active f B N
    have hs : A ⊆ range N := filter_subset _ _
    have ev {i} (h : i ∈ A) : Even (f i) := (mem_filter.mp h).2.2
    have hsep {i} (h : i ∈ A) : ¬Even (f (i+1)) := sep i (mem_filter.mp h).2.1 (ev h)
    obtain ⟨hhalf,C,hsize,hC⟩ := centers A N hs (fun _ h h' => hsep h (ev h'))
    refine ⟨C,hC,hsize,?_⟩
    have hc : C.card ≤ A.card := card_le_card (fun i h => (hC i h).1)
    have ha : A.card ≤ N := by simpa only [card_range] using card_le_card hs
    obtain ⟨m,hm,hm',hodd,hfree⟩ := unusedOdd f A N hs (fun _ h => ev h)
    have get {i : ℕ} (hi : i ∈ C) := fromCenter sep (show Center f B N i from hC i hi)
    have small {z : ℕ} (hz : 2 ≤ z) (ho : Odd z) (he : ∀ j < N, f j ≠ z)
        {i : ℕ} (hi : i ∈ C) : f (i+2) ≤ z := by
      obtain ⟨h,ee,eo,_⟩ := get hi
      exact hg i z hz (fun j hj => he j (by omega)) ee eo ho
    let V := C.image fun i => f (i+2) / 2
    have hV : V.card = C.card := by
      apply card_image_of_injOn
      intro i hi j hj h
      have ei := Nat.even_iff.mp (get hi).2.2.2.1
      have ej := Nat.even_iff.mp (get hj).2.2.2.1
      change f (i+2) / 2 = f (j+2) / 2 at h
      have h' := inj (show f (i+2) = f (j+2) by omega)
      omega
    let W := V.image fun i => 2*i
    let U := (range C.card).image fun j => 2*j+1
    have hW : W.card = C.card := by
      rw [show W = V.image (fun i => 2*i) from rfl, card_image_of_injective _ (by
        intro i j h; simp only at h; omega), hV]
    have hU : U.card = C.card := by
      unfold U
      rw [card_image_of_injective _ (by intro i j h; dsimp only at h; omega), card_range]
    have disj : Disjoint W U := by
      refine disjoint_left.mpr ?_
      intro x h k
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      obtain ⟨l,_,eq⟩ := mem_image.mp k
      omega
    let R := Icc 1 (2*(N-A.card)+2)
    have sub : W ∪ U ⊆ R := by
      intro j hj
      rcases mem_union.mp hj with e|o
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp e
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
        have h := small (by omega : 2 ≤ m) hodd hfree hi
        have := pos (i+2)
        exact mem_Icc.mpr (by omega)
      · obtain ⟨l,hl,rfl⟩ := mem_image.mp o
        have := mem_range.mp hl
        exact mem_Icc.mpr (by omega)
    have missing : holes f N ⊆ insert 1 (R \ (W ∪ U)) := by
      intro j hj
      obtain ⟨hjn,notSeen⟩ := mem_sdiff.mp hj
      have hj' := mem_Icc.mp hjn
      have unseen : ∀ i < N, f i ≠ j := fun i hi eq =>
        notSeen (mem_image.mpr ⟨i,mem_range.mpr hi,eq⟩)
      by_cases one : j = 1
      · exact mem_insert.mpr (Or.inl one)
      apply mem_insert.mpr
      refine Or.inr (mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),?_⟩)
      intro h
      rcases mem_union.mp h with e|o
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp e
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
        have h := (get hi).1
        have := Nat.even_iff.mp (get hi).2.2.2.1
        exact unseen (i+2) (by omega) (by omega)
      · obtain ⟨l,hl,rfl⟩ := mem_image.mp o
        have hlt := mem_range.mp hl
        have subV : V ⊆ Icc 1 l := by
          intro t ht
          obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
          have hu := small (by omega : 2 ≤ 2*l+1) ⟨l,rfl⟩ unseen hi
          have := pos (i+2)
          exact mem_Icc.mpr (by omega)
        have hcount := card_le_card subV
        rw [hV, Nat.card_Icc] at hcount
        omega
    have hle := (card_le_card missing).trans (card_insert_le _ _)
    rw [card_sdiff_of_subset sub, card_union_of_disjoint disj, hW, hU] at hle
    have hr : R.card = 2*(N-A.card)+2 := by simp [R]
    change (holes f N).card + 2*C.card + 2*A.card ≤ 2*N+3
    omega

  let primesIn (N : ℕ) := (Ioc N (2*N)).filter Nat.Prime

  let ValidChange (f : ℕ → ℕ) :=
    ∀ i, ∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ f (i+2) [MOD p]

  -- If a prime is flanked by two isolated evens, its successor is smaller
  -- than each future odd. The step after that successor has size at least p.
  have jump {f : ℕ → ℕ} (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
      (hg : OddOffer f) (hv : ValidChange f) {B N i : ℕ} (sep : Gap f B)
      (h : Center f B N i) (hp : (f (i+1)).Prime) :
      f (i+2) + f (i+1) ≤ f (i+3) := by
    obtain ⟨_,ei,oi,_,oj⟩ := fromCenter sep h
    have hl := hg i (f (i+3)) (pos _) (fun j hj h => by have := inj h; omega) ei oi oj
    have hlt : f (i+2) < f (i+3) := lt_of_le_of_ne hl (fun he => by have := inj he; omega)
    obtain ⟨p,pp,pd,peq⟩ := hv (i+1)
    obtain rfl := ((Nat.dvd_prime hp).mp pd).resolve_left pp.ne_one
    have hd : f (i+1) ∣ f (i+3) - f (i+2) := by
      apply Int.natCast_dvd_natCast.mp
      rw [Int.ofNat_sub hlt.le]
      exact Nat.modEq_iff_dvd.mp peq
    have := Nat.le_of_dvd (by omega) hd
    omega

  have twoWindows {f : ℕ → ℕ} (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
      (hg : OddOffer f) (hv : ValidChange f) {B : ℕ} (sep : Gap f B) (N : ℕ) (hn : 2 ≤ N) :
      (primesIn N).card + 24*(active f B N).card + 30*(active f B (2*N)).card
        ≤ 42*N + 48 := by
    classical
    obtain ⟨C₀,_,size₀,small₀⟩ := pack inj pos hg sep N
    obtain ⟨C,hs,size,small⟩ := pack inj pos hg sep (2*N)
    let A := active f B (2*N)
    let J := C.image (fun i => i+1)
    have cj : J.card = C.card := card_image_of_injective _ (by intro a b h; dsimp at h; omega)
    have dis : Disjoint A J := by
      refine disjoint_left.mpr ?_
      intro i hi hj
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
      exact (Nat.not_even_iff_odd.mpr (fromCenter sep (hs l hl)).2.2.1)
        (mem_filter.mp hi).2.2
    have sub : A ∪ J ⊆ range (2*N) := by
      refine union_subset (filter_subset _ _) ?_
      intro i hi
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
      have := (fromCenter sep (hs l hl)).1
      exact mem_range.mpr (by omega)
    let W := (range (2*N) \ (A ∪ J)).image f
    have cw : W.card = 2*N - (A.card + C.card) := by
      unfold W
      rw [card_image_of_injective _ inj,card_sdiff_of_subset sub,card_range,
        card_union_of_disjoint dis,cj]
    let left := fun y => f (Function.invFun f y - 1)
    let back := fun z => f (Function.invFun f z - 2)
    have cover : primesIn N ⊆
        (((holes f (2*N) ∪ W) ∪ high f N) ∪ (holes f N).image left) ∪
          (high f (2*N)).image back := by
      intro p hp
      obtain ⟨hnp,hprime⟩ := mem_filter.mp hp
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hnp
      simp only [mem_union]
      by_cases old : p ∈ labels f (2*N)
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp old
        have notA : j ∉ A := by
          intro ha
          exact (Nat.not_even_iff_odd.mpr (hprime.odd_of_ne_two (by omega)))
            (mem_filter.mp ha).2.2
        by_cases mid : j ∈ J
        · obtain ⟨i,hi,rfl⟩ := mem_image.mp mid
          have lim := (fromCenter sep (hs i hi)).1
          by_cases early : i+1 < N
          · exact Or.inl (Or.inl (Or.inr (mem_sdiff.mpr
              ⟨mem_image.mpr ⟨i+1,mem_range.mpr early,rfl⟩,
                fun h => by have := (mem_Icc.mp h).2; omega⟩)))
          by_cases low : f (i+2) ≤ N
          · have hole : f (i+2) ∈ holes f N := by
              refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by have := pos (i+2); omega,low⟩,?_⟩
              intro h
              obtain ⟨k,hk,eq⟩ := mem_image.mp h
              have hik := inj eq
              have := mem_range.mp hk
              omega
            refine Or.inl (Or.inr (mem_image.mpr ⟨f (i+2),hole,?_⟩))
            unfold left
            rw [Function.leftInverse_invFun inj (i+2)]
            rfl
          · have hstep := jump inj pos hg hv sep (hs i hi) hprime
            have up : f (i+3) ∈ high f (2*N) := by
              refine mem_sdiff.mpr ⟨mem_image.mpr ⟨i+3,mem_range.mpr (by omega),rfl⟩,?_⟩
              intro h
              have := (mem_Icc.mp h).2
              omega
            refine Or.inr (mem_image.mpr ⟨f (i+3),up,?_⟩)
            unfold back
            rw [Function.leftInverse_invFun inj (i+3)]
            rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_image.mpr ⟨j,
            mem_sdiff.mpr ⟨hj,fun h => (mem_union.mp h).elim notA mid⟩,rfl⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (mem_sdiff.mpr
          ⟨mem_Icc.mpr ⟨by omega,hhi⟩,old⟩))))
    have count := card_le_card cover
    have add₁ := card_union_le (holes f (2*N)) W
    have add₂ := card_union_le (holes f (2*N) ∪ W) (high f N)
    have add₃ := card_union_le ((holes f (2*N) ∪ W) ∪ high f N) ((holes f N).image left)
    have add₄ := card_union_le (((holes f (2*N) ∪ W) ∪ high f N) ∪ (holes f N).image left)
      ((high f (2*N)).image back)
    have lim₁ : ((holes f N).image left).card ≤ (holes f N).card := card_image_le
    have lim₂ : ((high f (2*N)).image back).card ≤ (high f (2*N)).card := card_image_le
    have lim₃ := sameCount inj N
    have lim₄ := sameCount inj (2*N)
    have lim₅ := card_le_card sub
    rw [card_union_of_disjoint dis, cj, card_range] at lim₅
    dsimp only [A] at cw lim₅
    omega

  let evenCount (f : ℕ → ℕ) (N : ℕ) :=
    ((range N).filter fun i => Even (f i)).card

  have cutLoss (f : ℕ → ℕ) (N B : ℕ) :
      evenCount f N ≤ (active f B N).card + B := by
    have h : (range N).filter (fun i => Even (f i)) ⊆ active f B N ∪ range B := by
      intro j hj
      obtain ⟨hn,he⟩ := mem_filter.mp hj
      by_cases b : B ≤ j
      · exact mem_union_left _ (mem_filter.mpr ⟨hn,b,he⟩)
      · exact mem_union_right _ (mem_range.mpr (by omega))
    simpa only [evenCount,card_range] using (card_le_card h).trans (card_union_le _ _)

  have hw := twoWindows inj pos offer change_ok no_pair n hn
  have h₁ := cutLoss f n B
  have h₂ := cutLoss f (2*n) B
  -- Translate the even positions in the second half back by n.
  let T := (range n).filter fun j => Even (f (n+j))
  have hT : 2*T.card ≤ n+1 := by
    refine (centers T n (filter_subset _ _) ?_).1
    intro j hj hj'
    exact no_pair (n+j) (by omega) (mem_filter.mp hj).2
      (by simpa only [← Nat.add_assoc] using (mem_filter.mp hj').2)
  have hE : evenCount f (2*n) ≤ evenCount f n + T.card := by
    let S := (range n).filter fun i => Even (f i)
    have hsub : (range (2*n)).filter (fun i => Even (f i)) ⊆ S ∪ T.image (fun j => n+j) := by
      intro i hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      have hlt := mem_range.mp hi
      by_cases hl : i < n
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hl,he⟩)
      · have eq : n+(i-n) = i := by omega
        exact mem_union_right _ (mem_image.mpr ⟨i-n,mem_filter.mpr ⟨mem_range.mpr (by omega),
          by rw [eq]; exact he⟩,eq⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  change (primesIn n).card + 24 * evenCount f n + 30 * evenCount f (2*n)
        ≤ 42*n + 54*B + 48 ∧
    (primesIn n).card + 54 * evenCount f (2*n) ≤ 54*n + 54*B + 60
  omega

-- Credit: @PythonProgrammer77 and @samyycX. The orbit and coverage arguments
-- below are adapted from reductions/oeis-a360931-c2.R1.lean, with the new
-- two-window bound used in the proof of adjacent.
-- https://github.com/lefttosolve2/open-math-agents/blob/0cf1d8705f5e6ca9f4590a2c8bbdb9365cd6cc78/reductions/oeis-a360931-c2.R1.lean
set_option maxHeartbeats 2600000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360931_c2.main := by
  intro growth parity
  let eligible (f : ℕ → ℕ) (n m : ℕ) : Prop :=
    ∃ p : ℕ, p.Prime ∧ p ∣ f n ∧ f (n + 1) ≡ m [MOD p]

  let Greedy (f : ℕ → ℕ) : Prop :=
    ∀ n m, 2 ≤ m → (∀ i ≤ n + 1, f i ≠ m) → eligible f n m → f (n + 2) ≤ m

  have threshold {f : ℕ → ℕ} (hf : Function.Injective f) (m : ℕ) :
      ∃ N, ∀ n ≥ N, m < f n := by
    exact eventually_atTop.mp ((tendsto_atTop.1 hf.nat_tendsto_atTop) (m + 1))

  have prefix_bound (f : ℕ → ℕ) (N : ℕ) : ∃ C, ∀ i < N, f i ≤ C := by
    exact ⟨(Finset.range N).sup f, fun i hi => Finset.le_sup (f := f) (Finset.mem_range.mpr hi)⟩

  have missing_ineligible {f : ℕ → ℕ} (hinj : Function.Injective f) (hg : Greedy f)
      {m : ℕ} (hm : 2 ≤ m) (hmiss : ∀ i, f i ≠ m) :
      ∃ N, ∀ n ≥ N, ¬ eligible f n m := by
    obtain ⟨N, hN⟩ := threshold hinj m
    exact ⟨N, fun n hn hel =>
      (not_le_of_gt (hN (n + 2) (by omega))) (hg n m hm (fun i _ => hmiss i) hel)⟩

  have not_eventually_odd {f : ℕ → ℕ} (hinj : Function.Injective f) (hg : Greedy f)
      (hv : ∀ n, eligible f n (f (n + 2))) : ¬ ∃ N, ∀ n ≥ N, Odd (f n) := by
    rintro ⟨N, hN⟩
    obtain ⟨C, hC⟩ := prefix_bound f N
    obtain ⟨K, hK⟩ := threshold hinj (C + 2)
    let B := max N K
    have down (n : ℕ) (hn : B ≤ n) : f (n + 2) ≤ f (n + 1) := by
      by_contra! hup
      obtain ⟨p, hp, hpf, hmod⟩ := hv n
      have hpo := (hN n (by omega)).of_dvd_nat hpf
      have hyo := hN (n + 2) (by omega)
      have hdiv := hmod.dvd'
      have hpbound := Nat.le_of_dvd (Nat.sub_pos_of_lt hup) hdiv
      let z := f (n + 2) - p
      have hz : f (n + 1) ≤ z := by unfold z; omega
      have hzb : C + 2 < z := (hK (n + 1) (by omega)).trans_le hz
      have hze : Even z := by
        unfold z
        obtain ⟨a, ha⟩ := hpo
        obtain ⟨b, hb⟩ := hyo
        refine ⟨b - a, ?_⟩
        omega
      have hzunused (i : ℕ) (_ : i ≤ n + 1) : f i ≠ z := by
        intro heq
        by_cases hi : i < N
        · have := hC i hi
          omega
        · obtain ⟨a, ha⟩ := hN i (by omega)
          obtain ⟨b, hb⟩ := hze
          omega
      have hzp : z + p = f (n + 2) := by unfold z; omega
      have heq : z ≡ f (n + 2) [MOD p] := by
        rw [← hzp]
        exact (Nat.add_mod_right z p).symm
      have high := hg n z (by omega) hzunused ⟨p, hp, hpf, hmod.trans heq.symm⟩
      have := hp.pos
      omega
    have bounded (j : ℕ) : f (B + 1 + j) ≤ f (B + 1) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have h := down (B + j) (by omega)
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h.trans (by
          simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih)
    obtain ⟨J, hJ⟩ := threshold hinj (f (B + 1))
    exact (not_le_of_gt (hJ (B + 1 + J) (by omega))) (bounded J)

  have even_tail_progression {f : ℕ → ℕ} (hinj : Function.Injective f) (hg : Greedy f)
      {N : ℕ} (hN : ∀ n ≥ N, Even (f n)) :
      ∃ B, N + 2 ≤ B ∧ ∀ n ≥ B, f (n + 1) = f n + 2 := by
    have helper (n m : ℕ) (hn : N ≤ n) (hm : 2 ≤ m) (he : Even m)
        (hu : ∀ i ≤ n + 1, f i ≠ m) : f (n + 2) ≤ m := by
      apply hg n m hm hu
      refine ⟨2, Nat.prime_two, even_iff_two_dvd.mp (hN n hn), ?_⟩
      exact (Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp (hN (n + 1) (by omega)))).trans
        (Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp he)).symm
    have increasing {n k : ℕ} (hn : N + 2 ≤ n) (hk : n < k) (h2 : 2 ≤ f k) : f n < f k := by
      have hs : n - 2 + 2 = n := by omega
      have h := helper (n - 2) (f k) (by omega) h2 (hN k (by omega))
        (fun i hi he => by have := hinj he; omega)
      rw [hs] at h
      exact lt_of_le_of_ne h (fun he => (ne_of_lt hk) (hinj he))
    obtain ⟨C, hC⟩ := prefix_bound f (N + 2)
    obtain ⟨K, hK⟩ := threshold hinj (C + 2)
    let B := max (N + 2) K
    refine ⟨B, le_max_left _ _, fun n hn => ?_⟩
    have hb : C + 2 < f n := hK n (by omega)
    have hstep : f n < f (n + 1) := increasing (by omega) (by omega) (by
      have := hK (n + 1) (by omega); omega)
    have hx (i : ℕ) (hi : i ≤ n) : f i ≠ f n + 2 := by
      intro heq
      by_cases hi' : i < N + 2
      · have := hC i hi'
        omega
      · by_cases hin : i = n
        · subst i; omega
        · have := increasing (n := i) (k := n) (by omega) (by omega) (by omega)
          omega
    have hsmall := helper (n - 1) (f n + 2) (by omega) (by omega)
      ((hN n (by omega)).add (by decide)) (fun i hi => hx i (by omega))
    rw [show n - 1 + 2 = n + 1 by omega] at hsmall
    obtain ⟨a, ha⟩ := hN n (by omega)
    obtain ⟨b, hb'⟩ := hN (n + 1) (by omega)
    omega

  -- Every odd integer at least three occurs in the greedy orbit from `2, 3`.
  have covers_odds {f : ℕ → ℕ} (hinj : Function.Injective f) (hg : Greedy f)
      (hv : ∀ n, eligible f n (f (n + 2))) (h3 : f 1 = 3)
      {m : ℕ} (hm : 3 ≤ m) (hmo : Odd m) : ∃ n, f n = m := by
    by_contra! hmiss
    have hm5 : 5 ≤ m := by
      obtain ⟨k, hk⟩ := hmo
      have hne := hmiss 1
      omega
    obtain ⟨N, hN⟩ := missing_ineligible hinj hg (by omega : 2 ≤ m) hmiss
    have propagate (n : ℕ) (hn : N ≤ n) (he : Even (f n)) : Even (f (n + 1)) := by
      rcases (f (n + 1)).even_or_odd with hi | ho
      · exact hi
      · exfalso
        refine hN n hn ⟨2, Nat.prime_two, even_iff_two_dvd.mp he, ?_⟩
        obtain ⟨k, hk⟩ := ho
        obtain ⟨j, hj⟩ := hmo
        change f (n + 1) % 2 = m % 2
        omega
    obtain ⟨M, hMN, hM⟩ : ∃ M ≥ N, Even (f M) := by
      by_contra! h
      apply not_eventually_odd hinj hg hv
      exact ⟨N, fun n hn => ((f n).even_or_odd).resolve_left (h n hn)⟩
    have allEven (n : ℕ) (hn : M ≤ n) : Even (f n) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction j with
      | zero => simpa using hM
      | succ j ih => exact propagate (M + j) (by omega) (ih (by omega))
    obtain ⟨B, hBM, hB⟩ := even_tail_progression hinj hg allEven
    have progression (j : ℕ) : f (B + j) = f B + 2 * j := by
      induction j with
      | zero => simp
      | succ i ih =>
        rw [show B + (i + 1) = B + i + 1 by omega, hB (B + i) (by omega), ih]
        omega
    let p := (m - 2).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m - 2 := Nat.minFac_dvd _
    obtain ⟨c, hc⟩ := allEven B (by omega)
    let j := p * (c + 1) - c
    have hj : c ≤ p * (c + 1) := by
      calc c ≤ c + 1 := Nat.le_succ c
        _ = 1 * (c + 1) := (one_mul _).symm
        _ ≤ p * (c + 1) := Nat.mul_le_mul_right _ hp.one_lt.le
    have hdiv : p ∣ f (B + j) := by
      rw [progression j, hc]
      refine ⟨2 * (c + 1), ?_⟩
      have heq : c + j = p * (c + 1) := by unfold j; omega
      calc c + c + 2 * j = 2 * (c + j) := by omega
        _ = p * (2 * (c + 1)) := by rw [heq]; ring
    refine hN (B + j) (by omega) ⟨p, hp, hdiv, ?_⟩
    have heq := Nat.modEq_zero_iff_dvd.mpr hdiv |>.trans (Nat.modEq_zero_iff_dvd.mpr hpm).symm
    have hplus := heq.add_right 2
    rw [Nat.sub_add_cancel (by omega : 2 ≤ m)] at hplus
    simpa only [hB (B + j) (by omega)] using hplus

  have gcd_iff (u v m : ℕ) (hu : 0 < u) :
      1 < Nat.gcd (Int.natAbs ((m : ℤ) - v)) u ↔
        ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ v ≡ m [MOD p] := by
    constructor
    · intro h
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
      refine ⟨p, hp, dvd_trans hpd (Nat.gcd_dvd_right _ _), Nat.modEq_iff_dvd.mpr ?_⟩
      exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hpd (Nat.gcd_dvd_left _ _)))
    · rintro ⟨p, hp, hpu, hv⟩
      have hpd := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Nat.modEq_iff_dvd.mp hv))
      exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hu) (Nat.dvd_gcd hpd hpu))

  let Candidates (l : List ℕ) : Set ℕ :=
    {m | 1 < m ∧ m ∉ l ∧ 1 < Nat.gcd (Int.natAbs ((m : ℤ) - (l.getD 0 0 : ℤ))) (l.getD 1 0)}

  have candidates_nonempty {l : List ℕ} (hl : 1 < l.getD 1 0) :
      (Candidates l).Nonempty := by
    let m := l.getD 0 0 + (l.sum + 2) * l.getD 1 0
    have hmul : l.sum + 2 ≤ (l.sum + 2) * l.getD 1 0 := by
      simpa only [mul_one] using Nat.mul_le_mul_left (l.sum + 2) (by omega : 1 ≤ l.getD 1 0)
    have hm : l.sum + 2 ≤ m := by unfold m; omega
    have hI : (l.getD 1 0 : ℤ) ∣ (m : ℤ) - (l.getD 0 0 : ℤ) := by
      refine ⟨(l.sum : ℤ) + 2, ?_⟩
      unfold m
      push_cast
      ring
    have hd := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hI)
    exact ⟨m, by omega, fun h => by have := List.le_sum_of_mem h; omega,
      hl.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) (Nat.dvd_gcd hd dvd_rfl))⟩

  have next_mem {l : List ℕ} (hl : 1 < l.getD 1 0) : next l ∈ Candidates l :=
    Nat.sInf_mem (candidates_nonempty hl)

  let orbit (n : ℕ) : ℕ := (terms n).getD 1 0

  have orbit_next (n : ℕ) : orbit (n + 2) = next (terms n) := rfl

  have orbit_last (n : ℕ) : orbit (n + 1) = (terms n).getD 0 0 := rfl

  have orbit_gt_pair (n : ℕ) : 1 < orbit n ∧ 1 < orbit (n + 1) := by
    induction n with
    | zero => exact (by decide : 1 < 2 ∧ 1 < 3)
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [orbit_next n]
      exact (next_mem ih.1).1

  have mem_terms (m n : ℕ) : m ∈ terms n ↔ ∃ i ≤ n + 1, orbit i = m := by
    induction n with
    | zero =>
      constructor
      · simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl)
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨0, by decide, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self
    | succ n ih =>
      rw [terms, List.mem_cons, ← orbit_next, ih]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨n + 2, by omega, rfl⟩
        · exact ⟨i, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases he : i = n + 2
        · exact Or.inl (by rw [he])
        · exact Or.inr ⟨i, by omega, rfl⟩

  have orbit_inj : Function.Injective orbit := by
    have hneq {i j : ℕ} (hij : i < j) : orbit i ≠ orbit j := by
      intro heq
      cases j with
      | zero => omega
      | succ j =>
        cases j with
        | zero =>
          have hi : i = 0 := by omega
          subst i
          cases (show (2 : ℕ) = 3 from heq)
        | succ j =>
          have hn := (next_mem (orbit_gt_pair j).1).2.1
          exact hn ((mem_terms _ _).mpr ⟨i, by omega, heq.trans (orbit_next j)⟩)
    intro i j heq
    rcases lt_trichotomy i j with h | h | h
    · exact (hneq h heq).elim
    · exact h
    · exact (hneq h heq.symm).elim

  have orbit_greedy : Greedy orbit := by
    intro n m hm hu he
    rw [orbit_next]
    change sInf (Candidates (terms n)) ≤ m
    apply Nat.sInf_le
    change 1 < m ∧ m ∉ terms n ∧ _
    refine ⟨by omega, fun hm => ?_, ?_⟩
    · obtain ⟨i, hi, h⟩ := (mem_terms m n).mp hm
      exact hu i hi h
    · rw [← orbit_last]
      exact (gcd_iff _ _ _ ((orbit_gt_pair n).1.trans' Nat.zero_lt_one)).mpr he

  have orbit_valid (n : ℕ) : eligible orbit n (orbit (n + 2)) := by
    rw [orbit_next]
    exact (gcd_iff _ _ _ ((orbit_gt_pair n).1.trans' Nat.zero_lt_one)).mp
      (next_mem (orbit_gt_pair n).1).2.2

  have a_succ (n : ℕ) : a (n + 1) = orbit n := by
    have hlen (i : ℕ) : (terms i).length = i + 2 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [terms, List.length_cons, ih]
    unfold a
    rw [Nat.add_sub_cancel, List.getD_reverse n (by rw [hlen]; omega), hlen]
    rw [show n + 1 + 2 - 1 - n = 2 by omega]
    rfl

  have covers_odds_exact {m : ℕ} (hm : 3 ≤ m) (hmo : Odd m) :
      ∃ n ≥ 1, a n = m := by
    obtain ⟨n, hn⟩ := covers_odds orbit_inj orbit_greedy orbit_valid rfl hm hmo
    exact ⟨n + 1, by omega, (a_succ n).trans hn⟩

  have adjacent : ∀ B : ℕ, ∃ k ≥ B, Even (a k) ∧ Even (a (k+1)) := by
    intro B
    by_contra! no
    have hsep (i : ℕ) (hi : B ≤ i) (he : Even (orbit i)) : ¬ Even (orbit (i+1)) := by
      have hs := no (i+1) (by omega)
      rw [a_succ i, a_succ (i+1)] at hs
      exact hs he
    have hg (i z : ℕ) (hz : 2 ≤ z) (hf : ∀ j ≤ i+1, orbit j ≠ z)
        (he : Even (orbit i)) (ho : Odd (orbit (i+1))) (hoz : Odd z) : orbit (i+2) ≤ z := by
      apply orbit_greedy i z hz hf
      refine ⟨2, Nat.prime_two, even_iff_two_dvd.mp he, ?_⟩
      obtain ⟨r,hr⟩ := ho
      obtain ⟨s,hz'⟩ := hoz
      change orbit (i+1) % 2 = z % 2
      omega
    obtain ⟨n₀,hp⟩ := growth (54*B+61)
    obtain ⟨n,hn,hcount⟩ := parity (max n₀ (max 2 B))
    have hprime := hp n (by omega)
    have bound := (prime_bound orbit_inj (fun i => (orbit_gt_pair i).1)
      hg orbit_valid (B:=B) hsep n (by omega) (by omega)).2
    change ((Ioc n (2*n)).filter Nat.Prime).card +
      54 * ((range (2*n)).filter fun i => Even (orbit i)).card ≤
        54*n + 54*B + 60 at bound
    simp only [a_succ] at hcount
    have budget : 27 * (n / (128 * (Nat.log 2 n + 1))) ≤ n / (4 * (Nat.log 2 n + 1)) := by
      let L := Nat.log 2 n + 1
      apply (Nat.le_div_iff_mul_le (by omega : 0 < 4 * L)).mpr
      calc
        27 * (n / (128 * L)) * (4 * L) = n / (128 * L) * (108 * L) := by ring
        _ ≤ n / (128 * L) * (128 * L) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ n := Nat.div_mul_le_self _ _
    omega
  have a_at {n : ℕ} (hn : 1 ≤ n) : a n = orbit (n - 1) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa [Nat.add_comm 1 j] using a_succ j
  have even_coverage {m : ℕ} (hm : 2 ≤ m) (hmE : Even m) : ∃ n ≥ 1, a n = m := by
    by_contra! miss
    have miss_orbit (n : ℕ) : orbit n ≠ m := by
      exact fun h => miss (n + 1) (by omega) ((a_succ n).trans h)
    obtain ⟨N, hN⟩ := missing_ineligible orbit_inj orbit_greedy hm miss_orbit
    obtain ⟨k, hk, hkE, hk'E⟩ := adjacent (N + 1)
    have hk₁ : 1 ≤ k := by omega
    have hk₂ : 1 ≤ k + 1 := by omega
    rw [a_at hk₁] at hkE
    rw [a_at hk₂, Nat.add_sub_cancel] at hk'E
    apply hN (k - 1) (by omega)
    change ∃ p : ℕ, p.Prime ∧ p ∣ orbit (k - 1) ∧ orbit (k - 1 + 1) ≡ m [MOD p]
    rw [show k - 1 + 1 = k by omega]
    exact ⟨2, Nat.prime_two, even_iff_two_dvd.mp hkE,
      (Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp hk'E)).trans
        (Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp hmE)).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    rw [a_at hn]
    exact (orbit_gt_pair (n - 1)).1
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    rw [a_at hi, a_at hj] at he
    have := orbit_inj he
    omega
  · intro m hm
    change 2 ≤ m at hm
    rcases m.even_or_odd with he | ho
    · exact even_coverage hm he
    · have hm₃ : 3 ≤ m := by obtain ⟨k, hk⟩ := ho; omega
      exact covers_odds_exact hm₃ ho

end OMA.R_oeis_a360931_c2_R2

