import OMAReductions.R_mo_514678_R1

/-!
# Simultaneous insertions for the unsigned path of MathOverflow 514678

Credit: @PythonProgrammer77
Source: https://mathoverflow.net/questions/514678
See also the 45-entry replacement by @DoyeonKim3604 in the discussion
of mo-514678 (29 December). The conversion from coverage to a bijection
follows the argument in mo-514678.R1.H1.R2.

A word on twelve positive labels has two forms with matching first and last
pairs. The long form adds p. In the short form the eight interior labels
occur in reverse order. All turns have linear square witnesses.

The interval for p below allows the same q across a whole group of
insertions. Each of the twelve label functions is injective in p and
the twelve images are disjoint. The choice of which insertions to make
can therefore be postponed until after arranging the short words.
-/
namespace OMA.R_mo_514678_R1_H1_R3

open List

section Replacements

variable {α : Type} (good : List α → Prop) (T : α → α → α → Prop)
  (step : ∀ a b c t, good (a :: b :: c :: t) ↔ T a b c ∧ good (b :: c :: t))

include step in
theorem keepPrefix (a b : α) (x y : List α)
    (h : good (a :: b :: x) → good (a :: b :: y)) (pre : List α) :
    good (pre ++ a :: b :: x) → good (pre ++ a :: b :: y) := by
  induction pre using List.reverseRecOn generalizing a b x y with
  | nil => exact h
  | append_singleton ds d ih =>
    simp only [List.append_assoc, List.singleton_append]
    apply ih d a (b :: x) (b :: y)
    rw [step, step d a b y]
    exact fun e => ⟨e.1, h e.2⟩

end Replacements

theorem shortTurns (p q : ℤ) (good : List ℤ → Prop)
    (step : ∀ (a b c : ℤ) (t : List ℤ), good (a :: b :: c :: t) ↔
      (IsSquare (b^2-4*a*c) ∨ IsSquare (b^2+4*a*c)) ∧ good (b :: c :: t))
    (s : List ℤ) :
    good ([-38*p+144*q, 39*p-144*q, 10*p-36*q, -p+4*q, 3*p-11*q, 2*p-6*q, -p+5*q, 6*p-21*q, 5*p-16*q, -4*p+16*q, 9*p-32*q, 9*p-33*q] ++ s) ↔
      good ((9*p-32*q) :: (9*p-33*q) :: s) := by
  simp only [List.cons_append, List.nil_append, step]
  constructor
  · exact fun h => h.2.2.2.2.2.2.2.2.2.2
  intro h

  refine ⟨Or.inr ⟨1*p + (0)*q, ?_⟩, ?_⟩
  · ring
  refine ⟨Or.inl ⟨16*p + (-60)*q, ?_⟩, ?_⟩
  · ring
  refine ⟨Or.inr ⟨11*p + (-40)*q, ?_⟩, ?_⟩
  · ring
  refine ⟨Or.inr ⟨1*p + (-5)*q, ?_⟩, ?_⟩
  · ring
  refine ⟨Or.inl ⟨4*p + (-16)*q, ?_⟩, ?_⟩
  · ring
  refine ⟨Or.inr ⟨7*p + (-23)*q, ?_⟩, ?_⟩
  · ring
  refine ⟨Or.inr ⟨4*p + (-11)*q, ?_⟩, ?_⟩
  · ring
  refine ⟨Or.inl ⟨11*p + (-40)*q, ?_⟩, ?_⟩
  · ring
  refine ⟨Or.inr ⟨14*p + (-48)*q, ?_⟩, ?_⟩
  · ring
  refine ⟨Or.inl ⟨15*p + (-56)*q, ?_⟩, ?_⟩
  · ring
  exact h

theorem longTurns (p q : ℤ) (good : List ℤ → Prop)
    (step : ∀ (a b c : ℤ) (t : List ℤ), good (a :: b :: c :: t) ↔
      (IsSquare (b^2-4*a*c) ∨ IsSquare (b^2+4*a*c)) ∧ good (b :: c :: t))
    (s : List ℤ) :
    good ([-38*p+144*q, 39*p-144*q, p, -4*p+16*q, 5*p-16*q, 6*p-21*q, -p+5*q, 2*p-6*q, 3*p-11*q, -p+4*q, 10*p-36*q, 9*p-32*q, 9*p-33*q] ++ s) ↔
      good ((9*p-32*q) :: (9*p-33*q) :: s) := by
  simp only [List.cons_append, List.nil_append, step]
  constructor
  · exact fun h => h.2.2.2.2.2.2.2.2.2.2.2
  intro h

  refine ⟨Or.inr ⟨37*p + (-144)*q, ?_⟩, ?_⟩
  · ring
  refine ⟨Or.inl ⟨25*p + (-96)*q, ?_⟩, ?_⟩
  · ring
  refine ⟨Or.inr ⟨6*p + (-16)*q, ?_⟩, ?_⟩
  · ring
  refine ⟨Or.inl ⟨11*p + (-40)*q, ?_⟩, ?_⟩
  · ring
  refine ⟨Or.inr ⟨4*p + (-11)*q, ?_⟩, ?_⟩
  · ring
  refine ⟨Or.inr ⟨7*p + (-23)*q, ?_⟩, ?_⟩
  · ring
  refine ⟨Or.inl ⟨4*p + (-16)*q, ?_⟩, ?_⟩
  · ring
  refine ⟨Or.inr ⟨1*p + (-5)*q, ?_⟩, ?_⟩
  · ring
  refine ⟨Or.inr ⟨11*p + (-40)*q, ?_⟩, ?_⟩
  · ring
  refine ⟨Or.inr ⟨8*p + (-28)*q, ?_⟩, ?_⟩
  · ring
  refine ⟨Or.inr ⟨21*p + (-76)*q, ?_⟩, ?_⟩
  · ring
  exact h

theorem sameLabels (p q : ℤ) :
    [-38*p+144*q, 39*p-144*q, p, -4*p+16*q, 5*p-16*q, 6*p-21*q, -p+5*q, 2*p-6*q, 3*p-11*q, -p+4*q, 10*p-36*q, 9*p-32*q, 9*p-33*q].Perm
      (p :: [-38*p+144*q, 39*p-144*q, 10*p-36*q, -p+4*q, 3*p-11*q, 2*p-6*q, -p+5*q, 6*p-21*q, 5*p-16*q, -4*p+16*q, 9*p-32*q, 9*p-33*q]) := by
  apply List.perm_iff_count.mpr
  intro z
  simp only [List.count_cons, List.count_nil]
  ac_rfl

theorem many {α β : Type} (good : List α → Prop)
    (old new add : β → List α)
    (push : ∀ x pre post, good (pre ++ (old x ++ post)) →
      good (pre ++ (new x ++ post)))
    (count : ∀ x, (new x).Perm (old x ++ add x))
    (l : List β) :
    (∀ pre post, good (pre ++ (l.flatMap old ++ post)) →
      good (pre ++ (l.flatMap new ++ post))) ∧
    (l.flatMap new).Perm (l.flatMap old ++ l.flatMap add) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    constructor
    · intro pre post h
      apply push
      simpa only [List.append_assoc] using
        ih.1 (pre ++ old x) post (by simpa only [List.append_assoc] using h)
    · apply ((count x).append ih.2).trans
      rw [List.append_assoc, ← List.append_assoc (add x)]
      simpa only [List.append_assoc] using
        (((List.perm_append_comm (l₁ := add x) (l₂ := l.flatMap old)).append_right
          (l.flatMap add)).append_left (old x))

theorem takeInitial (m n M : ℕ) (hm : m ≤ n) (hM : n ≤ M) :
    (List.range' (1+m) (M-m)).filter (fun p => decide (p ≤ n)) =
      List.range' (1+m) (n-m) := by
  rw [show M-m = (n-m) + (M-n) by omega, ← List.range'_append, List.filter_append]
  have lo : (List.range' (1+m) (n-m)).filter (fun p => decide (p ≤ n)) =
      List.range' (1+m) (n-m) := by
    apply List.filter_eq_self.mpr
    simp only [List.mem_range', decide_eq_true_eq, one_mul]
    rintro p ⟨i, hi, he⟩
    omega
  rw [lo]
  suffices (List.range' (1+m+1*(n-m)) (M-n)).filter (fun p => decide (p ≤ n)) = [] by
    rw [this, List.append_nil]
  apply List.filter_eq_nil_iff.mpr
  simp only [List.mem_range', decide_eq_true_eq, one_mul]
  rintro p ⟨i, hi, he⟩
  omega

theorem window (n : ℕ) (hn : 1508 ≤ n) :
    ∃ k j : ℕ, 400 ≤ j ∧ j < 800 ∧
      (181 * (2^k * j) - 1) / 48 ≤ n ∧ n ≤ (181 * (2^k * (j+1)) - 1) / 48 := by
  let v := (48*n+48)/181
  have vl : 400 ≤ v := by dsimp [v]; omega
  let k := Nat.log 2 (v/400)
  have pos : 0 < 2^k := by positivity
  have l : 2^k ≤ v/400 := Nat.pow_log_le_self 2 (by omega)
  have r : v/400 < 2^k * 2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  let j := v / 2^k
  have a : 400 ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have b : j < 800 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have c : 2^k * j ≤ v := Nat.mul_div_le _ _
  have d : v < 2^k * (j+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  refine ⟨k,j,a,b,?_⟩
  unfold v at c d
  omega

/-- Sort the twelve slots by value, independently of the target p.
Every entry in one slot lies strictly below every entry in the next.
The final bound puts all twelve below the first target. -/
theorem separated (q d p r : ℤ) (hq : 400*d ≤ q)
    (hp : 181*q ≤ 48*p) (hp' : 48*p < 181*(q+d))
    (hr : 181*q ≤ 48*r) (hr' : 48*r < 181*(q+d)) :
    0 < -p+4*q ∧
    -p+4*q < 3*r-11*q ∧
    3*p-11*q < -38*r+144*q ∧
    -38*p+144*q < -4*r+16*q ∧
    -4*p+16*q < 9*r-33*q ∧
    9*p-33*q < -r+5*q ∧
    -p+5*q < 2*r-6*q ∧
    2*p-6*q < 6*r-21*q ∧
    6*p-21*q < 10*r-36*q ∧
    10*p-36*q < 9*r-32*q ∧
    9*p-32*q < 5*r-16*q ∧
    5*p-16*q < 39*r-144*q ∧
    48*(39*p-144*q) < 181*q := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- For a fixed q each individual slot takes distinct values as p varies. -/
theorem noRepeats (q p r : ℤ) (hne : p ≠ r) :
    -p+4*q ≠ -r+4*q ∧
    3*p-11*q ≠ 3*r-11*q ∧
    -38*p+144*q ≠ -38*r+144*q ∧
    -4*p+16*q ≠ -4*r+16*q ∧
    9*p-33*q ≠ 9*r-33*q ∧
    -p+5*q ≠ -r+5*q ∧
    2*p-6*q ≠ 2*r-6*q ∧
    6*p-21*q ≠ 6*r-21*q ∧
    10*p-36*q ≠ 10*r-36*q ∧
    9*p-32*q ≠ 9*r-32*q ∧
    5*p-16*q ≠ 5*r-16*q ∧
    39*p-144*q ≠ 39*r-144*q := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/- In particular, a single block can be made at every p ≥ 321.
Below 963 we check the exact finite range. Above it one explicit choice
of q stays between consecutive collision parameters 7/26 and 10/37. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3800000 in
theorem oneBlock (p : ℕ) (hp : 321 ≤ p) :
    ∃ q : ℤ, let p := (p : ℤ)
             let l := [-38*p+144*q, 39*p-144*q, 10*p-36*q, -p+4*q, 3*p-11*q, 2*p-6*q, -p+5*q, 6*p-21*q, 5*p-16*q, -4*p+16*q, 9*p-32*q, 9*p-33*q]
             l.Nodup ∧ ∀ x ∈ l, 0 < x ∧ x < p := by
  let ok (p : ℕ) (q : ℤ) : Prop :=
    let p := (p : ℤ)
    let l := [-38*p+144*q, 39*p-144*q, 10*p-36*q, -p+4*q, 3*p-11*q, 2*p-6*q, -p+5*q, 6*p-21*q, 5*p-16*q, -4*p+16*q, 9*p-32*q, 9*p-33*q]
    l.Nodup ∧ ∀ x ∈ l, 0 < x ∧ x < p
  by_cases h : p < 963
  · have hc : ((List.range' 321 642).all fun a =>
        (List.range' (a*19/72+1) 7).any fun b => decide (ok a b)) = true := by
      unfold ok
      decide +kernel
    obtain ⟨q, _, hq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc p (by
      rw [List.mem_range']
      exact ⟨p-321, by omega, by omega⟩))
    exact ⟨q, of_decide_eq_true hq⟩
  let q : ℤ := (p : ℤ)*7/26 + 1
  have h₁ : 7*(p : ℤ) < 26*q := by unfold q; omega
  have h₂ : 37*q < 10*(p : ℤ) := by unfold q; omega
  refine ⟨q, ?_⟩
  clear_value q
  simp only [List.nodup_cons, List.mem_cons, not_false_eq_true,
    not_or, List.nodup_nil, forall_eq_or_imp, List.mem_nil_iff, false_implies,
    implies_true, and_true]
  repeat' first | constructor | omega

/- An independent restriction on possible constructions. Call a triple
additive if one entry is the sum of the other two. Additive triples
automatically pass the square test. There must be linearly many other
triples, regardless of how the permutation is produced. -/
section Counting
open Finset

private theorem halfBound {n : ℕ} {b : ℕ → ℤ}
    (hb : Set.BijOn b (Set.Iio n) (Set.Icc 1 (n:ℤ)))
    {A : ℕ → Prop} (ha : ∀ i, A i →
      b (i-1) + b (i+1) = b i ∨ b (i-1) + b i = b (i+1) ∨ b i + b (i+1) = b (i-1))
    {i : ℕ} (lo : 0 < i) (hi : i+2 < n) (u : A i) (v : A (i+1)) :
    b i + b (i+1) ≤ n := by
  have diff := hb.injOn.ne (x := i-1) (y := i+2)
    (show i-1 < n by omega) (show i+2 < n by omega) (by omega)
  have t := ha (i+1) v
  rw [Nat.add_sub_cancel, show i+1+1=i+2 by omega] at t
  have s := ha i u
  have h₁ := (hb.mapsTo (show i-1 < n by omega)).2
  have h₂ := (hb.mapsTo (show i+2 < n by omega)).2
  have p := (hb.mapsTo (show i-1 < n by omega)).1
  have q := (hb.mapsTo (show i+2 < n by omega)).1
  change b i + b (i+1) ≤ (n : ℤ)
  omega

private theorem fiveCenters {n : ℕ} {b : ℕ → ℤ}
    (hb : Set.BijOn b (Set.Iio n) (Set.Icc 1 (n:ℤ)))
    {A : ℕ → Prop} (ha : ∀ i, A i →
      b (i-1) + b (i+1) = b i ∨ b (i-1) + b i = b (i+1) ∨ b i + b (i+1) = b (i-1))
    (i : ℕ) (hi : i+6 < n) (a : A (i+1)) (c : A (i+2)) (d : A (i+3))
    (e : A (i+4)) (f : A (i+5)) : 2 * b (i+3) ≤ n := by
  have p₁ := (hb.mapsTo (show i+1 < n by omega)).1
  have p₂ := (hb.mapsTo (show i+2 < n by omega)).1
  have p₃ := (hb.mapsTo (show i+3 < n by omega)).1
  have p₄ := (hb.mapsTo (show i+4 < n by omega)).1
  have p₅ := (hb.mapsTo (show i+5 < n by omega)).1
  have h₁ := halfBound hb ha (by omega : 0 < i+1) (by omega) a c
  have h₂ := halfBound hb ha (by omega : 0 < i+2) (by omega) c d
  have h₃ := halfBound hb ha (by omega : 0 < i+3) (by omega) d e
  have h₄ := halfBound hb ha (by omega : 0 < i+4) (by omega) e f
  have ne₁ := hb.injOn.ne (x := i+1) (y := i+4)
    (show i+1 < n by omega) (show i+4 < n by omega) (by omega)
  have ne₂ := hb.injOn.ne (x := i+2) (y := i+5)
    (show i+2 < n by omega) (show i+5 < n by omega) (by omega)
  have t := ha _ c
  have u := ha _ d
  have v := ha _ e
  rw [show i+2-1=i+1 by omega] at t
  rw [show i+3-1=i+2 by omega] at u
  rw [show i+4-1=i+3 by omega] at v
  simp only [show i+1+1=i+2 by omega, show i+2+1=i+3 by omega,
    show i+3+1=i+4 by omega, show i+4+1=i+5 by omega] at h₁ h₂ h₃ h₄ t u v
  omega

/-- For every permutation the number r of nonadditive windows satisfies
n ≤ 6r + 8. A high entry lies within two steps of such a center or an
endpoint. In either direction at most one high noncenter can be charged. -/
theorem requiredTurns (n : ℕ) (b : ℕ → ℤ)
    (hb : Set.BijOn b (Set.Iio n) (Set.Icc 1 (n:ℤ))) :
    let A := fun i : ℕ =>
      b (i-1) + b (i+1) = b i ∨ b (i-1) + b i = b (i+1) ∨ b i + b (i+1) = b (i-1)
    n ≤ 6 * ((Finset.range n).filter fun i => 0 < i ∧ i+1 < n ∧ ¬ A i).card + 8 := by
  intro A
  let R := (Finset.range n).filter fun i => 0 < i ∧ i+1 < n ∧ ¬ A i
  let B := insert 0 (insert (n-1) R)
  let U := (Finset.range n).filter fun i => (n : ℤ) < 2 * b i
  let S := U \ B
  have count : n ≤ 2 * U.card := by
    have cv : Set.SurjOn b (↑U) (↑(Finset.Icc ((n:ℤ)/2+1) n)) := by
      intro x hx
      obtain ⟨hx₁,hx₂⟩ := Finset.mem_Icc.mp hx
      obtain ⟨i, hi, rfl⟩ := hb.surjOn (show x ∈ Set.Icc 1 (n:ℤ) from ⟨by omega,hx₂⟩)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, by omega⟩, rfl⟩
    have e := Finset.card_le_card_of_surjOn b cv
    rw [Int.card_Icc] at e
    omega
  have away (i : ℕ) (hi : i < n) (e : i ∉ B) : 0 < i ∧ i+1 < n ∧ A i := by
    simp only [B, R, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at e
    have lo : 0 < i := by omega
    have up : i+1 < n := by omega
    exact ⟨lo,up,by by_contra z; exact e (.inr (.inr ⟨hi,lo,up,z⟩))⟩
  have apart (i : ℕ) (u : i ∈ S) (v : i+1 ∈ S) : False := by
    obtain ⟨e,ne⟩ := Finset.mem_sdiff.mp u
    obtain ⟨f,nf⟩ := Finset.mem_sdiff.mp v
    obtain ⟨r,e⟩ := Finset.mem_filter.mp e
    obtain ⟨s,f⟩ := Finset.mem_filter.mp f
    obtain ⟨lo,_,h⟩ := away _ (Finset.mem_range.mp r) ne
    obtain ⟨_,up,k⟩ := away _ (Finset.mem_range.mp s) nf
    have t := halfBound hb (A := A) (fun _ a => a) lo up h k
    omega
  have near (i : ℕ) (hi : i ∈ U) : ∃ t ∈ B, i ≤ t+2 ∧ t ≤ i+2 := by
    obtain ⟨s,lt⟩ := Finset.mem_filter.mp hi
    have il := Finset.mem_range.mp s
    by_contra! h
    have left := h 0 (by simp [B])
    have right := h (n-1) (by simp [B])
    have ht (j : ℕ) (u : i ≤ j+2) (v : j ≤ i+2) : A j :=
      (away j (by omega) (fun hj => (h j hj u).not_ge v)).2.2
    have t := fiveCenters hb (A := A) (fun _ a => a) (i-3) (by omega)
      (ht _ (by omega) (by omega)) (ht _ (by omega) (by omega))
      (ht _ (by omega) (by omega)) (ht _ (by omega) (by omega))
      (ht _ (by omega) (by omega))
    rw [show i-3+3=i by omega] at t
    omega
  let L := fun t : ℕ => S.filter fun i => i < t ∧ t ≤ i+2
  let D := fun t : ℕ => S.filter fun i => t < i ∧ i ≤ t+2
  have one (s : Finset ℕ) (hs : s ⊆ S) (hs' : ∀ i ∈ s, ∀ j ∈ s, i ≤ j+1) : s.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have l := hs' i hi j hj
    have r := hs' j hj i hi
    rcases lt_trichotomy i j with h|h|h
    · exact (apart i (hs hi) (by rw [show i+1=j by omega]; exact hs hj)).elim
    · exact h
    · exact (apart j (hs hj) (by rw [show j+1=i by omega]; exact hs hi)).elim
  have lc (t : ℕ) : (L t).card ≤ 1 := by
    apply one _ (Finset.filter_subset _ _)
    simp only [Finset.mem_filter]
    rintro i ⟨_,_,_⟩ j ⟨_,_,_⟩
    omega
  have dc (t : ℕ) : (D t).card ≤ 1 := by
    apply one _ (Finset.filter_subset _ _)
    simp only [Finset.mem_filter]
    rintro i ⟨_,_,_⟩ j ⟨_,_,_⟩
    omega
  let C := fun t : ℕ => insert t (L t ∪ D t)
  have ub : (R.biUnion C).card ≤ R.card * 3 := by
    apply Finset.card_biUnion_le.trans
    simpa using Finset.sum_le_card_nsmul R (fun t => (C t).card) 3 (by
      intro t _
      have := Finset.card_union_le (L t) (D t)
      have := Finset.card_insert_le t (L t ∪ D t)
      have := lc t
      have := dc t
      unfold C
      omega)
  have sub : U ⊆ R.biUnion C ∪ insert 0 (D 0) ∪ insert (n-1) (L (n-1)) := by
    intro i hi
    by_cases h : i ∈ B
    · rcases Finset.mem_insert.mp h with rfl|h
      · simp
      rcases Finset.mem_insert.mp h with rfl|h
      · simp
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i,h,Finset.mem_insert_self ..⟩))
    have u : i ∈ S := Finset.mem_sdiff.mpr ⟨hi,h⟩
    obtain ⟨t,ht,v,w⟩ := near _ hi
    have ne : i ≠ t := by rintro rfl; contradiction
    have it := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨u,by omega,v⟩)))
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨u,by omega,w⟩))
    refine Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_insert_of_mem ?_⟩))
    rcases lt_or_gt_of_ne ne with e|e
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨u,e,w⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨u,e,v⟩)
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have b₂ := Finset.card_union_le (R.biUnion C) (insert 0 (D 0))
  have a := Finset.card_insert_le 0 (D 0)
  have b' := Finset.card_insert_le (n-1) (L (n-1))
  have c := dc 0
  have d := lc (n-1)
  change n ≤ 6 * R.card + 8
  omega

end Counting

theorem realize {n : ℕ} {l : List ℤ}
    (hp : l.Perm ((List.range' 1 n).map (fun i : ℕ => (i : ℤ))))
    (hc : (l.zip l.tail).IsChain fun (u v : ℤ × ℤ) =>
      IsSquare (u.2^2-4*u.1*v.2) ∨ IsSquare (u.2^2+4*u.1*v.2)) :
    ∃ b : ℕ → ℤ, Set.BijOn b (Set.Iio n) (Set.Icc 1 (n : ℤ)) ∧
      ∀ i, i+2 < n → (IsSquare (b (i+1)^2-4*b i*b (i+2)) ∨
        IsSquare (b (i+1)^2+4*b i*b (i+2))) := by
  have len : l.length = n := by simpa using hp.length_eq
  let b := fun i : ℕ => l[i]?.getD 0
  have atIdx (i : ℕ) (hi : i < l.length) : b i = l[i] := by
    simp [b, List.getElem?_eq_getElem hi]
  have cov : Set.SurjOn b (Set.Iio n) (Set.Icc 1 (n:ℤ)) := by
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := hx
    have mem : x ∈ l := by
      apply hp.mem_iff.mpr
      rw [List.mem_map]
      refine ⟨x.toNat, ?_, by omega⟩
      rw [List.mem_range']
      exact ⟨x.toNat-1,by omega,by omega⟩
    obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp mem
    exact ⟨i,len ▸ hi,(atIdx i hi).trans ei⟩
  have count : (Set.Icc 1 (n:ℤ)).ncard = (Set.Iio n).ncard := by
    rw [Set.ncard_Iio_nat, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    omega
  have eq : Set.Icc 1 (n:ℤ) = b '' Set.Iio n :=
    Set.eq_of_subset_of_ncard_le cov (count ▸ Set.ncard_image_le (Set.finite_Iio n))
      ((Set.finite_Iio n).image b)
  have maps : Set.MapsTo b (Set.Iio n) (Set.Icc 1 (n:ℤ)) := by
    intro i hi
    rw [eq]
    exact ⟨i,hi,rfl⟩
  refine ⟨b, ⟨maps, Set.injOn_of_ncard_image_eq (eq.symm ▸ count)
      (Set.finite_Iio n), cov⟩, ?_⟩
  intro i hi
  have h := hc.getElem i (by rw [List.length_zip, List.length_tail]; omega)
  simp only [List.getElem_zip, List.getElem_tail] at h
  rw [atIdx i (by omega), atIdx (i+1) (by omega), atIdx (i+2) (by omega)]
  exact h


/-- The finite initial interval. For context, through 960 a stronger base
with prescribed starts from size 30 was proved for R1.H1.R2.H1. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 1508 → ∃ l : List ℤ,
  l.Perm ((List.range' 1 n).map fun i : ℕ => (i : ℤ)) ∧
  (l.zip l.tail).IsChain (fun (u v : ℤ × ℤ) =>
    IsSquare (u.2^2-4*u.1*v.2) ∨ IsSquare (u.2^2+4*u.1*v.2))

/-- One arrangement per window. The left symbols are single labels.
The right symbols (p,q) stand for the short words. Only the labels up
to m must be arranged. The pending labels run over m+1 through M.
The common parameter from separated is allowed, as are other choices
of q for the individual words. -/
def H2 : Prop := ∀ k j : ℕ, 400 ≤ j → j < 800 →
  let m := (181 * (2^k * j) - 1) / 48
  let M := (181 * (2^k * (j+1)) - 1) / 48
  let tag : ℤ ⊕ (ℕ × ℤ) → List ℕ := Sum.elim (fun _ => []) (fun z => [z.1])
  let block := fun (p q : ℤ) => [-38*p+144*q, 39*p-144*q, 10*p-36*q, -p+4*q, 3*p-11*q, 2*p-6*q, -p+5*q, 6*p-21*q, 5*p-16*q, -4*p+16*q, 9*p-32*q, 9*p-33*q]
  let old : ℤ ⊕ (ℕ × ℤ) → List ℤ :=
    Sum.elim (fun a => [a]) (fun z => block z.1 z.2)
  ∃ l : List (ℤ ⊕ (ℕ × ℤ)), (l.flatMap tag).Perm (List.range' (1+m) (M-m)) ∧
    (l.flatMap old).Perm ((List.range' 1 m).map fun i : ℕ => (i : ℤ)) ∧
    let r := l.flatMap old
    (r.zip r.tail).IsChain (fun (u v : ℤ × ℤ) =>
      IsSquare (u.2^2-4*u.1*v.2) ∨ IsSquare (u.2^2+4*u.1*v.2))

/-- Simultaneously choose arbitrary insertions, each at most once if
the tags are distinct. The interior of the unmarked path is unrestricted. -/
theorem choose (P : ℕ → Bool) (l : List (ℤ ⊕ (ℕ × ℤ))) :
    let tag : ℤ ⊕ (ℕ × ℤ) → List ℕ := Sum.elim (fun _ => []) (fun z => [z.1])
    let block := fun (p q : ℤ) => [-38*p+144*q, 39*p-144*q, 10*p-36*q, -p+4*q, 3*p-11*q, 2*p-6*q, -p+5*q, 6*p-21*q, 5*p-16*q, -4*p+16*q, 9*p-32*q, 9*p-33*q]
    let old : ℤ ⊕ (ℕ × ℤ) → List ℤ :=
      Sum.elim (fun a => [a]) (fun z => block z.1 z.2)
    let good := fun r : List ℤ => (r.zip r.tail).IsChain fun (u v : ℤ × ℤ) =>
      IsSquare (u.2^2-4*u.1*v.2) ∨ IsSquare (u.2^2+4*u.1*v.2)
    good (l.flatMap old) → ∃ r : List ℤ, good r ∧
      r.Perm (l.flatMap old ++ ((l.flatMap tag).filter P).map fun i : ℕ => (i : ℤ)) := by
  intro tag block old good h
  let T := fun a b c : ℤ => IsSquare (b^2-4*a*c) ∨ IsSquare (b^2+4*a*c)
  have step : ∀ a b c t, good (a :: b :: c :: t) ↔ T a b c ∧ good (b :: c :: t) := by
    intro a b c t
    simp only [good, List.tail_cons, List.zip_cons_cons, List.isChain_cons_cons, T]
  let big := fun (p q : ℤ) => [-38*p+144*q, 39*p-144*q, p, -4*p+16*q, 5*p-16*q, 6*p-21*q, -p+5*q, 2*p-6*q, 3*p-11*q, -p+4*q, 10*p-36*q, 9*p-32*q, 9*p-33*q]
  let new : ℤ ⊕ (ℕ × ℤ) → List ℤ := Sum.elim (fun a => [a])
    (fun z => if P z.1 then big z.1 z.2 else block z.1 z.2)
  let add := fun a => ((tag a).filter P).map fun i : ℕ => (i : ℤ)
  have cnt : ∀ a, (new a).Perm (old a ++ add a) := by
    rintro (a | ⟨p, q⟩)
    · exact List.Perm.refl _
    · cases hh : P p
      · simp [new, old, add, tag, hh]
      · simp only [new, old, add, tag, Sum.elim_inr, hh, ↓reduceIte,
          List.filter_cons, List.filter_nil, List.map_cons, List.map_nil]
        exact (sameLabels p q).trans
          (List.perm_append_comm (l₁ := [(p : ℤ)]) (l₂ := block p q))
  have push : ∀ a pre post, good (pre ++ (old a ++ post)) →
      good (pre ++ (new a ++ post)) := by
    rintro (a | ⟨p, q⟩) pre post
    · exact id
    · cases hh : P p
      · simp [new,old,hh]
      · simp only [new, old, Sum.elim_inr, hh, ↓reduceIte]
        have hlocal := (shortTurns p q good step post).mp
        have hlocal' := (longTurns p q good step post).mpr
        unfold block big
        simp only [List.cons_append, List.nil_append]
        apply keepPrefix good T step
        exact hlocal' ∘ hlocal
  obtain ⟨lifted, pm⟩ := many good old new add push cnt l
  refine ⟨l.flatMap new, ?_, ?_⟩
  · simpa using lifted [] [] (by simpa using h)
  · have eq : l.flatMap add = ((l.flatMap tag).filter P).map fun i : ℕ => (i : ℤ) := by
      clear lifted pm h
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.flatMap_cons,List.flatMap_cons,List.filter_append,List.map_append,ih]
    rw [← eq]
    exact pm

theorem main : H1 → H2 → OMA.R_mo_514678_R1.H1 := by
  intro small extend n
  by_cases h : n ≤ 1508
  · obtain ⟨l,hl,chain⟩ := small n h
    exact realize hl chain
  obtain ⟨k,j,hj,hj',hn,hn'⟩ := window n (by omega)
  let m := (181 * (2^k * j) - 1) / 48
  let M := (181 * (2^k * (j+1)) - 1) / 48
  change m ≤ n at hn
  change n ≤ M at hn'
  obtain ⟨l,pt,po,chain⟩ := extend k j hj hj'
  obtain ⟨r,hr,pr⟩ := choose (fun p => decide (p ≤ n)) l chain
  refine realize (l := r) ?_ hr
  have acc := pt.filter (fun p => decide (p ≤ n))
  rw [takeInitial m n M hn hn'] at acc
  apply pr.trans
  apply (po.append (acc.map fun i : ℕ => (i : ℤ))).trans
  rw [← List.map_append, show 1+m = 1+1*m by omega, List.range'_append,
    Nat.add_sub_of_le hn]

end OMA.R_mo_514678_R1_H1_R3
