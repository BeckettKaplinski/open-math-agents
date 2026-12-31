import OMAReductions.R_monotone_influence_vs_sensitivity_R1_H2_R1

-- Credit: @iKzN

/-!
It suffices to get any uniform power saving at *one dimension*
per certificate bound r, namely 64 r². A certificate at x is a set
of coordinates whose values force the answer at x.

H1 squares the rule on independent blocks. H2 identifies variables,
allowing collisions and losing at most a factor of two. Iterated
squaring absorbs every constant in the final estimate, including
this factor. H3 is the remaining asymptotic question.
-/

namespace OMA.R_monotone_influence_vs_sensitivity_R1_H2_R1_H3_R1
open OMA.S_monotone_influence_vs_sensitivity Finset
open OMA.R_monotone_influence_vs_sensitivity_R1_H2_R1 (total_margin)

/-- Two levels of a self-dual rule on disjoint blocks. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (f : Cube n → Bool), Monotone f →
    (∀ x, f (fun i => !(x i)) = !(f x)) →
    (∀ x : Cube n, ∃ E : Finset (Fin n), E.card ≤ r ∧
      ∀ z : Cube n, (∀ i ∈ E, z i = x i) → f z = f x) →
    ∃ g : Cube (n*n) → Bool, Monotone g ∧
      (∀ x, g (fun i => !(x i)) = !(g x)) ∧
      (∀ x : Cube (n*n), ∃ E : Finset (Fin (n*n)), E.card ≤ r*r ∧
        ∀ z : Cube (n*n), (∀ i ∈ E, z i = x i) → g z = g x) ∧
      (∑ y, (sens g y : ℝ)) / (2:ℝ)^(n*n) = ((∑ x, (sens f x : ℝ)) / (2:ℝ)^n)^2

/-- Dimension reduction by a single map of the variables. Neither
monotonicity nor self-duality is required for this step. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (f : Cube n → Bool), 0 < r →
    (∀ x : Cube n, ∃ E : Finset (Fin n), E.card ≤ r ∧
      ∀ z : Cube n, (∀ i ∈ E, z i = x i) → f z = f x) →
    let m := 64*r*r
    ∃ p : Fin n → Fin m, (∑ x, (sens f x : ℝ)) / (2:ℝ)^n ≤
      2 * ((∑ y : Cube m, (sens (fun z => f (fun i => z (p i))) y : ℝ)) / (2:ℝ)^m)

/-- Only quadratic dimension remains. -/
def H3 : Prop :=
  ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ δ < 1 ∧ ∀ r : ℕ, 0 < r →
    let m := 64*r*r
    ∀ g : Cube m → Bool, Monotone g →
      (∀ x, g (fun i => !(x i)) = !(g x)) →
      (∀ x : Cube m, ∃ E : Finset (Fin m), E.card ≤ r ∧
        ∀ z : Cube m, (∀ i ∈ E, z i = x i) → g z = g x) →
      (∑ y, (sens g y : ℝ)) / (2:ℝ)^m ≤ K * (r:ℝ)^δ

lemma realize {n r : ℕ} (A : Finset (Finset (Fin n))) (rank : ∀ e ∈ A, e.card ≤ r)
    (meet : ∀ e ∈ A, ∀ d ∈ A, ∃ i ∈ e, i ∈ d)
    (monoedge : ∀ x : Cube n, ∃ e ∈ A, ∃ b : Bool, ∀ i ∈ e, x i = b) :
    0 < r ∧ ∃ f : Cube n → Bool, Monotone f ∧
      (∀ x : Cube n, f (fun j => !(x j)) = !(f x)) ∧ (∀ x : Cube n, ∃ E : Finset (Fin n), E.card ≤ r ∧
      ∀ z : Cube n, (∀ i ∈ E, z i = x i) → f z = f x) ∧
      ∀ x, f x = true ↔ ∃ e ∈ A, ∀ i ∈ e, x i = true := by
  let f := fun x : Cube n => decide (∃ e ∈ A, ∀ i ∈ e, x i = true)
  have rep (x : Cube n) : f x = true ↔ ∃ e ∈ A, ∀ i ∈ e, x i = true := by simp [f]
  have excl (x : Cube n) (e d : Finset (Fin n)) (he : e ∈ A) (hd : d ∈ A)
      (hx : ∀ i ∈ e, x i = true) (hy : ∀ i ∈ d, x i = false) : False := by
    obtain ⟨i,hi,hj⟩ := meet e he d hd
    exact (show true ≠ false by decide) ((hx i hi).symm.trans (hy i hj))
  have red (x : Cube n) (e : Finset (Fin n)) (he : e ∈ A)
      (hx : ∀ i ∈ e, x i = false) : f x = false := by
    by_contra! h
    obtain ⟨d,hd,hy⟩ := (rep x).mp (by simpa using h)
    exact excl x d e hd he hy hx
  have const_on (x : Cube n) (e : Finset (Fin n)) (he : e ∈ A)
      (b : Bool) (h : ∀ i ∈ e, x i = b) : f x = b := by
    cases b
    · exact red x e he h
    exact (rep x).mpr ⟨e,he,h⟩
  refine ⟨?_,f,?_,?_,?_,rep⟩
  · obtain ⟨e,he,_⟩ := monoedge (fun _ => false)
    obtain ⟨i,hi,_⟩ := meet e he e he
    exact (card_pos.mpr ⟨i,hi⟩).trans_le (rank _ he)
  · intro x y le
    by_cases h : f x = true
    · obtain ⟨e,he,w⟩ := (rep x).mp h
      have hy : f y = true := (rep y).mpr ⟨e,he,fun i hi =>
        le_antisymm (by cases y i <;> decide) ((w i hi) ▸ le i)⟩
      rw [h,hy]
    rw [show f x = false by simpa using h]
    cases f y <;> decide
  · intro x
    obtain ⟨e,he,b,hh⟩ := monoedge x
    rw [const_on x e he b hh]
    exact const_on _ e he (!b) (fun i hi => by rw [hh i hi])
  intro x
  obtain ⟨e,he,b,hh⟩ := monoedge x
  refine ⟨e,rank e he,?_⟩
  intro z hz
  exact (const_on z e he b fun i hi => (hz i hi).trans (hh i hi)).trans
    (const_on x e he b hh).symm

lemma convert_margin {q n r a b : ℕ} {δ : ℝ} (pos : 0 < r)
    (dq : δ * (q:ℝ) ≤ ((q-1:ℕ):ℝ))
    (p : ((a:ℝ)-b) / 2^n ≤ (r:ℝ)^δ) :
    (a-b)^q ≤ r^(q-1) * (2^n)^q := by
  have cmp : ((a-b:ℕ):ℝ) ≤ (r:ℝ)^δ * 2^n := by
    rcases le_total b a with h|h
    · rw [Nat.cast_sub h]
      exact (div_le_iff₀ (by positivity)).mp p
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    positivity
  have h := pow_le_pow_left₀ (by positivity) cmp q
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg r)] at h
  have lift := Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ r by exact_mod_cast pos) dq
  rw [Real.rpow_natCast] at lift
  have z := h.trans (mul_le_mul_of_nonneg_right lift (by positivity))
  exact_mod_cast z

lemma first_le {n : ℕ} (f : Cube n → Bool) :
    (∑ i : Fin n, ∑ x : Cube n,
      (if f x then (1:ℝ) else -1) * (if x i then (1:ℝ) else -1)) ≤
      ∑ x, (sens f x : ℝ) := by
  let flip := fun (x : Cube n) (i : Fin n) (j : Fin n) => if j = i then !(x j) else x j
  let d := fun (x : Cube n) (i : Fin n) => if f (flip x i) ≠ f x then (1:ℝ) else 0
  have count (x) : (sens f x:ℝ) = ∑ i, d x i := by
    unfold sens
    rw [card_filter]
    push_cast
    rfl
  simp only [count]
  rw [sum_comm (f:=d)]
  apply sum_le_sum
  intro i _
  let a := fun x : Cube n => (if f x then (1:ℝ) else -1) * (if x i then (1:ℝ) else -1)
  have inv : Function.Involutive (fun x => flip x i) := by
    intro x
    funext j
    by_cases h : j = i <;> simp [flip,h]
  have same := Equiv.sum_comp (Function.Involutive.toPerm _ inv) a
  change ∑ x, a (flip x i) = ∑ x, a x at same
  have pt (x) : a x + a (flip x i) ≤ 2 * d x i := by
    have hh : flip x i i = !(x i) := by simp [flip]
    unfold a d
    rw [hh]
    cases f x <;> cases f (flip x i) <;> cases x i <;> norm_num
  have h := sum_le_sum (s:=univ) (fun x _ => pt x)
  rw [sum_add_distrib,same,← mul_sum] at h
  change ∑ x, a x ≤ ∑ x, d x i
  linarith

theorem main : H1 → H2 → H3 → OMA.R_monotone_influence_vs_sensitivity_R1_H2_R1.H3 := by
  intro square shrink estimate
  obtain ⟨K,δ,_,_,d1,est⟩ := estimate
  have pp := sub_pos.mpr d1
  obtain ⟨q,hq⟩ := exists_nat_gt (max (1:ℝ) (1/(1-δ)))
  have two : 2 ≤ q := by
    have big : (1:ℝ) < q := (le_max_left _ _).trans_lt hq
    have : 1 < q := by exact_mod_cast big
    omega
  have dq : δ * (q:ℝ) ≤ ((q-1:ℕ):ℝ) := by
    have l := (div_lt_iff₀ pp).mp ((le_max_right _ _).trans_lt hq)
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    linarith
  refine ⟨q,two,?_⟩
  intro n r A rank meet col
  obtain ⟨hr,f,m,sd,cap,rep⟩ := realize A rank meet col
  have tight : (∑ x, (sens f x : ℝ)) / (2:ℝ)^n ≤ (r:ℝ)^δ := by
    by_contra! bad
    let c := ((∑ x, (sens f x : ℝ)) / (2:ℝ)^n) / (r:ℝ)^δ - 1
    have hc : 0 < c := sub_pos.mpr ((one_lt_div (by positivity)).mpr bad)
    have amp (k : ℕ) : ∃ (s t : ℕ) (g : Cube s → Bool), 0 < t ∧ Monotone g ∧
        (∀ x, g (fun i => !(x i)) = !(g x)) ∧
        (∀ x : Cube s, ∃ E : Finset (Fin s), E.card ≤ t ∧
          ∀ z : Cube s, (∀ i ∈ E, z i = x i) → g z = g x) ∧
        1 + (k+1:ℝ)*c ≤ ((∑ x, (sens g x : ℝ)) / (2:ℝ)^s) / (t:ℝ)^δ := by
      induction k with
      | zero => exact ⟨n,r,f,hr,m,sd,cap,by unfold c; push_cast; linarith⟩
      | succ k ih =>
        obtain ⟨s,t,g,ht,mg,dg,cg,lo⟩ := ih
        obtain ⟨h,mh,dh,ch,eq⟩ := square s t g mg dg cg
        refine ⟨s*s,t*t,h,mul_pos ht ht,mh,dh,ch,?_⟩
        rw [eq,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),
          ← sq,← div_pow,Nat.cast_succ]
        nlinarith only [lo,sq_nonneg (((∑ x, (sens g x : ℝ)) / (2:ℝ)^s) / (t:ℝ)^δ - 1),
          mul_nonneg (Nat.cast_nonneg k) hc.le]
    obtain ⟨k,hk⟩ := exists_nat_gt (2*K/c)
    obtain ⟨s,t,g,ht,mg,dg,cg,lo⟩ := amp k
    obtain ⟨p,hp⟩ := shrink s t g ht cg
    let h := fun z : Cube (64*t*t) => g (fun i => z (p i))
    have top := est t ht h (fun _ _ le => mg fun i => le (p i))
      (fun z => dg (fun i => z (p i))) (by
        intro z
        obtain ⟨E,sz,fixing⟩ := cg (fun i => z (p i))
        exact ⟨E.image p,card_image_le.trans sz,fun v eq =>
          fixing (fun i => v (p i)) (fun i hi => eq (p i) (mem_image_of_mem p hi))⟩)
    have upper := hp.trans (mul_le_mul_of_nonneg_left top (show (0:ℝ) ≤ 2 by norm_num))
    rw [← mul_assoc] at upper
    linarith only [lo,(div_le_iff₀ (by positivity)).mpr upper,(div_lt_iff₀ hc).mp hk,hc]
  have h := (div_le_div_of_nonneg_right (first_le f)
    (show (0:ℝ) ≤ 2^n by positivity)).trans tight
  let W := univ.filter (fun x : Cube n => ∃ e ∈ A, ∀ i ∈ e, x i = true)
  have w (x) : x ∈ W ↔ f x = true := by simp only [W,mem_filter,mem_univ,true_and,rep]
  apply convert_margin hr dq
  rw [total_margin f W w] at h
  change (((4 * ∑ x ∈ W, (univ.filter (fun i => x i = true)).card : ℕ) : ℝ) -
    ((2 * n * W.card : ℕ) : ℝ)) / 2^n ≤ (r:ℝ)^δ
  push_cast
  exact h

end OMA.R_monotone_influence_vs_sensitivity_R1_H2_R1_H3_R1
