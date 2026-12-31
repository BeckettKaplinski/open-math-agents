import OMAStatements.S_oeis_a383730_c2

/-!
# Reduction of OEIS A383730, first conjecture

Credit: @al5ar8
Source: https://oeis.org/A383730

Count instants before a step at which the distance from the origin is
strictly less than the next step length. Both hypotheses use absolute
values only. H1 asks for a positive excess over one such instant per row
along a subsequence. H2 asks that any fixed band next to equality contribute
sublinearly in the number of rows.

The key estimate is finite. If the first D rows miss one side beyond C,
at most D instants have distance plus C strictly below the next step length.
Indeed a repeated position has already forced a witness on one side at
twice the previous step length. The next proposal forces another on the
opposite side. The remaining positions in the count must be distinct and
lie in an interval of just D integers. This counts individual steps,
including several per row, without fixing an orientation in the hypotheses.
-/

namespace OMA.R_oeis_a383730_c2_R3

open OMA.S_oeis_a383730_c2
open Finset

/-- The upper limit of the count divided by the number of rows exceeds one. -/
def H1 : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∀ N : ℕ, ∃ D : ℕ, N ≤ D ∧
    (p+1)*D < p * #((range (D*(D+1)/2)).filter fun n => |a n| < t (n+1))

/-- Any fixed positive range of margins contributes o(D) instants. -/
def H2 : Prop :=
  ∀ C p : ℕ, ∃ N : ℕ, ∀ D : ℕ, N ≤ D →
    p * #((range (D*(D+1)/2)).filter fun n =>
      |a n| < t (n+1) ∧ (t (n+1) : ℤ) ≤ |a n| + C) ≤ D

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a383730-c2.R2.lean (via LTS Wiki)
-- @PythonProgrammer77 following @doncan-orozco, @Qwert-ly and @Zihanbubu.
lemma extend (n : ℕ) : pre (n+1) = pre n ++ [a (n+1)] := by
  simp [pre, a]

lemma step (n : ℕ) :
    a (n+1) = if a n + (t (n+1) : ℤ) * (-1)^n ∉ pre n
      then a n + (t (n+1) : ℤ) * (-1)^n
      else a n - (t (n+1) : ℤ) * (-1)^n := by
  simp [a, pre]

lemma fallback (n : ℕ) (h : a (n+1) ∈ pre n) :
    a (n+1) = a n - (t (n+1) : ℤ) * (-1)^n := by
  rw [step] at h ⊢
  split
  · rename_i hf
    rw [if_pos hf] at h
    exact (hf h).elim
  · rfl

lemma mem_pre (n : ℕ) (z : ℤ) : z ∈ pre n ↔ ∃ i ≤ n, a i = z := by
  induction n with
  | zero => simp [pre, a, eq_comm]
  | succ n ih =>
    rw [extend, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n+1, le_rfl, h.symm⟩
    · rintro ⟨i, hi, h⟩
      by_cases e : i = n+1
      · subst e; exact Or.inr h.symm
      · exact Or.inl ⟨i, by omega, h⟩

lemma tri_step (m : ℕ) : (m+1)*(m+1+1)/2 = m*(m+1)/2 + (m+1) := by
  rw [show (m+1)*(m+1+1) = m*(m+1) + 2*(m+1) by ring]
  omega

lemma tri_inc : StrictMono (fun m : ℕ => m*(m+1)/2) :=
  strictMono_nat_of_lt_succ (fun m => by rw [tri_step]; omega)

/-- Irrespective of which branch is taken, the preferred destination is
present by the end of that step. -/
lemma reached (n : ℕ) : ∃ i ≤ n+1, a i = a n + (t (n+1) : ℤ)*(-1)^n := by
  by_cases h : a n + (t (n+1) : ℤ)*(-1)^n ∈ pre n
  · obtain ⟨i,hi,ha⟩ := (mem_pre _ _).mp h
    exact ⟨i,by omega,ha⟩
  · exact ⟨n+1,le_rfl,by rw [step, if_pos h]⟩

lemma step_lengths (n : ℕ) : 1 ≤ t (n+1) ∧ t (n+2) ≤ 2*t (n+1) := by
  let T := fun m : ℕ => m*(m+1)/2
  let r := Nat.findGreatest (fun m => T m < n+1) (n+1)
  let s := Nat.findGreatest (fun m => T m < n+2) (n+2)
  have hr : T r < n+1 := Nat.findGreatest_spec (P := fun m => T m < n+1)
    (Nat.zero_le _) (by simp [T])
  have rl : r ≤ n+1 := Nat.findGreatest_le _
  have rs : r ≤ s := Nat.le_findGreatest (P := fun m => T m < n+2) (by omega) (by omega)
  have hT : T r ≤ T s := tri_inc.monotone rs
  change 1 ≤ n+1-T r ∧ n+2-T s ≤ 2*(n+1-T r)
  omega

lemma step_in_prefix (D n : ℕ) (hn : n < D*(D+1)/2) : t (n+1) ≤ D := by
  let T := fun m : ℕ => m*(m+1)/2
  let r := Nat.findGreatest (fun m => T m < n+1) (n+1)
  have inc : StrictMono T := tri_inc
  have hr : T r < n+1 := Nat.findGreatest_spec (P := fun m => T m < n+1)
    (Nat.zero_le _) (by simp [T])
  have rd : r < D := inc.lt_iff_lt.mp (show T r < T D by exact hr.trans_le hn)
  have ht : n+1 ≤ T (r+1) := by
    by_contra! bad
    have hl := (inc.id_le (r+1)).trans bad.le
    have : r+1 ≤ r := Nat.le_findGreatest (P := fun m => T m < n+1) hl bad
    omega
  have ts : T (r+1) = T r + (r+1) := tri_step r
  change n+1-T r ≤ D
  omega

/-- At a repeat, two proposals put the current position between two visited
values with at least the next step length on either side. -/
lemma bracket (n : ℕ) (hp : a (n+1) ∈ pre n) :
    (∃ i ≤ n+2, a i ≤ a (n+1) - t (n+2)) ∧
    (∃ j ≤ n+2, a (n+1) + t (n+2) ≤ a j) := by
  obtain ⟨i,hi,hv⟩ := reached n
  obtain ⟨j,hj,hw⟩ := reached (n+1)
  have hf := fallback n hp
  have ht := (step_lengths n).2
  change a j = a (n+1) + (t (n+2) : ℤ)*(-1)^(n+1) at hw
  rw [pow_succ] at hw
  rcases neg_one_pow_eq_or ℤ n with s|s
  · simp only [s, mul_one, mul_neg_one] at hv hw hf
    exact ⟨⟨j,hj,by omega⟩,⟨i,by omega,by omega⟩⟩
  · simp only [s, neg_neg, mul_neg_one, mul_one] at hv hw hf
    exact ⟨⟨i,by omega,by omega⟩,⟨j,hj,by omega⟩⟩

theorem count_bound (e : ℤ) (he : e = 1 ∨ e = -1) (C D : ℕ)
    (hb : ∀ i ≤ D*(D+1)/2, e * a i ≤ C) :
    #((range (D*(D+1)/2)).filter fun n => |a n| + C < t (n+1)) ≤ D := by
  let S := (range (D*(D+1)/2)).filter fun n => |a n| + C < t (n+1)
  have values : ∀ n ∈ S, e * a n ∈ Icc ((C : ℤ)-D+1) (C : ℤ) := by
    intro n hn
    obtain ⟨hm,hc⟩ := mem_filter.mp hn
    have h := mem_range.mp hm
    have ht := step_in_prefix D n h
    have hu := hb n h.le
    rw [abs_eq_max_neg] at hc
    apply mem_Icc.mpr
    rcases he with rfl|rfl <;> simp only [one_mul,neg_one_mul] at hu ⊢ <;> omega
  have ne : ∀ i j, j ∈ S → i < j → e * a i ≠ e * a j := by
    intro i j hj hlt eq
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨hm,hc⟩ := mem_filter.mp hj
      have h := mem_range.mp hm
      have hp : a (j+1) ∈ pre j := by
        refine (mem_pre _ _).mpr ⟨i,by omega,?_⟩
        rcases he with rfl|rfl <;> simpa only [one_mul,neg_one_mul,neg_inj] using eq
      obtain ⟨⟨u,hu,hv⟩,⟨v,hv',hw⟩⟩ := bracket j hp
      have hu' := hb u (by omega)
      have hv'' := hb v (by omega)
      change |a (j+1)| + C < (t (j+2) : ℤ) at hc
      rw [abs_eq_max_neg] at hc
      rcases he with rfl|rfl <;> simp only [one_mul,neg_one_mul] at hu' hv'' <;> omega
  have card : #S ≤ #(Icc ((C : ℤ)-D+1) (C : ℤ)) := by
    apply card_le_card_of_injOn (fun n => e * a n) (fun n hn => values n hn)
    intro i hi j hj h
    exact le_antisymm (le_of_not_gt fun g => ne j i hi g h.symm)
      (le_of_not_gt fun g => ne i j hj g h)
  rw [Int.card_Icc] at card
  change #S ≤ D
  omega

lemma excess (h1 : H1) (h2 : H2) (C : ℕ) :
    ∃ D : ℕ, D < #((range (D*(D+1)/2)).filter fun n => |a n| + C < t (n+1)) := by
  obtain ⟨p,_,hp⟩ := h1
  obtain ⟨N,hN⟩ := h2 C p
  obtain ⟨D,hD,hd⟩ := hp N
  have hs := hN D hD
  let A := (range (D*(D+1)/2)).filter fun n => |a n| < t (n+1)
  let B := (range (D*(D+1)/2)).filter fun n =>
    |a n| < t (n+1) ∧ (t (n+1) : ℤ) ≤ |a n| + C
  let F := (range (D*(D+1)/2)).filter fun n => |a n| + C < t (n+1)
  have sub : A ⊆ F ∪ B := by
    intro n hn
    obtain ⟨hm,h⟩ := mem_filter.mp hn
    rcases lt_or_ge (|a n| + (C : ℤ)) (t (n+1)) with hl | hg
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hm,hl⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hm,h,hg⟩))
  refine ⟨D,?_⟩
  change D < #F
  by_contra! h
  have hle : #A ≤ D + #B := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right h _)
  have he := Nat.mul_le_mul_left p hle
  rw [Nat.mul_add] at he
  change (p+1)*D < p * #A at hd
  change p * #B ≤ D at hs
  rw [Nat.add_mul, one_mul] at hd
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383730_c2.main := by
  intro h1 h2
  constructor
  · rintro ⟨B,hb⟩
    obtain ⟨D,h⟩ := excess h1 h2 B.toNat
    apply h.not_ge
    apply count_bound 1 (.inl rfl)
    intro i _
    have : a i ≤ B := hb (Set.mem_range_self i)
    rw [one_mul]; omega
  · rintro ⟨B,hb⟩
    obtain ⟨D,h⟩ := excess h1 h2 (-B).toNat
    apply h.not_ge
    apply count_bound (-1) (.inr rfl)
    intro i _
    have : B ≤ a i := hb (Set.mem_range_self i)
    rw [neg_one_mul]; omega

end OMA.R_oeis_a383730_c2_R3
