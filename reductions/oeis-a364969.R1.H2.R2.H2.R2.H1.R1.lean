import OMAReductions.R_oeis_a364969_R1_H2_R2_H2_R2

/-!
# A364969: two three-row tests for the nested count bound
Credit: @qtyan0721 with OpenAI Codex (GPT-6).
Source: https://oeis.org/A364969
Target: the first step of #377788, using the ancestor prefix lemmas
of @anywheredoor. Rank counting also occurs in @NIGHTPURI's #329800.

If a(w) = b on a finite set W, sum the counts of b in prefixes
of lengths D_w(n), w in W. Once the lengths dominate the indices
in W, each pair of new terms can increase the sum by at most one.
Such an increase forces b at the next even lookup. Thus, on odd
prefixes n, the excess of D_b(n+2) over that sum cannot decrease.
Starting at n=147 gives surpluses 3 and 16 for {1,2,4} and {3,6,7}.
Only shorter-prefix counts occur on the right of the two open tests.
-/

namespace OMA.R_oeis_a364969_R1_H2_R2_H2_R2_H1_R1
open OMA.S_oeis_a364969 Finset
open OMA.R_oeis_a364969_R1_H2_R2 (bounds even_step odd_step cnt_succ)

def H1 : Prop :=
  ∀ t : ℕ, 149 ≤ t → t % 2 ≠ 0 → ∀ x y : ℕ,
    (pre ((pre t).count x)).count y ≤
      (pre ((pre (t-2)).count 1)).count 1 +
      (pre ((pre (t-2)).count 2)).count 1 +
      (pre ((pre (t-2)).count 4)).count 1 + 3

def H2 : Prop :=
  ∀ t : ℕ, 149 ≤ t → t % 2 ≠ 0 → ∀ x y : ℕ,
    (pre ((pre t).count x)).count y ≤
      (pre ((pre (t-2)).count 3)).count 2 +
      (pre ((pre (t-2)).count 6)).count 2 +
      (pre ((pre (t-2)).count 7)).count 2 + 16

lemma mono_count (x : ℕ) {i j : ℕ} (le : i ≤ j) :
    (pre i).count x ≤ (pre j).count x := by
  have hm : Monotone (fun n => (pre n).count x) := by
    apply monotone_nat_of_le_succ
    intro n
    change (pre n).count x ≤ (pre (n+1)).count x
    rw [cnt_succ]
    omega
  exact hm le

lemma gain (W : Finset ℕ) (n b : ℕ) :
    (∑ w ∈ W, (pre ((pre (n+1)).count w)).count b) =
      (∑ w ∈ W, (pre ((pre n).count w)).count b) +
      if a (n+1) ∈ W ∧ a ((pre (n+1)).count (a (n+1))) = b then 1 else 0 := by
  classical
  let z := a (n+1)
  let c : ℕ := if a ((pre (n+1)).count z) = b then 1 else 0
  have single (w : ℕ) :
      (pre ((pre (n+1)).count w)).count b =
      (pre ((pre n).count w)).count b + if z = w then c else 0 := by
    by_cases he : z = w
    · subst w
      unfold c z
      rw [cnt_succ n,if_pos rfl,cnt_succ,if_pos rfl]
    · have neq : a (n+1) ≠ w := he
      rw [cnt_succ n,if_neg neq,if_neg he]
      simp
  simp_rw [single]
  rw [sum_add_distrib,sum_ite_eq]
  unfold c z
  by_cases h : a (n+1) ∈ W <;> simp [h]

/-- In a pair, the first occurrence in W forces the rank to be
outside W. Either possible gain then forces b in the same position. -/
lemma pair (W : Finset ℕ) (b n : ℕ) (ho : n%2 ≠ 0)
    (common : ∀ w ∈ W, a w = b)
    (room : ∀ w ∈ W, ∀ v ∈ W, v ≤ (pre n).count w) :
    (∑ w ∈ W, (pre ((pre (n+2)).count w)).count b) + (pre (n+2)).count b ≤
      (∑ w ∈ W, (pre ((pre n).count w)).count b) + (pre (n+4)).count b := by
  have rank : a (n+2) = (pre (n+1)).count (a (n+1)) :=
    odd_step (m:=n+1) (by omega) (by omega)
  have lookup : a (n+3) = a (a (n+2)) :=
    even_step (m:=n+2) (by omega) (by omega) (bounds _ (by omega)).1 (bounds _ (by omega)).2
  have sep (h : a (n+1) ∈ W) : a (n+2) ∉ W := by
    intro h'
    have le := room _ h _ h'
    rw [cnt_succ n,if_pos rfl] at rank
    omega
  have endstep := mono_count b (show n+3 ≤ n+4 by omega)
  rw [gain W (n+1),gain W n]
  by_cases hu : a (n+1) ∈ W
  · have hn := sep hu
    simp only [hn,false_and,if_false,add_zero]
    split
    · rename_i h
      have hit : a (n+3) = b := lookup.trans ((congrArg a rank).trans h.2)
      rw [cnt_succ (n+2), if_pos hit] at endstep
      omega
    · have := mono_count b (show n+2 ≤ n+4 by omega)
      omega
  · simp only [hu,false_and,if_false,add_zero]
    split
    · rename_i h
      have hit := lookup.trans (common _ h.1)
      rw [cnt_succ (n+2), if_pos hit] at endstep
      omega
    · have := mono_count b (show n+2 ≤ n+4 by omega)
      omega

theorem propagate (W : Finset ℕ) (b s c : ℕ) (so : s%2 ≠ 0)
    (common : ∀ w ∈ W, a w = b)
    (room : ∀ w ∈ W, ∀ v ∈ W, v ≤ (pre s).count w)
    (seed : (∑ w ∈ W, (pre ((pre s).count w)).count b) + c ≤ (pre (s+2)).count b)
    (n : ℕ) (sn : s ≤ n) (ho : n%2 ≠ 0) :
    (∑ w ∈ W, (pre ((pre n).count w)).count b) + c ≤ (pre (n+2)).count b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases e : n=s
    · subst n
      exact seed
    obtain ⟨m,eq⟩ : ∃ m : ℕ, n=m+2 := ⟨n-2,by omega⟩
    subst n
    have prev := ih m (by omega) (by omega) (by omega)
    have step := pair W b m (by omega) common (fun w hw v hv =>
      (room w hw v hv).trans (mono_count w (by omega)))
    rw [show m+2+2=m+4 by omega]
    omega

theorem lower_one (n : ℕ) (sn : 147 ≤ n) (ho : n%2 ≠ 0) :
    (pre ((pre n).count 1)).count 1 +
    (pre ((pre n).count 2)).count 1 +
    (pre ((pre n).count 4)).count 1 + 3 ≤ (pre (n+2)).count 1 := by
  have h := propagate {1,2,4} 1 147 3 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n sn ho
  simp at h
  omega

theorem lower_two (n : ℕ) (sn : 147 ≤ n) (ho : n%2 ≠ 0) :
    (pre ((pre n).count 3)).count 2 +
    (pre ((pre n).count 6)).count 2 +
    (pre ((pre n).count 7)).count 2 + 16 ≤ (pre (n+2)).count 2 := by
  have h := propagate {3,6,7} 2 147 16 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n sn ho
  simp at h
  omega

lemma initial (x y t n k l : ℕ) (ht : t ≤ n)
    (xs : (pre n).all (fun i => decide ((pre n).count i ≤ k)) = true)
    (ys : (pre k).all (fun i => decide ((pre k).count i ≤ l)) = true) :
    (pre ((pre t).count x)).count y ≤ l := by
  simp only [List.all_eq_true, decide_eq_true_eq] at xs ys
  have mx : (pre n).count x ≤ k := by
    by_contra! h
    exact h.not_ge (xs x (List.count_pos_iff.mp (by omega)))
  refine (mono_count y ((mono_count x ht).trans mx)).trans ?_
  by_contra! h
  exact h.not_ge (ys y (List.count_pos_iff.mp (by omega)))

theorem main : H1 → H2 → OMA.R_oeis_a364969_R1_H2_R2_H2_R2.H1 := by
  intro h1 h2 t _ odd x y
  by_cases small : t < 73
  · rw [if_pos small]
    exact initial x y t 72 17 7 (by omega) (by decide +kernel) (by decide +kernel)
  rw [if_neg small]
  by_cases early : t < 149
  · have m := initial x y t 148 28 9 (by omega) (by decide +kernel) (by decide +kernel)
    have a1 := mono_count 1 (show 73 ≤ t by omega)
    have a2 := mono_count 2 (show 73 ≤ t by omega)
    have z : (pre 73).count 1 = 13 ∧ (pre 73).count 2 = 17 := by decide +kernel
    omega
  have eq : t-2+2=t := by omega
  have first := lower_one (t-2) (by omega) (by omega)
  have second := lower_two (t-2) (by omega) (by omega)
  rw [eq] at first second
  exact le_min ((h1 t (by omega) odd x y).trans first)
    ((h2 t (by omega) odd x y).trans second)

end OMA.R_oeis_a364969_R1_H2_R2_H2_R2_H1_R1
