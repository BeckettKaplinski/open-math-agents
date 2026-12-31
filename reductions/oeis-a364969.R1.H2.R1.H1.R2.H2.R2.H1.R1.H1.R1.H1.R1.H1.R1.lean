import OMAReductions.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2_H1_R1_H1_R1_H1_R1

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A364969
-- Use the special role of row 1. Its rank increases only at even
-- positions after the initial term, so it emits every rank from 2
-- onwards without gaps. An even second visit would have to look up
-- the very first such emission. Compare the rank of the address
-- with the size of row 1 to force that emission to be early enough.
namespace OMA.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.S_oeis_a364969
open OMA.R_oeis_a364969_R1_H2_R1
  (bounds read_even rank_monotone rank_step odd_rank prefix_member prefix_size)

/-- Compare the current rank to the size of row one. -/
def H1 : Prop :=
  ∀ t : ℕ, 30 ≤ t → t % 2 = 0 →
    (pre t).count (a t) ≤ 2 * (pre t).count 1

/-- Row one emits only old values from rank eleven onwards. -/
def H2 : Prop :=
  ∀ t : ℕ, 2 ≤ t → t % 2 = 0 → a t = 1 → 11 ≤ (pre t).count 1 →
    (pre t).count 1 ∈ pre t

lemma copy_bound (t : ℕ) (ht : 2 ≤ t) (ev : t % 2 = 0) : 2 ≤ (pre t).count (a t) := by
  have h : a t ∈ pre (t-1) := by
    have e : a t = a (a (t-1)) := by
      simpa only [show t-1+1 = t by omega] using
        (read_even (index := t-1) (by omega) (by omega))
    rw [e]
    have b := bounds (t-1) (by omega)
    exact prefix_member b.1 (by omega)
  have m := List.count_pos_iff.mpr h
  have v := rank_step (t-1) (a t)
  rw [show t-1+1=t by omega,if_pos rfl] at v
  omega

-- No odd term after the first is 1, since the preceding even
-- lookup repeats a value. Thus an odd term and its following copy
-- differ. This gives a uniform bound for every label, not just 1.
lemma half_prefix (t : ℕ) (ht : 6 ≤ t) (he : t%2 = 0) (y : ℕ) :
    2 * (pre t).count y ≤ t := by
  obtain ⟨k,rfl⟩ : ∃ k, t = 6+2*k := ⟨(t-6)/2,by omega⟩
  clear ht he
  induction k with
  | zero =>
    change 2 * (pre 6).count y ≤ 6
    by_cases h : y ∈ pre 6
    · exact (show ∀ x ∈ pre 6, 2 * (pre 6).count x ≤ 6 by decide +kernel) y h
    · have h0 : ¬ 0 < (pre 6).count y := fun p => h (List.count_pos_iff.mp p)
      omega
  | succ k ih =>
    let j := 6+2*k
    have d := copy_bound j (by dsimp [j]; omega) (by dsimp [j]; omega)
    have r : a (j+1) = (pre j).count (a j) := odd_rank
      (by dsimp [j]; omega) (by dsimp [j]; omega)
    have b := (bounds (a (j+1)) (by omega)).2
    have g : a (j+1+1) = a (a (j+1)) :=
      read_even (by omega) (by dsimp [j]; omega)
    rw [show 6+2*(k+1) = j+1+1 by dsimp [j]; omega,rank_step,rank_step]
    change 2 * (pre j).count y ≤ j at ih
    split <;> split <;> omega

lemma emit_one (x t : ℕ) (hx : 2 ≤ x) (hi : x ≤ (pre t).count 1) :
    ∃ k, 2 ≤ k ∧ k ≤ t ∧ k % 2 = 0 ∧ a k = 1 ∧ (pre k).count 1 = x := by
  induction t with
  | zero =>
    have u : (pre 0).count 1 = 0 := rfl
    omega
  | succ t ih =>
    by_cases h : x ≤ (pre t).count 1
    · obtain ⟨k,p,b,e,u,v⟩ := ih h
      exact ⟨k,p,by omega,e,u,v⟩
    have a1 : a (t+1) = 1 := by
      by_contra hn
      rw [rank_step,if_neg hn] at hi
      omega
    have u := List.count_le_length (l := pre (t+1)) (a := 1)
    rw [prefix_size] at u
    have e : (t+1) % 2 = 0 := by
      by_contra he
      have c := copy_bound t (by omega) (by omega)
      rw [odd_rank (by omega) (by omega)] at a1
      omega
    exact ⟨t+1,by omega,le_rfl,e,a1,by rw [rank_step,if_pos a1] at hi ⊢; omega⟩

lemma twice (large : H2) (t x : ℕ) (hx : 11 ≤ x)
    (hi : x ≤ (pre t).count 1) : 2 ≤ (pre (t+1)).count x := by
  obtain ⟨k,p,b,e,u,v⟩ := emit_one x t (by omega) hi
  have m := large k p e u (by omega)
  rw [v] at m
  have g : a (k+1) = x := by rw [odd_rank (by omega) (by omega),u,v]
  have pos := List.count_pos_iff.mpr m
  have w : (pre (k+1)).count x ≤ (pre (t+1)).count x :=
    rank_monotone _ (by omega : k+1 ≤ t+1)
  rw [rank_step,if_pos g] at w
  omega

lemma small (t x j : ℕ) (ht : 30 ≤ t) (hx : 0 < x) (eq : x = a j)
    (hj : j ≤ (pre t).count (a t)) (h : x ≤ 10) : 2 ≤ (pre (t+1)).count x := by
  by_cases late : 73 ≤ t
  · have e : ∀ v ∈ List.range 10, 2 ≤ (pre 73).count (v+1) := by decide +kernel
    have d := e (x-1) (List.mem_range.mpr (by omega))
    rw [show x-1+1=x by omega] at d
    exact d.trans (rank_monotone x (by omega : 73 ≤ t+1))
  have b : (pre t).count (a t) ≤ (pre 73).count (a t) :=
    rank_monotone _ (by omega : t ≤ 73)
  have f : ∀ y ∈ pre 73, (pre 73).count y ≤ 17 := by decide +kernel
  have g := f (a t) (prefix_member (by omega) (by omega))
  have l : ∀ i ∈ List.range 18, a i ≤ 6 := by decide +kernel
  have m := l j (List.mem_range.mpr (by omega))
  have e : ∀ v ∈ List.range 6, 2 ≤ (pre 30).count (v+1) := by decide +kernel
  have d := e (x-1) (List.mem_range.mpr (by omega))
  rw [show x-1+1=x by omega] at d
  exact d.trans (rank_monotone x (by omega : 30 ≤ t+1))

theorem main : H1 → H2 → OMA.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro comp large n hn he
  obtain ⟨t,rfl⟩ : ∃ t, n = t+1+1 := ⟨n-2,by omega⟩
  let j := (pre t).count (a t)
  have jv : a (t+1) = j := odd_rank (by omega) (by omega)
  have lookup : a (t+1+1) = a j := by rw [read_even (by omega) he,jv]
  have pos := (bounds (t+1+1) (by omega)).1
  rw [lookup] at pos
  have cnt : 2 ≤ (pre (t+1)).count (a j) := by
    by_cases h : a j ≤ 10
    · exact small t _ j (by omega) pos rfl le_rfl h
    have prior := (bounds j (by
      have m := (bounds (t+1) (by omega)).1
      omega)).2
    by_cases even : j%2 = 0
    · have jt : j ≤ t := by
        have v := List.count_le_length (l := pre t) (a := a t)
        rw [prefix_size] at v
        exact v
      exact (copy_bound j (by omega) even).trans
        (rank_monotone _ (by omega : j ≤ t+1))
    have rhs : 2 * a j ≤ j := by
      have e : a j = (pre (j-1)).count (a (j-1)) := by
        simpa only [show j-1+1=j by omega] using
          (odd_rank (index := j-1) (by omega) (by omega))
      have b := half_prefix (j-1) (by omega) (by omega) (a (j-1))
      omega
    have bound : j ≤ 2 * (pre t).count 1 := comp t (by omega) (by omega)
    exact twice large t _ (by omega) (by omega)
  rw [rank_step,if_pos rfl,lookup]
  omega

end OMA.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
