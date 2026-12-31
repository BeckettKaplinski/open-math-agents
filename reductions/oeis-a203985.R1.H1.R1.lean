import OMAReductions.R_oeis_a203985_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a203985_R1_H1_R1
open Finset OMA.S_oeis_a203985
open scoped Classical
noncomputable section
open OMA.R_oeis_a203985_R1.Support

-- Trials ignore whether the head has been used. Distinct entries
-- and a fresh tail alone need no primality test on differences.

/-- Collision-free trials recur for each fixed odd prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ B : ℕ, ∃ N : ℕ, B < ((range N).filter (fun n =>
      let w := newDiag (st (n+1)).1 p
      w.Nodup ∧ ∀ x ∈ w.tail, x ∉ (st (n+1)).2)).card

/-- A sieve on just the terminal difference, allowing a bounded initial error.
This can hold even when the number of clear trials is bounded. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ C : ℕ, ∀ N : ℕ,
    4 * (((range N).filter (fun n =>
      let w := newDiag (st (n+1)).1 p
      w.Nodup ∧ ∀ x ∈ w.tail, x ∉ (st (n+1)).2)).filter fun n => ∃ M : List ℕ, ∃ z : ℕ,
      newDiag (st (n+1)).1 p = p :: (M ++ [z]) ∧ z.Prime).card ≤
      3 * ((range N).filter (fun n =>
      let w := newDiag (st (n+1)).1 p
      w.Nodup ∧ ∀ x ∈ w.tail, x ∉ (st (n+1)).2)).card + C

lemma update (n : ℕ) :
    (st (n+1)).2 = (st n).2 ∪ (st (n+1)).1.toFinset := by
  rw [st_succ]
  rfl

lemma stored_mono {i j : ℕ} (h : i ≤ j) : (st i).2 ⊆ (st j).2 := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih =>
    rw [update]
    exact ih.trans subset_union_left

lemma stored_prime (p : ℕ) (hp : p.Prime) (n : ℕ) (h : p ∈ (st n).2) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = p := by
  induction n with
  | zero => simp [st] at h
  | succ n ih =>
    rw [update,mem_union,List.mem_toFinset] at h
    rcases h with h|h
    · exact ih h
    refine ⟨n+1,by omega,?_⟩
    have ht : p ∉ (st (n+1)).1.tail :=
      fun hz => (tail_positive_nonprime _ _ hz).2 hp
    unfold a
    cases he : (st (n+1)).1 with
    | nil => simp [he] at h
    | cons t ts =>
      simp [he] at h ht
      exact (h.resolve_right ht).symm

lemma chosen (n : ℕ) :
    a (n+2) ∉ (st (n+1)).2 ∧ a (n+2) ∈ (st (n+2)).2 := by
  obtain ⟨q,M,z,hq,_,hd,_,_⟩ := st_next n
  have he : a (n+2) = q := by simp [a,hd]
  rw [he]
  refine ⟨hq.2.1 _ (mem_newDiag_head _ _),?_⟩
  rw [update (n+1)]
  exact mem_union_right _ (by simp [hd])

lemma different : Function.Injective (fun n : ℕ => a (n+2)) := by
  have diff : ∀ i j : ℕ, i < j → a (i+2) ≠ a (j+2) := by
    intro i j hij e
    have ht := stored_mono (show i+2 ≤ j+1 by omega) (chosen i).2
    exact (chosen j).1 (e ▸ ht)
  intro i j e
  exact (lt_trichotomy i j).elim (fun h => (diff i j h e).elim)
    (fun h => h.resolve_right (fun h' => diff j i h' e.symm))

lemma budget (p : ℕ) (hp : p.Prime) (ho : p ≠ 2) (N : ℕ)
    (missing : ¬ ∃ i : ℕ, 1 ≤ i ∧ a i = p) :
    ((range N).filter (fun n =>
      let w := newDiag (st (n+1)).1 p
      w.Nodup ∧ ∀ x ∈ w.tail, x ∉ (st (n+1)).2)).card ≤
      (((range N).filter (fun n =>
      let w := newDiag (st (n+1)).1 p
      w.Nodup ∧ ∀ x ∈ w.tail, x ∉ (st (n+1)).2)).filter fun n => ∃ M : List ℕ, ∃ z : ℕ,
        newDiag (st (n+1)).1 p = p :: (M ++ [z]) ∧ z.Prime).card + p := by
  let D := ((range N).filter (fun n =>
      let w := newDiag (st (n+1)).1 p
      w.Nodup ∧ ∀ x ∈ w.tail, x ∉ (st (n+1)).2))
  let F : ℕ → Prop := fun n => ∃ M : List ℕ, ∃ z : ℕ,
        newDiag (st (n+1)).1 p = p :: (M ++ [z]) ∧ z.Prime
  let S := D.filter (fun n => ¬F n)
  have sub : S.image (fun n => a (n+2)) ⊆ range p := by
    intro q hq
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hq
    obtain ⟨hc,hf⟩ := mem_filter.mp hn
    obtain ⟨nd,ht⟩ := (mem_filter.mp hc).2
    obtain ⟨shape,htwo,_⟩ := st_invariants n
    obtain ⟨M,z,hh,_,even⟩ := shape_of_next shape (hp.eq_two_or_odd.resolve_left ho)
    have hv : Valid (st (n+1)).1 (st (n+1)).2 p := by
      refine ⟨hp,?_,nd,?_⟩
      · intro x hx
        rw [hh,List.mem_cons] at hx
        rcases hx with rfl|hx
        · exact fun hu => missing (stored_prime _ hp _ hu)
        · exact ht x (by rw [hh]; exact hx)
      · intro x hx hxprime
        have hne : x ≠ 2 := fun e => ht x hx (e.symm ▸ htwo)
        rw [hh,List.tail_cons,List.mem_append,List.mem_singleton] at hx
        rcases hx with h|rfl
        · have hodd := hxprime.eq_two_or_odd.resolve_left hne
          have := even x h
          omega
        · exact hf ⟨M,x,hh,hxprime⟩
    have le : a (n+2) ≤ p := by
      unfold a
      rw [st_succ (n+1)]
      have sl := Nat.sInf_le (s := {t : ℕ | Valid (st (n+1)).1 (st (n+1)).2 t}) hv
      cases h : (st (n+1)).1 <;> simpa [step,newDiag,h] using sl
    exact mem_range.mpr (le.lt_of_ne (fun e => missing ⟨n+2,by omega,e⟩))
  have small := card_le_card sub
  rw [card_image_of_injective _ different,card_range] at small
  have eq := card_filter_add_card_filter_not (s := D) F
  change D.card ≤ (D.filter F).card + p
  unfold S at small
  omega

theorem main : H1 → H2 → OMA.R_oeis_a203985_R1.H1 := by
  intro many ratio p hp ho
  by_contra missing
  obtain ⟨C,hC⟩ := ratio p hp ho
  obtain ⟨N,hN⟩ := many p hp ho (4*p+C)
  have low := budget p hp ho N missing
  have high := hC N
  omega

end
end OMA.R_oeis_a203985_R1_H1_R1
