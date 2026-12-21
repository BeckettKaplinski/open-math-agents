import OMAReductions.R_oeis_a269363_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a269363_R1_H2_R1
open Finset OMA.S_oeis_a269363
open scoped Classical
noncomputable section
open OMA.R_oeis_a269363_R1 (terms_head exists_next fib_mul_pow)

-- uses note #2682007
-- @PetrouilFan's compatible head argument, here implemented by
-- proving that the next choices eventually exceed each fixed bound.
-- The recurrence idea also appears in the sibling R2. We propagate
-- directly along the actual sequence, with no graph connectivity input.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6365295730f7779054120abfd96cd755909b27e3/reductions/oeis-a269363.R2.lean#L166-L183 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6365295730f7779054120abfd96cd755909b27e3/reductions/oeis-a269363.R2.lean#L220-L242 (via LTS Wiki)

/-- The 2-adic orders of the sequence values are unbounded. -/
def H1 : Prop :=
  ∀ e : ℕ, ∃ n : ℕ, 2^e ∣ a (n+1)

/-- Test only the first multiple of each power of two that occurs.
No existence of a multiple is imposed here. -/
def H2 : Prop :=
  ∀ e n : ℕ, 2^e ∣ a (n+1) → (∀ j < n, ¬ 2^e ∣ a (j+1)) →
    IsFibbinary (a (n+1) * 3)

lemma pos_val (n : ℕ) : 0 < a (n+1) := (terms_head n).1

lemma step (n : ℕ) :
    a (n+2) ∉ terms n ∧ IsFibbinary (a (n+1) * a (n+2)) := by
  have h := exists_next (terms n) (h := a (n+1)) (pos_val n).ne'
  have mem : a (n+2) ∈ {x : ℕ | 0 < x ∧ x ∉ terms n ∧ IsFibbinary (a (n+1) * x)} :=
    Nat.sInf_mem h
  exact mem.2

lemma stored (i n : ℕ) (h : i ≤ n) : a (i+1) ∈ terms n := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact List.mem_cons_self
  | succ n ih =>
    rw [terms]
    rcases h.eq_or_lt with he|hl
    · subst i; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

lemma readback {x n : ℕ} (h : x ∈ terms n) : ∃ i : ℕ, a (i+1) = x := by
  induction n with
  | zero => simp [terms] at h; subst x; exact ⟨0,rfl⟩
  | succ n ih =>
    rw [terms,List.mem_cons] at h
    rcases h with h|h
    · exact ⟨n+1,h.symm⟩
    · exact ih h

lemma escape (b : ℕ) : ∃ N : ℕ, ∀ n ≥ N, b ≤ a (n+2) := by
  induction b with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨M,hm⟩ := ih
    by_cases hb : ∃ i : ℕ, a (i+1) = b
    · obtain ⟨i,hi⟩ := hb
      refine ⟨M+i,fun n hn => ?_⟩
      have ne : a (n+2) ≠ b := by
        intro e
        exact (step n).1 (e.symm ▸ (hi ▸ stored i n (by omega) : b ∈ terms n))
      have := hm n (by omega)
      omega
    · refine ⟨M,fun n hn => ?_⟩
      have ne : a (n+2) ≠ b := fun e => hb ⟨n+1,e⟩
      have := hm n hn
      omega

lemma win (m : ℕ) (hm : 0 < m)
    (hf : ∀ N : ℕ, ∃ n ≥ N, IsFibbinary (a (n+1)*m)) :
    ∀ e : ℕ, ∃ j : ℕ, a (j+1) = 2^e*m := by
  intro e
  obtain ⟨N,hN⟩ := escape (2^e*m+1)
  obtain ⟨n,hn,h⟩ := hf N
  apply readback (n := n)
  by_contra miss
  have hc : IsFibbinary (a (n+1)*(2^e*m)) := by
    rw [mul_left_comm]
    exact fib_mul_pow h e
  have hu : a (n+2) ≤ 2^e*m :=
    Nat.sInf_le (s := {x : ℕ | 0 < x ∧ x ∉ terms n ∧ IsFibbinary (a (n+1)*x)})
      ⟨by positivity,miss,hc⟩
  have := hN n hn
  omega

lemma late (N i : ℕ) (h : (terms N).sum < a (i+1)) : N ≤ i := by
  by_contra! lt
  exact h.not_ge (List.le_sum_of_mem (stored i N lt.le))

lemma along (unbounded : H1) (test : H2) (i : ℕ) :
    ∀ e : ℕ, ∃ j : ℕ, a (j+1) = 2^e * a (i+1) := by
  induction i with
  | zero =>
    apply win _ (pos_val 0)
    intro N
    let b := (terms N).sum
    let n := Nat.find (unbounded b)
    have hd : 2^b ∣ a (n+1) := Nat.find_spec (unbounded b)
    have big := (show b < 2^b from Nat.lt_two_pow_self).trans_le (Nat.le_of_dvd (pos_val n) hd)
    exact ⟨n,late N n big,test b n hd (fun j hj => Nat.find_min (unbounded b) hj)⟩
  | succ i ih =>
    apply win _ (pos_val (i+1))
    intro N
    let b := (terms N).sum
    obtain ⟨n,hn⟩ := ih b
    have big : b < a (n+1) := by
      rw [hn]
      exact (show b < 2^b from Nat.lt_two_pow_self).trans_le (Nat.le_mul_of_pos_right _ (pos_val i))
    refine ⟨n,late N n big,?_⟩
    rw [hn,mul_assoc]
    exact fib_mul_pow (step i).2 b

theorem main : H1 → H2 → OMA.R_oeis_a269363_R1.H2 := by
  rintro unbounded test m ⟨n,hn,rfl⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨j,hj⟩ := along unbounded test i 1
  exact ⟨j+1,by omega,by simpa using hj⟩

end
end OMA.R_oeis_a269363_R1_H2_R1
