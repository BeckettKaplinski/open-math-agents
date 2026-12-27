import OMAStatements.S_oeis_a039671
import Mathlib

-- Problem: A039671: Row sums up to the main diagonal of the "postage stamp" array (n,m) defined in A007059.
-- Upstream: formal-conjectures statements/oeis-a039671.lean:0 (declaration OMA.S_oeis_a039671.main)
-- Credit: @npnelson (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Proof. Let S k n be the finite set of lists of integers in [1, k] with sum n, built by the
-- same recursion as the array: a list of sum n + 1 is (j + 1) :: t with j < min (n + 1) k and t
-- of sum n - j. Then S k n has postage k n elements, and the blocks of a composition give a
-- bijection between compositions of n with parts at most k and S k n. Finally postage 0 n = 0
-- for n > 0, so the two sums agree term by term.

namespace Postage039671Proof
open OMA.S_oeis_a039671 Finset

def S (k : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => (Finset.univ : Finset (Fin (min (n+1) k))).biUnion
      fun j => (S k (n - j.val)).image (List.cons (j.val + 1))
termination_by n => n
decreasing_by omega

lemma card_S (k : ℕ) : ∀ n, (S k n).card = postage k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [S, postage]; simp
    | succ m =>
      rw [S, postage, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro j _
        rw [Finset.card_image_of_injective _ (List.cons_injective), ih (m - j.val) (by omega)]
      · intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        simp only [mem_image]
        rintro _ ⟨_, _, rfl⟩ ⟨_, _, he⟩
        exact hij (Fin.ext (Nat.succ.inj (List.cons.inj he).1).symm)

lemma mem_S (k : ℕ) : ∀ n (l : List ℕ),
    l ∈ S k n ↔ (∀ a ∈ l, 0 < a ∧ a ≤ k) ∧ l.sum = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l
    cases n with
    | zero =>
      cases l <;> simp [S] <;> omega
    | succ m =>
      rw [S, Finset.mem_biUnion]
      constructor
      · simp only [Finset.mem_image]
        rintro ⟨j, _, t, ht, rfl⟩
        obtain ⟨h1, h2⟩ := (ih (m - j.val) (by omega) t).mp ht
        have hj := lt_min_iff.mp j.isLt
        rw [List.forall_mem_cons, List.sum_cons, h2]
        exact ⟨⟨⟨by omega, by omega⟩, h1⟩, by omega⟩
      · rintro ⟨h1, h2⟩
        cases l with
        | nil => simp at h2
        | cons b t =>
          have hb := h1 b (by simp)
          rw [List.sum_cons] at h2
          have hlt : b - 1 < min (m+1) k := lt_min_iff.mpr ⟨by omega, by omega⟩
          refine ⟨⟨b - 1, hlt⟩, Finset.mem_univ _, ?_⟩
          rw [Finset.mem_image]
          refine ⟨t, (ih (m - (b - 1)) (by omega) t).mpr
            ⟨fun a ha => h1 a (List.mem_cons_of_mem _ ha), by omega⟩, ?_⟩
          show (b - 1 + 1) :: t = b :: t
          rw [Nat.sub_add_cancel hb.1]

lemma card_bounded (n k : ℕ) : Nat.card (Bounded n k) = (S k n).card := by
  rw [← Nat.card_eq_finsetCard (S k n)]
  apply Nat.card_congr
  exact
    { toFun := fun c => ⟨c.1.blocks,
        (mem_S k n _).mpr ⟨fun a ha => ⟨c.1.blocks_pos ha, c.2 a ha⟩, c.1.blocks_sum⟩⟩
      invFun := fun l =>
        ⟨⟨l.1, fun {i} hi => (((mem_S k n _).mp l.2).1 i hi).1, ((mem_S k n _).mp l.2).2⟩,
          fun a ha => (((mem_S k n _).mp l.2).1 a ha).2⟩
      left_inv := fun c => rfl
      right_inv := fun l => rfl }

end Postage039671Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a039671.main := by
  intro n hn
  rw [Finset.sum_range_succ']
  have h0 : OMA.S_oeis_a039671.postage 0 n = 0 := by
    cases n with
    | zero => omega
    | succ m =>
      rw [OMA.S_oeis_a039671.postage]
      exact Finset.sum_eq_zero fun j _ => (Nat.not_lt_zero _ (lt_min_iff.mp j.isLt).2).elim
  rw [h0, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [Postage039671Proof.card_bounded, Postage039671Proof.card_S]
