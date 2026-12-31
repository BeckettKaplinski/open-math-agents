import OMAReductions.R_oeis_a401046_R2
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A401046
-- Strengthens @ledester's H2_holds in #415216, adapting the
-- injection behind #415062 to a smaller product of intervals.

open Finset

-- Remove both empty rows (p = 0,1) and the unused columns below d.
-- The number of maps and degree cutoff may be any positive integers.
private theorem powerBoxes (t d R : ℕ) (ht : 0 < t) (hd : 0 < d)
    (f : Fin t → ℕ → ℕ) (A : Finset ℕ) (inj : ∀ i, Function.Injective (f i))
    (bad : ∀ k ∈ A, ∃ (i : Fin t) (p e : ℕ), 2 ≤ p ∧ d ≤ e ∧
      f i k = p^e ∧ p^e ≤ R^d) :
    A.card ≤ t * (R - 1) * (Nat.log 2 (R^d) + 1 - d) := by
  classical
  let _ : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  choose! i p e hp he eq le using bad
  let boxes := (univ (α := Fin t) ×ˢ Icc 2 R) ×ˢ Icc d (Nat.log 2 (R^d))
  have h : A.card ≤ boxes.card := by
    apply card_le_card_of_injOn (fun k => ((i k,p k),e k))
    · intro k hk
      have lo := hp k hk
      have b := (Nat.pow_le_pow_right (by omega : 0 < p k) (he k hk)).trans (le k hk)
      have bound : p k ≤ R := by
        by_contra! gt
        exact (not_lt_of_ge b) (Nat.pow_lt_pow_left gt hd.ne')
      have l := Nat.le_log_of_pow_le (by decide : 1 < 2)
        ((Nat.pow_le_pow_left lo (e k)).trans (le k hk))
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ⟨lo,bound⟩⟩,
        mem_Icc.mpr ⟨he k hk,l⟩⟩
    · intro k hk m hm h
      simp only [Prod.mk.injEq] at h
      apply inj (i k)
      rw [eq k hk, h.1.1, h.1.2, h.2, eq m hm]
  simpa [boxes,Nat.card_Icc,show R+1-2=R-1 by omega] using h

theorem OMA.solution : OMA.R_oeis_a401046_R2.H2 := by
  intro f A R inj bad
  apply (powerBoxes 2 3 R (by decide) (by decide) f A inj bad).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) (Nat.sub_le _ _)
