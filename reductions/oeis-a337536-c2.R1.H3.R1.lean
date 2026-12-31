import OMAReductions.R_oeis_a337536_c2_R1
import Mathlib

-- Credit: @ckpxgfnksd-max
-- Parent: @derek1403, #401046. Corrected statement by @bear20252026.
-- Source: https://oeis.org/A337536, D. A. Corneth's ternary observation.

namespace OMA.R_oeis_a337536_c2_R1_H3_R1

open OMA.S_oeis_a337536_c2 Finset

/-- A ternary expansion without 2 gives a sparse sum. Track its
parity at the same time, since each summand is odd. -/
lemma support (k : ℕ) (h : ¬ hasMaxDigit k 3) :
    ∃ S : Finset ℕ, k = ∑ i ∈ S, 3^i ∧ S.card % 2 = k % 2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · exact ⟨∅, by simp [hk]⟩
    have dig := Nat.digits_def' (by decide : 1 < 3) (by omega : 0 < k)
    have small : k % 3 ≠ 2 := by
      intro he
      apply h
      exact ⟨k % 3, by rw [dig]; exact List.mem_cons_self, he⟩
    have tail : ¬ hasMaxDigit (k/3) 3 := by
      rintro ⟨d,hd,e⟩
      exact h ⟨d, by rw [dig]; exact List.mem_cons_of_mem _ hd, e⟩
    obtain ⟨T,eq,par⟩ := ih (k/3) (by omega) tail
    let U := T.image Nat.succ
    have shift : (∑ i ∈ U, (3:ℕ)^i) = k/3 * 3 := by
      unfold U
      rw [sum_image ((Nat.succ_injective).injOn), eq, sum_mul]
      exact sum_congr rfl fun i _ => pow_succ 3 i
    have size : U.card = T.card := card_image_of_injective _ Nat.succ_injective
    by_cases hz : k % 3 = 0
    · exact ⟨U, by omega, by omega⟩
    have fresh : 0 ∉ U := by simp [U]
    refine ⟨insert 0 U, ?_, ?_⟩
    · rw [sum_insert fresh, shift, pow_zero]
      omega
    · rw [card_insert_of_notMem fresh, size]
      omega

/-- Primality of k+1 prevents the forbidden digit from being the
units digit. A higher occurrence forces b(b-1) ≤ k. -/
lemma base_bound {k b : ℕ} (p : (k + 1).Prime) (hb : 3 ≤ b) (le : b ≤ k)
    (bad : hasMaxDigit k b) : b * (b-1) ≤ k := by
  have digit_le (x : ℕ) : ∀ d ∈ Nat.digits b x, d ≤ x := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases hx : x = 0
      · simp [hx]
      rw [Nat.digits_def' (by omega : 1 < b) (by omega : 0 < x)]
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.mod_le _ _
      · have lt := Nat.div_lt_self (by omega : 0 < x) (by omega : 1 < b)
        exact (ih _ lt d hd).trans lt.le
  obtain ⟨d,hd,heq⟩ := bad
  subst d
  rw [Nat.digits_def' (by omega : 1 < b) (by omega : 0 < k)] at hd
  rcases List.mem_cons.mp hd with hu | ht
  · have div : b ∣ k + 1 := by
      refine ⟨k/b + 1, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]
      have := Nat.mod_add_div k b
      omega
    rcases (Nat.dvd_prime p).mp div with h|h <;> omega
  · exact (Nat.mul_le_mul_left b (digit_le _ _ ht)).trans (Nat.mul_div_le k b)

/-- Two nonzero trits. -/
def H1 : Prop :=
  ∀ i j : ℕ, i ≠ j →
    let k : ℕ := 3^i + 3^j
    256 < k → (k + 1).Prime →
    ∃ b : ℕ, 4 ≤ b ∧ b * (b-1) ≤ k ∧ hasMaxDigit k b

/-- At least four nonzero trits, with even support size. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, 4 ≤ S.card → Even S.card →
    let k : ℕ := ∑ i ∈ S, 3^i
    256 < k → (k + 1).Prime →
    ∃ b : ℕ, 4 ≤ b ∧ b * (b-1) ≤ k ∧ hasMaxDigit k b

theorem main : H1 → H2 → OMA.R_oeis_a337536_c2_R1.H3 := by
  intro two many k large prime term
  obtain ⟨S,eq,par⟩ := support k (term.2 3 le_rfl (by omega))
  have evenS : Even S.card := by
    have odd := prime.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at odd
    rw [Nat.even_iff]
    omega
  have pos : 0 < S.card := by
    by_contra! h
    have emp := card_eq_zero.mp (show S.card = 0 by omega)
    rw [emp, sum_empty] at eq
    omega
  have witness : ∃ b : ℕ, 4 ≤ b ∧ b * (b-1) ≤ k ∧ hasMaxDigit k b := by
    by_cases small : S.card = 2
    · obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp small
      simp [ne] at eq
      rw [eq] at large prime ⊢
      exact two i j ne large prime
    · have h4 : 4 ≤ S.card := by
        rw [Nat.even_iff] at evenS
        omega
      rw [eq] at large prime ⊢
      exact many S h4 evenS large prime
  obtain ⟨b,hb,bd,bad⟩ := witness
  have le : b ≤ k := by
    have h := Nat.mul_le_mul_left b (show 1 ≤ b-1 by omega)
    omega
  exact term.2 b (by omega) le bad

end OMA.R_oeis_a337536_c2_R1_H3_R1
