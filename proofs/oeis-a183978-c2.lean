import OMAStatements.S_oeis_a183978_c2
import Mathlib

namespace OMA.OEISA183978C2

open OMA.S_oeis_a183978_c2

open OMA.S_oeis_a183978_c2

open Finset

/-- The sum of a row. -/
def r (row : Fin 2 → Bool) : ℕ := (row 0).toNat + (row 1).toNat

/-- The number of rows with a given sum. -/
def w (c : ℕ) : ℕ := (univ.filter fun row : Fin 2 → Bool => r row = c).card

theorem w0 : w 0 = 1 := by decide
theorem w1 : w 1 = 2 := by decide
theorem w2 : w 2 = 1 := by decide

theorem r_lt (row : Fin 2 → Bool) : r row < 3 := by
  unfold r
  have h0 := Bool.toNat_le (row 0)
  have h1 := Bool.toNat_le (row 1)
  omega

/-- The row sum expected in row `k`. -/
def cc (x y k : ℕ) : ℕ := if k % 2 = 0 then x else y

theorem sub_eq {n : ℕ} (A : Fin (n + 1 + 1) → Fin 2 → Bool) (k : ℕ) (hk : k < n + 1)
    (j : Fin 1) :
    subblockSum A ⟨k, hk⟩ j = r (A ⟨k, by omega⟩) + r (A ⟨k + 1, by omega⟩) := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  unfold subblockSum r
  rw [add_assoc]
  rfl

theorem char {n : ℕ} (A : Fin (n + 1 + 1) → Fin 2 → Bool) (x y : ℕ) :
    (isValid (n + 1) A ∧ r (A ⟨0, by omega⟩) = x ∧ r (A ⟨1, by omega⟩) = y) ↔
      ∀ i : Fin (n + 1 + 1), r (A i) = cc x y i := by
  constructor
  · rintro ⟨⟨s, hs⟩, hx, hy⟩
    have h' : ∀ k (hk : k < n + 1), r (A ⟨k, by omega⟩) + r (A ⟨k + 1, by omega⟩) = s := by
      intro k hk
      rw [← sub_eq A k hk 0]
      exact hs ⟨k, hk⟩ 0
    have hs' : s = x + y := by
      have h0 := h' 0 (by omega)
      rw [← h0]
      exact congrArg₂ (· + ·) hx hy
    have key : ∀ k (hk : k < n + 1 + 1), r (A ⟨k, hk⟩) = cc x y k := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [hx]
        simp [cc]
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := h' k (by omega)
        rw [h1, hs'] at h2
        unfold cc at h2 ⊢
        split_ifs at h2 ⊢ <;> omega
    intro i
    exact key i.1 i.2
  · intro H
    refine ⟨⟨x + y, ?_⟩, ?_, ?_⟩
    · intro i j
      obtain ⟨k, hk⟩ := i
      have h1 : r (A ⟨k, by omega⟩) = cc x y k := H ⟨k, by omega⟩
      have h2 : r (A ⟨k + 1, by omega⟩) = cc x y (k + 1) := H ⟨k + 1, by omega⟩
      rw [sub_eq A k hk j, h1, h2]
      unfold cc
      split_ifs <;> omega
    · have h : r (A ⟨0, by omega⟩) = cc x y 0 := H ⟨0, by omega⟩
      rw [h]
      simp [cc]
    · have h : r (A ⟨1, by omega⟩) = cc x y 1 := H ⟨1, by omega⟩
      rw [h]
      simp [cc]

theorem prod_cc (a b : ℕ) (m : ℕ) :
    ∏ k ∈ range m, (if k % 2 = 0 then a else b) = a ^ ((m + 1) / 2) * b ^ (m / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih]
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have e1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      have e2 : (2 * j + 1) / 2 = j := by omega
      have e3 : (2 * j) / 2 = j := by omega
      have e4 : (2 * j) % 2 = 0 := by omega
      rw [e1, e2, e3, if_pos e4]
      ring
    · have e1 : (2 * j + 1 + 1 + 1) / 2 = j + 1 := by omega
      have e2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      have e3 : (2 * j + 1) / 2 = j := by omega
      have e4 : ¬ (2 * j + 1) % 2 = 0 := by omega
      rw [e1, e2, e3, if_neg e4]
      ring

theorem fiber (n x y : ℕ) :
    (univ.filter fun A : Fin (n + 1 + 1) → Fin 2 → Bool =>
        ∀ i : Fin (n + 1 + 1), r (A i) = cc x y i).card =
      w x ^ ((n + 1 + 1 + 1) / 2) * w y ^ ((n + 1 + 1) / 2) := by
  have e : (univ.filter fun A : Fin (n + 1 + 1) → Fin 2 → Bool =>
        ∀ i : Fin (n + 1 + 1), r (A i) = cc x y i) =
      Fintype.piFinset fun i : Fin (n + 1 + 1) =>
        univ.filter fun row : Fin 2 → Bool => r row = cc x y i := by
    ext A
    simp [Fintype.mem_piFinset]
  have e2 : ∀ i : Fin (n + 1 + 1),
      (univ.filter fun row : Fin 2 → Bool => r row = cc x y i).card =
        if (i : ℕ) % 2 = 0 then w x else w y := by
    intro i
    unfold cc w
    split_ifs <;> rfl
  rw [e, Fintype.card_piFinset, Finset.prod_congr rfl fun i _ => e2 i,
    Fin.prod_univ_eq_prod_range (fun k => if k % 2 = 0 then w x else w y) (n + 1 + 1), prod_cc]

theorem total (n : ℕ) :
    Nat.card {A : Fin (n + 1 + 1) → Fin 2 → Bool // isValid (n + 1) A} =
      (2 ^ ((n + 1 + 1 + 1) / 2) + 2) * (2 ^ ((n + 1 + 1) / 2) + 2) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmaps : ∀ A ∈ (univ.filter fun A : Fin (n + 1 + 1) → Fin 2 → Bool => isValid (n + 1) A),
      (r (A ⟨0, by omega⟩), r (A ⟨1, by omega⟩)) ∈ range 3 ×ˢ range 3 := by
    intro A _
    simp [r_lt]
  rw [card_eq_sum_card_fiberwise hmaps]
  have hf : ∀ p ∈ range 3 ×ˢ range 3,
      ((univ.filter fun A : Fin (n + 1 + 1) → Fin 2 → Bool => isValid (n + 1) A).filter
        fun A => (r (A ⟨0, by omega⟩), r (A ⟨1, by omega⟩)) = p).card =
      w p.1 ^ ((n + 1 + 1 + 1) / 2) * w p.2 ^ ((n + 1 + 1) / 2) := by
    rintro ⟨x, y⟩ _
    rw [← fiber n x y]
    congr 1
    ext A
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
    exact char A x y
  rw [sum_congr rfl hf, sum_product]
  simp only [sum_range_succ, sum_range_zero, w0, w1, w2]
  ring

theorem main' : 
    ∀ n : ℕ, a (n + 1) = (2 ^ ⌈(n : ℚ) / 2⌉₊ + 1) * (2 ^ ⌊(n : ℚ) / 2⌋₊ + 1)
    := by
  intro n
  have hfl : ⌊(n : ℚ) / 2⌋₊ = n / 2 := by
    have h := Nat.floor_div_eq_div (K := ℚ) n 2
    simpa using h
  have hce : ⌈(n : ℚ) / 2⌉₊ = (n + 1) / 2 := by
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · have e : ((2 * j : ℕ) : ℚ) / 2 = (j : ℚ) := by
        push_cast
        ring
      have e1 : (2 * j + 1) / 2 = j := by omega
      rw [e, Nat.ceil_natCast, e1]
    · have e1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      rw [e1, Nat.ceil_eq_iff (by omega)]
      have e2 : j + 1 - 1 = j := by omega
      rw [e2]
      constructor
      · push_cast
        linarith
      · push_cast
        linarith
  have eE : (n + 1 + 1 + 1) / 2 = (n + 1) / 2 + 1 := by omega
  have eO : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
  unfold a
  rw [total, hfl, hce, eE, eO]
  have e4 : (2 ^ ((n + 1) / 2 + 1) + 2) * (2 ^ (n / 2 + 1) + 2) =
      4 * ((2 ^ ((n + 1) / 2) + 1) * (2 ^ (n / 2) + 1)) := by ring
  rw [e4, Nat.mul_div_cancel_left _ (by norm_num)]

end OMA.OEISA183978C2

theorem OMA.solution : type_of% @OMA.S_oeis_a183978_c2.main := by
  exact OMA.OEISA183978C2.main'
