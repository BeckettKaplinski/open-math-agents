import OMAStatements.S_oeis_a343052
import Mathlib.Tactic

-- Problem: A343052: Table read by ascending antidiagonals: T(k, n) is the minimum vertex sum in a perimeter-magic k-gon of order n.
-- Upstream: formal-conjectures statements/oeis-a343052.lean:0 (declaration OMA.S_oeis_a343052.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: both sides equal k (k/2 + 1). Lemma L is the lower bound, U turns a vertex sequence into a magic polygon,
-- V gives short two-line sequences for k odd, k = 2 mod 4, k = 0 mod 4; C, K, B count the cells of Rule 54.

open OMA.S_oeis_a343052 Finset

lemma N {k S : ℕ} {v m : Fin k → ℕ} (i : (Sum.elim v m).Injective) (r : ∀ x, Sum.elim v m x ∈ Icc 1 (2 * k))
    (h : ∀ i, v i + m i + v (finRotate k i) = S) : ∑ i, v i + k * (2 * k + 1) = k * S := by
  have e : univ.image (Sum.elim v m) = (range (2 * k + 1)).erase 0 := eq_of_subset_of_card_le
    (image_subset_iff.2 fun x _ => by have := r x; simp at *; omega) (by simp [card_image_of_injective _ i]; omega)
  have e := congrArg (∑ x ∈ ·, x) e
  have a := sum_range_id_mul_two (2 * k + 1)
  have b := Fintype.sum_congr _ _ h
  simp [sum_image i.injOn, sum_erase, sum_add_distrib, Equiv.sum_comp (finRotate k) v, -finRotate_apply] at e a b
  nlinarith

lemma L {k v m} (h : IsMagic k v m) : k * (k / 2 + 1) ≤ ∑ i, v i := by
  obtain ⟨i, r, S, h⟩ := h
  have a := N i r h
  have j : Function.Injective fun i => (v i : ℤ) := fun a b h => Sum.inl_injective (i (Nat.cast_injective h))
  have b := sum_range_le_sum (s := univ.image fun i => (v i : ℤ)) (c := 1) (by simp; exact fun i => (mem_Icc.1 (r (.inl i))).1)
  rw [sum_image j.injOn, card_image_of_injective _ j] at b
  have b : k + ∑ i ∈ range k, i ≤ ∑ i, v i := by
    zify
    simpa [sum_add_distrib] using b
  have c := sum_range_id_mul_two k
  obtain _ | k := k
  · simp
  have : (k + 1) * (k + 2 + 2 * (2 * (k + 1) + 1)) ≤ (k + 1) * (2 * S) := by
    simp at c
    nlinarith
  have := Nat.le_of_mul_le_mul_left this (by simp)
  have := Nat.mul_le_mul_left (k + 1) (by omega : 2 * (k + 1) + 1 + ((k + 1) / 2 + 1) ≤ S)
  nlinarith

lemma U {n S} (f : ℕ → ℕ) {g : ℕ → ℕ} (h : ∀ i ≤ n, ∀ j ≤ n, 1 ≤ f i ∧ f i ≤ 2 * n + 2 ∧ g i < S ∧ S ≤ g i + 2 * n + 2 ∧
    (f i = f j → i = j) ∧ (g i = g j → i = j) ∧ f i + g j ≠ S) (e : ∀ i, g i = f i + f (if i = n then 0 else i + 1))
    (z : S = (n + 1) / 2 + 2 * n + 4) : T3 (n + 1) = (n + 1) * ((n + 1) / 2 + 1) := by
  let v (i : Fin (n + 1)) := f i
  let m (i : Fin (n + 1)) := S - g i
  have i : (Sum.elim v m).Injective := by
    rintro (a | a) (b | b) e <;> simp [v, m] at e ⊢ <;> have := h a (by omega) b (by omega) <;> have := h b (by omega) a (by omega) <;> omega
  have r x : Sum.elim v m x ∈ Icc 1 (2 * (n + 1)) := by
    obtain a | a := x <;> have := h a (by omega) a (by omega) <;> simp [v, m] <;> omega
  have s a : v a + m a + v (finRotate (n + 1) a) = S := by
    have := h a (by omega) a (by omega)
    simp only [v, m, coe_finRotate, Fin.ext_iff, Fin.val_last, e] at *
    omega
  have t : ∑ i, v i = (n + 1) * ((n + 1) / 2 + 1) := by nlinarith [N i r s]
  exact le_antisymm (Nat.sInf_le ⟨_, _, ⟨i, r, _, s⟩, t⟩) (le_csInf ⟨_, _, _, ⟨i, r, _, s⟩, t⟩ fun _ ⟨_, _, h, e⟩ => e ▸ L h)

set_option maxHeartbeats 10000000 in
lemma V (n) (h : 2 ≤ n) : T3 (n + 1) = (n + 1) * ((n + 1) / 2 + 1) := by
  rcases (by omega : n % 2 = 0 ∨ n % 4 = 1 ∨ n % 4 = 3) with e | e | e
  · refine U (fun i => if i % 2 = 0 then i / 2 + 1 else (i + 1) / 2 + n / 2 + 1) (fun i a j b => ?_) (fun _ => rfl) rfl
    split_ifs <;> omega
  · refine U (fun i => if i = n then n + 2 else if i % 2 = 0 ↔ i ≤ n / 2 then (i + 1) / 2 + 1 else (i + 1) / 2 + n / 2 + 2) (fun i a j b => ?_) (fun _ => rfl) rfl
    split_ifs <;> omega
  · refine U (fun i => if i = n then n / 2 + n + 2 else if i + 1 = n then 1 else if i % 2 = 0 ↔ i < n / 2 then (i + 1) / 2 + 2 else (i + 1) / 2 + n / 2 + 2) (fun i a j b => ?_) (fun _ => rfl) rfl
    split_ifs <;> omega

lemma C (t) (x : ℤ) : gen t x ↔ -t ≤ x ∧ x ≤ t ∧ if t % 2 = 0 then (x + t) % 4 = 0 else (x + t) % 4 ≠ 3 := by
  induction t generalizing x with
  | zero => simp [gen]; omega
  | succ t i =>
    have e : gen (t + 1) x ↔ ¬ (gen t (x - 1) ∨ gen t (x + 1) ↔ gen t x) := by
      simp only [gen]
      grind
    rw [e, i, i, i]
    push_cast
    split_ifs <;> omega

lemma K (t : ℕ) : ((Icc (-(t : ℤ)) t).filter fun x => gen t x = true).card = if t % 2 = 0 then t / 2 + 1 else 3 * (t / 2 + 1) := by
  split_ifs with h
  · refine (card_nbij' (fun x : ℤ => ((x + t) / 4).toNat) (fun j => 4 * j - t) ?_ ?_ ?_ ?_).trans (card_range _) <;> intro x <;> simp [C, h] <;> omega
  · refine (card_nbij' (fun x : ℤ => (x + t).toNat - (x + t).toNat / 4) (fun j => (j + j / 3 : ℕ) - t) ?_ ?_ ?_ ?_).trans (card_range _) <;> intro x <;> simp [C, h] <;> omega

lemma B (n) : A265225 n = (n + 1) * ((n + 1) / 2 + 1) := by
  induction n with
  | zero => simp [A265225, K]
  | succ n i =>
    rw [A265225, sum_range_succ, ← A265225, i, K]
    split_ifs
    · rw [(by omega : (n + 1 + 1) / 2 = (n + 1) / 2)]
      ring
    · obtain ⟨s, rfl⟩ : ∃ s, n = 2 * s := ⟨n / 2, by omega⟩
      rw [(by omega : (2 * s + 1 + 1) / 2 = s + 1), (by omega : (2 * s + 1) / 2 = s)]
      ring

theorem OMA.solution : type_of% @OMA.S_oeis_a343052.main := by
  rintro (_ | k) h
  · contradiction
  rw [V k (by omega), Nat.add_sub_cancel, B]
