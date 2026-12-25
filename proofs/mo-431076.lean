import OMAStatements.S_mo_431076
import Mathlib

-- Character multiplicativity via a ZMod 2 case split, orthogonality by an addRight shift, moment formula by sum_ite_eq.

namespace OMA.S_mo_431076

lemma C2 (a b : ZMod 2) : (if a + b = 0 then 1 else -1 : ℝ) = (if a = 0 then 1 else -1) * if b = 0 then 1 else -1 := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by revert b; decide
  all_goals simp [show (1 : ZMod 2) + 1 = 0 from rfl]

lemma CR {n : ℕ} (d u v : Word n) : character d (u+v) = character d u * character d v := by
  unfold character; rw [show parity d (u+v) = parity d u + parity d v by simp only [parity, Pi.add_apply, mul_add, Finset.sum_add_distrib]]; exact C2 _ _

lemma CL {n : ℕ} (d u v : Word n) : character (u+v) d = character u d * character v d := by
  unfold character; rw [show parity (u+v) d = parity u d + parity v d by simp only [parity, Pi.add_apply, add_mul, Finset.sum_add_distrib]]; exact C2 _ _

lemma CS {n : ℕ} (v : Word n) : (∑ d, character d v) = if v = 0 then (Fintype.card (Word n) : ℝ) else 0 := by
  split_ifs with hv
  · simp [hv, character, parity]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have h := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : Word n)) fun d => character d v
  have : character (Pi.single i 1) v = -1 := by simp [character, parity, Pi.single_apply]; exact fun h => (hi h).elim
  simp [CL, this] at h
  linarith

lemma AZ {n : ℕ} (x y v : Word n) : x+y+v = 0 ↔ x + v = y := by
  rw [add_right_comm, add_eq_zero_iff_eq_neg, show -y = y from funext fun i => ZMod.neg_eq_self_mod_two _]

lemma M {n : ℕ} (S : Finset (Word n)) (v : Word n) :
    (∑ d, outcome S d * character d v) = ((S.filter fun x => x+v ∈ S).card : ℝ) / S.card := by
  have hN : (Fintype.card (Word n) : ℝ) ≠ 0 := by positivity
  simp only [outcome, div_mul_eq_mul_div, ← Finset.sum_div, pow_two, Finset.sum_mul, Finset.mul_sum, ← CR]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (s := Finset.univ), CS, AZ]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [mul_comm, mul_div_mul_left _ _ hN]

lemma PO {n : ℕ} {x y d : Word n} (hxy : x ≠ y) :
    outcome {x,y} d = if parity d (x+y) = 0 then 2 / (Fintype.card (Word n) : ℝ) else 0 := by
  have h := CR d x y
  rw [outcome, Finset.sum_pair hxy, Finset.card_pair hxy]
  unfold character at *
  split_ifs at * <;> norm_num at h <;> ring

lemma N {n : ℕ} (S : Finset (Word n)) (hS : S.Nonempty) : (∑ d, outcome S d) = 1 := by
  simpa [character, parity, hS.card_pos.ne'] using M S 0

lemma PP {n : ℕ} {x y v : Word n} (hxy : x ≠ y) :
    (∀ d, outcome {x,y} d ≠ 0 → parity d v = 0) ↔ v = 0 ∨ v = x+y := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra! hv
    have := M {x,y} v
    rw [Finset.sum_congr rfl fun d _ => show outcome {x,y} d * character d v = outcome {x,y} d by
      by_cases o : outcome {x,y} d = 0 <;> simp [o, character, h], N _ (by simp)] at this
    have XX : ∀ a : Word n, a + a = 0 := fun a => funext fun i => CharTwo.add_self_eq_zero (a i)
    have e1 : x + v ≠ y := fun e => hv.2 (by rw [← e, ← add_assoc, XX, zero_add])
    have e2 : y + v ≠ x := fun e => hv.2 (by rw [← e, add_right_comm, XX, zero_add])
    simp [Finset.filter_insert, Finset.filter_singleton, e1, e2, hv.1] at this
  · rintro (rfl | rfl) d hout
    · simp [parity]
    · by_contra hp
      exact hout (by rw [PO hxy, if_neg hp])

lemma T1 : outcome ((squareFiber 21 21 1).image (bits 5)) (bits 5 16) = 1/32 := by
  have h : (∑ x ∈ (squareFiber 21 21 1).image (bits 5), if parity (bits 5 16) x = 0 then (1:ℤ) else -1) = 2 := by decide
  have c : ((squareFiber 21 21 1).image (bits 5)).card = 4 := by decide
  rw [outcome, c]
  have := congrArg (Int.cast (R := ℝ)) h
  push_cast [apply_ite] at this
  simp [character, this]
  norm_num

end OMA.S_mo_431076

open OMA.S_mo_431076 in
theorem OMA.solution : type_of% @OMA.S_mo_431076.main := by
  refine ⟨fun _ S hS => ⟨fun d => by unfold outcome; positivity, N S hS, M S⟩, fun _ _ _ _ => PO, fun _ _ _ _ => PP,
    ⟨by decide, by decide, T1⟩, by decide, by decide, by decide, fun v h1 h4 => ?_⟩
  rw [show squareFiber 21 11 1 = {1,8} by decide, Finset.image_insert, Finset.image_singleton, PP (by decide)] at h1
  rw [show squareFiber 21 11 4 = {2,5} by decide, Finset.image_insert, Finset.image_singleton, PP (by decide)] at h4
  exact h1.elim id fun h => h4.elim id fun h' => absurd (h.symm.trans h') (by decide)
