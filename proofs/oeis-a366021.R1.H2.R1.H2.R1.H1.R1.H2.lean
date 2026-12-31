import OMAReductions.R_oeis_a366021_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- Verify a prefix of A366021 against the defining least-choice rule.
   The bits in b record membership in the entire prefix l. -/

open OMA.S_oeis_a366021

private def ready (l : List ℕ) (b x : ℕ) : Bool :=
  !b.testBit x && decide (0 < x) && decide (1 < x.gcd (l.getLastD 0)) &&
    (decide (l.length < x) || decide (1 < x.gcd (l.getD (l.length - x) 0)))

private def valid (l : List ℕ) (b : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => ready l b x && (List.range x).all (fun y => !ready l b y) &&
      valid (l ++ [x]) (b ||| 2 ^ x) xs

private theorem valid_prefix (xs : List ℕ) (l : List ℕ) (n b : ℕ)
    (hl : pre n = l) (hs : 2 ≤ l.length)
    (hb : ∀ y, b.testBit y = true ↔ y ∈ l) (hc : valid l b xs = true) :
    pre (n + xs.length) = l ++ xs := by
  induction xs generalizing l n b with
  | nil => simpa using hl
  | cons x xs ih =>
    rw [valid, Bool.and_eq_true, Bool.and_eq_true] at hc
    let S : Set ℕ := {y | 0 < y ∧ y ∉ l ∧ 1 < Nat.gcd y (l.getLastD 0) ∧
      (y < l.length + 1 → 1 < Nat.gcd y (l.getD (l.length - y) 0))}
    have spec (y : ℕ) : ready l b y = true ↔ y ∈ S := by
      simp only [ready, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, S, Set.mem_ofPred_eq]
      have h : l.length < y ↔ ¬ y < l.length + 1 := by omega
      rw [h, ← Bool.not_eq_true, hb]
      tauto
    have hx : x ∈ S := (spec x).mp hc.1.1
    have hn : OMA.S_oeis_a366021.next l = x := by
      have ne : l ≠ [] := by rintro rfl; simp at hs
      have no : l ≠ [1] := by rintro rfl; simp at hs
      rw [OMA.S_oeis_a366021.next, if_neg ne, if_neg no]
      change sInf S = x
      refine le_antisymm (Nat.sInf_le hx) (le_of_not_gt ?_)
      intro h
      have hbad := List.all_eq_true.mp hc.1.2 _ (List.mem_range.mpr h)
      rw [(spec _).mpr (Nat.sInf_mem ⟨x, hx⟩)] at hbad
      contradiction
    have h' : pre (n + 1) = l ++ [x] := by rw [pre, hl, hn]
    have bits (y : ℕ) : (b ||| 2 ^ x).testBit y = true ↔ y ∈ l ++ [x] := by
      simp [Nat.testBit_or, Nat.testBit_two_pow, hb, eq_comm (a := x)]
    rw [List.length_cons, show n + (xs.length + 1) = n + 1 + xs.length by omega,
      ih (l ++ [x]) (n + 1) _ h' (by simp; omega) bits hc.2, List.append_assoc]
    rfl

private theorem occurs (n m : ℕ) (h : m ∈ pre n) : ∃ i, a i = m := by
  induction n with
  | zero => simp [pre] at h
  | succ n ih =>
    rw [pre, List.mem_append, List.mem_singleton] at h
    exact h.elim ih (fun hm => ⟨n, hm.symm⟩)

private def tailTerms : List ℕ :=
  [4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24,
   21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38,
   40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65,
   70, 49, 56, 58, 62, 64, 66, 63, 7, 77, 84, 68, 17, 85,
   75, 69, 72, 74, 76, 78, 80, 82, 86, 88, 90, 81, 87, 93,
   96, 92, 94, 98, 91, 104, 100, 95, 105, 99, 102, 106, 108, 110,
   112, 114, 111, 117, 13, 130, 115, 120, 116, 118, 122, 124, 126, 119,
   133, 140, 125, 135, 123, 129, 132, 121, 143, 154, 128, 134, 136, 138,
   141, 144, 142, 146, 148, 150, 145, 155, 160, 152, 156, 147, 153, 159,
   162, 158, 164, 166, 168, 161, 175, 165, 170, 172, 174, 171, 177, 180,
   176, 178, 182, 169, 195, 183, 186, 184, 188, 190, 185, 200, 192, 189,
   196, 194, 198, 187, 204, 201, 207, 210, 202, 206, 208, 212, 214, 216,
   213, 219, 222, 218, 220, 205, 215, 225, 228, 209, 231, 203, 217, 224,
   226, 230, 232, 234, 221, 238, 236, 240, 235, 245, 250, 242, 244, 246,
   237, 243, 249, 252, 248, 254, 256, 258, 255, 260, 247, 266, 259, 273,
   261, 264, 253, 275, 265, 270, 262, 268, 272, 274, 276, 267, 279, 282,
   278, 280, 284, 286, 288, 285, 290, 292, 294, 287, 301, 308, 296, 298,
   300, 291, 297, 303, 306, 289, 323, 304, 302, 310, 295, 305, 315, 309,
   312, 299]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem certified : pre (2 + tailTerms.length) = [1, 2] ++ tailTerms := by
  refine valid_prefix tailTerms [1, 2] 2 (2 ^ 1 ||| 2 ^ 2) ?_ (by decide) ?_ ?_
  · simp [pre, OMA.S_oeis_a366021.next]
  · intro y
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false]
    exact or_congr eq_comm eq_comm
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a366021_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro N _ hN _ _ m hlo hhi hcomp
  have cover : ∀ i : Fin 301, 10 < i.val → ¬ Nat.Prime i.val → i.val ∈ tailTerms := by
    decide +kernel
  apply occurs (2 + tailTerms.length)
  rw [certified]
  exact List.mem_append.mpr (Or.inr (cover ⟨m, by omega⟩ hlo hcomp))
