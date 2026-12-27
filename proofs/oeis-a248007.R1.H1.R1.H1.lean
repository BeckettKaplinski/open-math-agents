import OMAReductions.R_oeis_a248007_R1_H1_R1

-- Step oeis-a248007.R1.H1.R1.H1
-- Credit: @dotneet
-- Finite witness computation of Zhi-Wei Sun, OEIS A248007.
-- Source: https://oeis.org/A248007/b248007.txt
-- On this interval the witnesses even satisfy m ≤ n. We check the
-- divisibility directly and need none of the restrictions on n.

namespace SunWitness

private def data : List ℕ :=
  [93, 86, 291, 42, 169, 88, 27, 146, 31, 20, 35, 138, 17, 80, 15,
   46, 33, 52, 31, 106, 61, 72, 38, 37, 117, 68, 107, 59, 31, 192,
   103, 30, 61, 108, 35, 166, 33, 56, 31, 310, 65, 37, 51, 330, 17,
   48, 79, 78, 45, 172, 19, 90, 77, 40, 7, 342, 172, 100, 71, 34,
   81, 160, 175, 110, 65, 124, 27, 354, 357, 24, 95, 58, 77, 20, 67,
   94, 182, 83, 15, 62, 45, 108, 123, 251, 25, 38, 127, 108, 41, 52,
   123, 74, 190, 128, 95, 190, 33, 284, 131, 58, 185, 49, 127, 194, 21,
   84, 35, 130, 33, 112, 79, 93, 77, 76, 27, 98, 73, 104, 83, 70,
   99, 132, 22, 114, 77, 96, 89, 86, 37, 156, 209, 208, 129, 152, 87,
   99, 53, 208, 51, 50, 109, 80, 71, 196, 13, 44, 91, 138, 89, 200,
   63, 70, 77, 68, 259, 146, 71, 64, 31, 30, 253, 60, 147, 224, 25,
   120, 119, 94, 69, 244, 91, 98, 65, 48, 15, 158, 465, 108, 147, 174,
   105, 224, 31, 150, 5, 164, 147, 82, 238, 32, 86, 46, 45, 66, 91,
   243, 161, 152, 159, 14, 83, 148, 403, 82, 145, 144, 7, 486, 101, 125,
   163, 123, 501, 72, 95, 44, 117, 68, 507, 258, 65, 512, 135, 254, 29,
   44, 35, 22, 169, 56, 59, 150, 86, 356, 75, 260, 49, 112, 87, 110,
   165, 332, 43, 170, 313, 124, 86, 132, 21, 36, 215, 178, 87, 224, 79,
   30, 69, 132, 141, 250, 277, 88, 95, 182, 21, 116, 277, 142, 17, 208,
   79, 278, 280, 172, 75, 280, 81, 104, 191, 150, 89, 68, 35, 98, 65,
   192, 143, 238, 61, 316, 75, 186, 145, 172, 55, 582, 292, 84, 11, 338]

private def witness (n : ℕ) := data[n-291]?.getD 0

private abbrev valid (n : ℕ) : Prop :=
  0 < witness n ∧ witness n ≤ n ∧
    witness n + n ∣ (witness n).totient * n.totient

set_option maxRecDepth 4096 in
private theorem block0 : ∀ t : Fin 50, valid (291 + t.val) := by decide +kernel

set_option maxRecDepth 4096 in
private theorem block1 : ∀ t : Fin 50, valid (341 + t.val) := by decide +kernel

set_option maxRecDepth 4096 in
private theorem block2 : ∀ t : Fin 50, valid (391 + t.val) := by decide +kernel

set_option maxRecDepth 4096 in
private theorem block3 : ∀ t : Fin 50, valid (441 + t.val) := by decide +kernel

set_option maxRecDepth 4096 in
private theorem block4 : ∀ t : Fin 50, valid (491 + t.val) := by decide +kernel

set_option maxRecDepth 4096 in
private theorem block5 : ∀ t : Fin 50, valid (541 + t.val) := by decide +kernel

private theorem checked (n : ℕ) (hn : 290 < n) (hb : n ≤ 590) : valid n := by
  by_cases h0 : n < 341
  · simpa only [Nat.add_sub_of_le (by omega : 291 ≤ n)] using
      block0 ⟨n-291, by omega⟩
  by_cases h1 : n < 391
  · simpa only [Nat.add_sub_of_le (by omega : 341 ≤ n)] using
      block1 ⟨n-341, by omega⟩
  by_cases h2 : n < 441
  · simpa only [Nat.add_sub_of_le (by omega : 391 ≤ n)] using
      block2 ⟨n-391, by omega⟩
  by_cases h3 : n < 491
  · simpa only [Nat.add_sub_of_le (by omega : 441 ≤ n)] using
      block3 ⟨n-441, by omega⟩
  by_cases h4 : n < 541
  · simpa only [Nat.add_sub_of_le (by omega : 491 ≤ n)] using
      block4 ⟨n-491, by omega⟩
  simpa only [Nat.add_sub_of_le (by omega : 541 ≤ n)] using
      block5 ⟨n-541, by omega⟩

end SunWitness

theorem OMA.solution : OMA.R_oeis_a248007_R1_H1_R1.H1 := by
  intro n hn hb _ _ _
  have h := SunWitness.checked n hn hb
  exact ⟨SunWitness.witness n, h.1, h.2.2⟩
