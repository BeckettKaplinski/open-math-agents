import OMAStatements.S_oeis_a179988_c2

open OMA.S_oeis_a179988_c2

private def checkSteps (xs : List ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest =>
    eligible xs x && (List.range x).all (fun y => !eligible xs y) &&
      checkSteps (x :: xs) rest

private theorem checked (k : ℕ) (xs ys : List ℕ) (h : prefixRev k = xs)
    (hc : checkSteps xs ys = true) :
    prefixRev (k + ys.length) = ys.reverse ++ xs := by
  induction ys generalizing k xs with
  | nil => simpa using h
  | cons x ys ih =>
    simp only [checkSteps, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.not_eq_true'] at hc
    have hm : IsLeast {y : ℕ | eligible xs y = true} x := by
      refine ⟨hc.1.1, ?_⟩
      intro y hy
      change eligible xs y = true at hy
      exact le_of_not_gt fun hl => by simp [hc.1.2 y hl] at hy
    have hs : prefixRev (k + 1) = x :: xs := by
      rw [prefixRev, h]
      exact congrArg (fun z => z :: xs) hm.csInf_eq
    rw [List.length_cons, List.reverse_cons, List.append_assoc,
      show k + (ys.length + 1) = k + 1 + ys.length by omega]
    exact ih (k + 1) (x :: xs) hs hc.2

private def terms : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 16, 15,
   14, 13, 12, 11, 10, 20, 21, 22, 23, 24, 25, 26,
   18, 19, 27, 28, 29, 37, 36, 35, 34, 33, 32, 31,
   30, 40, 41, 42, 43, 44, 45, 46, 38, 39, 47, 48,
   49, 57, 56, 55, 54, 53, 52, 51, 50, 60, 61, 62,
   63, 64, 65, 66, 58, 59, 67, 68, 69, 77, 76, 75,
   74, 73, 72, 71, 70, 80, 81, 82, 83, 84, 85, 86,
   78, 79, 87, 88, 89, 97, 96, 95, 94, 93, 92, 91,
   90, 107, 106, 105, 104, 103, 102, 101, 100, 110, 111, 112,
   113, 114, 115, 116, 108, 109, 117, 118, 119, 127, 126, 125,
   124, 123, 122, 121, 120, 130, 131, 132, 133, 134, 135, 136,
   128, 129, 137, 138, 139, 147, 146, 145, 144, 143, 142, 141,
   140, 150, 151, 152, 153, 154, 155, 156, 148, 149, 157, 158,
   159, 167, 166, 165, 164, 163, 162, 161, 160, 170, 171, 172,
   173, 174, 175, 176, 168, 169, 98, 99]

set_option maxHeartbeats 4000000 in
private theorem valid : checkSteps [] terms = true := by decide +kernel

private theorem firstBound : a 18 ≤ 176 := by
  have h := checked 0 [] terms rfl valid
  rw [show 0 + terms.length = 176 by decide +kernel] at h
  apply Nat.sInf_le
  refine ⟨by decide, ?_⟩
  unfold A108971
  rw [h]
  decide +kernel

private theorem minimum19 : A051885 19 = 199 := by
  have hc : (List.range 199).all (fun y => digitSum y != 19) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, bne_iff_ne] at hc
  have hm : IsLeast {x : ℕ | digitSum x = 19} 199 :=
    ⟨by change digitSum 199 = 19; decide +kernel,
     fun y hy => le_of_not_gt fun hl => hc y hl hy⟩
  exact hm.csInf_eq

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a179988_c2.main) := by
  intro h
  have he : a 18 = A051885 19 + 77 := h 18 (by decide)
  rw [minimum19] at he
  have := firstBound
  omega
