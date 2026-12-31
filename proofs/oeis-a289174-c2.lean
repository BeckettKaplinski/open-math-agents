import OMAStatements.S_oeis_a289174_c2

namespace OMA.S_oeis_a289174_c2

private def digit (b : Bool) : Char := if b then '1' else '0'

private def finish (s : List Char × Option Char) :=
  s.1.reverse ++ s.2.toList

private theorem scan_correct (w : List Bool) (out : List Char) :
    finish ((w.map digit).foldl scan (out, none)) =
      out.reverse ++ (substitute w).map digit := by
  induction w using substitute.induct generalizing out with
  | case1 w ih =>
    change finish ((w.map digit).foldl scan ('0' :: '1' :: '0' :: '0' :: out, none)) = _
    rw [ih]
    simp [substitute, digit]
  | case2 w ih =>
    change finish ((w.map digit).foldl scan ('0' :: '0' :: '1' :: out, none)) = _
    rw [ih]
    simp [substitute, digit]
  | case3 w ih =>
    change finish ((w.map digit).foldl scan ('1' :: '1' :: '0' :: out, none)) = _
    rw [ih]
    simp [substitute, digit]
  | case4 w ih =>
    change finish (((true :: w).map digit).foldl scan ('1' :: out, none)) = _
    rw [ih]
    simp [substitute, digit]
  | case5 w h00 h01 h10 h11 =>
    match w with
    | [] => rfl
    | [false] => rfl
    | [true] => rfl
    | false :: false :: t => exact (h00 t rfl).elim
    | false :: true :: t => exact (h01 t rfl).elim
    | true :: false :: t => exact (h10 t rfl).elim
    | true :: true :: t => exact (h11 t rfl).elim

private theorem iterate_correct (n : ℕ) :
    replacePairs^[n] (String.ofList ['0', '0']) = String.ofList ((word n).map digit) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold replacePairs
    rw [String.toList_ofList]
    change String.ofList (finish (((word n).map digit).foldl scan ([], none))) = _
    rw [scan_correct]
    simp [word, Function.iterate_succ_apply']

private theorem total (w : List Bool) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega

end OMA.S_oeis_a289174_c2

open OMA.S_oeis_a289174_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a289174_c2.main := by
  intro n
  rw [total, a289177, iterate_correct]
  simp
