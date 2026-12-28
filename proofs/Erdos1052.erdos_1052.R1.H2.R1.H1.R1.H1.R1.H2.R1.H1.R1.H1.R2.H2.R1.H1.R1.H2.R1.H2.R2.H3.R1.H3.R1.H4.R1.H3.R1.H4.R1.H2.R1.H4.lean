import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-! The states in H4 of the exact window through 257.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private Post127No37Hard127257.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1

namespace Window257H4

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := Post127No37Hard127257.Covers s

-- The saved paths never have 9 ∣ r+1. Each generated state is checked independently.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (2804882079744, 1758386860283, [257, 127, 61, 47, 23, 19], 257, 5)

private theorem empty : ∀ s ∈ ([] : List State), Covers s := by
  intro s h
  exact (List.not_mem_nil h).elim

private theorem add {s : State} {xs : List State} (h : Covers s)
    (hs : ∀ t ∈ xs, Covers t) : ∀ t ∈ s :: xs, Covers t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

private theorem check : type_of% @Post127No37Hard127257.of_check := @Post127No37Hard127257.of_check

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b12 : Covers (walk [367, 1951]) := by
  have b8 : Covers (walk [367, 1951, 3571, 4111, 6143]) := check empty (by decide +kernel)
  have b6 : Covers (walk [367, 1951, 3571, 4111, 8191, 8221, 11743, 15607, 131071, 263071]) := check empty (by decide +kernel)
  have b5 : Covers (walk [367, 1951, 3571, 4111, 8191, 8221, 11743, 15607, 131071, 262111, 499423]) := check empty (by decide +kernel)
  have b7 : Covers (walk [367, 1951, 3571, 4111, 8191, 8221, 11743, 15607]) := check (add b6 (add b5 empty)) (by decide +kernel)
  exact check (add b8 (add b7 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b3 : Covers (walk [367, 761, 8191, 131071]) := by
  have b2 : Covers (walk [367, 761, 8191, 131071, 524287, 1048447]) := check empty (by decide +kernel)
  exact check (add b2 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b14 : Covers (walk [367]) := by
  have b1 : Covers (walk [367, 751, 11743]) := check empty (by decide +kernel)
  have b9 : Covers (walk [367, 751]) := check (add b1 empty) (by decide +kernel)
  have b0 : Covers (walk [367, 733, 16447]) := check empty (by decide +kernel)
  have b10 : Covers (walk [367, 733]) := check (add b0 empty) (by decide +kernel)
  have b11 : Covers (walk [367, 1823]) := check empty (by decide +kernel)
  have b4 : Covers (walk [367, 1523, 1951]) := check empty (by decide +kernel)
  have b13 : Covers (walk [367, 1523]) := check (add b4 empty) (by decide +kernel)
  exact check (add b9 (add b10 (add b11 (add b12 (add b13 (add b3 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b18 : Covers (walk [563]) := by
  have b15 : Covers (walk [563, 607, 4111, 8191, 8221, 9007, 18013]) := check empty (by decide +kernel)
  have b16 : Covers (walk [563, 607, 4111]) := check (add b15 empty) (by decide +kernel)
  have b17 : Covers (walk [563, 607, 2251]) := check empty (by decide +kernel)
  exact check (add b16 (add b17 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : Covers (walk [751]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b20 : Covers (walk [281]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b21 : Covers (walk [761]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : Covers (walk [911]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b23 : Covers (walk [1103]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b24 : Covers (walk [1471]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b25 : Covers (walk [1523]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b14 (add b18 (add b19 (add b20 (add b21 (add b22 (add b23 (add b24 (add b25 empty)))))))))
  exact allRoots st member p hp high residue far T allowed balance inv

end Window257H4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H4 := Window257H4.solved
