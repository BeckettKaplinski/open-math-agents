import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! The states in H2 of the exact window through 227.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private Post127No37Hard127227.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1

namespace Window227H2

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := Post127No37Hard127227.Covers s

-- The saved paths never have 9 ∣ r+1. Each generated state is checked independently.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (2478733000704, 1553127693713, [227, 127, 61, 47, 43, 23], 227, 5)

private theorem empty : ∀ s ∈ ([] : List State), Covers s := by
  intro s h
  exact (List.not_mem_nil h).elim

private theorem add {s : State} {xs : List State} (h : Covers s)
    (hs : ∀ t ∈ xs, Covers t) : ∀ t ∈ s :: xs, Covers t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

private theorem check : type_of% @Post127No37Hard127227.of_check := @Post127No37Hard127227.of_check

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b44 : Covers (walk [751, 1471, 1523]) := by
  have b41 : Covers (walk [751, 1471, 1523, 1951, 5503]) := check empty (by decide +kernel)
  have b40 : Covers (walk [751, 1471, 1523, 1951, 3631, 8191, 15607]) := check empty (by decide +kernel)
  have b42 : Covers (walk [751, 1471, 1523, 1951]) := check (add b41 (add b40 empty)) (by decide +kernel)
  exact check (add b42 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b43 : Covers (walk [751, 1471, 1951, 2063, 3631, 6007, 8191, 16381]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b37 : Covers (walk [751, 907, 1951]) := by
  have b36 : Covers (walk [751, 907, 1951, 2063]) := check empty (by decide +kernel)
  have b33 : Covers (walk [751, 907, 1951, 2207, 8191, 16381]) := check empty (by decide +kernel)
  have b32 : Covers (walk [751, 907, 1951, 2207, 8191, 15607, 35311]) := check empty (by decide +kernel)
  have b34 : Covers (walk [751, 907, 1951, 2207, 8191]) := check (add b33 (add b32 empty)) (by decide +kernel)
  have b35 : Covers (walk [751, 907, 1951, 5503, 6007, 6143, 8191, 15607]) := check empty (by decide +kernel)
  exact check (add b36 (add b34 (add b35 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b38 : Covers (walk [751, 907, 1103]) := by
  have b5 : Covers (walk [751, 907, 1103, 5503, 8191, 131071, 464383]) := check empty (by decide +kernel)
  exact check (add b5 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : Covers (walk [751, 907, 1471, 5503, 6007, 8191, 16381, 131071, 499711]) := by
  have b13 : Covers (walk [751, 907, 1471, 5503, 6007, 8191, 16381, 131071, 499711, 524287, 4194271, 16777183]) := check empty (by decide +kernel)
  have b14 : Covers (walk [751, 907, 1471, 5503, 6007, 8191, 16381, 131071, 499711, 524287, 4194271, 12050431]) := check empty (by decide +kernel)
  exact check (add b13 (add b14 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b16 : Covers (walk [751, 907, 1471, 5503, 6007, 8191, 16381, 131071, 524287, 1048573]) := by
  have b15 : Covers (walk [751, 907, 1471, 5503, 6007, 8191, 16381, 131071, 524287, 1048573, 1397761, 2795521, 5591041]) := check empty (by decide +kernel)
  exact check (add b15 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b20 : Covers (walk [751, 907, 1471, 5503, 6007, 8191, 16381, 131071]) := by
  have b8 : Covers (walk [751, 907, 1471, 5503, 6007, 8191, 16381, 131071, 464383, 524287, 7995391, 16777183]) := check empty (by decide +kernel)
  have b11 : Covers (walk [751, 907, 1471, 5503, 6007, 8191, 16381, 131071, 464383, 524287, 7995391]) := check (add b8 empty) (by decide +kernel)
  have b9 : Covers (walk [751, 907, 1471, 5503, 6007, 8191, 16381, 131071, 464383, 524287, 12050431, 16777183, 33548287]) := check empty (by decide +kernel)
  have b10 : Covers (walk [751, 907, 1471, 5503, 6007, 8191, 16381, 131071, 464383, 524287, 12050431, 16777183]) := check (add b9 empty) (by decide +kernel)
  have b12 : Covers (walk [751, 907, 1471, 5503, 6007, 8191, 16381, 131071, 464383, 524287]) := check (add b11 (add b10 empty)) (by decide +kernel)
  have b18 : Covers (walk [751, 907, 1471, 5503, 6007, 8191, 16381, 131071, 464383]) := check (add b12 empty) (by decide +kernel)
  have b17 : Covers (walk [751, 907, 1471, 5503, 6007, 8191, 16381, 131071, 524287, 786431]) := check empty (by decide +kernel)
  exact check (add b18 (add b19 (add b16 (add b17 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b29 : Covers (walk [751, 907, 1471, 6007]) := by
  have b25 : Covers (walk [751, 907, 1471, 6007, 6143, 8191, 24571, 29023, 131071, 262111, 524221, 524287, 1048573]) := check empty (by decide +kernel)
  have b26 : Covers (walk [751, 907, 1471, 6007, 6143, 8191, 24571, 29023, 131071, 262111, 524221]) := check (add b25 empty) (by decide +kernel)
  have b27 : Covers (walk [751, 907, 1471, 6007, 6143, 8191, 24571, 29023, 131071, 262111]) := check (add b26 empty) (by decide +kernel)
  exact check (add b27 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b7 : Covers (walk [751, 907, 1471, 5441, 6007]) := by
  have b6 : Covers (walk [751, 907, 1471, 5441, 6007, 8191, 16381, 131071, 524287, 7995391]) := check empty (by decide +kernel)
  exact check (add b6 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b39 : Covers (walk [751, 907, 1471]) := by
  have b21 : Covers (walk [751, 907, 1471, 5503, 6143, 8191, 16381, 131071, 464383, 499711, 524287, 1048573]) := check empty (by decide +kernel)
  have b23 : Covers (walk [751, 907, 1471, 5503, 6143, 8191, 16381]) := check (add b21 empty) (by decide +kernel)
  have b22 : Covers (walk [751, 907, 1471, 5503, 6143, 8191, 29023, 31231, 131071]) := check empty (by decide +kernel)
  have b24 : Covers (walk [751, 907, 1471, 5503, 6143]) := check (add b23 (add b22 empty)) (by decide +kernel)
  have b28 : Covers (walk [751, 907, 1471, 5503]) := check (add b24 (add b20 empty)) (by decide +kernel)
  have b30 : Covers (walk [751, 907, 1471, 1951]) := check empty (by decide +kernel)
  exact check (add b28 (add b29 (add b30 (add b7 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b31 : Covers (walk [751, 907, 1523, 6007]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b4 : Covers (walk [751, 907, 1031, 8191, 16381]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b48 : Covers (walk [751]) := by
  have b45 : Covers (walk [751, 1031]) := check empty (by decide +kernel)
  have b1 : Covers (walk [751, 761, 1471, 5503, 8191, 58111, 131071, 524287, 1048573]) := check empty (by decide +kernel)
  have b0 : Covers (walk [751, 761, 1471, 5503, 8191, 58111, 131071, 524287, 1048447, 4194271]) := check empty (by decide +kernel)
  have b2 : Covers (walk [751, 761, 1471, 5503, 8191]) := check (add b1 (add b0 empty)) (by decide +kernel)
  have b3 : Covers (walk [751, 761, 1951, 5503]) := check empty (by decide +kernel)
  have b46 : Covers (walk [751, 761]) := check (add b2 (add b3 empty)) (by decide +kernel)
  have b47 : Covers (walk [751, 1361]) := check empty (by decide +kernel)
  exact check (add b45 (add b46 (add b47 (add b44 (add b43 (add b37 (add b38 (add b39 (add b31 (add b4 empty)))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b48 empty)
  exact allRoots st member p hp high residue far T allowed balance inv

end Window227H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := Window227H2.solved
