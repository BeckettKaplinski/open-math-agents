import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! The states in H3 of the exact window through 227.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private Post127No37Hard127227.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1

namespace Window227H3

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
private theorem b21 : Covers (walk [383, 1531, 5503, 8191, 16381, 58111, 131071, 524287, 770047]) := by
  have b19 : Covers (walk [383, 1531, 5503, 8191, 16381, 58111, 131071, 524287, 770047, 1397761]) := check empty (by decide +kernel)
  have b18 : Covers (walk [383, 1531, 5503, 8191, 16381, 58111, 131071, 524287, 770047, 1048573, 1859551, 2991103]) := check empty (by decide +kernel)
  have b17 : Covers (walk [383, 1531, 5503, 8191, 16381, 58111, 131071, 524287, 770047, 1048573, 1859551, 3135487, 7995391, 59505631, 67108351]) := check empty (by decide +kernel)
  exact check (add b19 (add b18 (add b17 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : Covers (walk [383, 1531, 5503, 8191, 16381, 58111, 131071, 524287, 1048573]) := by
  have b20 : Covers (walk [383, 1531, 5503, 8191, 16381, 58111, 131071, 524287, 1048573, 1397761, 1859551, 2795521, 3135487]) := check empty (by decide +kernel)
  exact check (add b20 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b25 : Covers (walk [383, 1531, 5503, 8191, 16381, 58111, 131071]) := by
  have b15 : Covers (walk [383, 1531, 5503, 8191, 16381, 58111, 131071, 499711, 524287, 1397761]) := check empty (by decide +kernel)
  have b14 : Covers (walk [383, 1531, 5503, 8191, 16381, 58111, 131071, 499711, 524287, 1859551, 2991103]) := check empty (by decide +kernel)
  have b16 : Covers (walk [383, 1531, 5503, 8191, 16381, 58111, 131071, 499711, 524287, 1859551]) := check (add b14 empty) (by decide +kernel)
  have b12 : Covers (walk [383, 1531, 5503, 8191, 16381, 58111, 131071, 499711, 524287, 1048573, 4194271, 29752831]) := check empty (by decide +kernel)
  have b13 : Covers (walk [383, 1531, 5503, 8191, 16381, 58111, 131071, 499711, 524287, 1048573, 4194271]) := check (add b12 empty) (by decide +kernel)
  have b23 : Covers (walk [383, 1531, 5503, 8191, 16381, 58111, 131071, 499711]) := check (add b15 (add b16 (add b13 empty))) (by decide +kernel)
  have b24 : Covers (walk [383, 1531, 5503, 8191, 16381, 58111, 131071, 195967]) := check empty (by decide +kernel)
  exact check (add b23 (add b24 (add b21 (add b22 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b11 : Covers (walk [383, 1531, 5503, 8191, 16381, 48991, 131071]) := by
  have b5 : Covers (walk [383, 1531, 5503, 8191, 16381, 48991, 131071, 524287, 25083391, 33548287]) := check empty (by decide +kernel)
  have b6 : Covers (walk [383, 1531, 5503, 8191, 16381, 48991, 131071, 524287, 25083391, 31981567]) := check empty (by decide +kernel)
  have b7 : Covers (walk [383, 1531, 5503, 8191, 16381, 48991, 131071, 524287, 25083391, 31975711]) := check empty (by decide +kernel)
  have b8 : Covers (walk [383, 1531, 5503, 8191, 16381, 48991, 131071, 524287, 25083391]) := check (add b5 (add b6 (add b7 empty))) (by decide +kernel)
  have b9 : Covers (walk [383, 1531, 5503, 8191, 16381, 48991, 131071, 524287]) := check (add b8 empty) (by decide +kernel)
  have b10 : Covers (walk [383, 1531, 5503, 8191, 16381, 48991, 131071, 770047]) := check empty (by decide +kernel)
  exact check (add b9 (add b10 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b33 : Covers (walk [383, 1531, 8191]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b48 : Covers (walk [383, 1531]) := by
  have b29 : Covers (walk [383, 1531, 5503, 8191, 15493]) := check empty (by decide +kernel)
  have b26 : Covers (walk [383, 1531, 5503, 8191, 16381, 94207]) := check empty (by decide +kernel)
  have b27 : Covers (walk [383, 1531, 5503, 8191, 16381, 58111]) := check (add b25 empty) (by decide +kernel)
  have b30 : Covers (walk [383, 1531, 5503, 8191, 16381]) := check (add b26 (add b27 (add b11 empty))) (by decide +kernel)
  have b28 : Covers (walk [383, 1531, 5503, 8191, 31231, 48991]) := check empty (by decide +kernel)
  have b31 : Covers (walk [383, 1531, 5503, 8191, 31231]) := check (add b28 empty) (by decide +kernel)
  have b32 : Covers (walk [383, 1531, 5503]) := check (add b29 (add b30 (add b31 empty))) (by decide +kernel)
  exact check (add b32 (add b33 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b41 : Covers (walk [383, 1951, 3631, 8191, 15607, 16381, 131071]) := by
  have b39 : Covers (walk [383, 1951, 3631, 8191, 15607, 16381, 131071, 464767]) := check empty (by decide +kernel)
  have b37 : Covers (walk [383, 1951, 3631, 8191, 15607, 16381, 131071, 499423, 524287, 1048573]) := check empty (by decide +kernel)
  have b38 : Covers (walk [383, 1951, 3631, 8191, 15607, 16381, 131071, 499423, 524287, 1568767]) := check empty (by decide +kernel)
  have b40 : Covers (walk [383, 1951, 3631, 8191, 15607, 16381, 131071, 499423]) := check (add b37 (add b38 empty)) (by decide +kernel)
  exact check (add b39 (add b40 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b46 : Covers (walk [383, 1951, 3631, 8191]) := by
  have b44 : Covers (walk [383, 1951, 3631, 8191, 15823]) := check empty (by decide +kernel)
  have b35 : Covers (walk [383, 1951, 3631, 8191, 8647, 116191, 131071, 262111]) := check empty (by decide +kernel)
  have b36 : Covers (walk [383, 1951, 3631, 8191, 8647, 116191, 131071]) := check (add b35 empty) (by decide +kernel)
  have b45 : Covers (walk [383, 1951, 3631, 8191, 8647]) := check (add b36 empty) (by decide +kernel)
  have b43 : Covers (walk [383, 1951, 3631, 8191, 15607, 15823]) := check empty (by decide +kernel)
  have b42 : Covers (walk [383, 1951, 3631, 8191, 15607, 16381, 116191]) := check empty (by decide +kernel)
  exact check (add b44 (add b45 (add b43 (add b41 (add b42 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b34 : Covers (walk [383, 1951, 3631, 5503, 15607, 131071]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b50 : Covers (walk [383]) := by
  have b0 : Covers (walk [383, 1471, 5503, 8191, 16381, 524287, 1397761]) := check empty (by decide +kernel)
  have b1 : Covers (walk [383, 1471, 5503, 8191, 16381, 524287, 770047]) := check empty (by decide +kernel)
  have b2 : Covers (walk [383, 1471, 5503, 8191, 16381, 524287]) := check (add b0 (add b1 empty)) (by decide +kernel)
  have b3 : Covers (walk [383, 1471, 5503, 8191, 31231, 58111, 131071, 262111, 524287, 1048573]) := check empty (by decide +kernel)
  have b4 : Covers (walk [383, 1471, 5503, 8191, 31231, 58111, 131071]) := check (add b3 empty) (by decide +kernel)
  have b47 : Covers (walk [383, 1471]) := check (add b2 (add b4 empty)) (by decide +kernel)
  have b49 : Covers (walk [383, 2161]) := check empty (by decide +kernel)
  exact check (add b47 (add b48 (add b49 (add b46 (add b34 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b50 empty)
  exact allRoots st member p hp high residue far T allowed balance inv

end Window227H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := Window227H3.solved
