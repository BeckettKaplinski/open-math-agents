import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-! The states in H2 of the exact window through 257.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private Post127No37Hard127257.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1

namespace Window257H2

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
private theorem b5 : Covers (walk [383, 751, 8191, 16381, 28537, 131071]) := by
  have b3 : Covers (walk [383, 751, 8191, 16381, 28537, 131071, 524287, 913183]) := check empty (by decide +kernel)
  have b4 : Covers (walk [383, 751, 8191, 16381, 28537, 131071, 524287, 1048573]) := check empty (by decide +kernel)
  exact check (add b3 (add b4 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b17 : Covers (walk [383, 751, 8191, 16447]) := by
  have b11 : Covers (walk [383, 751, 8191, 16447, 31231, 131071, 262111, 524287, 1513123]) := check empty (by decide +kernel)
  have b12 : Covers (walk [383, 751, 8191, 16447, 31231, 131071, 262111, 524287]) := check (add b11 empty) (by decide +kernel)
  have b13 : Covers (walk [383, 751, 8191, 16447, 31231]) := check (add b12 empty) (by decide +kernel)
  have b14 : Covers (walk [383, 751, 8191, 16447, 27967]) := check empty (by decide +kernel)
  have b10 : Covers (walk [383, 751, 8191, 16447, 28537, 131071]) := check empty (by decide +kernel)
  exact check (add b13 (add b14 (add b10 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b18 : Covers (walk [383, 751, 8191, 28537]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : Covers (walk [383, 751, 8191, 19531]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b1 : Covers (walk [383, 751, 8191, 11821, 98047]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b20 : Covers (walk [383, 751, 8191]) := by
  have b2 : Covers (walk [383, 751, 8191, 16381, 27967, 131071, 524287, 1568767]) := check empty (by decide +kernel)
  have b8 : Covers (walk [383, 751, 8191, 16381, 27967]) := check (add b2 empty) (by decide +kernel)
  have b9 : Covers (walk [383, 751, 8191, 16381, 47287]) := check empty (by decide +kernel)
  have b6 : Covers (walk [383, 751, 8191, 16381, 31231, 131071, 263167]) := check empty (by decide +kernel)
  have b7 : Covers (walk [383, 751, 8191, 16381, 31231, 131071]) := check (add b6 empty) (by decide +kernel)
  have b15 : Covers (walk [383, 751, 8191, 16381]) := check (add b8 (add b9 (add b7 (add b5 empty)))) (by decide +kernel)
  have b16 : Covers (walk [383, 751, 8191, 15493]) := check empty (by decide +kernel)
  exact check (add b15 (add b16 (add b17 (add b18 (add b19 (add b1 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b27 : Covers (walk [383, 1531, 1951, 4111, 8191, 94207, 131071]) := by
  have b26 : Covers (walk [383, 1531, 1951, 4111, 8191, 94207, 131071, 195967]) := check empty (by decide +kernel)
  exact check (add b26 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b35 : Covers (walk [383, 1531, 1951, 8191]) := by
  have b33 : Covers (walk [383, 1531, 1951, 8191, 8647, 15607]) := check empty (by decide +kernel)
  exact check (add b33 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b69 : Covers (walk [383, 1531, 1951]) := by
  have b31 : Covers (walk [383, 1531, 1951, 4111, 8221, 94207]) := check empty (by decide +kernel)
  have b30 : Covers (walk [383, 1531, 1951, 4111, 8221, 48991, 131071]) := check empty (by decide +kernel)
  have b32 : Covers (walk [383, 1531, 1951, 4111, 8221]) := check (add b31 (add b30 empty)) (by decide +kernel)
  have b25 : Covers (walk [383, 1531, 1951, 4111, 8191, 48991, 131071]) := check empty (by decide +kernel)
  have b28 : Covers (walk [383, 1531, 1951, 4111, 8191, 48991]) := check (add b25 empty) (by decide +kernel)
  have b29 : Covers (walk [383, 1531, 1951, 4111, 8191, 111871]) := check empty (by decide +kernel)
  have b34 : Covers (walk [383, 1531, 1951, 4111]) := check (add b32 (add b28 (add b29 (add b27 empty)))) (by decide +kernel)
  exact check (add b34 (add b35 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b54 : Covers (walk [383, 1531, 3061, 4111, 6121, 8191, 32887]) := by
  have b50 : Covers (walk [383, 1531, 3061, 4111, 6121, 8191, 32887, 111871, 131071, 524287, 783487]) := check empty (by decide +kernel)
  have b51 : Covers (walk [383, 1531, 3061, 4111, 6121, 8191, 32887, 111871]) := check (add b50 empty) (by decide +kernel)
  have b48 : Covers (walk [383, 1531, 3061, 4111, 6121, 8191, 32887, 94207, 131071, 524287, 1048447]) := check empty (by decide +kernel)
  have b47 : Covers (walk [383, 1531, 3061, 4111, 6121, 8191, 32887, 94207, 131071, 524287, 1048573, 7995391, 67108351]) := check empty (by decide +kernel)
  have b49 : Covers (walk [383, 1531, 3061, 4111, 6121, 8191, 32887, 94207, 131071, 524287]) := check (add b48 (add b47 empty)) (by decide +kernel)
  have b52 : Covers (walk [383, 1531, 3061, 4111, 6121, 8191, 32887, 94207]) := check (add b49 empty) (by decide +kernel)
  exact check (add b51 (add b52 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b58 : Covers (walk [383, 1531, 3061, 4111, 6991, 8191]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b67 : Covers (walk [383, 1531, 3061, 4111]) := by
  have b56 : Covers (walk [383, 1531, 3061, 4111, 6121, 12241]) := check empty (by decide +kernel)
  have b57 : Covers (walk [383, 1531, 3061, 4111, 6121, 8221]) := check empty (by decide +kernel)
  have b53 : Covers (walk [383, 1531, 3061, 4111, 6121, 8191, 31231]) := check empty (by decide +kernel)
  have b55 : Covers (walk [383, 1531, 3061, 4111, 6121, 8191, 27967]) := check empty (by decide +kernel)
  have b61 : Covers (walk [383, 1531, 3061, 4111, 6121]) := check (add b56 (add b57 (add b53 (add b54 (add b55 empty))))) (by decide +kernel)
  have b59 : Covers (walk [383, 1531, 3061, 4111, 8191, 8221, 16381]) := check empty (by decide +kernel)
  have b60 : Covers (walk [383, 1531, 3061, 4111, 8191, 8221]) := check (add b59 empty) (by decide +kernel)
  exact check (add b61 (add b60 (add b58 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b46 : Covers (walk [383, 1531, 3061, 3571, 6121, 8191]) := by
  have b41 : Covers (walk [383, 1531, 3061, 3571, 6121, 8191, 131071, 499711]) := check empty (by decide +kernel)
  have b39 : Covers (walk [383, 1531, 3061, 3571, 6121, 8191, 131071, 262111, 524287, 1048573]) := check empty (by decide +kernel)
  have b42 : Covers (walk [383, 1531, 3061, 3571, 6121, 8191, 131071, 262111]) := check (add b39 empty) (by decide +kernel)
  have b43 : Covers (walk [383, 1531, 3061, 3571, 6121, 8191, 131071, 457087]) := check empty (by decide +kernel)
  have b44 : Covers (walk [383, 1531, 3061, 3571, 6121, 8191, 131071, 189151]) := check empty (by decide +kernel)
  have b40 : Covers (walk [383, 1531, 3061, 3571, 6121, 8191, 131071, 263167, 524287]) := check empty (by decide +kernel)
  have b45 : Covers (walk [383, 1531, 3061, 3571, 6121, 8191, 131071]) := check (add b41 (add b42 (add b43 (add b44 (add b40 empty))))) (by decide +kernel)
  exact check (add b45 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b38 : Covers (walk [383, 1531, 2161, 4111]) := by
  have b36 : Covers (walk [383, 1531, 2161, 4111, 8191, 32887, 48991, 69151, 131071, 262111]) := check empty (by decide +kernel)
  have b37 : Covers (walk [383, 1531, 2161, 4111, 8191, 32887]) := check (add b36 empty) (by decide +kernel)
  exact check (add b37 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b75 : Covers (walk [383, 1531]) := by
  have b70 : Covers (walk [383, 1531, 3571]) := check empty (by decide +kernel)
  have b68 : Covers (walk [383, 1531, 3061, 3571]) := check (add b46 empty) (by decide +kernel)
  have b62 : Covers (walk [383, 1531, 3061, 6121, 6991, 8191, 12241, 16381]) := check empty (by decide +kernel)
  have b63 : Covers (walk [383, 1531, 3061, 6121, 6991, 8191, 12241, 24481]) := check empty (by decide +kernel)
  have b66 : Covers (walk [383, 1531, 3061, 6121, 6991]) := check (add b62 (add b63 empty)) (by decide +kernel)
  have b64 : Covers (walk [383, 1531, 3061, 6121, 8191, 8647]) := check empty (by decide +kernel)
  have b65 : Covers (walk [383, 1531, 3061, 6121, 8191, 12241]) := check empty (by decide +kernel)
  exact check (add b69 (add b70 (add b67 (add b68 (add b66 (add b64 (add b65 (add b38 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b72 : Covers (walk [383, 1951, 2161, 4111, 8191, 8221, 15607]) := by
  have b71 : Covers (walk [383, 1951, 2161, 4111, 8191, 8221, 15607, 69151, 131071, 262111]) := check empty (by decide +kernel)
  exact check (add b71 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b76 : Covers (walk [383]) := by
  have b24 : Covers (walk [383, 1471, 1951]) := check empty (by decide +kernel)
  have b21 : Covers (walk [383, 1471, 1531, 8191, 16381, 31231, 131071, 524287, 770047]) := check empty (by decide +kernel)
  have b23 : Covers (walk [383, 1471, 1531, 8191, 16381]) := check (add b21 empty) (by decide +kernel)
  have b22 : Covers (walk [383, 1471, 1531, 8191, 16447, 31231]) := check empty (by decide +kernel)
  have b73 : Covers (walk [383, 1471]) := check (add b24 (add b23 (add b22 empty))) (by decide +kernel)
  have b0 : Covers (walk [383, 751, 6007, 19531]) := check empty (by decide +kernel)
  have b74 : Covers (walk [383, 751]) := check (add b20 (add b0 empty)) (by decide +kernel)
  exact check (add b73 (add b74 (add b75 (add b72 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b76 empty)
  exact allRoots st member p hp high residue far T allowed balance inv

end Window257H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := Window257H2.solved
