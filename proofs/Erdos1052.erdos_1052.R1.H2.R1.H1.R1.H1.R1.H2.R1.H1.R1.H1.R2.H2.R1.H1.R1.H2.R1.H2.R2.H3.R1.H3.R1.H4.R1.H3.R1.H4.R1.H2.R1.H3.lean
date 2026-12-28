import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-! The states in H3 of the exact window through 257.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private Post127No37Hard127257.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1

namespace Window257H3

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
private theorem b44 : Covers (walk [487, 751, 4111, 6143, 8191, 8221, 15583, 16381, 131071, 524287, 1994623]) := by
  have b38 : Covers (walk [487, 751, 4111, 6143, 8191, 8221, 15583, 16381, 131071, 524287, 1994623, 4209151, 6152191, 16777183]) := check empty (by decide +kernel)
  have b39 : Covers (walk [487, 751, 4111, 6143, 8191, 8221, 15583, 16381, 131071, 524287, 1994623, 4209151]) := check (add b38 empty) (by decide +kernel)
  have b40 : Covers (walk [487, 751, 4111, 6143, 8191, 8221, 15583, 16381, 131071, 524287, 1994623, 2991103]) := check empty (by decide +kernel)
  have b41 : Covers (walk [487, 751, 4111, 6143, 8191, 8221, 15583, 16381, 131071, 524287, 1994623, 3025327]) := check empty (by decide +kernel)
  have b42 : Covers (walk [487, 751, 4111, 6143, 8191, 8221, 15583, 16381, 131071, 524287, 1994623, 3120643]) := check empty (by decide +kernel)
  have b37 : Covers (walk [487, 751, 4111, 6143, 8191, 8221, 15583, 16381, 131071, 524287, 1994623, 4194271, 6152191]) := check empty (by decide +kernel)
  exact check (add b39 (add b40 (add b41 (add b42 (add b37 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b48 : Covers (walk [487, 751, 4111, 6143, 8191, 8221, 15583, 16381, 131071]) := by
  have b43 : Covers (walk [487, 751, 4111, 6143, 8191, 8221, 15583, 16381, 131071, 524287, 1052287]) := check empty (by decide +kernel)
  have b45 : Covers (walk [487, 751, 4111, 6143, 8191, 8221, 15583, 16381, 131071, 524287, 1789951]) := check empty (by decide +kernel)
  have b46 : Covers (walk [487, 751, 4111, 6143, 8191, 8221, 15583, 16381, 131071, 524287, 1048573]) := check empty (by decide +kernel)
  have b47 : Covers (walk [487, 751, 4111, 6143, 8191, 8221, 15583, 16381, 131071, 524287]) := check (add b43 (add b44 (add b45 (add b46 empty)))) (by decide +kernel)
  exact check (add b47 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b58 : Covers (walk [487, 751, 4111, 6143]) := by
  have b51 : Covers (walk [487, 751, 4111, 6143, 8191, 8221, 15583, 27967, 55933, 131071, 263071, 447463, 524287, 1048447, 1994623]) := check empty (by decide +kernel)
  have b52 : Covers (walk [487, 751, 4111, 6143, 8191, 8221, 15583, 27967, 55933, 131071, 263071]) := check (add b51 empty) (by decide +kernel)
  have b53 : Covers (walk [487, 751, 4111, 6143, 8191, 8221, 15583, 27967]) := check (add b52 empty) (by decide +kernel)
  have b54 : Covers (walk [487, 751, 4111, 6143, 8191, 8221, 15583, 28537]) := check empty (by decide +kernel)
  have b49 : Covers (walk [487, 751, 4111, 6143, 8191, 8221, 15583, 24571, 94207, 131071, 262111, 263071, 524287]) := check empty (by decide +kernel)
  have b50 : Covers (walk [487, 751, 4111, 6143, 8191, 8221, 15583, 24571, 94207]) := check (add b49 empty) (by decide +kernel)
  have b55 : Covers (walk [487, 751, 4111, 6143, 8191]) := check (add b53 (add b54 (add b50 (add b48 empty)))) (by decide +kernel)
  exact check (add b55 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b36 : Covers (walk [487, 751, 4111, 6007, 8191]) := by
  have b29 : Covers (walk [487, 751, 4111, 6007, 8191, 8221, 15583, 27967, 55933, 131071, 447463, 524287, 1048447, 1994623]) := check empty (by decide +kernel)
  have b30 : Covers (walk [487, 751, 4111, 6007, 8191, 8221, 15583, 27967, 55933, 131071, 447463]) := check (add b29 empty) (by decide +kernel)
  have b31 : Covers (walk [487, 751, 4111, 6007, 8191, 8221, 15583, 27967, 55933, 131071, 262111]) := check empty (by decide +kernel)
  have b32 : Covers (walk [487, 751, 4111, 6007, 8191, 8221, 15583, 27967, 55933, 131071]) := check (add b30 (add b31 empty)) (by decide +kernel)
  have b33 : Covers (walk [487, 751, 4111, 6007, 8191, 8221, 15583, 27967]) := check (add b32 empty) (by decide +kernel)
  have b28 : Covers (walk [487, 751, 4111, 6007, 8191, 8221, 15583, 16381, 263071]) := check empty (by decide +kernel)
  have b34 : Covers (walk [487, 751, 4111, 6007, 8191, 8221, 15583]) := check (add b33 (add b28 empty)) (by decide +kernel)
  exact check (add b34 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b62 : Covers (walk [487, 751, 4111]) := by
  have b25 : Covers (walk [487, 751, 4111, 5843, 8191, 8221, 16381, 23371]) := check empty (by decide +kernel)
  have b26 : Covers (walk [487, 751, 4111, 5843, 8191]) := check (add b25 empty) (by decide +kernel)
  have b57 : Covers (walk [487, 751, 4111, 5843]) := check (add b26 empty) (by decide +kernel)
  have b56 : Covers (walk [487, 751, 4111, 6991, 8191, 8221, 15583, 16381, 55927]) := check empty (by decide +kernel)
  have b35 : Covers (walk [487, 751, 4111, 6007, 6143]) := check empty (by decide +kernel)
  have b27 : Covers (walk [487, 751, 4111, 6007, 6991, 8191, 15583, 32887]) := check empty (by decide +kernel)
  exact check (add b57 (add b58 (add b56 (add b35 (add b36 (add b27 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b21 : Covers (walk [487, 607, 6143]) := by
  have b17 : Covers (walk [487, 607, 6143, 8191, 15583, 19423]) := check empty (by decide +kernel)
  have b18 : Covers (walk [487, 607, 6143, 8191, 15583, 16447]) := check empty (by decide +kernel)
  have b15 : Covers (walk [487, 607, 6143, 8191, 15583, 16381, 19423, 131071, 1994623, 4194271]) := check empty (by decide +kernel)
  have b16 : Covers (walk [487, 607, 6143, 8191, 15583, 16381, 19423, 131071, 1994623]) := check (add b15 empty) (by decide +kernel)
  have b19 : Covers (walk [487, 607, 6143, 8191, 15583]) := check (add b17 (add b18 (add b16 empty))) (by decide +kernel)
  have b20 : Covers (walk [487, 607, 6143, 8191, 16381]) := check empty (by decide +kernel)
  have b14 : Covers (walk [487, 607, 6143, 8191, 8647, 17293]) := check empty (by decide +kernel)
  exact check (add b19 (add b20 (add b14 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b9 : Covers (walk [487, 607, 4111, 8191, 19423, 32887]) := by
  have b8 : Covers (walk [487, 607, 4111, 8191, 19423, 32887, 131071]) := check empty (by decide +kernel)
  have b7 : Covers (walk [487, 607, 4111, 8191, 19423, 32887, 94207, 131071]) := check empty (by decide +kernel)
  exact check (add b8 (add b7 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b6 : Covers (walk [487, 607, 4111, 8191, 16381, 32887]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b12 : Covers (walk [487, 607, 4111, 8191]) := by
  have b3 : Covers (walk [487, 607, 4111, 8191, 15583, 34591]) := check empty (by decide +kernel)
  have b0 : Covers (walk [487, 607, 4111, 8191, 15583, 32887, 131071, 524287, 1994623, 9943873]) := check empty (by decide +kernel)
  have b1 : Covers (walk [487, 607, 4111, 8191, 15583, 32887, 131071, 524287, 1994623]) := check (add b0 empty) (by decide +kernel)
  have b2 : Covers (walk [487, 607, 4111, 8191, 15583, 32887, 131071, 524287]) := check (add b1 empty) (by decide +kernel)
  have b4 : Covers (walk [487, 607, 4111, 8191, 15583, 32887]) := check (add b2 empty) (by decide +kernel)
  have b5 : Covers (walk [487, 607, 4111, 8191, 15583, 35327]) := check empty (by decide +kernel)
  have b10 : Covers (walk [487, 607, 4111, 8191, 15583]) := check (add b3 (add b4 (add b5 empty))) (by decide +kernel)
  exact check (add b10 (add b9 (add b6 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b65 : Covers (walk [487, 607]) := by
  have b11 : Covers (walk [487, 607, 4111, 8221]) := check empty (by decide +kernel)
  have b22 : Covers (walk [487, 607, 4111]) := check (add b11 (add b12 empty)) (by decide +kernel)
  have b13 : Covers (walk [487, 607, 5843, 8191, 16381]) := check empty (by decide +kernel)
  have b23 : Covers (walk [487, 607, 5843]) := check (add b13 empty) (by decide +kernel)
  exact check (add b21 (add b22 (add b23 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b67 : Covers (walk [487]) := by
  have b63 : Covers (walk [487, 563]) := check empty (by decide +kernel)
  have b59 : Covers (walk [487, 751, 2207]) := check empty (by decide +kernel)
  have b24 : Covers (walk [487, 751, 1747, 8191, 15583]) := check empty (by decide +kernel)
  have b60 : Covers (walk [487, 751, 1747]) := check (add b24 empty) (by decide +kernel)
  have b61 : Covers (walk [487, 751, 1823]) := check empty (by decide +kernel)
  have b64 : Covers (walk [487, 751]) := check (add b59 (add b60 (add b61 (add b62 empty)))) (by decide +kernel)
  have b66 : Covers (walk [487, 1471]) := check empty (by decide +kernel)
  exact check (add b63 (add b64 (add b65 (add b66 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b67 empty)
  exact allRoots st member p hp high residue far T allowed balance inv

end Window257H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := Window257H3.solved
