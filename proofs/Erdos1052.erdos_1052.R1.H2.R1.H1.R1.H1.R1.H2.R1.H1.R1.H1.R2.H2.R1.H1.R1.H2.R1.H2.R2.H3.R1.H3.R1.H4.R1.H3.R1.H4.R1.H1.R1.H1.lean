import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! The states in H1 of the exact window through 227.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private Post127No37Hard127227.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1

namespace Window227H1

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := Post127No37Hard127227.Covers s

-- The saved paths never have 9 ∣ r+1. Each generated state is checked independently.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (912173744259072, 569997863592671, [367, 227, 127, 61, 47, 43], 367, 5)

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
private theorem b78 : Covers (walk [1951, 6143, 8191, 15607, 24571, 58111, 131071]) := by
  have b76 : Covers (walk [1951, 6143, 8191, 15607, 24571, 58111, 131071, 262111]) := check empty (by decide +kernel)
  have b77 : Covers (walk [1951, 6143, 8191, 15607, 24571, 58111, 131071, 372871]) := check empty (by decide +kernel)
  have b75 : Covers (walk [1951, 6143, 8191, 15607, 24571, 58111, 131071, 499423, 524287, 770047]) := check empty (by decide +kernel)
  exact check (add b76 (add b77 (add b75 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b70 : Covers (walk [1951, 6143, 8191, 11743, 24571, 131071, 524287]) := by
  have b68 : Covers (walk [1951, 6143, 8191, 11743, 24571, 131071, 524287, 786271]) := check empty (by decide +kernel)
  have b69 : Covers (walk [1951, 6143, 8191, 11743, 24571, 131071, 524287, 770047]) := check empty (by decide +kernel)
  exact check (add b68 (add b69 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b60 : Covers (walk [1951, 5503, 8191, 11743, 58111, 131071, 366787]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b61 : Covers (walk [1951, 5503, 8191, 11743, 58111, 131071, 288767]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b62 : Covers (walk [1951, 5503, 8191, 11743, 58111, 131071]) := by
  have b56 : Covers (walk [1951, 5503, 8191, 11743, 58111, 131071, 262111, 524287, 770047]) := check empty (by decide +kernel)
  have b57 : Covers (walk [1951, 5503, 8191, 11743, 58111, 131071, 262111, 524287]) := check (add b56 empty) (by decide +kernel)
  have b58 : Covers (walk [1951, 5503, 8191, 11743, 58111, 131071, 262111]) := check (add b57 empty) (by decide +kernel)
  have b53 : Covers (walk [1951, 5503, 8191, 11743, 58111, 131071, 249727, 524287, 770047]) := check empty (by decide +kernel)
  have b54 : Covers (walk [1951, 5503, 8191, 11743, 58111, 131071, 249727, 524287, 1048447]) := check empty (by decide +kernel)
  have b55 : Covers (walk [1951, 5503, 8191, 11743, 58111, 131071, 249727, 524287]) := check (add b53 (add b54 empty)) (by decide +kernel)
  have b59 : Covers (walk [1951, 5503, 8191, 11743, 58111, 131071, 249727]) := check (add b55 empty) (by decide +kernel)
  exact check (add b58 (add b59 (add b60 (add b61 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b82 : Covers (walk [1951, 5503]) := by
  have b67 : Covers (walk [1951, 5503, 6143]) := check empty (by decide +kernel)
  have b63 : Covers (walk [1951, 5503, 8191, 11743, 70457, 131071, 249727, 524287]) := check empty (by decide +kernel)
  have b64 : Covers (walk [1951, 5503, 8191, 11743, 70457]) := check (add b63 empty) (by decide +kernel)
  have b65 : Covers (walk [1951, 5503, 8191, 11743, 58111]) := check (add b62 empty) (by decide +kernel)
  have b66 : Covers (walk [1951, 5503, 8191, 11743]) := check (add b64 (add b65 empty)) (by decide +kernel)
  exact check (add b67 (add b66 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b15 : Covers (walk [1951, 3631, 8191, 116191, 131071, 249727, 524287, 929527]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b16 : Covers (walk [1951, 3631, 8191, 116191, 131071, 249727, 524287, 786431]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b17 : Covers (walk [1951, 3631, 8191, 116191, 131071, 249727, 524287]) := by
  have b8 : Covers (walk [1951, 3631, 8191, 116191, 131071, 249727, 524287, 770047, 1048447, 1059584671]) := check empty (by decide +kernel)
  have b9 : Covers (walk [1951, 3631, 8191, 116191, 131071, 249727, 524287, 770047, 1048447, 713877503]) := check empty (by decide +kernel)
  have b12 : Covers (walk [1951, 3631, 8191, 116191, 131071, 249727, 524287, 770047, 1048447]) := check (add b8 (add b9 empty)) (by decide +kernel)
  have b10 : Covers (walk [1951, 3631, 8191, 116191, 131071, 249727, 524287, 770047, 1048573, 1059584671]) := check empty (by decide +kernel)
  have b11 : Covers (walk [1951, 3631, 8191, 116191, 131071, 249727, 524287, 770047, 1048573, 713877503]) := check empty (by decide +kernel)
  have b13 : Covers (walk [1951, 3631, 8191, 116191, 131071, 249727, 524287, 770047]) := check (add b12 (add b10 (add b11 empty))) (by decide +kernel)
  have b14 : Covers (walk [1951, 3631, 8191, 116191, 131071, 249727, 524287, 1048447]) := check empty (by decide +kernel)
  exact check (add b13 (add b14 (add b15 (add b16 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : Covers (walk [1951, 3631, 8191, 116191, 131071, 262111, 524221, 524287]) := by
  have b18 : Covers (walk [1951, 3631, 8191, 116191, 131071, 262111, 524221, 524287, 3995647, 4194271, 33554167, 59489791]) := check empty (by decide +kernel)
  exact check (add b18 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b30 : Covers (walk [1951, 3631, 8191, 116191, 131071, 262111]) := by
  have b22 : Covers (walk [1951, 3631, 8191, 116191, 131071, 262111, 524287, 929527]) := check empty (by decide +kernel)
  have b20 : Covers (walk [1951, 3631, 8191, 116191, 131071, 262111, 524287, 770047, 1048573, 6291437, 59489791, 67108351]) := check empty (by decide +kernel)
  have b21 : Covers (walk [1951, 3631, 8191, 116191, 131071, 262111, 524287, 770047, 1048573]) := check (add b20 empty) (by decide +kernel)
  have b23 : Covers (walk [1951, 3631, 8191, 116191, 131071, 262111, 524287, 770047]) := check (add b21 empty) (by decide +kernel)
  have b24 : Covers (walk [1951, 3631, 8191, 116191, 131071, 262111, 524287]) := check (add b22 (add b23 empty)) (by decide +kernel)
  have b25 : Covers (walk [1951, 3631, 8191, 116191, 131071, 262111, 372871]) := check empty (by decide +kernel)
  exact check (add b24 (add b25 (add b19 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b7 : Covers (walk [1951, 3631, 8191, 116191, 131071, 232381, 262111]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b34 : Covers (walk [1951, 3631, 8191, 116191, 131071, 232381]) := by
  have b1 : Covers (walk [1951, 3631, 8191, 116191, 131071, 232381, 524287, 1048447, 2096893]) := check empty (by decide +kernel)
  have b0 : Covers (walk [1951, 3631, 8191, 116191, 131071, 232381, 524287, 1048447, 1048573, 32319487]) := check empty (by decide +kernel)
  have b2 : Covers (walk [1951, 3631, 8191, 116191, 131071, 232381, 524287, 1048447, 1048573]) := check (add b0 empty) (by decide +kernel)
  have b3 : Covers (walk [1951, 3631, 8191, 116191, 131071, 232381, 524287, 1048447]) := check (add b1 (add b2 empty)) (by decide +kernel)
  have b4 : Covers (walk [1951, 3631, 8191, 116191, 131071, 232381, 524287, 528383]) := check empty (by decide +kernel)
  have b5 : Covers (walk [1951, 3631, 8191, 116191, 131071, 232381, 524287, 770047]) := check empty (by decide +kernel)
  have b6 : Covers (walk [1951, 3631, 8191, 116191, 131071, 232381, 524287]) := check (add b3 (add b4 (add b5 empty))) (by decide +kernel)
  exact check (add b6 (add b7 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b35 : Covers (walk [1951, 3631, 8191, 116191, 131071, 196583]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b36 : Covers (walk [1951, 3631, 8191, 116191, 131071, 144383]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b37 : Covers (walk [1951, 3631, 8191, 116191, 131071, 288767]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b39 : Covers (walk [1951, 3631, 8191, 116191, 131071]) := by
  have b29 : Covers (walk [1951, 3631, 8191, 116191, 131071, 249727]) := check (add b17 empty) (by decide +kernel)
  have b26 : Covers (walk [1951, 3631, 8191, 116191, 131071, 372871, 524287, 745741, 1048447, 1048573, 4194271, 23863711, 33554167, 59489791, 1073733343, 2147483647]) := check empty (by decide +kernel)
  have b27 : Covers (walk [1951, 3631, 8191, 116191, 131071, 372871, 524287, 745741, 1048447, 1048573]) := check (add b26 empty) (by decide +kernel)
  have b28 : Covers (walk [1951, 3631, 8191, 116191, 131071, 372871, 524287, 745741]) := check (add b27 empty) (by decide +kernel)
  have b31 : Covers (walk [1951, 3631, 8191, 116191, 131071, 372871]) := check (add b28 empty) (by decide +kernel)
  have b32 : Covers (walk [1951, 3631, 8191, 116191, 131071, 524287]) := check empty (by decide +kernel)
  have b33 : Covers (walk [1951, 3631, 8191, 116191, 131071, 366787]) := check empty (by decide +kernel)
  exact check (add b29 (add b30 (add b31 (add b32 (add b33 (add b34 (add b35 (add b36 (add b37 empty))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b50 : Covers (walk [1951, 3631, 8191, 131071]) := by
  have b45 : Covers (walk [1951, 3631, 8191, 131071, 249727, 262111, 372871]) := check empty (by decide +kernel)
  have b46 : Covers (walk [1951, 3631, 8191, 131071, 249727]) := check (add b45 empty) (by decide +kernel)
  have b47 : Covers (walk [1951, 3631, 8191, 131071, 195071]) := check empty (by decide +kernel)
  have b48 : Covers (walk [1951, 3631, 8191, 131071, 262111]) := check empty (by decide +kernel)
  have b43 : Covers (walk [1951, 3631, 8191, 131071, 144383, 249727]) := check empty (by decide +kernel)
  have b44 : Covers (walk [1951, 3631, 8191, 131071, 144383, 262111]) := check empty (by decide +kernel)
  exact check (add b46 (add b47 (add b48 (add b43 (add b44 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b52 : Covers (walk [1951, 3631, 8191]) := by
  have b40 : Covers (walk [1951, 3631, 8191, 116191, 249727]) := check empty (by decide +kernel)
  have b38 : Covers (walk [1951, 3631, 8191, 116191, 232381, 249727]) := check empty (by decide +kernel)
  have b41 : Covers (walk [1951, 3631, 8191, 116191, 232381]) := check (add b38 empty) (by decide +kernel)
  have b42 : Covers (walk [1951, 3631, 8191, 116191, 144383]) := check empty (by decide +kernel)
  have b49 : Covers (walk [1951, 3631, 8191, 116191]) := check (add b39 (add b40 (add b41 (add b42 empty)))) (by decide +kernel)
  have b51 : Covers (walk [1951, 3631, 8191, 66047]) := check empty (by decide +kernel)
  exact check (add b49 (add b50 (add b51 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b83 : Covers (walk [1951]) := by
  have b73 : Covers (walk [1951, 6143, 8191, 15607, 16381, 131071, 524287, 929791]) := check empty (by decide +kernel)
  have b74 : Covers (walk [1951, 6143, 8191, 15607, 16381, 131071, 524287]) := check (add b73 empty) (by decide +kernel)
  have b71 : Covers (walk [1951, 6143, 8191, 15607, 16381, 131071, 499423, 524287, 4194271]) := check empty (by decide +kernel)
  have b72 : Covers (walk [1951, 6143, 8191, 15607, 16381, 131071, 499423, 524287]) := check (add b71 empty) (by decide +kernel)
  have b79 : Covers (walk [1951, 6143, 8191, 15607]) := check (add b74 (add b72 (add b78 empty))) (by decide +kernel)
  have b80 : Covers (walk [1951, 6143, 8191, 16381]) := check empty (by decide +kernel)
  have b81 : Covers (walk [1951, 6143]) := check (add b79 (add b80 (add b70 empty))) (by decide +kernel)
  exact check (add b81 (add b82 (add b52 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b92 : Covers (walk [1361]) := by
  have b91 : Covers (walk [1361, 8191]) := check empty (by decide +kernel)
  exact check (add b91 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b93 : Covers (walk [2927]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b94 : Covers (walk []) := by
  have b84 : Covers (walk [1523, 8191]) := check empty (by decide +kernel)
  have b85 : Covers (walk [1523]) := check (add b84 empty) (by decide +kernel)
  have b86 : Covers (walk [2063]) := check empty (by decide +kernel)
  have b87 : Covers (walk [5503]) := check empty (by decide +kernel)
  have b88 : Covers (walk [4127]) := check empty (by decide +kernel)
  have b89 : Covers (walk [3631, 5503, 6143, 8191, 11743]) := check empty (by decide +kernel)
  have b90 : Covers (walk [3631]) := check (add b89 empty) (by decide +kernel)
  exact check (add b83 (add b85 (add b86 (add b87 (add b88 (add b90 (add b92 (add b93 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b94 empty)
  exact allRoots st member p hp high residue far T allowed balance inv

end Window227H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := Window227H1.solved
