import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! The thirteen targets of H2 under the exact prefix through 383.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No43Via4773383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1

namespace Via383H2

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No43Via4773383.Covers s

-- The saved paths never have 9 ∣ r+1. Each generated state is checked independently.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (2087354105856, 1308896866453, [383, 127, 73, 47, 31, 23, 11], 383, 5)

private theorem empty : ∀ s ∈ ([] : List State), Covers s := by
  intro s h
  exact (List.not_mem_nil h).elim

private theorem add {s : State} {xs : List State} (h : Covers s)
    (hs : ∀ t ∈ xs, Covers t) : ∀ t ∈ s :: xs, Covers t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

private theorem check : type_of% @No43Via4773383.of_check := @No43Via4773383.of_check

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b10 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 786431, 1048447, 2029567]) := by
  have b7 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 786431, 1048447, 2029567, 2096893, 5978143]) := check empty (by decide +kernel)
  have b5 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 786431, 1048447, 2029567, 2096893, 4194271, 12050431]) := check empty (by decide +kernel)
  have b8 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 786431, 1048447, 2029567, 2096893, 4194271]) := check (add b5 empty) (by decide +kernel)
  have b6 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 786431, 1048447, 2029567, 2096893, 6152191, 12050431, 12534271]) := check empty (by decide +kernel)
  exact check (add b7 (add b8 (add b6 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b13 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 190271]) := by
  have b12 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 190271, 6152191]) := check empty (by decide +kernel)
  exact check (add b12 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b14 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 195071]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b15 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 761087]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b16 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 780287]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b17 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 786431]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b23 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 1048447, 1048573, 2029567, 2096893, 4194271]) := by
  have b18 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 1048447, 1048573, 2029567, 2096893, 4194271, 6152191, 6291437]) := check empty (by decide +kernel)
  have b19 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 1048447, 1048573, 2029567, 2096893, 4194271, 6152191]) := check (add b18 empty) (by decide +kernel)
  have b20 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 1048447, 1048573, 2029567, 2096893, 4194271, 5978143]) := check empty (by decide +kernel)
  have b21 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 1048447, 1048573, 2029567, 2096893, 4194271, 4700351]) := check empty (by decide +kernel)
  have b22 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 1048447, 1048573, 2029567, 2096893, 4194271, 5722111]) := check empty (by decide +kernel)
  exact check (add b19 (add b20 (add b21 (add b22 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b28 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 1048447]) := by
  have b25 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 1048447, 1048573, 1120901]) := check empty (by decide +kernel)
  have b26 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 1048447, 1048573, 1488481]) := check empty (by decide +kernel)
  have b24 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 1048447, 1048573, 2029567, 2096893, 3289087]) := check empty (by decide +kernel)
  have b27 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 1048447, 1048573]) := check (add b25 (add b26 (add b23 (add b24 empty)))) (by decide +kernel)
  exact check (add b27 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b30 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 288383]) := by
  have b29 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 288383, 524287]) := check empty (by decide +kernel)
  exact check (add b29 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b31 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 644297]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b32 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 1048573]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b33 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 1048447]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b34 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 1120901]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b35 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 1144523]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b43 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 761087, 1048447, 2096893, 3044347]) := by
  have b41 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 761087, 1048447, 2096893, 3044347, 4194271, 6152191, 12050431]) := check empty (by decide +kernel)
  have b42 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 761087, 1048447, 2096893, 3044347, 4194271, 6152191]) := check (add b41 empty) (by decide +kernel)
  exact check (add b42 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b44 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 761087]) := by
  have b36 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 761087, 1048447, 1048573, 4194271, 12050431, 24100861]) := check empty (by decide +kernel)
  have b38 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 761087, 1048447, 1048573, 4194271]) := check (add b36 empty) (by decide +kernel)
  have b39 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 761087, 1048447, 1048573, 5978143]) := check empty (by decide +kernel)
  have b37 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 761087, 1048447, 1048573, 6152191, 12050431, 12534271]) := check empty (by decide +kernel)
  have b40 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 761087, 1048447, 1048573, 6152191]) := check (add b37 empty) (by decide +kernel)
  exact check (add b38 (add b39 (add b40 (add b43 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b47 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 407923]) := by
  have b45 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 407923, 524287, 1048573]) := check empty (by decide +kernel)
  have b46 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 407923, 524287]) := check (add b45 empty) (by decide +kernel)
  exact check (add b46 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b49 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 536447]) := by
  have b48 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 536447, 1048447]) := check empty (by decide +kernel)
  exact check (add b48 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b50 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 190753]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b51 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 1488481]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b52 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 1586111]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b53 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 536447]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b59 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 780287]) := by
  have b54 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 780287, 1048447, 1048573, 4194271, 6152191, 33554167, 196870111]) := check empty (by decide +kernel)
  have b55 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 780287, 1048447, 1048573, 4194271, 6152191]) := check (add b54 empty) (by decide +kernel)
  have b57 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 780287, 1048447, 1048573]) := check (add b55 empty) (by decide +kernel)
  have b56 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 780287, 1048447, 2029567, 2096893, 6152191]) := check empty (by decide +kernel)
  have b58 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 780287, 1048447]) := check (add b57 (add b56 empty)) (by decide +kernel)
  exact check (add b58 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b63 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 262111]) := by
  have b61 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 262111, 780287]) := check empty (by decide +kernel)
  have b62 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 262111, 761087]) := check empty (by decide +kernel)
  have b60 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 262111, 786431, 4194271]) := check empty (by decide +kernel)
  exact check (add b61 (add b62 (add b60 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b65 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 196583]) := by
  have b64 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 196583, 4194271]) := check empty (by decide +kernel)
  exact check (add b64 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b66 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 616703]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b67 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 396527]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b68 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 616703]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b69 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 644297]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b157 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071]) := by
  have b0 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 786431, 1048447, 1048573, 4194271, 6152191, 33554167]) := check empty (by decide +kernel)
  have b1 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 786431, 1048447, 1048573, 4194271, 6152191]) := check (add b0 empty) (by decide +kernel)
  have b2 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 786431, 1048447, 1048573, 4194271, 12050431]) := check empty (by decide +kernel)
  have b3 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 786431, 1048447, 1048573, 4194271]) := check (add b1 (add b2 empty)) (by decide +kernel)
  have b4 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 786431, 1048447, 1048573, 5722111]) := check empty (by decide +kernel)
  have b9 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 786431, 1048447, 1048573]) := check (add b3 (add b4 empty)) (by decide +kernel)
  have b11 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 786431]) := check (add b9 (add b10 empty)) (by decide +kernel)
  exact check (add b11 (add b13 (add b14 (add b15 (add b16 (add b17 (add b28 (add b30 (add b31 (add b32 (add b33 (add b34 (add b35 (add b44 (add b47 (add b49 (add b50 (add b51 (add b52 (add b53 (add b59 (add b63 (add b65 (add b66 (add b67 (add b68 (add b69 empty))))))))))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b82 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 28031, 131071, 262111, 391711]) := by
  have b79 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 28031, 131071, 262111, 391711, 524287, 783421, 1793983]) := check empty (by decide +kernel)
  have b77 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 28031, 131071, 262111, 391711, 524287, 783421, 1048573, 6267367]) := check empty (by decide +kernel)
  have b80 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 28031, 131071, 262111, 391711, 524287, 783421, 1048573]) := check (add b77 empty) (by decide +kernel)
  have b78 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 28031, 131071, 262111, 391711, 524287, 783421, 2029567, 4194271, 6152191]) := check empty (by decide +kernel)
  have b81 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 28031, 131071, 262111, 391711, 524287]) := check (add b79 (add b80 (add b78 empty))) (by decide +kernel)
  have b76 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 28031, 131071, 262111, 391711, 524221, 783421, 1793983]) := check empty (by decide +kernel)
  have b75 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 28031, 131071, 262111, 391711, 524221, 524287, 4194271, 6152191]) := check empty (by decide +kernel)
  exact check (add b81 (add b76 (add b75 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b85 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 28031]) := by
  have b84 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 28031, 97927]) := check empty (by decide +kernel)
  have b83 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 28031, 131071, 190753]) := check empty (by decide +kernel)
  exact check (add b84 (add b83 (add b82 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b88 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 130811]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b89 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 74167]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b90 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 97927]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b91 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 524287]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b92 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 196583]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b93 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 288383]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b98 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 149503]) := by
  have b97 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 149503, 262111, 524221]) := check empty (by decide +kernel)
  have b94 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 149503, 262111, 524287, 2029567, 6152191, 16777183]) := check empty (by decide +kernel)
  have b95 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 149503, 262111, 524287, 2029567, 6152191]) := check (add b94 empty) (by decide +kernel)
  have b96 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 149503, 262111, 524287, 2029567]) := check (add b95 empty) (by decide +kernel)
  exact check (add b97 (add b96 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b101 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 33791]) := by
  have b99 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 33791, 97927]) := check empty (by decide +kernel)
  have b100 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 33791, 131071]) := check empty (by decide +kernel)
  exact check (add b99 (add b100 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b102 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 190271]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b103 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 190753]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b104 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 195071]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b105 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 70607]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b106 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 48767]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b107 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 262111]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b108 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 18541]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b156 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241]) := by
  have b70 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 131071]) := check empty (by decide +kernel)
  have b71 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 396527]) := check empty (by decide +kernel)
  have b72 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 407923]) := check empty (by decide +kernel)
  have b73 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 99131]) := check empty (by decide +kernel)
  have b74 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 130811]) := check empty (by decide +kernel)
  have b86 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 99131]) := check empty (by decide +kernel)
  have b87 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 12241, 38543]) := check empty (by decide +kernel)
  exact check (add b157 (add b70 (add b71 (add b72 (add b73 (add b74 (add b85 (add b86 (add b87 (add b88 (add b89 (add b90 (add b91 (add b92 (add b93 (add b98 (add b101 (add b102 (add b103 (add b104 (add b105 (add b106 (add b107 (add b108 empty)))))))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b121 : Covers (walk [751, 761, 1531, 3061, 3967, 6121, 7933, 8191, 12241, 26863, 131071]) := by
  have b120 : Covers (walk [751, 761, 1531, 3061, 3967, 6121, 7933, 8191, 12241, 26863, 131071, 391711]) := check empty (by decide +kernel)
  exact check (add b120 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b125 : Covers (walk [751, 761, 1531, 3061, 3967, 6121, 7933, 8191]) := by
  have b123 : Covers (walk [751, 761, 1531, 3061, 3967, 6121, 7933, 8191, 16381, 16741, 131071, 524287, 1015423]) := check empty (by decide +kernel)
  have b124 : Covers (walk [751, 761, 1531, 3061, 3967, 6121, 7933, 8191, 16381]) := check (add b123 empty) (by decide +kernel)
  have b116 : Covers (walk [751, 761, 1531, 3061, 3967, 6121, 7933, 8191, 9343, 63463]) := check empty (by decide +kernel)
  have b118 : Covers (walk [751, 761, 1531, 3061, 3967, 6121, 7933, 8191, 12241, 24481, 131071, 1015423]) := check empty (by decide +kernel)
  have b117 : Covers (walk [751, 761, 1531, 3061, 3967, 6121, 7933, 8191, 12241, 24481, 131071, 524287, 4194271]) := check empty (by decide +kernel)
  have b119 : Covers (walk [751, 761, 1531, 3061, 3967, 6121, 7933, 8191, 12241, 24481, 131071, 524287]) := check (add b117 empty) (by decide +kernel)
  have b122 : Covers (walk [751, 761, 1531, 3061, 3967, 6121, 7933, 8191, 12241, 24481]) := check (add b118 (add b119 empty)) (by decide +kernel)
  exact check (add b124 (add b116 (add b122 (add b121 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b129 : Covers (walk [751, 761, 1531, 3061, 3967]) := by
  have b126 : Covers (walk [751, 761, 1531, 3061, 3967, 6121, 8191, 9343, 12241, 24481]) := check empty (by decide +kernel)
  have b127 : Covers (walk [751, 761, 1531, 3061, 3967, 6121, 8191, 9343, 12241, 16381]) := check empty (by decide +kernel)
  have b128 : Covers (walk [751, 761, 1531, 3061, 3967, 6121]) := check (add b126 (add b127 (add b125 empty))) (by decide +kernel)
  have b114 : Covers (walk [751, 761, 1531, 3061, 3967, 6007, 6121, 8191, 12241, 131071]) := check empty (by decide +kernel)
  have b115 : Covers (walk [751, 761, 1531, 3061, 3967, 6007, 6121, 8191]) := check (add b114 empty) (by decide +kernel)
  exact check (add b128 (add b115 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b131 : Covers (walk [751, 761]) := by
  have b109 : Covers (walk [751, 761, 1471, 1531, 3967, 8191, 16381, 131071, 3135487]) := check empty (by decide +kernel)
  have b110 : Covers (walk [751, 761, 1471, 1531, 3967, 8191, 16381]) := check (add b109 empty) (by decide +kernel)
  have b111 : Covers (walk [751, 761, 1471, 1531, 3967, 8191]) := check (add b110 empty) (by decide +kernel)
  have b130 : Covers (walk [751, 761, 1471]) := check (add b111 empty) (by decide +kernel)
  have b112 : Covers (walk [751, 761, 1531, 2851, 3061, 6121, 8191, 12241, 22807]) := check empty (by decide +kernel)
  have b113 : Covers (walk [751, 761, 1531, 2851, 3061, 6121, 8191]) := check (add b112 empty) (by decide +kernel)
  exact check (add b130 (add b129 (add b113 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b140 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 6143, 12241, 131071, 391711, 524287]) := by
  have b138 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 6143, 12241, 131071, 391711, 524287, 1572607]) := check empty (by decide +kernel)
  have b139 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 6143, 12241, 131071, 391711, 524287, 2029567]) := check empty (by decide +kernel)
  have b136 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 6143, 12241, 131071, 391711, 524287, 1048573, 6152191, 12050431]) := check empty (by decide +kernel)
  have b137 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 6143, 12241, 131071, 391711, 524287, 1048573, 6152191]) := check (add b136 empty) (by decide +kernel)
  have b133 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 6143, 12241, 131071, 391711, 524287, 1048573, 4194271, 33554167, 802224127]) := check empty (by decide +kernel)
  have b134 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 6143, 12241, 131071, 391711, 524287, 1048573, 4194271, 33554167, 738197503]) := check empty (by decide +kernel)
  have b135 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 6143, 12241, 131071, 391711, 524287, 1048573, 4194271, 33554167]) := check (add b133 (add b134 empty)) (by decide +kernel)
  exact check (add b138 (add b139 (add b137 (add b135 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b143 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 6143]) := by
  have b141 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 6143, 12241, 131071]) := check (add b140 empty) (by decide +kernel)
  have b142 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 6143, 12241, 149503]) := check empty (by decide +kernel)
  have b132 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 6143, 12241, 97927, 524287, 1048573]) := check empty (by decide +kernel)
  exact check (add b141 (add b142 (add b132 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b146 : Covers (walk [751, 991, 1471, 1531, 6007]) := by
  have b145 : Covers (walk [751, 991, 1471, 1531, 6007, 6143, 7927, 8191, 9343, 16381]) := check empty (by decide +kernel)
  have b144 : Covers (walk [751, 991, 1471, 1531, 6007, 6143, 7927, 8191, 9343, 24571, 131071]) := check empty (by decide +kernel)
  exact check (add b145 (add b144 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b147 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 9343]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b148 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 16381]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b149 : Covers (walk [751, 1523]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b150 : Covers (walk [751, 991, 2207]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b151 : Covers (walk [751, 1487]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b152 : Covers (walk [751, 2111]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b153 : Covers (walk [1103]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b154 : Covers (walk [1487]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b155 : Covers (walk [1523]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b156 (add b131 (add b143 (add b146 (add b147 (add b148 (add b149 (add b150 (add b151 (add b152 (add b153 (add b154 (add b155 empty)))))))))))))
  exact allRoots st member p hp high residue far T allowed balance inv

end Via383H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := Via383H2.solved
