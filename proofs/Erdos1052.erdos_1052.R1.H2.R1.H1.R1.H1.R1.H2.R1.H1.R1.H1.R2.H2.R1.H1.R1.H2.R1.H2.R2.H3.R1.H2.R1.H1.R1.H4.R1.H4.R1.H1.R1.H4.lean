import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! The thirteen targets of H4 under the exact prefix through 383.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No43Via4773383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1

namespace Via383H4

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
private theorem b10 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 23767, 131071]) := by
  have b3 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 23767, 131071, 149503, 524287, 1048447, 1048573, 4194271, 6152191, 33554167]) := check empty (by decide +kernel)
  have b4 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 23767, 131071, 149503, 524287, 1048447, 1048573]) := check (add b3 empty) (by decide +kernel)
  have b5 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 23767, 131071, 149503, 524287]) := check (add b4 empty) (by decide +kernel)
  have b9 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 23767, 131071, 149503]) := check (add b5 empty) (by decide +kernel)
  have b6 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 23767, 131071, 262111, 391711, 524287, 783421, 1048573, 4194271, 6152191]) := check empty (by decide +kernel)
  have b7 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 23767, 131071, 262111, 391711, 524287, 783421, 1048573, 4194271]) := check (add b6 empty) (by decide +kernel)
  have b8 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 23767, 131071, 262111, 391711]) := check (add b7 empty) (by decide +kernel)
  exact check (add b9 (add b8 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b12 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 24481, 94207, 131071]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 24481]) := by
  have b16 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 24481, 95071, 262111]) := check empty (by decide +kernel)
  have b13 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 24481, 95071, 131071, 1048447, 2096893, 6152191, 48676351]) := check empty (by decide +kernel)
  have b14 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 24481, 95071, 131071, 1048447, 2096893]) := check (add b13 empty) (by decide +kernel)
  have b15 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 24481, 95071, 131071, 1048447]) := check (add b14 empty) (by decide +kernel)
  have b19 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 24481, 95071]) := check (add b16 (add b15 empty)) (by decide +kernel)
  have b17 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 24481, 131071, 149503]) := check empty (by decide +kernel)
  have b18 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 24481, 131071, 262111]) := check empty (by decide +kernel)
  exact check (add b19 (add b17 (add b18 (add b12 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b1 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 9343, 94207]) := by
  have b0 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 9343, 94207, 95071, 131071, 524287, 760567, 783487]) := check empty (by decide +kernel)
  exact check (add b0 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b26 : Covers (walk [743, 751, 1531, 2971, 3061, 6121]) := by
  have b24 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 16381]) := check empty (by decide +kernel)
  have b11 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 23767, 94207]) := check empty (by decide +kernel)
  have b21 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 23767]) := check (add b10 (add b11 empty)) (by decide +kernel)
  have b2 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 18541, 262111]) := check empty (by decide +kernel)
  have b23 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 18541]) := check (add b2 empty) (by decide +kernel)
  have b20 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191, 12241, 26863, 95071]) := check empty (by decide +kernel)
  have b25 : Covers (walk [743, 751, 1531, 2971, 3061, 6121, 8191]) := check (add b24 (add b21 (add b22 (add b23 (add b20 (add b1 empty)))))) (by decide +kernel)
  exact check (add b25 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b34 : Covers (walk [743, 751, 1471]) := by
  have b31 : Covers (walk [743, 751, 1471, 1531, 6007, 8191, 11887, 48991, 131071, 262111]) := check empty (by decide +kernel)
  have b32 : Covers (walk [743, 751, 1471, 1531, 6007, 8191, 11887]) := check (add b31 empty) (by decide +kernel)
  have b28 : Covers (walk [743, 751, 1471, 1531, 6007, 8191, 9343, 131071, 190207, 524287, 1048573]) := check empty (by decide +kernel)
  have b29 : Covers (walk [743, 751, 1471, 1531, 6007, 8191, 9343, 131071, 190207]) := check (add b28 empty) (by decide +kernel)
  have b30 : Covers (walk [743, 751, 1471, 1531, 6007, 8191, 9343, 131071, 262111]) := check empty (by decide +kernel)
  have b33 : Covers (walk [743, 751, 1471, 1531, 6007]) := check (add b32 (add b29 (add b30 empty))) (by decide +kernel)
  have b27 : Covers (walk [743, 751, 1471, 1531, 2971, 18541, 95071, 131071, 524287]) := check empty (by decide +kernel)
  exact check (add b33 (add b27 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b42 : Covers (walk [743, 751, 1531, 3061]) := by
  have b41 : Covers (walk [743, 751, 1531, 3061, 6007, 6121, 8191, 11887, 12241, 18541]) := check empty (by decide +kernel)
  exact check (add b41 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b44 : Covers (walk [743, 1471]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b125 : Covers (walk [743]) := by
  have b36 : Covers (walk [743, 751, 1531, 2971, 3061, 6007, 8191, 9343]) := check empty (by decide +kernel)
  have b35 : Covers (walk [743, 751, 1531, 2971, 3061, 6007, 6121, 12241, 131071]) := check empty (by decide +kernel)
  have b37 : Covers (walk [743, 751, 1531, 2971, 3061, 6007]) := check (add b36 (add b35 empty)) (by decide +kernel)
  have b38 : Covers (walk [743, 1033, 1471, 1531, 3061, 6121, 8191]) := check empty (by decide +kernel)
  have b39 : Covers (walk [743, 1033, 1471, 1531, 3061]) := check (add b38 empty) (by decide +kernel)
  have b40 : Covers (walk [743, 1033]) := check (add b39 empty) (by decide +kernel)
  have b43 : Covers (walk [743, 751, 1531, 2971, 3061, 8191]) := check empty (by decide +kernel)
  exact check (add b26 (add b34 (add b37 (add b40 (add b42 (add b43 (add b44 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b59 : Covers (walk [751, 991, 1531, 2207, 3061, 6121, 7927, 8191, 12241, 16381, 24481]) := by
  have b56 : Covers (walk [751, 991, 1531, 2207, 3061, 6121, 7927, 8191, 12241, 16381, 24481, 35311, 70621, 131071, 524287, 2259871]) := check empty (by decide +kernel)
  have b52 : Covers (walk [751, 991, 1531, 2207, 3061, 6121, 7927, 8191, 12241, 16381, 24481, 35311, 70621, 131071, 524287, 4194271, 6152191, 16777183, 33554167]) := check empty (by decide +kernel)
  have b53 : Covers (walk [751, 991, 1531, 2207, 3061, 6121, 7927, 8191, 12241, 16381, 24481, 35311, 70621, 131071, 524287, 4194271, 6152191, 16777183]) := check (add b52 empty) (by decide +kernel)
  have b54 : Covers (walk [751, 991, 1531, 2207, 3061, 6121, 7927, 8191, 12241, 16381, 24481, 35311, 70621, 131071, 524287, 4194271, 6152191, 12534271]) := check empty (by decide +kernel)
  have b55 : Covers (walk [751, 991, 1531, 2207, 3061, 6121, 7927, 8191, 12241, 16381, 24481, 35311, 70621, 131071, 524287, 4194271, 6152191]) := check (add b53 (add b54 empty)) (by decide +kernel)
  have b57 : Covers (walk [751, 991, 1531, 2207, 3061, 6121, 7927, 8191, 12241, 16381, 24481, 35311, 70621, 131071, 524287, 4194271]) := check (add b55 empty) (by decide +kernel)
  have b58 : Covers (walk [751, 991, 1531, 2207, 3061, 6121, 7927, 8191, 12241, 16381, 24481, 35311, 70621, 131071]) := check (add b56 (add b57 empty)) (by decide +kernel)
  exact check (add b58 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b51 : Covers (walk [751, 991, 1531, 2207, 3061, 6121, 7927, 8191, 12241, 16381, 18541, 35311, 131071]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b61 : Covers (walk [751, 991, 1531, 2207, 3061, 6121]) := by
  have b49 : Covers (walk [751, 991, 1531, 2207, 3061, 6121, 7927, 8191, 9343, 12241, 35311, 70621]) := check empty (by decide +kernel)
  have b46 : Covers (walk [751, 991, 1531, 2207, 3061, 6121, 7927, 8191, 9343, 12241, 35311, 131071, 262111, 391711]) := check empty (by decide +kernel)
  have b45 : Covers (walk [751, 991, 1531, 2207, 3061, 6121, 7927, 8191, 9343, 12241, 35311, 131071, 262111, 282487, 524221]) := check empty (by decide +kernel)
  have b47 : Covers (walk [751, 991, 1531, 2207, 3061, 6121, 7927, 8191, 9343, 12241, 35311, 131071, 282487, 391711, 524287, 564973, 783421]) := check empty (by decide +kernel)
  have b48 : Covers (walk [751, 991, 1531, 2207, 3061, 6121, 7927, 8191, 9343, 12241, 35311, 131071, 282487, 391711, 524287]) := check (add b47 empty) (by decide +kernel)
  have b50 : Covers (walk [751, 991, 1531, 2207, 3061, 6121, 7927, 8191, 9343, 12241, 35311, 131071]) := check (add b46 (add b45 (add b48 empty))) (by decide +kernel)
  have b60 : Covers (walk [751, 991, 1531, 2207, 3061, 6121, 7927, 8191, 9343]) := check (add b49 (add b50 empty)) (by decide +kernel)
  exact check (add b60 (add b59 (add b51 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b75 : Covers (walk [751, 991, 1531, 2207, 3061, 6007, 6121, 8191, 12241, 18541]) := by
  have b73 : Covers (walk [751, 991, 1531, 2207, 3061, 6007, 6121, 8191, 12241, 18541, 35311, 70621, 131071, 262111]) := check empty (by decide +kernel)
  exact check (add b73 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b66 : Covers (walk [751, 991, 1531, 2207, 3061, 6007, 6121, 7927, 8191]) := by
  have b65 : Covers (walk [751, 991, 1531, 2207, 3061, 6007, 6121, 7927, 8191, 35311, 70621, 131071, 141241, 262111]) := check empty (by decide +kernel)
  have b64 : Covers (walk [751, 991, 1531, 2207, 3061, 6007, 6121, 7927, 8191, 35311, 70621, 131071, 141241, 149503, 282481]) := check empty (by decide +kernel)
  exact check (add b65 (add b64 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b76 : Covers (walk [751, 991, 1531, 2207, 3061, 6007, 6121]) := by
  have b68 : Covers (walk [751, 991, 1531, 2207, 3061, 6007, 6121, 8191, 12241, 16381, 35311, 70621, 131071, 524287, 2029567]) := check empty (by decide +kernel)
  have b67 : Covers (walk [751, 991, 1531, 2207, 3061, 6007, 6121, 8191, 12241, 16381, 35311, 70621, 131071, 524287, 1048573, 33548287]) := check empty (by decide +kernel)
  have b69 : Covers (walk [751, 991, 1531, 2207, 3061, 6007, 6121, 8191, 12241, 16381, 35311, 70621, 131071, 524287, 1048573]) := check (add b67 empty) (by decide +kernel)
  have b70 : Covers (walk [751, 991, 1531, 2207, 3061, 6007, 6121, 8191, 12241, 16381, 35311, 70621, 131071, 524287]) := check (add b68 (add b69 empty)) (by decide +kernel)
  have b71 : Covers (walk [751, 991, 1531, 2207, 3061, 6007, 6121, 8191, 12241, 16381, 35311, 70621]) := check (add b70 empty) (by decide +kernel)
  have b72 : Covers (walk [751, 991, 1531, 2207, 3061, 6007, 6121, 8191, 12241, 16381, 35311, 97927]) := check empty (by decide +kernel)
  have b74 : Covers (walk [751, 991, 1531, 2207, 3061, 6007, 6121, 8191, 12241, 16381]) := check (add b71 (add b72 empty)) (by decide +kernel)
  exact check (add b74 (add b75 (add b66 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b82 : Covers (walk [751, 991, 1531, 2111]) := by
  have b78 : Covers (walk [751, 991, 1531, 2111, 3061, 6121, 7927, 8191, 8443, 12241, 131071, 391711, 524287, 783421]) := check empty (by decide +kernel)
  have b80 : Covers (walk [751, 991, 1531, 2111, 3061, 6121, 7927, 8191, 8443]) := check (add b78 empty) (by decide +kernel)
  have b79 : Covers (walk [751, 991, 1531, 2111, 3061, 6121, 7927, 8191, 9343, 12241, 94207]) := check empty (by decide +kernel)
  have b81 : Covers (walk [751, 991, 1531, 2111, 3061, 6121]) := check (add b80 (add b79 empty)) (by decide +kernel)
  exact check (add b81 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b126 : Covers (walk [751, 991, 1531]) := by
  have b62 : Covers (walk [751, 991, 1531, 3061]) := check empty (by decide +kernel)
  have b63 : Covers (walk [751, 991, 1531, 4817]) := check empty (by decide +kernel)
  have b77 : Covers (walk [751, 991, 1531, 2207, 3061, 6007]) := check (add b76 empty) (by decide +kernel)
  exact check (add b61 (add b62 (add b63 (add b77 (add b82 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b92 : Covers (walk [751, 991, 1471, 1531, 3061, 6143, 7927, 8191, 131071, 524287, 4194271, 5766463]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b93 : Covers (walk [751, 991, 1471, 1531, 3061, 6143, 7927, 8191, 131071, 524287, 4194271, 5722111]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b84 : Covers (walk [751, 991, 1471, 1531, 3061, 6143, 7927, 8191, 131071, 524287, 4194271, 5978143, 6152191]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b94 : Covers (walk [751, 991, 1471, 1531, 3061, 6143, 7927, 8191, 131071, 524287, 4194271]) := by
  have b85 : Covers (walk [751, 991, 1471, 1531, 3061, 6143, 7927, 8191, 131071, 524287, 4194271, 6152191, 12050431, 16777183, 33554167, 49217527]) := check empty (by decide +kernel)
  have b86 : Covers (walk [751, 991, 1471, 1531, 3061, 6143, 7927, 8191, 131071, 524287, 4194271, 6152191, 12050431, 16777183, 33554167]) := check (add b85 empty) (by decide +kernel)
  have b88 : Covers (walk [751, 991, 1471, 1531, 3061, 6143, 7927, 8191, 131071, 524287, 4194271, 6152191, 12050431, 16777183]) := check (add b86 empty) (by decide +kernel)
  have b87 : Covers (walk [751, 991, 1471, 1531, 3061, 6143, 7927, 8191, 131071, 524287, 4194271, 6152191, 12050431, 24100861, 33554167]) := check empty (by decide +kernel)
  have b89 : Covers (walk [751, 991, 1471, 1531, 3061, 6143, 7927, 8191, 131071, 524287, 4194271, 6152191, 12050431, 24100861]) := check (add b87 empty) (by decide +kernel)
  have b90 : Covers (walk [751, 991, 1471, 1531, 3061, 6143, 7927, 8191, 131071, 524287, 4194271, 6152191, 12050431]) := check (add b88 (add b89 empty)) (by decide +kernel)
  have b91 : Covers (walk [751, 991, 1471, 1531, 3061, 6143, 7927, 8191, 131071, 524287, 4194271, 6152191]) := check (add b90 empty) (by decide +kernel)
  exact check (add b91 (add b92 (add b93 (add b84 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b101 : Covers (walk [751, 991, 1471, 1531, 3061, 6143, 7927]) := by
  have b98 : Covers (walk [751, 991, 1471, 1531, 3061, 6143, 7927, 8191, 131071, 1048447, 1572607, 2096893]) := check empty (by decide +kernel)
  have b99 : Covers (walk [751, 991, 1471, 1531, 3061, 6143, 7927, 8191, 131071, 1048447]) := check (add b98 empty) (by decide +kernel)
  have b95 : Covers (walk [751, 991, 1471, 1531, 3061, 6143, 7927, 8191, 131071, 524287, 3120643]) := check empty (by decide +kernel)
  have b96 : Covers (walk [751, 991, 1471, 1531, 3061, 6143, 7927, 8191, 131071, 524287, 3289087]) := check empty (by decide +kernel)
  have b83 : Covers (walk [751, 991, 1471, 1531, 3061, 6143, 7927, 8191, 131071, 524287, 2013457, 16777183]) := check empty (by decide +kernel)
  have b97 : Covers (walk [751, 991, 1471, 1531, 3061, 6143, 7927, 8191, 131071, 524287, 2013457]) := check (add b83 empty) (by decide +kernel)
  have b100 : Covers (walk [751, 991, 1471, 1531, 3061, 6143, 7927, 8191, 131071]) := check (add b99 (add b94 (add b95 (add b96 (add b97 empty))))) (by decide +kernel)
  exact check (add b100 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b102 : Covers (walk [751, 991, 1471, 1531, 3061, 6143]) := by
  exact check (add b101 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b110 : Covers (walk [761]) := by
  have b107 : Covers (walk [761, 991, 1471, 1531, 3061, 6121, 8191, 12241, 16741, 131071, 524287]) := check empty (by decide +kernel)
  have b108 : Covers (walk [761, 991, 1471, 1531, 3061, 6121, 8191, 12241, 16741]) := check (add b107 empty) (by decide +kernel)
  have b104 : Covers (walk [761, 991, 1471, 1531, 3061, 6121, 8191, 12241, 16381, 131071, 524287, 1566847]) := check empty (by decide +kernel)
  have b103 : Covers (walk [761, 991, 1471, 1531, 3061, 6121, 8191, 12241, 16381, 131071, 524287, 2029567, 4194271]) := check empty (by decide +kernel)
  have b105 : Covers (walk [761, 991, 1471, 1531, 3061, 6121, 8191, 12241, 16381, 131071, 524287]) := check (add b104 (add b103 empty)) (by decide +kernel)
  have b106 : Covers (walk [761, 991, 1471, 1531, 3061, 6121, 8191, 12241, 16381, 131071]) := check (add b105 empty) (by decide +kernel)
  have b109 : Covers (walk [761, 1033, 1471]) := check empty (by decide +kernel)
  exact check (add b108 (add b106 (add b109 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b115 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 9343]) := by
  have b114 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 9343, 48767]) := check empty (by decide +kernel)
  have b112 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 9343, 70607, 131071, 262111]) := check empty (by decide +kernel)
  have b111 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 9343, 70607, 131071, 282427, 524287, 1048447]) := check empty (by decide +kernel)
  have b113 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 9343, 70607, 131071]) := check (add b112 (add b111 empty)) (by decide +kernel)
  exact check (add b114 (add b113 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b117 : Covers (walk [751, 991, 1471, 1531, 3061, 7927]) := by
  have b116 : Covers (walk [751, 991, 1471, 1531, 3061, 7927, 8191, 9343]) := check empty (by decide +kernel)
  exact check (add b116 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b118 : Covers (walk [751, 991, 1471, 1531, 2111]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b119 : Covers (walk [751, 991, 1471, 1523]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b120 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 12241]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b121 : Covers (walk [751, 991, 1471, 1531, 4817]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b122 : Covers (walk [751, 991, 1471, 1531, 7927]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b123 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 18541]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b124 : Covers (walk [1531]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b125 (add b126 (add b102 (add b110 (add b115 (add b117 (add b118 (add b119 (add b120 (add b121 (add b122 (add b123 (add b124 empty)))))))))))))
  exact allRoots st member p hp high residue far T allowed balance inv

end Via383H4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H4 := Via383H4.solved
