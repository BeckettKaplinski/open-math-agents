import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! The thirteen targets of H3 under the exact prefix through 383.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No43Via4773383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1

namespace Via383H3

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
private theorem b21 : Covers (walk [563, 1471, 1531, 3061, 3967, 6121, 7933, 8191, 9007, 12241, 18013, 24481]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b20 : Covers (walk [563, 1471, 1531, 3061, 3967, 6121, 7933, 8191, 9007, 12241, 18013, 18541, 97927]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : Covers (walk [563, 1471, 1531, 3061, 3967, 6121, 7933, 8191, 9007, 12241, 18013, 18541, 131071, 262111]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b17 : Covers (walk [563, 1471, 1531, 3061, 3967, 6121, 7933, 8191, 9007, 12241, 18013, 18541, 131071, 144103, 391711]) := by
  have b15 : Covers (walk [563, 1471, 1531, 3061, 3967, 6121, 7933, 8191, 9007, 12241, 18013, 18541, 131071, 144103, 391711, 524287]) := check empty (by decide +kernel)
  exact check (add b15 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b18 : Covers (walk [563, 1471, 1531, 3061, 3967, 6121, 7933, 8191, 9007, 12241, 18013, 18541, 131071, 144103, 524287]) := by
  have b16 : Covers (walk [563, 1471, 1531, 3061, 3967, 6121, 7933, 8191, 9007, 12241, 18013, 18541, 131071, 144103, 524287, 1015423, 1048447, 1048573]) := check empty (by decide +kernel)
  exact check (add b16 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b23 : Covers (walk [563, 1471, 1531, 3061, 3967, 6121, 7933, 8191, 9007, 12241]) := by
  have b11 : Covers (walk [563, 1471, 1531, 3061, 3967, 6121, 7933, 8191, 9007, 12241, 16381, 18013, 144103]) := check empty (by decide +kernel)
  have b9 : Covers (walk [563, 1471, 1531, 3061, 3967, 6121, 7933, 8191, 9007, 12241, 16381, 18013, 131071, 391711, 783421, 1015423, 4194271]) := check empty (by decide +kernel)
  have b10 : Covers (walk [563, 1471, 1531, 3061, 3967, 6121, 7933, 8191, 9007, 12241, 16381, 18013, 131071, 391711]) := check (add b9 empty) (by decide +kernel)
  have b14 : Covers (walk [563, 1471, 1531, 3061, 3967, 6121, 7933, 8191, 9007, 12241, 16381, 18013]) := check (add b11 (add b10 empty)) (by decide +kernel)
  have b12 : Covers (walk [563, 1471, 1531, 3061, 3967, 6121, 7933, 8191, 9007, 12241, 16381, 18541, 131071, 391711, 524287, 783421, 1048573]) := check empty (by decide +kernel)
  have b13 : Covers (walk [563, 1471, 1531, 3061, 3967, 6121, 7933, 8191, 9007, 12241, 16381, 18541, 131071, 391711, 524287, 783421]) := check (add b12 empty) (by decide +kernel)
  have b22 : Covers (walk [563, 1471, 1531, 3061, 3967, 6121, 7933, 8191, 9007, 12241, 16381]) := check (add b14 (add b13 empty)) (by decide +kernel)
  exact check (add b22 (add b21 (add b20 (add b19 (add b17 (add b18 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b5 : Covers (walk [563, 1471, 1531, 2251, 3061, 6121, 8191, 9343]) := by
  have b4 : Covers (walk [563, 1471, 1531, 2251, 3061, 6121, 8191, 9343, 12241, 24481, 63487]) := check empty (by decide +kernel)
  have b3 : Covers (walk [563, 1471, 1531, 2251, 3061, 6121, 8191, 9343, 12241, 24481, 72031, 131071]) := check empty (by decide +kernel)
  exact check (add b4 (add b3 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b41 : Covers (walk [563, 991, 1531, 3061, 6121, 8191, 9007, 9343, 12241, 16381, 131071]) := by
  have b38 : Covers (walk [563, 991, 1531, 3061, 6121, 8191, 9007, 9343, 12241, 16381, 131071, 524287, 1048573, 33548287]) := check empty (by decide +kernel)
  have b39 : Covers (walk [563, 991, 1531, 3061, 6121, 8191, 9007, 9343, 12241, 16381, 131071, 524287, 1048573]) := check (add b38 empty) (by decide +kernel)
  have b40 : Covers (walk [563, 991, 1531, 3061, 6121, 8191, 9007, 9343, 12241, 16381, 131071, 524287, 1566847]) := check empty (by decide +kernel)
  exact check (add b39 (add b40 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b32 : Covers (walk [563, 991, 1531, 3061, 6121, 7927, 8191, 9007, 16381]) := by
  have b30 : Covers (walk [563, 991, 1531, 3061, 6121, 7927, 8191, 9007, 16381, 18013, 131071, 149503]) := check empty (by decide +kernel)
  have b29 : Covers (walk [563, 991, 1531, 3061, 6121, 7927, 8191, 9007, 16381, 18013, 131071, 144103, 524287, 1048573]) := check empty (by decide +kernel)
  exact check (add b30 (add b29 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b33 : Covers (walk [563, 991, 1531, 3061, 6121, 7927, 8191, 9007, 18013]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b37 : Covers (walk [563, 991, 1531, 3061, 6121, 7927, 8191]) := by
  have b34 : Covers (walk [563, 991, 1531, 3061, 6121, 7927, 8191, 9343, 12241, 24481, 131071, 262111, 524221, 524287, 4194271, 12534271]) := check empty (by decide +kernel)
  have b35 : Covers (walk [563, 991, 1531, 3061, 6121, 7927, 8191, 9343, 12241, 24481, 131071, 262111, 524221, 524287, 4194271]) := check (add b34 empty) (by decide +kernel)
  have b36 : Covers (walk [563, 991, 1531, 3061, 6121, 7927, 8191, 9343]) := check (add b35 empty) (by decide +kernel)
  have b26 : Covers (walk [563, 991, 1531, 3061, 6121, 7927, 8191, 9007, 12241, 24481, 131071, 524287, 1048447, 2096893]) := check empty (by decide +kernel)
  have b27 : Covers (walk [563, 991, 1531, 3061, 6121, 7927, 8191, 9007, 12241, 24481, 131071, 524287, 1048447]) := check (add b26 empty) (by decide +kernel)
  have b28 : Covers (walk [563, 991, 1531, 3061, 6121, 7927, 8191, 9007, 12241, 24481, 131071]) := check (add b27 empty) (by decide +kernel)
  have b31 : Covers (walk [563, 991, 1531, 3061, 6121, 7927, 8191, 9007, 12241]) := check (add b28 empty) (by decide +kernel)
  exact check (add b36 (add b31 (add b32 (add b33 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b49 : Covers (walk [563, 991, 1531, 3061]) := by
  have b48 : Covers (walk [563, 991, 1531, 3061, 6121, 8191, 9007, 12241, 18013]) := check empty (by decide +kernel)
  have b46 : Covers (walk [563, 991, 1531, 3061, 6121, 8191, 9007, 12241, 16381, 18013, 24481, 94207, 131071, 524287, 1048573]) := check empty (by decide +kernel)
  have b47 : Covers (walk [563, 991, 1531, 3061, 6121, 8191, 9007, 12241, 16381, 18013, 24481]) := check (add b46 empty) (by decide +kernel)
  have b42 : Covers (walk [563, 991, 1531, 3061, 6121, 8191, 9007, 9343, 12241, 18013, 131071, 391711]) := check empty (by decide +kernel)
  have b43 : Covers (walk [563, 991, 1531, 3061, 6121, 8191, 9007, 9343, 12241, 18013, 131071, 262111]) := check empty (by decide +kernel)
  have b44 : Covers (walk [563, 991, 1531, 3061, 6121, 8191, 9007, 9343, 12241, 18013, 131071]) := check (add b42 (add b43 empty)) (by decide +kernel)
  have b45 : Covers (walk [563, 991, 1531, 3061, 6121, 8191, 9007, 9343, 12241, 18013]) := check (add b44 empty) (by decide +kernel)
  exact check (add b48 (add b47 (add b45 (add b41 (add b37 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b50 : Covers (walk [563, 991, 1531]) := by
  have b25 : Covers (walk [563, 991, 1531, 2251, 3061, 8191, 16381]) := check empty (by decide +kernel)
  exact check (add b49 (add b25 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b53 : Covers (walk [563, 991, 1471, 1531, 8191, 9007, 16381, 131071]) := by
  have b51 : Covers (walk [563, 991, 1471, 1531, 8191, 9007, 16381, 131071, 524287, 12050431, 24100861]) := check empty (by decide +kernel)
  have b52 : Covers (walk [563, 991, 1471, 1531, 8191, 9007, 16381, 131071, 524287, 12050431]) := check (add b51 empty) (by decide +kernel)
  exact check (add b52 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b61 : Covers (walk [563, 991, 1471, 1531, 8191, 9007]) := by
  have b56 : Covers (walk [563, 991, 1471, 1531, 8191, 9007, 18013, 131071, 195967]) := check empty (by decide +kernel)
  have b55 : Covers (walk [563, 991, 1471, 1531, 8191, 9007, 18013, 131071, 262111, 524287, 1048573, 2029567]) := check empty (by decide +kernel)
  have b57 : Covers (walk [563, 991, 1471, 1531, 8191, 9007, 18013, 131071, 262111]) := check (add b55 empty) (by decide +kernel)
  have b54 : Covers (walk [563, 991, 1471, 1531, 8191, 9007, 18013, 131071, 144103, 3135487]) := check empty (by decide +kernel)
  have b58 : Covers (walk [563, 991, 1471, 1531, 8191, 9007, 18013, 131071]) := check (add b56 (add b57 (add b54 empty))) (by decide +kernel)
  have b60 : Covers (walk [563, 991, 1471, 1531, 8191, 9007, 18013]) := check (add b58 empty) (by decide +kernel)
  have b59 : Covers (walk [563, 991, 1471, 1531, 8191, 9007, 18541, 131071, 262111]) := check empty (by decide +kernel)
  exact check (add b60 (add b59 (add b53 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b63 : Covers (walk [563, 991, 1471]) := by
  have b62 : Covers (walk [563, 991, 1471, 1531, 7927]) := check empty (by decide +kernel)
  exact check (add b62 (add b61 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b64 : Covers (walk [563, 1531]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b123 : Covers (walk [563]) := by
  have b7 : Covers (walk [563, 1471, 1531, 3061, 3967, 6121, 7933, 8191, 9007, 9343, 12241, 97927, 131071, 524287, 1015423, 1048447]) := check empty (by decide +kernel)
  have b8 : Covers (walk [563, 1471, 1531, 3061, 3967, 6121, 7933, 8191, 9007, 9343, 12241, 97927]) := check (add b7 empty) (by decide +kernel)
  have b1 : Covers (walk [563, 1471, 1531, 2251, 3061, 3967, 7933]) := check empty (by decide +kernel)
  have b0 : Covers (walk [563, 1471, 1531, 2251, 3061, 3967, 6121, 8191]) := check empty (by decide +kernel)
  have b6 : Covers (walk [563, 1471, 1531, 2251, 3061, 3967]) := check (add b1 (add b0 empty)) (by decide +kernel)
  have b2 : Covers (walk [563, 1471, 1531, 2251, 3061, 6121, 7873, 8191, 12241]) := check empty (by decide +kernel)
  have b24 : Covers (walk [563, 1471]) := check (add b23 (add b8 (add b6 (add b5 (add b2 empty))))) (by decide +kernel)
  exact check (add b24 (add b50 (add b63 (add b64 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b67 : Covers (walk [751, 1471, 1523, 1531, 3061, 3967, 6091, 6121, 8191, 16381, 131071, 524287, 1048573, 12050431]) := by
  have b66 : Covers (walk [751, 1471, 1523, 1531, 3061, 3967, 6091, 6121, 8191, 16381, 131071, 524287, 1048573, 12050431, 24100861, 67108351]) := check empty (by decide +kernel)
  exact check (add b66 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b75 : Covers (walk [751, 1471, 1523, 1531, 3061, 3967, 6091, 6121, 8191, 16381, 131071]) := by
  have b70 : Covers (walk [751, 1471, 1523, 1531, 3061, 3967, 6091, 6121, 8191, 16381, 131071, 524287, 2031103, 4194271, 6152191, 12474367]) := check empty (by decide +kernel)
  have b71 : Covers (walk [751, 1471, 1523, 1531, 3061, 3967, 6091, 6121, 8191, 16381, 131071, 524287, 2031103, 4194271, 6152191, 12535807]) := check empty (by decide +kernel)
  have b69 : Covers (walk [751, 1471, 1523, 1531, 3061, 3967, 6091, 6121, 8191, 16381, 131071, 524287, 2031103, 4194271, 6152191, 12050431, 16777183]) := check empty (by decide +kernel)
  have b72 : Covers (walk [751, 1471, 1523, 1531, 3061, 3967, 6091, 6121, 8191, 16381, 131071, 524287, 2031103, 4194271, 6152191, 12050431]) := check (add b69 empty) (by decide +kernel)
  have b73 : Covers (walk [751, 1471, 1523, 1531, 3061, 3967, 6091, 6121, 8191, 16381, 131071, 524287, 2031103, 4194271, 6152191]) := check (add b70 (add b71 (add b72 empty))) (by decide +kernel)
  have b74 : Covers (walk [751, 1471, 1523, 1531, 3061, 3967, 6091, 6121, 8191, 16381, 131071, 524287, 2031103]) := check (add b73 empty) (by decide +kernel)
  have b68 : Covers (walk [751, 1471, 1523, 1531, 3061, 3967, 6091, 6121, 8191, 16381, 131071, 524287, 1048573, 12474367]) := check empty (by decide +kernel)
  exact check (add b74 (add b67 (add b68 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b82 : Covers (walk [751, 1471, 1523, 1531, 3061, 3967]) := by
  have b79 : Covers (walk [751, 1471, 1523, 1531, 3061, 3967, 6121, 7933, 8191, 12241, 131071]) := check empty (by decide +kernel)
  have b78 : Covers (walk [751, 1471, 1523, 1531, 3061, 3967, 6121, 7933, 8191, 12241, 97927, 131071, 149503]) := check empty (by decide +kernel)
  have b76 : Covers (walk [751, 1471, 1523, 1531, 3061, 3967, 6121, 7933, 8191, 12241, 63463, 131071, 524287]) := check empty (by decide +kernel)
  have b77 : Covers (walk [751, 1471, 1523, 1531, 3061, 3967, 6121, 7933, 8191, 12241, 63463, 131071]) := check (add b76 empty) (by decide +kernel)
  have b80 : Covers (walk [751, 1471, 1523, 1531, 3061, 3967, 6121, 7933, 8191, 12241]) := check (add b79 (add b78 (add b77 empty))) (by decide +kernel)
  have b81 : Covers (walk [751, 1471, 1523, 1531, 3061, 3967, 6121]) := check (add b80 empty) (by decide +kernel)
  have b65 : Covers (walk [751, 1471, 1523, 1531, 3061, 3967, 6007, 6121]) := check empty (by decide +kernel)
  exact check (add b81 (add b75 (add b65 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b89 : Covers (walk [751, 1471, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 16381, 131071]) := by
  have b87 : Covers (walk [751, 1471, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 16381, 131071, 391711, 524287, 783421, 1048573, 6267367]) := check empty (by decide +kernel)
  have b88 : Covers (walk [751, 1471, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 16381, 131071, 391711]) := check (add b87 empty) (by decide +kernel)
  have b84 : Covers (walk [751, 1471, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 16381, 131071, 253951, 524287, 1048573]) := check empty (by decide +kernel)
  have b83 : Covers (walk [751, 1471, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 16381, 131071, 253951, 524287, 1566847, 4194271, 8126431]) := check empty (by decide +kernel)
  have b85 : Covers (walk [751, 1471, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 16381, 131071, 253951, 524287]) := check (add b84 (add b83 empty)) (by decide +kernel)
  have b86 : Covers (walk [751, 1471, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 16381, 131071, 253951, 391711]) := check empty (by decide +kernel)
  exact check (add b88 (add b85 (add b86 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b97 : Covers (walk [751, 1471, 1531]) := by
  have b93 : Covers (walk [751, 1471, 1531, 2111, 3061, 3967, 6007, 6121, 7933, 8191, 8443]) := check empty (by decide +kernel)
  have b96 : Covers (walk [751, 1471, 1531, 2111, 3061, 3967, 6007, 6121, 7933]) := check (add b93 empty) (by decide +kernel)
  have b94 : Covers (walk [751, 1471, 1531, 2111, 3061, 3967, 6007, 6121, 8191, 8443, 12241, 24481, 131071, 524287, 1048447]) := check empty (by decide +kernel)
  have b95 : Covers (walk [751, 1471, 1531, 2111, 3061, 3967, 6007, 6121, 8191, 8443]) := check (add b94 empty) (by decide +kernel)
  exact check (add b96 (add b95 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b124 : Covers (walk [751, 1471]) := by
  have b91 : Covers (walk [751, 1471, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 24481]) := check empty (by decide +kernel)
  have b90 : Covers (walk [751, 1471, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 16381, 149503]) := check empty (by decide +kernel)
  have b92 : Covers (walk [751, 1471, 1523, 1531, 3061, 6007]) := check (add b91 (add b89 (add b90 empty))) (by decide +kernel)
  have b98 : Covers (walk [751, 1471, 1523, 1531, 3061, 6091]) := check empty (by decide +kernel)
  have b99 : Covers (walk [751, 1471, 1487]) := check empty (by decide +kernel)
  have b100 : Covers (walk [751, 1471, 1523, 1531, 3967]) := check empty (by decide +kernel)
  have b101 : Covers (walk [751, 1471, 2111]) := check empty (by decide +kernel)
  exact check (add b82 (add b92 (add b97 (add b98 (add b99 (add b100 (add b101 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b108 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 8447]) := by
  have b105 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 8447, 131071, 262111]) := check empty (by decide +kernel)
  have b104 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 8447, 131071, 149503, 524287, 2029567]) := check empty (by decide +kernel)
  have b106 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 8447, 131071, 149503]) := check (add b104 empty) (by decide +kernel)
  have b102 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 8447, 131071, 135151, 524287, 6152191]) := check empty (by decide +kernel)
  have b103 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 8447, 131071, 135151, 524287]) := check (add b102 empty) (by decide +kernel)
  have b107 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 8447, 131071]) := check (add b105 (add b106 (add b103 empty))) (by decide +kernel)
  exact check (add b107 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b120 : Covers (walk [751, 991, 1523]) := by
  have b116 : Covers (walk [751, 991, 1523, 1531, 3061, 6091, 6121, 9343, 131071, 524287]) := check empty (by decide +kernel)
  have b117 : Covers (walk [751, 991, 1523, 1531, 3061, 6091, 6121]) := check (add b116 empty) (by decide +kernel)
  have b119 : Covers (walk [751, 991, 1523, 1531, 3061, 6091]) := check (add b117 empty) (by decide +kernel)
  have b118 : Covers (walk [751, 991, 1523, 1531, 3061, 6121, 8191, 12241, 16381, 131071]) := check empty (by decide +kernel)
  exact check (add b119 (add b118 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b121 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 9011]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b122 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8447]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b109 : Covers (walk [751, 1103]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b110 : Covers (walk [751, 991, 1471, 1531, 3061, 4817]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b111 : Covers (walk [751, 991, 1471, 1531, 6143]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b112 : Covers (walk [1471]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b113 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 28031]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b114 : Covers (walk [751, 991, 1471, 1531, 3061, 8447]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b115 : Covers (walk [751, 991, 1471, 2297]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b123 (add b124 (add b108 (add b120 (add b121 (add b122 (add b109 (add b110 (add b111 (add b112 (add b113 (add b114 (add b115 empty)))))))))))))
  exact allRoots st member p hp high residue far T allowed balance inv

end Via383H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := Via383H3.solved
