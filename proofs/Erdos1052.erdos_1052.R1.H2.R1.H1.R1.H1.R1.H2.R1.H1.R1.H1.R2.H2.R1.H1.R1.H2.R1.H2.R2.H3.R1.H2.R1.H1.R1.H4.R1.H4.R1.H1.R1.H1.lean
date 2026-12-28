import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! The thirteen targets of H1 under the exact prefix through 383.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No43Via4773383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1

namespace Via383H1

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
private theorem b17 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 536866807]) := by
  have b8 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 536866807, 738197503, 1574961151]) := check empty (by decide +kernel)
  have b9 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 536866807, 738197503]) := check (add b8 empty) (by decide +kernel)
  have b10 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 536866807, 590610431]) := check empty (by decide +kernel)
  have b11 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 536866807, 578350127]) := check empty (by decide +kernel)
  have b12 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 536866807, 732340927]) := check empty (by decide +kernel)
  have b13 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 536866807, 799014911]) := check empty (by decide +kernel)
  exact check (add b9 (add b10 (add b11 (add b12 (add b13 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b20 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 373139743]) := by
  have b4 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 373139743, 536866807]) := check empty (by decide +kernel)
  have b5 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 373139743, 738197503]) := check empty (by decide +kernel)
  exact check (add b4 (add b5 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b21 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 401096887]) := by
  have b6 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 401096887, 536866807, 1574961151]) := check empty (by decide +kernel)
  have b7 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 401096887, 536866807]) := check (add b6 empty) (by decide +kernel)
  exact check (add b7 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b24 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 526076671]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b25 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 424212863]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b26 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 738197503]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b27 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351]) := by
  have b14 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 303792127]) := check empty (by decide +kernel)
  have b15 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 398011903]) := check empty (by decide +kernel)
  have b16 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 288127711]) := check empty (by decide +kernel)
  have b18 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 515445247]) := check empty (by decide +kernel)
  have b19 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 366215167]) := check empty (by decide +kernel)
  have b22 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 420951871]) := check empty (by decide +kernel)
  have b23 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 67108351, 222800671]) := check empty (by decide +kernel)
  exact check (add b14 (add b15 (add b16 (add b17 (add b18 (add b19 (add b20 (add b21 (add b22 (add b23 (add b24 (add b25 (add b26 empty))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b31 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 78642607]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b32 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 53026607]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b33 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 49938431]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b34 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287]) := by
  have b28 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 74069887]) := check empty (by decide +kernel)
  have b0 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 52625407, 1574961151]) := check empty (by decide +kernel)
  have b1 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 52625407, 2147205121]) := check empty (by decide +kernel)
  have b2 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 52625407, 2147483647]) := check empty (by decide +kernel)
  have b3 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 52625407, 1263009767]) := check empty (by decide +kernel)
  have b29 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 52625407]) := check (add b0 (add b1 (add b2 (add b3 empty)))) (by decide +kernel)
  have b30 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 524287, 49211527]) := check empty (by decide +kernel)
  exact check (add b27 (add b28 (add b29 (add b30 (add b31 (add b32 (add b33 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b47 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 2096893, 4194271]) := by
  have b40 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 2096893, 4194271, 6152191, 33554167]) := check empty (by decide +kernel)
  have b41 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 2096893, 4194271, 6152191, 12050431]) := check empty (by decide +kernel)
  have b42 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 2096893, 4194271, 6152191]) := check (add b40 (add b41 empty)) (by decide +kernel)
  have b43 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 2096893, 4194271, 5722111]) := check empty (by decide +kernel)
  have b44 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 2096893, 4194271, 12050431]) := check empty (by decide +kernel)
  have b45 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 2096893, 4194271, 8459263]) := check empty (by decide +kernel)
  have b46 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 2096893, 4194271, 11906353]) := check empty (by decide +kernel)
  exact check (add b42 (add b43 (add b44 (add b45 (add b46 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b54 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 1554733]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b55 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 2013457]) := by
  have b39 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 2013457, 4194271]) := check empty (by decide +kernel)
  exact check (add b39 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b56 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 1157341]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b57 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 2350463]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b58 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447]) := by
  have b48 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 2096893, 3289087]) := check empty (by decide +kernel)
  have b49 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 2096893, 6152191]) := check empty (by decide +kernel)
  have b50 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 2096893, 5722111]) := check empty (by decide +kernel)
  have b51 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 2096893, 5978143]) := check empty (by decide +kernel)
  have b52 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 2096893]) := check (add b47 (add b48 (add b49 (add b50 (add b51 empty))))) (by decide +kernel)
  have b38 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 1521983, 6152191]) := check empty (by decide +kernel)
  have b53 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1048447, 1521983]) := check (add b38 empty) (by decide +kernel)
  exact check (add b52 (add b53 (add b54 (add b55 (add b56 (add b57 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b63 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1586111]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b64 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 2350463]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b65 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 3106751]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b71 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 783487]) := by
  have b66 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 783487, 4194271, 6152191]) := check empty (by decide +kernel)
  have b67 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 783487, 4194271, 5978143]) := check empty (by decide +kernel)
  have b68 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 783487, 4194271, 5766463]) := check empty (by decide +kernel)
  have b69 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 783487, 4194271]) := check (add b66 (add b67 (add b68 empty))) (by decide +kernel)
  have b70 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 783487, 2013457]) := check empty (by decide +kernel)
  exact check (add b69 (add b70 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b74 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 786431]) := by
  have b72 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 786431, 4194271, 6152191]) := check empty (by decide +kernel)
  have b73 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 786431, 4194271]) := check (add b72 empty) (by decide +kernel)
  exact check (add b73 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b75 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 780287]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b76 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 616703]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b77 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1157341]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b78 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1521983]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b79 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 644297]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b80 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 536447]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b172 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071]) := by
  have b35 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 3289087]) := check empty (by decide +kernel)
  have b36 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 3587657]) := check empty (by decide +kernel)
  have b37 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 3618317]) := check empty (by decide +kernel)
  have b59 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1120901]) := check empty (by decide +kernel)
  have b60 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1144523]) := check empty (by decide +kernel)
  have b61 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 1554733]) := check empty (by decide +kernel)
  have b62 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 131071, 2013457]) := check empty (by decide +kernel)
  exact check (add b34 (add b35 (add b36 (add b37 (add b58 (add b59 (add b60 (add b61 (add b62 (add b63 (add b64 (add b65 (add b71 (add b74 (add b75 (add b76 (add b77 (add b78 (add b79 (add b80 empty)))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b93 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 149503, 524287, 1048573]) := by
  have b87 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 149503, 524287, 1048573, 229636607]) := check empty (by decide +kernel)
  have b88 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 149503, 524287, 1048573, 147099871]) := check empty (by decide +kernel)
  have b89 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 149503, 524287, 1048573, 151895047]) := check empty (by decide +kernel)
  have b90 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 149503, 524287, 1048573, 288127711]) := check empty (by decide +kernel)
  have b91 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 149503, 524287, 1048573, 373139743]) := check empty (by decide +kernel)
  exact check (add b87 (add b88 (add b89 (add b90 (add b91 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b95 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 149503]) := by
  have b84 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 149503, 524287, 1048447, 151895047]) := check empty (by decide +kernel)
  have b85 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 149503, 524287, 1048447, 288127711]) := check empty (by decide +kernel)
  have b86 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 149503, 524287, 1048447, 229636607]) := check empty (by decide +kernel)
  have b92 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 149503, 524287, 1048447]) := check (add b84 (add b85 (add b86 empty))) (by decide +kernel)
  have b94 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 149503, 524287]) := check (add b92 (add b93 empty)) (by decide +kernel)
  exact check (add b94 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b100 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 9011]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b101 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8447]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b102 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 407923]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b103 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 524287]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b104 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 396527]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b111 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 12241]) := by
  have b107 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 12241, 24481, 149503]) := check empty (by decide +kernel)
  have b105 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 12241, 24481, 131071, 786431]) := check empty (by decide +kernel)
  have b106 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 12241, 24481, 131071, 1157341]) := check empty (by decide +kernel)
  have b109 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 12241, 24481]) := check (add b107 (add b105 (add b106 empty))) (by decide +kernel)
  have b110 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 12241, 33791]) := check empty (by decide +kernel)
  have b108 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 12241, 28031, 131071, 391711, 524287, 783421]) := check empty (by decide +kernel)
  exact check (add b109 (add b110 (add b108 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b116 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 262111]) := by
  have b112 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 262111, 524221, 524287, 1048573, 1521983]) := check empty (by decide +kernel)
  have b113 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 262111, 524221, 524287, 1048573]) := check (add b112 empty) (by decide +kernel)
  have b114 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 262111, 524221, 524287, 783487]) := check empty (by decide +kernel)
  have b115 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 262111, 524221]) := check (add b113 (add b114 empty)) (by decide +kernel)
  exact check (add b115 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b117 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 9343]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b118 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 288383]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b119 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 18541]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b120 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 536447]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b121 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 616703]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b122 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 644297]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b123 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 780287]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b171 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927]) := by
  have b81 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 16763]) := check empty (by decide +kernel)
  have b82 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 28031]) := check empty (by decide +kernel)
  have b83 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 33791]) := check empty (by decide +kernel)
  have b96 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 190753, 524287, 1048447]) := check empty (by decide +kernel)
  have b97 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 190753]) := check (add b96 empty) (by decide +kernel)
  have b98 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 195071]) := check empty (by decide +kernel)
  have b99 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 7927, 8191, 196583]) := check empty (by decide +kernel)
  exact check (add b172 (add b81 (add b82 (add b83 (add b95 (add b97 (add b98 (add b99 (add b100 (add b101 (add b102 (add b103 (add b104 (add b111 (add b116 (add b117 (add b118 (add b119 (add b120 (add b121 (add b122 (add b123 empty)))))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b134 : Covers (walk [991, 1033, 1471, 1531, 3061, 6121, 6143, 8191, 8263, 12241]) := by
  have b133 : Covers (walk [991, 1033, 1471, 1531, 3061, 6121, 6143, 8191, 8263, 12241, 18541]) := check empty (by decide +kernel)
  have b132 : Covers (walk [991, 1033, 1471, 1531, 3061, 6121, 6143, 8191, 8263, 12241, 16381, 24571]) := check empty (by decide +kernel)
  exact check (add b133 (add b132 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b131 : Covers (walk [991, 1033, 1471, 1531, 3061, 6121, 6143, 8191, 8263, 9343, 12241, 66103]) := by
  have b129 : Covers (walk [991, 1033, 1471, 1531, 3061, 6121, 6143, 8191, 8263, 9343, 12241, 66103, 131071, 524287, 1048447]) := check empty (by decide +kernel)
  have b130 : Covers (walk [991, 1033, 1471, 1531, 3061, 6121, 6143, 8191, 8263, 9343, 12241, 66103, 131071, 524287]) := check (add b129 empty) (by decide +kernel)
  exact check (add b130 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b137 : Covers (walk [991, 1033, 1471, 1531]) := by
  have b136 : Covers (walk [991, 1033, 1471, 1531, 3061, 6121, 7927]) := check empty (by decide +kernel)
  have b126 : Covers (walk [991, 1033, 1471, 1531, 3061, 6121, 6143, 7927, 8191, 8263, 16381]) := check empty (by decide +kernel)
  have b127 : Covers (walk [991, 1033, 1471, 1531, 3061, 6121, 6143, 7927, 8191, 8263]) := check (add b126 empty) (by decide +kernel)
  have b128 : Covers (walk [991, 1033, 1471, 1531, 3061, 6121, 6143, 7927, 8191, 9343]) := check empty (by decide +kernel)
  have b135 : Covers (walk [991, 1033, 1471, 1531, 3061, 6121, 6143, 7927]) := check (add b127 (add b128 empty)) (by decide +kernel)
  exact check (add b136 (add b135 (add b134 (add b131 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b141 : Covers (walk [991]) := by
  have b124 : Covers (walk [991, 1033, 1103, 1531, 3061, 6121, 8191]) := check empty (by decide +kernel)
  have b140 : Covers (walk [991, 1033, 1103]) := check (add b124 empty) (by decide +kernel)
  have b138 : Covers (walk [991, 1033, 1523, 1531, 3061, 6091, 6121, 7927, 8191, 8263, 12241, 66103]) := check empty (by decide +kernel)
  have b139 : Covers (walk [991, 1033, 1523, 1531, 3061, 6091, 6121, 7927]) := check (add b138 empty) (by decide +kernel)
  have b125 : Covers (walk [991, 1033, 1471, 1523, 1531, 6091]) := check empty (by decide +kernel)
  exact check (add b140 (add b139 (add b137 (add b125 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b149 : Covers (walk [751, 991, 1471, 1531, 3061, 6007, 6121, 12241, 131071, 524287]) := by
  have b143 : Covers (walk [751, 991, 1471, 1531, 3061, 6007, 6121, 12241, 131071, 524287, 16777183, 67108351]) := check empty (by decide +kernel)
  have b144 : Covers (walk [751, 991, 1471, 1531, 3061, 6007, 6121, 12241, 131071, 524287, 16777183, 46648351]) := check empty (by decide +kernel)
  have b145 : Covers (walk [751, 991, 1471, 1531, 3061, 6007, 6121, 12241, 131071, 524287, 16777183, 49209343]) := check empty (by decide +kernel)
  have b146 : Covers (walk [751, 991, 1471, 1531, 3061, 6007, 6121, 12241, 131071, 524287, 16777183]) := check (add b143 (add b144 (add b145 empty))) (by decide +kernel)
  have b142 : Covers (walk [751, 991, 1471, 1531, 3061, 6007, 6121, 12241, 131071, 524287, 12050431, 100278271]) := check empty (by decide +kernel)
  have b147 : Covers (walk [751, 991, 1471, 1531, 3061, 6007, 6121, 12241, 131071, 524287, 12050431]) := check (add b142 empty) (by decide +kernel)
  have b148 : Covers (walk [751, 991, 1471, 1531, 3061, 6007, 6121, 12241, 131071, 524287, 22150831]) := check empty (by decide +kernel)
  exact check (add b146 (add b147 (add b148 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b155 : Covers (walk [751, 991, 1471, 1531, 3061, 6007, 8191, 16381, 18541]) := by
  have b154 : Covers (walk [751, 991, 1471, 1531, 3061, 6007, 8191, 16381, 18541, 131071, 134683, 524287]) := check empty (by decide +kernel)
  exact check (add b154 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b159 : Covers (walk [751, 991, 1471, 1531, 3061, 6007]) := by
  have b157 : Covers (walk [751, 991, 1471, 1531, 3061, 6007, 7927]) := check empty (by decide +kernel)
  have b150 : Covers (walk [751, 991, 1471, 1531, 3061, 6007, 6121, 12241, 131071, 786431]) := check empty (by decide +kernel)
  have b151 : Covers (walk [751, 991, 1471, 1531, 3061, 6007, 6121, 12241, 131071]) := check (add b149 (add b150 empty)) (by decide +kernel)
  have b152 : Covers (walk [751, 991, 1471, 1531, 3061, 6007, 6121, 12241, 149503]) := check empty (by decide +kernel)
  have b158 : Covers (walk [751, 991, 1471, 1531, 3061, 6007, 6121]) := check (add b151 (add b152 empty)) (by decide +kernel)
  have b153 : Covers (walk [751, 991, 1471, 1531, 3061, 6007, 8191, 9343, 131071]) := check empty (by decide +kernel)
  have b156 : Covers (walk [751, 991, 1471, 1531, 3061, 6007, 8191, 9343]) := check (add b153 empty) (by decide +kernel)
  exact check (add b157 (add b158 (add b156 (add b155 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b161 : Covers (walk [751, 991, 1103]) := by
  have b160 : Covers (walk [751, 991, 1103, 1531, 3061, 8191, 16381]) := check empty (by decide +kernel)
  exact check (add b160 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b162 : Covers (walk [1033]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b163 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 9011]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b164 : Covers (walk [751, 991, 1471, 1531, 3061, 8191]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b165 : Covers (walk [751, 1531]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b166 : Covers (walk [751, 991, 1471, 1531, 8191]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b167 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 16763]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b168 : Covers (walk [751, 991, 1471, 1531, 3061, 6121, 8191, 33791]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b169 : Covers (walk [751, 991, 1471, 2111]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b170 : Covers (walk [751, 991, 2111]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b171 (add b141 (add b159 (add b161 (add b162 (add b163 (add b164 (add b165 (add b166 (add b167 (add b168 (add b169 (add b170 empty)))))))))))))
  exact allRoots st member p hp high residue far T allowed balance inv

end Via383H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := Via383H1.solved
