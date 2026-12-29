import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/- Reconstruct the 7 states of H1 above 191. Each path reconstructs the original state before its kernel check. -/

open private WindowCover.Covers WindowCover.Closed WindowCover.add WindowCover.empty WindowCover.node
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1

namespace Cover191A

private abbrev Covers (s : ℕ × ℕ × List ℕ × ℕ × ℕ) : Prop := WindowCover.Covers s

private theorem empty : WindowCover.Closed [] := WindowCover.empty
private theorem add : type_of% @WindowCover.add := @WindowCover.add
private theorem node : type_of% @WindowCover.node := @WindowCover.node

private abbrev CutState := ℕ × ℕ × List ℕ × ℕ × ℕ
private def advance (s : CutState) (r : ℕ) : CutState :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
   r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (base : CutState) (xs : List ℕ) : CutState := xs.foldl advance base

private def start0 : CutState := (4715349623961550848, 2944676498311370317, [6007, 191, 127, 73, 31, 23, 11], 6007, 5)
private def start1 : CutState := (4822088563518603264, 3011344719348551333, [6143, 751, 191, 127, 73, 31, 23, 11], 6143, 6)
private def start2 : CutState := (1079162072727552, 674280100370173, [1033, 191, 127, 73, 31, 23], 1033, 5)
private def start3 : CutState := (776495727378432, 484985590101683, [743, 191, 127, 73, 47, 23, 11], 743, 6)
private def start4 : CutState := (1590563828662272, 994122548754863, [1523, 191, 73, 47, 31, 23, 11], 1523, 6)
private def start5 : CutState := (588633857851392, 367492445797103, [563, 191, 127, 73, 31, 23, 11], 563, 6)
private def start6 : CutState := (1732938077514498048, 1081887969331312517, [2207, 751, 191, 127, 73, 31, 11], 2207, 6)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b56 : Covers (walk start0 [8191, 9343, 16381, 131071, 253951, 388111, 524287]) := by
  have b50 : Covers (walk start0 [8191, 9343, 16381, 131071, 253951, 388111, 524287, 776221, 4194271]) := node empty (by decide +kernel)
  have b53 : Covers (walk start0 [8191, 9343, 16381, 131071, 253951, 388111, 524287, 776221]) := node (add b50 empty) (by decide +kernel)
  have b51 : Covers (walk start0 [8191, 9343, 16381, 131071, 253951, 388111, 524287, 1048573, 3104887, 4194271]) := node empty (by decide +kernel)
  have b52 : Covers (walk start0 [8191, 9343, 16381, 131071, 253951, 388111, 524287, 1048573, 3104887]) := node (add b51 empty) (by decide +kernel)
  have b54 : Covers (walk start0 [8191, 9343, 16381, 131071, 253951, 388111, 524287, 1048573]) := node (add b52 empty) (by decide +kernel)
  have b55 : Covers (walk start0 [8191, 9343, 16381, 131071, 253951, 388111, 524287, 720763]) := node empty (by decide +kernel)
  exact node (add b53 (add b54 (add b55 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b61 : Covers (walk start0 [8191, 9343, 16381, 131071]) := by
  have b59 : Covers (walk start0 [8191, 9343, 16381, 131071, 141311]) := node empty (by decide +kernel)
  have b57 : Covers (walk start0 [8191, 9343, 16381, 131071, 253951, 507901]) := node empty (by decide +kernel)
  have b58 : Covers (walk start0 [8191, 9343, 16381, 131071, 253951, 421727]) := node empty (by decide +kernel)
  have b49 : Covers (walk start0 [8191, 9343, 16381, 131071, 253951, 268927, 524287]) := node empty (by decide +kernel)
  have b60 : Covers (walk start0 [8191, 9343, 16381, 131071, 253951]) := node (add b57 (add b58 (add b56 (add b49 empty)))) (by decide +kernel)
  have b47 : Covers (walk start0 [8191, 9343, 16381, 131071, 144167, 524287, 1048573, 2306671]) := node empty (by decide +kernel)
  have b48 : Covers (walk start0 [8191, 9343, 16381, 131071, 144167, 524287]) := node (add b47 empty) (by decide +kernel)
  exact node (add b59 (add b60 (add b48 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b65 : Covers (walk start0 [8191, 9343, 16381]) := by
  have b62 : Covers (walk start0 [8191, 9343, 16381, 63487]) := node empty (by decide +kernel)
  have b63 : Covers (walk start0 [8191, 9343, 16381, 67231]) := node empty (by decide +kernel)
  have b45 : Covers (walk start0 [8191, 9343, 16381, 94207, 253951, 524287, 1048573]) := node empty (by decide +kernel)
  have b46 : Covers (walk start0 [8191, 9343, 16381, 94207, 253951]) := node (add b45 empty) (by decide +kernel)
  have b64 : Covers (walk start0 [8191, 9343, 16381, 94207]) := node (add b46 empty) (by decide +kernel)
  exact node (add b61 (add b62 (add b63 (add b64 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b69 : Covers (walk start0 [8191]) := by
  have b66 : Covers (walk start0 [8191, 8447]) := node empty (by decide +kernel)
  have b43 : Covers (walk start0 [8191, 8831, 18541]) := node empty (by decide +kernel)
  have b44 : Covers (walk start0 [8191, 8831, 35323]) := node empty (by decide +kernel)
  have b40 : Covers (walk start0 [8191, 8831, 16381, 131071, 524287, 565183, 4194271, 16777183]) := node empty (by decide +kernel)
  have b41 : Covers (walk start0 [8191, 8831, 16381, 131071, 524287, 565183]) := node (add b40 empty) (by decide +kernel)
  have b42 : Covers (walk start0 [8191, 8831, 16381, 131071]) := node (add b41 empty) (by decide +kernel)
  have b67 : Covers (walk start0 [8191, 8831]) := node (add b43 (add b44 (add b42 empty))) (by decide +kernel)
  exact node (add b66 (add b67 (add b65 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b9 : Covers (walk start0 [6143, 8191, 94207, 131071]) := by
  have b4 : Covers (walk start0 [6143, 8191, 94207, 131071, 524287, 892351]) := node empty (by decide +kernel)
  have b2 : Covers (walk start0 [6143, 8191, 94207, 131071, 524287, 1048447, 1048573, 1572607, 2096893, 67108351]) := node empty (by decide +kernel)
  have b3 : Covers (walk start0 [6143, 8191, 94207, 131071, 524287, 1048447, 1048573, 1572607]) := node (add b2 empty) (by decide +kernel)
  have b5 : Covers (walk start0 [6143, 8191, 94207, 131071, 524287]) := node (add b4 (add b3 empty)) (by decide +kernel)
  have b6 : Covers (walk start0 [6143, 8191, 94207, 131071, 388111]) := node empty (by decide +kernel)
  have b1 : Covers (walk start0 [6143, 8191, 94207, 131071, 253951, 1048447]) := node empty (by decide +kernel)
  have b7 : Covers (walk start0 [6143, 8191, 94207, 131071, 253951]) := node (add b1 empty) (by decide +kernel)
  exact node (add b5 (add b6 (add b7 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b26 : Covers (walk start0 [6143, 8191, 131071, 253951, 262111, 429823]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b27 : Covers (walk start0 [6143, 8191, 131071, 253951, 262111, 282577]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b28 : Covers (walk start0 [6143, 8191, 131071, 253951, 262111]) := by
  have b19 : Covers (walk start0 [6143, 8191, 131071, 253951, 262111, 388111, 524221, 524287, 776221, 8126431]) := node empty (by decide +kernel)
  have b22 : Covers (walk start0 [6143, 8191, 131071, 253951, 262111, 388111, 524221, 524287, 776221]) := node (add b19 empty) (by decide +kernel)
  have b20 : Covers (walk start0 [6143, 8191, 131071, 253951, 262111, 388111, 524221, 524287, 1048573, 4194271, 8126431, 25161727]) := node empty (by decide +kernel)
  have b21 : Covers (walk start0 [6143, 8191, 131071, 253951, 262111, 388111, 524221, 524287, 1048573, 4194271]) := node (add b20 empty) (by decide +kernel)
  have b23 : Covers (walk start0 [6143, 8191, 131071, 253951, 262111, 388111, 524221]) := node (add b22 (add b21 empty)) (by decide +kernel)
  have b24 : Covers (walk start0 [6143, 8191, 131071, 253951, 262111, 388111]) := node (add b23 empty) (by decide +kernel)
  have b25 : Covers (walk start0 [6143, 8191, 131071, 253951, 262111, 268927]) := node empty (by decide +kernel)
  exact node (add b24 (add b25 (add b26 (add b27 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b30 : Covers (walk start0 [6143, 8191, 131071, 149503]) := by
  have b14 : Covers (walk start0 [6143, 8191, 131071, 149503, 262111, 524221, 524287, 1048573, 4194271, 33554167]) := node empty (by decide +kernel)
  have b15 : Covers (walk start0 [6143, 8191, 131071, 149503, 262111, 524221, 524287, 1048573]) := node (add b14 empty) (by decide +kernel)
  have b16 : Covers (walk start0 [6143, 8191, 131071, 149503, 262111]) := node (add b15 empty) (by decide +kernel)
  have b12 : Covers (walk start0 [6143, 8191, 131071, 149503, 253951, 507901]) := node empty (by decide +kernel)
  have b13 : Covers (walk start0 [6143, 8191, 131071, 149503, 253951, 388111]) := node empty (by decide +kernel)
  have b11 : Covers (walk start0 [6143, 8191, 131071, 149503, 253951, 524287, 1048447]) := node empty (by decide +kernel)
  have b17 : Covers (walk start0 [6143, 8191, 131071, 149503, 253951]) := node (add b12 (add b13 (add b11 empty))) (by decide +kernel)
  exact node (add b16 (add b17 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b33 : Covers (walk start0 [6143, 8191, 67231]) := by
  have b0 : Covers (walk start0 [6143, 8191, 67231, 253951]) := node empty (by decide +kernel)
  exact node (add b0 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b35 : Covers (walk start0 [6143, 8191, 63487]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b36 : Covers (walk start0 [6143, 8191]) := by
  have b8 : Covers (walk start0 [6143, 8191, 94207, 253951, 262111]) := node empty (by decide +kernel)
  have b10 : Covers (walk start0 [6143, 8191, 94207, 253951]) := node (add b8 empty) (by decide +kernel)
  have b31 : Covers (walk start0 [6143, 8191, 94207]) := node (add b9 (add b10 empty)) (by decide +kernel)
  have b29 : Covers (walk start0 [6143, 8191, 131071, 253951]) := node (add b28 empty) (by decide +kernel)
  have b18 : Covers (walk start0 [6143, 8191, 131071, 223087, 253951, 262111]) := node empty (by decide +kernel)
  have b32 : Covers (walk start0 [6143, 8191, 131071]) := node (add b29 (add b30 (add b18 empty))) (by decide +kernel)
  have b34 : Covers (walk start0 [6143, 8191, 74167]) := node empty (by decide +kernel)
  exact node (add b31 (add b32 (add b33 (add b34 (add b35 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b70 : Covers start0 := by
  have b37 : Covers (walk start0 [7873, 8191, 62983]) := node empty (by decide +kernel)
  have b38 : Covers (walk start0 [7873, 8191, 26863]) := node empty (by decide +kernel)
  have b39 : Covers (walk start0 [7873, 8191, 35327]) := node empty (by decide +kernel)
  have b68 : Covers (walk start0 [7873]) := node (add b37 (add b38 (add b39 empty))) (by decide +kernel)
  exact node (add b68 (add b69 (add b36 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b81 : Covers (walk start1 [8191, 9343, 16381, 94207, 131071, 524287, 1048573, 4194271, 6152191]) := by
  have b77 : Covers (walk start1 [8191, 9343, 16381, 94207, 131071, 524287, 1048573, 4194271, 6152191, 33554167, 49217527, 98435053]) := node empty (by decide +kernel)
  have b78 : Covers (walk start1 [8191, 9343, 16381, 94207, 131071, 524287, 1048573, 4194271, 6152191, 33554167]) := node (add b77 empty) (by decide +kernel)
  have b79 : Covers (walk start1 [8191, 9343, 16381, 94207, 131071, 524287, 1048573, 4194271, 6152191, 25161727]) := node empty (by decide +kernel)
  have b76 : Covers (walk start1 [8191, 9343, 16381, 94207, 131071, 524287, 1048573, 4194271, 6152191, 33548287, 49217527]) := node empty (by decide +kernel)
  have b74 : Covers (walk start1 [8191, 9343, 16381, 94207, 131071, 524287, 1048573, 4194271, 6152191, 33548287, 33554167, 100646911]) := node empty (by decide +kernel)
  have b75 : Covers (walk start1 [8191, 9343, 16381, 94207, 131071, 524287, 1048573, 4194271, 6152191, 33548287, 33554167, 196870111]) := node empty (by decide +kernel)
  have b80 : Covers (walk start1 [8191, 9343, 16381, 94207, 131071, 524287, 1048573, 4194271, 6152191, 33548287]) := node (add b76 (add b74 (add b75 empty))) (by decide +kernel)
  exact node (add b78 (add b79 (add b80 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b93 : Covers (walk start1 [8191, 9343, 16381]) := by
  have b82 : Covers (walk start1 [8191, 9343, 16381, 94207, 131071, 524287, 1048573, 4194271]) := node (add b81 empty) (by decide +kernel)
  have b83 : Covers (walk start1 [8191, 9343, 16381, 94207, 131071, 524287, 1048573]) := node (add b82 empty) (by decide +kernel)
  have b84 : Covers (walk start1 [8191, 9343, 16381, 94207, 131071, 524287]) := node (add b83 empty) (by decide +kernel)
  have b85 : Covers (walk start1 [8191, 9343, 16381, 94207]) := node (add b84 empty) (by decide +kernel)
  have b86 : Covers (walk start1 [8191, 9343, 16381, 131071]) := node empty (by decide +kernel)
  exact node (add b85 (add b86 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b91 : Covers (walk start1 [8191, 9343, 24571, 67231, 94207]) := by
  have b89 : Covers (walk start1 [8191, 9343, 24571, 67231, 94207, 131071, 253951, 524287, 786271]) := node empty (by decide +kernel)
  have b90 : Covers (walk start1 [8191, 9343, 24571, 67231, 94207, 131071, 253951]) := node (add b89 empty) (by decide +kernel)
  exact node (add b90 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b73 : Covers (walk start1 [7873, 8191]) := by
  have b71 : Covers (walk start1 [7873, 8191, 24571, 94207]) := node empty (by decide +kernel)
  have b72 : Covers (walk start1 [7873, 8191, 24571, 131071]) := node empty (by decide +kernel)
  exact node (add b71 (add b72 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b97 : Covers start1 := by
  have b94 : Covers (walk start1 [8191, 16381, 18541, 24571, 67231, 131071, 253951, 524287, 537847, 786271, 1048573, 1075693, 4194271, 6152191, 8126431]) := node empty (by decide +kernel)
  have b95 : Covers (walk start1 [8191, 16381, 18541, 24571, 67231]) := node (add b94 empty) (by decide +kernel)
  have b96 : Covers (walk start1 [8191, 16381]) := node (add b95 empty) (by decide +kernel)
  have b88 : Covers (walk start1 [8191, 9343, 24571, 63487, 67231]) := node empty (by decide +kernel)
  have b87 : Covers (walk start1 [8191, 9343, 24571, 63487, 94207, 131071, 262111]) := node empty (by decide +kernel)
  have b92 : Covers (walk start1 [8191, 9343, 24571, 63487]) := node (add b88 (add b87 empty)) (by decide +kernel)
  exact node (add b96 (add b93 (add b92 (add b91 (add b73 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b114 : Covers (walk start2 [3967]) := by
  have b111 : Covers (walk start2 [3967, 4583]) := node empty (by decide +kernel)
  have b112 : Covers (walk start2 [3967, 7933]) := node empty (by decide +kernel)
  have b109 : Covers (walk start2 [3967, 6143, 8191, 8263, 9343, 24571, 66103]) := node empty (by decide +kernel)
  have b110 : Covers (walk start2 [3967, 6143, 8191]) := node (add b109 empty) (by decide +kernel)
  have b106 : Covers (walk start2 [3967, 6143, 7933, 8191, 8263, 24571, 131071, 524287]) := node empty (by decide +kernel)
  have b107 : Covers (walk start2 [3967, 6143, 7933, 8191, 8263, 24571]) := node (add b106 empty) (by decide +kernel)
  have b108 : Covers (walk start2 [3967, 6143, 7933, 8191, 8263]) := node (add b107 empty) (by decide +kernel)
  exact node (add b111 (add b112 (add b110 (add b108 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b115 : Covers (walk start2 [2851]) := by
  have b105 : Covers (walk start2 [2851, 6143]) := node empty (by decide +kernel)
  have b104 : Covers (walk start2 [2851, 5701, 8191]) := node empty (by decide +kernel)
  exact node (add b105 (add b104 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b116 : Covers start2 := by
  have b98 : Covers (walk start2 [1471, 8191, 63487]) := node empty (by decide +kernel)
  have b99 : Covers (walk start2 [1471, 8191, 70607]) := node empty (by decide +kernel)
  have b101 : Covers (walk start2 [1471, 8191]) := node (add b98 (add b99 empty)) (by decide +kernel)
  have b100 : Covers (walk start2 [1471, 8263, 66103]) := node empty (by decide +kernel)
  have b113 : Covers (walk start2 [1471]) := node (add b101 (add b100 empty)) (by decide +kernel)
  have b102 : Covers (walk start2 [2207, 8191, 8263, 16381, 35311]) := node empty (by decide +kernel)
  have b103 : Covers (walk start2 [2207, 8191]) := node (add b102 empty) (by decide +kernel)
  exact node (add b113 (add b114 (add b115 (add b103 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b119 : Covers start3 := by
  have b117 : Covers (walk start3 [2971]) := node empty (by decide +kernel)
  have b118 : Covers (walk start3 [8191]) := node empty (by decide +kernel)
  exact node (add b117 (add b118 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b121 : Covers start4 := by
  have b120 : Covers (walk start4 [2161, 3967, 6091, 7933]) := node empty (by decide +kernel)
  exact node (add b120 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b123 : Covers start5 := by
  have b122 : Covers (walk start5 [67231]) := node empty (by decide +kernel)
  exact node (add b122 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b124 : Covers start6 := by
  exact node empty (by decide +kernel)

theorem close1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro p hp high residue far T allowed balance st mem inv
  have whole : WindowCover.Closed [(4715349623961550848,2944676498311370317,[6007, 191, 127, 73, 31, 23, 11],6007,5),
    (4822088563518603264,3011344719348551333,[6143, 751, 191, 127, 73, 31, 23, 11],6143,6),
    (1079162072727552,674280100370173,[1033, 191, 127, 73, 31, 23],1033,5),
    (776495727378432,484985590101683,[743, 191, 127, 73, 47, 23, 11],743,6),
    (1590563828662272,994122548754863,[1523, 191, 73, 47, 31, 23, 11],1523,6),
    (588633857851392,367492445797103,[563, 191, 127, 73, 31, 23, 11],563,6),
    (1732938077514498048,1081887969331312517,[2207, 751, 191, 127, 73, 31, 11],2207,6)] := (WindowCover.add b70 (WindowCover.add b97 (WindowCover.add b116 (WindowCover.add b119 (WindowCover.add b121 (WindowCover.add b123 (WindowCover.add b124 WindowCover.empty)))))))
  exact whole st mem p hp high residue far T allowed balance inv
end Cover191A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := Cover191A.close1
