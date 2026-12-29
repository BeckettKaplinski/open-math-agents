import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/- Reconstruct the 8 states of H2 above 191. Each path reconstructs the original state before its kernel check. -/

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

private def start0 : CutState := (3114265530605764608, 1944653182753655077, [3967, 751, 191, 127, 73, 23, 11], 3967, 5)
private def start1 : CutState := (1035327636504576, 646865033365771, [991, 191, 127, 73, 47, 23, 11], 991, 5)
private def start2 : CutState := (1536292621910016, 960180084844651, [1471, 191, 127, 73, 47, 31, 11], 1471, 5)
private def start3 : CutState := (3597730139187707904, 2246621007451474973, [4583, 751, 127, 73, 31, 23, 11], 4583, 6)
private def start4 : CutState := (3297919294255398912, 2059361739538216531, [4201, 751, 127, 73, 31, 23], 4201, 5)
private def start5 : CutState := (795281914331136, 496734904532141, [761, 191, 73, 47, 31, 23, 11], 761, 6)
private def start6 : CutState := (2238378350122893312, 1397581604242669681, [2851, 751, 191, 127, 73, 11], 2851, 5)
private def start7 : CutState := (6179870662295814144, 3859403707542103963, [7873, 751, 191, 73, 23, 11], 7873, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b61 : Covers (walk start0 [6143]) := by
  have b6 : Covers (walk start0 [6143, 24571, 126943, 131071, 524287, 1048573, 4194271, 6152191]) := node empty (by decide +kernel)
  have b7 : Covers (walk start0 [6143, 24571, 126943, 131071, 524287, 1048573]) := node (add b6 empty) (by decide +kernel)
  have b5 : Covers (walk start0 [6143, 24571, 126943, 131071, 524287, 786271, 6152191]) := node empty (by decide +kernel)
  have b8 : Covers (walk start0 [6143, 24571, 126943, 131071, 524287, 786271]) := node (add b5 empty) (by decide +kernel)
  have b10 : Covers (walk start0 [6143, 24571, 126943]) := node (add b7 (add b8 empty)) (by decide +kernel)
  have b11 : Covers (walk start0 [6143, 24571, 94207]) := node empty (by decide +kernel)
  have b9 : Covers (walk start0 [6143, 24571, 131071, 149503]) := node empty (by decide +kernel)
  exact node (add b10 (add b11 (add b9 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b56 : Covers (walk start0 [8191, 18541, 33791]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b48 : Covers (walk start0 [8191, 18541, 35327, 131071]) := by
  have b47 : Covers (walk start0 [8191, 18541, 35327, 131071, 141307, 524287, 1048447]) := node empty (by decide +kernel)
  exact node (add b47 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b58 : Covers (walk start0 [8191, 18541]) := by
  have b50 : Covers (walk start0 [8191, 18541, 36671, 126943]) := node empty (by decide +kernel)
  have b49 : Covers (walk start0 [8191, 18541, 36671, 131071, 146683, 524287, 1048447, 1048573]) := node empty (by decide +kernel)
  have b54 : Covers (walk start0 [8191, 18541, 36671]) := node (add b50 (add b49 empty)) (by decide +kernel)
  have b51 : Covers (walk start0 [8191, 18541, 67231, 94207, 126943, 131071, 524287, 537847, 1075693]) := node empty (by decide +kernel)
  have b52 : Covers (walk start0 [8191, 18541, 67231, 94207, 126943, 131071, 524287, 537847]) := node (add b51 empty) (by decide +kernel)
  have b53 : Covers (walk start0 [8191, 18541, 67231, 94207, 126943]) := node (add b52 empty) (by decide +kernel)
  have b55 : Covers (walk start0 [8191, 18541, 67231]) := node (add b53 empty) (by decide +kernel)
  exact node (add b54 (add b55 (add b56 (add b48 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b40 : Covers (walk start0 [8191, 16381, 48767]) := by
  have b17 : Covers (walk start0 [8191, 16381, 48767, 126943, 131071, 524287, 1048573, 4194271, 6152191, 33554167]) := node empty (by decide +kernel)
  have b18 : Covers (walk start0 [8191, 16381, 48767, 126943, 131071, 524287, 1048573, 4194271]) := node (add b17 empty) (by decide +kernel)
  have b19 : Covers (walk start0 [8191, 16381, 48767, 126943, 131071, 524287, 1048573]) := node (add b18 empty) (by decide +kernel)
  have b20 : Covers (walk start0 [8191, 16381, 48767, 126943]) := node (add b19 empty) (by decide +kernel)
  exact node (add b20 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : Covers (walk start0 [8191, 16381, 67231, 94207, 126943, 524287, 537847, 1048573, 1075693, 6152191, 8605543]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b35 : Covers (walk start0 [8191, 16381, 67231, 94207]) := by
  have b26 : Covers (walk start0 [8191, 16381, 67231, 94207, 131071, 524287, 537847, 1048573, 1075693, 2031103]) := node empty (by decide +kernel)
  have b23 : Covers (walk start0 [8191, 16381, 67231, 94207, 131071, 524287, 537847, 1048573, 1075693, 4194271, 6152191, 8605543]) := node empty (by decide +kernel)
  have b24 : Covers (walk start0 [8191, 16381, 67231, 94207, 131071, 524287, 537847, 1048573, 1075693, 4194271, 6152191, 16121887]) := node empty (by decide +kernel)
  have b25 : Covers (walk start0 [8191, 16381, 67231, 94207, 131071, 524287, 537847, 1048573, 1075693, 4194271, 6152191]) := node (add b23 (add b24 empty)) (by decide +kernel)
  have b27 : Covers (walk start0 [8191, 16381, 67231, 94207, 131071, 524287, 537847, 1048573]) := node (add b26 (add b25 empty)) (by decide +kernel)
  have b28 : Covers (walk start0 [8191, 16381, 67231, 94207, 131071, 524287, 537847, 786431]) := node empty (by decide +kernel)
  have b29 : Covers (walk start0 [8191, 16381, 67231, 94207, 131071]) := node (add b27 (add b28 empty)) (by decide +kernel)
  exact node (add b29 (add b22 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b42 : Covers (walk start0 [8191, 16381, 67231]) := by
  have b21 : Covers (walk start0 [8191, 16381, 67231, 74167, 131071, 524287]) := node empty (by decide +kernel)
  have b34 : Covers (walk start0 [8191, 16381, 67231, 74167]) := node (add b21 empty) (by decide +kernel)
  have b31 : Covers (walk start0 [8191, 16381, 67231, 126943, 131071, 149503, 524287, 4194271]) := node empty (by decide +kernel)
  have b30 : Covers (walk start0 [8191, 16381, 67231, 126943, 131071, 149503, 524287, 6152191, 8605567]) := node empty (by decide +kernel)
  have b32 : Covers (walk start0 [8191, 16381, 67231, 126943, 131071, 149503, 524287, 6152191]) := node (add b30 empty) (by decide +kernel)
  have b33 : Covers (walk start0 [8191, 16381, 67231, 126943, 131071, 149503]) := node (add b31 (add b32 empty)) (by decide +kernel)
  have b36 : Covers (walk start0 [8191, 16381, 67231, 126943]) := node (add b33 empty) (by decide +kernel)
  exact node (add b34 (add b35 (add b36 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b44 : Covers (walk start0 [8191, 16381, 74167]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b45 : Covers (walk start0 [8191, 16381, 35051]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b46 : Covers (walk start0 [8191, 16381, 33791]) := by
  have b13 : Covers (walk start0 [8191, 16381, 33791, 131071, 524287]) := node empty (by decide +kernel)
  exact node (add b13 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b16 : Covers (walk start0 [8191, 16381, 36671, 131071]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b59 : Covers (walk start0 [8191, 16381]) := by
  have b37 : Covers (walk start0 [8191, 16381, 94207, 126943, 131071, 149503, 388111]) := node empty (by decide +kernel)
  have b38 : Covers (walk start0 [8191, 16381, 94207]) := node (add b37 empty) (by decide +kernel)
  have b39 : Covers (walk start0 [8191, 16381, 26863]) := node empty (by decide +kernel)
  have b41 : Covers (walk start0 [8191, 16381, 28031]) := node empty (by decide +kernel)
  have b14 : Covers (walk start0 [8191, 16381, 35327, 131071, 524287, 1048573, 4194271]) := node empty (by decide +kernel)
  have b15 : Covers (walk start0 [8191, 16381, 35327, 131071]) := node (add b14 empty) (by decide +kernel)
  have b43 : Covers (walk start0 [8191, 16381, 35327]) := node (add b15 empty) (by decide +kernel)
  exact node (add b38 (add b39 (add b40 (add b41 (add b42 (add b43 (add b44 (add b45 (add b46 (add b16 empty)))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b62 : Covers (walk start0 [8191]) := by
  have b57 : Covers (walk start0 [8191, 12143]) := node empty (by decide +kernel)
  exact node (add b57 (add b58 (add b59 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b63 : Covers start0 := by
  have b1 : Covers (walk start0 [6007, 36671]) := node empty (by decide +kernel)
  have b2 : Covers (walk start0 [6007, 28031]) := node empty (by decide +kernel)
  have b3 : Covers (walk start0 [6007, 35327]) := node empty (by decide +kernel)
  have b0 : Covers (walk start0 [6007, 26863, 126943, 131071, 524287]) := node empty (by decide +kernel)
  have b4 : Covers (walk start0 [6007, 26863]) := node (add b0 empty) (by decide +kernel)
  have b60 : Covers (walk start0 [6007]) := node (add b1 (add b2 (add b3 (add b4 empty)))) (by decide +kernel)
  have b12 : Covers (walk start0 [7933, 18541]) := node empty (by decide +kernel)
  exact node (add b60 (add b61 (add b62 (add b12 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b87 : Covers (walk start1 [2207]) := by
  have b81 : Covers (walk start1 [2207, 7927, 8191, 16381]) := node empty (by decide +kernel)
  have b84 : Covers (walk start1 [2207, 7927]) := node (add b81 empty) (by decide +kernel)
  have b82 : Covers (walk start1 [2207, 8191, 9343, 16381, 35311, 70621, 131071, 524287, 1048573]) := node empty (by decide +kernel)
  have b83 : Covers (walk start1 [2207, 8191, 9343, 16381, 35311, 70621, 131071, 524287]) := node (add b82 empty) (by decide +kernel)
  exact node (add b84 (add b83 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b88 : Covers (walk start1 [1471]) := by
  have b64 : Covers (walk start1 [1471, 9343, 131071, 524287, 4194271, 12050431]) := node empty (by decide +kernel)
  have b65 : Covers (walk start1 [1471, 9343, 131071, 524287]) := node (add b64 empty) (by decide +kernel)
  have b66 : Covers (walk start1 [1471, 9343, 131071]) := node (add b65 empty) (by decide +kernel)
  exact node (add b66 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b79 : Covers (walk start1 [2161, 7927]) := by
  have b75 : Covers (walk start1 [2161, 7927, 8191, 16381, 67231]) := node empty (by decide +kernel)
  have b73 : Covers (walk start1 [2161, 7927, 8191, 16381, 69151, 131071, 524287, 2212831]) := node empty (by decide +kernel)
  have b74 : Covers (walk start1 [2161, 7927, 8191, 16381, 69151, 131071]) := node (add b73 empty) (by decide +kernel)
  have b77 : Covers (walk start1 [2161, 7927, 8191, 16381]) := node (add b75 (add b74 empty)) (by decide +kernel)
  have b76 : Covers (walk start1 [2161, 7927, 8191, 18541, 69151, 131071, 262111]) := node empty (by decide +kernel)
  exact node (add b77 (add b76 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b80 : Covers (walk start1 [2161, 6143]) := by
  have b72 : Covers (walk start1 [2161, 6143, 8191, 67231]) := node empty (by decide +kernel)
  exact node (add b72 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b78 : Covers (walk start1 [2161, 8191, 9343]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b89 : Covers start1 := by
  have b68 : Covers (walk start1 [1523, 8191, 131071, 149503]) := node empty (by decide +kernel)
  have b67 : Covers (walk start1 [1523, 8191, 131071, 262111, 524221]) := node empty (by decide +kernel)
  have b69 : Covers (walk start1 [1523, 8191, 131071, 262111]) := node (add b67 empty) (by decide +kernel)
  have b70 : Covers (walk start1 [1523, 8191, 131071]) := node (add b68 (add b69 empty)) (by decide +kernel)
  have b85 : Covers (walk start1 [1523]) := node (add b70 empty) (by decide +kernel)
  have b71 : Covers (walk start1 [2111, 8191]) := node empty (by decide +kernel)
  have b86 : Covers (walk start1 [2111]) := node (add b71 empty) (by decide +kernel)
  exact node (add b85 (add b86 (add b87 (add b88 (add b79 (add b80 (add b78 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b97 : Covers (walk start2 [1523]) := by
  have b96 : Covers (walk start2 [1523, 3967]) := node empty (by decide +kernel)
  have b92 : Covers (walk start2 [1523, 6091, 8191, 9343, 16381, 131071, 253951, 524287, 1048573, 3079627]) := node empty (by decide +kernel)
  have b91 : Covers (walk start2 [1523, 6091, 8191, 9343, 16381, 131071, 253951, 524287, 1048573, 4194271, 8126431]) := node empty (by decide +kernel)
  have b93 : Covers (walk start2 [1523, 6091, 8191, 9343, 16381, 131071, 253951, 524287, 1048573]) := node (add b92 (add b91 empty)) (by decide +kernel)
  have b94 : Covers (walk start2 [1523, 6091, 8191, 9343, 16381, 131071, 253951]) := node (add b93 empty) (by decide +kernel)
  have b90 : Covers (walk start2 [1523, 6091, 8191, 9343, 16381, 131071, 194911, 524287, 12050431]) := node empty (by decide +kernel)
  have b95 : Covers (walk start2 [1523, 6091, 8191, 9343, 16381, 131071]) := node (add b94 (add b90 empty)) (by decide +kernel)
  exact node (add b96 (add b95 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b98 : Covers start2 := by
  exact node (add b97 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b100 : Covers (walk start3 [8191, 9343, 63487, 131071, 524287]) := by
  have b99 : Covers (walk start3 [8191, 9343, 63487, 131071, 524287, 1048447, 2096893]) := node empty (by decide +kernel)
  exact node (add b99 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b107 : Covers start3 := by
  have b106 : Covers (walk start3 [8191, 16381]) := node empty (by decide +kernel)
  have b102 : Covers (walk start3 [8191, 9343, 94207, 131071, 253951, 507901]) := node empty (by decide +kernel)
  have b103 : Covers (walk start3 [8191, 9343, 94207, 131071, 253951]) := node (add b102 empty) (by decide +kernel)
  have b104 : Covers (walk start3 [8191, 9343, 94207]) := node (add b103 empty) (by decide +kernel)
  have b101 : Covers (walk start3 [8191, 9343, 73327, 131071, 262111]) := node empty (by decide +kernel)
  have b105 : Covers (walk start3 [8191, 9343, 73327]) := node (add b101 empty) (by decide +kernel)
  exact node (add b106 (add b104 (add b105 (add b100 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b115 : Covers start4 := by
  have b113 : Covers (walk start4 [6007]) := node empty (by decide +kernel)
  have b114 : Covers (walk start4 [6143]) := node empty (by decide +kernel)
  have b110 : Covers (walk start4 [8191, 16381, 26863]) := node empty (by decide +kernel)
  have b111 : Covers (walk start4 [8191, 16381]) := node (add b110 empty) (by decide +kernel)
  have b109 : Covers (walk start4 [8191, 9343, 260461]) := node empty (by decide +kernel)
  have b108 : Covers (walk start4 [8191, 9343, 253951, 524287]) := node empty (by decide +kernel)
  have b112 : Covers (walk start4 [8191, 9343]) := node (add b109 (add b108 empty)) (by decide +kernel)
  exact node (add b113 (add b114 (add b111 (add b112 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b122 : Covers start5 := by
  have b118 : Covers (walk start5 [3967, 8191, 9343, 126943]) := node empty (by decide +kernel)
  have b117 : Covers (walk start5 [3967, 8191, 9343, 131071, 524287, 1048573]) := node empty (by decide +kernel)
  have b116 : Covers (walk start5 [3967, 8191, 9343, 131071, 524287, 1048447, 4194271]) := node empty (by decide +kernel)
  have b119 : Covers (walk start5 [3967, 8191, 9343]) := node (add b118 (add b117 (add b116 empty))) (by decide +kernel)
  have b120 : Covers (walk start5 [3967]) := node (add b119 empty) (by decide +kernel)
  have b121 : Covers (walk start5 [4201]) := node empty (by decide +kernel)
  exact node (add b120 (add b121 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b123 : Covers start6 := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b124 : Covers start7 := by
  exact node empty (by decide +kernel)

theorem close2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro p hp high residue far T allowed balance st mem inv
  have whole : WindowCover.Closed [(3114265530605764608,1944653182753655077,[3967, 751, 191, 127, 73, 23, 11],3967,5),
    (1035327636504576,646865033365771,[991, 191, 127, 73, 47, 23, 11],991,5),
    (1536292621910016,960180084844651,[1471, 191, 127, 73, 47, 31, 11],1471,5),
    (3597730139187707904,2246621007451474973,[4583, 751, 127, 73, 31, 23, 11],4583,6),
    (3297919294255398912,2059361739538216531,[4201, 751, 127, 73, 31, 23],4201,5),
    (795281914331136,496734904532141,[761, 191, 73, 47, 31, 23, 11],761,6),
    (2238378350122893312,1397581604242669681,[2851, 751, 191, 127, 73, 11],2851,5),
    (6179870662295814144,3859403707542103963,[7873, 751, 191, 73, 23, 11],7873,5)] := (WindowCover.add b63 (WindowCover.add b89 (WindowCover.add b98 (WindowCover.add b107 (WindowCover.add b115 (WindowCover.add b122 (WindowCover.add b123 (WindowCover.add b124 WindowCover.empty))))))))
  exact whole st mem p hp high residue far T allowed balance inv
end Cover191A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := Cover191A.close2
