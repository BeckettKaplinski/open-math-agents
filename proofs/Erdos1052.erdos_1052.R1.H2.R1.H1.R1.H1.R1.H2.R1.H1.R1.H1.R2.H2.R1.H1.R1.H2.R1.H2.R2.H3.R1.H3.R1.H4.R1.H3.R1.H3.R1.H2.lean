import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/- Reconstruct the 3 states of H2 above 191. Each path reconstructs the original state before its kernel check. -/

open private WindowCover.Covers WindowCover.Closed WindowCover.add WindowCover.empty WindowCover.node
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1

namespace Cover191B

private abbrev Covers (s : ℕ × ℕ × List ℕ × ℕ × ℕ) : Prop := WindowCover.Covers s

private theorem empty : WindowCover.Closed [] := WindowCover.empty
private theorem add : type_of% @WindowCover.add := @WindowCover.add
private theorem node : type_of% @WindowCover.node := @WindowCover.node

private abbrev CutState := ℕ × ℕ × List ℕ × ℕ × ℕ
private def advance (s : CutState) (r : ℕ) : CutState :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
   r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (base : CutState) (xs : List ℕ) : CutState := xs.foldl advance base

private def start0 : CutState := (1569690287603712, 981419337065579, [751, 191, 127, 61, 43, 23, 19], 751, 5)
private def start1 : CutState := (1018628803657728, 636419729894723, [487, 191, 127, 47, 43, 23, 19], 487, 5)
private def start2 : CutState := (1177267715702784, 735737798625727, [563, 191, 127, 61, 43, 23, 19], 563, 6)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b72 : Covers (walk start0 [1471, 1951, 6143, 8191, 131071, 249727, 262111]) := by
  have b70 : Covers (walk start0 [1471, 1951, 6143, 8191, 131071, 249727, 262111, 524221, 524287, 1048573]) := node empty (by decide +kernel)
  have b71 : Covers (walk start0 [1471, 1951, 6143, 8191, 131071, 249727, 262111, 524221]) := node (add b70 empty) (by decide +kernel)
  have b66 : Covers (walk start0 [1471, 1951, 6143, 8191, 131071, 249727, 262111, 388111, 524287, 776221, 4194271]) := node empty (by decide +kernel)
  have b65 : Covers (walk start0 [1471, 1951, 6143, 8191, 131071, 249727, 262111, 388111, 524287, 776221, 6152191, 16777183]) := node empty (by decide +kernel)
  have b68 : Covers (walk start0 [1471, 1951, 6143, 8191, 131071, 249727, 262111, 388111, 524287, 776221]) := node (add b66 (add b65 empty)) (by decide +kernel)
  have b67 : Covers (walk start0 [1471, 1951, 6143, 8191, 131071, 249727, 262111, 388111, 524287, 1048573, 4194271]) := node empty (by decide +kernel)
  have b69 : Covers (walk start0 [1471, 1951, 6143, 8191, 131071, 249727, 262111, 388111, 524287]) := node (add b68 (add b67 empty)) (by decide +kernel)
  exact node (add b71 (add b69 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b81 : Covers (walk start0 [1471, 1951, 6143]) := by
  have b74 : Covers (walk start0 [1471, 1951, 6143, 8191, 131071, 190753]) := node empty (by decide +kernel)
  have b73 : Covers (walk start0 [1471, 1951, 6143, 8191, 131071, 262111, 388111]) := node empty (by decide +kernel)
  have b75 : Covers (walk start0 [1471, 1951, 6143, 8191, 131071, 262111]) := node (add b73 empty) (by decide +kernel)
  exact node (add b74 (add b75 (add b72 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b52 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 262111, 418303]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b53 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 262111, 388111]) := by
  have b40 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 262111, 388111, 524287, 776221, 3995647]) := node empty (by decide +kernel)
  have b42 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 262111, 388111, 524287, 776221]) := node (add b40 empty) (by decide +kernel)
  have b41 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 262111, 388111, 524287, 1048573, 3104887, 4194271]) := node empty (by decide +kernel)
  have b43 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 262111, 388111, 524287, 1048573]) := node (add b41 empty) (by decide +kernel)
  have b44 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 262111, 388111, 524287]) := node (add b42 (add b43 empty)) (by decide +kernel)
  exact node (add b44 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b54 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 262111, 296551]) := by
  have b38 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 262111, 296551, 524287, 1048573, 12050431]) := node empty (by decide +kernel)
  have b39 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 262111, 296551, 524287, 1048573]) := node (add b38 empty) (by decide +kernel)
  exact node (add b39 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b57 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 262111]) := by
  have b46 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 262111, 524221, 524287, 786431]) := node empty (by decide +kernel)
  have b45 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 262111, 524221, 524287, 699007, 1048573, 12050431, 22368223]) := node empty (by decide +kernel)
  have b47 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 262111, 524221, 524287, 699007]) := node (add b45 empty) (by decide +kernel)
  have b48 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 262111, 524221, 524287, 749183]) := node empty (by decide +kernel)
  have b49 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 262111, 524221, 524287, 913063]) := node empty (by decide +kernel)
  have b50 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 262111, 524221, 524287, 780287]) := node empty (by decide +kernel)
  have b51 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 262111, 524221]) := node (add b46 (add b47 (add b48 (add b49 (add b50 empty))))) (by decide +kernel)
  exact node (add b51 (add b52 (add b53 (add b54 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b21 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 262111, 524287, 4194271, 11184127]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 262111, 524287, 4194271, 8454143]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b23 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 262111, 524287, 4194271]) := by
  have b15 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 262111, 524287, 4194271, 12050431, 16777183, 33554167]) := node empty (by decide +kernel)
  have b14 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 262111, 524287, 4194271, 12050431, 16777183, 24100861, 33554167]) := node empty (by decide +kernel)
  have b16 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 262111, 524287, 4194271, 12050431, 16777183]) := node (add b15 (add b14 empty)) (by decide +kernel)
  have b17 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 262111, 524287, 4194271, 12050431]) := node (add b16 empty) (by decide +kernel)
  have b18 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 262111, 524287, 4194271, 5978143]) := node empty (by decide +kernel)
  have b19 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 262111, 524287, 4194271, 9960217]) := node empty (by decide +kernel)
  have b20 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 262111, 524287, 4194271, 8096383]) := node empty (by decide +kernel)
  exact node (add b17 (add b18 (add b19 (add b20 (add b21 (add b22 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b37 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 388111]) := by
  have b29 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 388111, 524287, 1048447, 3104887]) := node empty (by decide +kernel)
  have b28 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 388111, 524287, 1048447, 2096893, 4194271, 33554167]) := node empty (by decide +kernel)
  have b30 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 388111, 524287, 1048447]) := node (add b29 (add b28 empty)) (by decide +kernel)
  have b31 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 388111, 524287, 1048573]) := node empty (by decide +kernel)
  have b26 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 388111, 524287, 776221, 4194271, 12050431, 16777183]) := node empty (by decide +kernel)
  have b27 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 388111, 524287, 776221, 4194271]) := node (add b26 empty) (by decide +kernel)
  have b32 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 388111, 524287]) := node (add b30 (add b31 (add b27 empty))) (by decide +kernel)
  exact node (add b32 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b58 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727]) := by
  have b13 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 262111, 524221, 4194271, 12050431]) := node empty (by decide +kernel)
  have b25 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 262111, 524221]) := node (add b13 empty) (by decide +kernel)
  have b24 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 262111, 524287, 3145721]) := node empty (by decide +kernel)
  have b35 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 262111]) := node (add b25 (add b23 (add b24 empty))) (by decide +kernel)
  have b33 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 524287, 699007]) := node empty (by decide +kernel)
  have b34 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 524287, 576671]) := node empty (by decide +kernel)
  have b36 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 249727, 524287]) := node (add b33 (add b34 empty)) (by decide +kernel)
  exact node (add b35 (add b36 (add b37 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b61 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 144167]) := by
  have b9 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 144167, 524287, 1048447, 4194271]) := node empty (by decide +kernel)
  have b11 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 144167, 524287, 1048447]) := node (add b9 empty) (by decide +kernel)
  have b10 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 144167, 524287, 1048573, 4194271]) := node empty (by decide +kernel)
  have b12 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 144167, 524287]) := node (add b11 (add b10 empty)) (by decide +kernel)
  exact node (add b12 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b82 : Covers (walk start0 [1471, 1951, 6007]) := by
  have b62 : Covers (walk start0 [1471, 1951, 6007, 8191, 144167]) := node empty (by decide +kernel)
  have b55 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 388111]) := node empty (by decide +kernel)
  have b56 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 196583]) := node empty (by decide +kernel)
  have b59 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 296551]) := node empty (by decide +kernel)
  have b60 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071, 195071]) := node empty (by decide +kernel)
  have b63 : Covers (walk start0 [1471, 1951, 6007, 8191, 131071]) := node (add b55 (add b56 (add b57 (add b58 (add b59 (add b60 (add b61 empty))))))) (by decide +kernel)
  have b64 : Covers (walk start0 [1471, 1951, 6007, 8191, 249727]) := node empty (by decide +kernel)
  exact node (add b62 (add b63 (add b64 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b77 : Covers (walk start0 [1471, 1951, 8191, 9011, 16381]) := by
  have b76 : Covers (walk start0 [1471, 1951, 8191, 9011, 16381, 131071, 524287]) := node empty (by decide +kernel)
  exact node (add b76 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b85 : Covers (walk start0 [1471, 1951]) := by
  have b5 : Covers (walk start0 [1471, 1951, 5503, 8191, 524287, 3995647]) := node empty (by decide +kernel)
  have b6 : Covers (walk start0 [1471, 1951, 5503, 8191, 524287]) := node (add b5 empty) (by decide +kernel)
  have b7 : Covers (walk start0 [1471, 1951, 5503, 8191, 1048447]) := node empty (by decide +kernel)
  have b8 : Covers (walk start0 [1471, 1951, 5503, 8191]) := node (add b6 (add b7 empty)) (by decide +kernel)
  have b80 : Covers (walk start0 [1471, 1951, 5503]) := node (add b8 empty) (by decide +kernel)
  have b78 : Covers (walk start0 [1471, 1951, 8191, 15607]) := node empty (by decide +kernel)
  have b79 : Covers (walk start0 [1471, 1951, 8191, 9803]) := node empty (by decide +kernel)
  exact node (add b80 (add b81 (add b82 (add b78 (add b79 (add b77 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b94 : Covers (walk start0 [761]) := by
  have b1 : Covers (walk start0 [761, 8191, 28537]) := node empty (by decide +kernel)
  have b2 : Covers (walk start0 [761, 8191, 20983]) := node empty (by decide +kernel)
  have b0 : Covers (walk start0 [761, 8191, 16381, 524287]) := node empty (by decide +kernel)
  have b3 : Covers (walk start0 [761, 8191]) := node (add b1 (add b2 (add b0 empty))) (by decide +kernel)
  exact node (add b3 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b95 : Covers (walk start0 [911]) := by
  have b4 : Covers (walk start0 [911, 3643]) := node empty (by decide +kernel)
  exact node (add b4 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b90 : Covers (walk start0 [1951, 2207]) := by
  have b89 : Covers (walk start0 [1951, 2207, 5503, 6007, 8191, 35311, 70621, 131071, 141241]) := node empty (by decide +kernel)
  exact node (add b89 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b86 : Covers (walk start0 [1523, 1951]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b96 : Covers start0 := by
  have b87 : Covers (walk start0 [1747, 1951, 5503]) := node empty (by decide +kernel)
  have b88 : Covers (walk start0 [1747, 1951, 6143]) := node empty (by decide +kernel)
  have b91 : Covers (walk start0 [1747]) := node (add b87 (add b88 empty)) (by decide +kernel)
  have b92 : Covers (walk start0 [1823]) := node empty (by decide +kernel)
  have b83 : Covers (walk start0 [1471, 2063, 6007, 8191, 31231, 131071, 262111]) := node empty (by decide +kernel)
  have b84 : Covers (walk start0 [1471, 2063]) := node (add b83 empty) (by decide +kernel)
  have b93 : Covers (walk start0 [1471]) := node (add b84 (add b85 empty)) (by decide +kernel)
  exact node (add b91 (add b92 (add b93 (add b94 (add b95 (add b90 (add b86 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b106 : Covers (walk start1 [2161]) := by
  have b101 : Covers (walk start1 [2161, 6143, 8191, 69151, 131071, 262111]) := node empty (by decide +kernel)
  have b102 : Covers (walk start1 [2161, 6143]) := node (add b101 empty) (by decide +kernel)
  have b100 : Covers (walk start1 [2161, 5503, 8191, 131071, 524287]) := node empty (by decide +kernel)
  have b103 : Covers (walk start1 [2161, 5503]) := node (add b100 empty) (by decide +kernel)
  exact node (add b102 (add b103 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b110 : Covers (walk start1 [5503]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b104 : Covers (walk start1 [3571, 5503]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b111 : Covers start1 := by
  have b97 : Covers (walk start1 [1747, 8191, 15583, 131071, 262111]) := node empty (by decide +kernel)
  have b98 : Covers (walk start1 [1747, 8191, 15583]) := node (add b97 empty) (by decide +kernel)
  have b105 : Covers (walk start1 [1747]) := node (add b98 empty) (by decide +kernel)
  have b107 : Covers (walk start1 [2063]) := node empty (by decide +kernel)
  have b108 : Covers (walk start1 [1471]) := node empty (by decide +kernel)
  have b99 : Covers (walk start1 [1823, 8191, 15583]) := node empty (by decide +kernel)
  have b109 : Covers (walk start1 [1823]) := node (add b99 empty) (by decide +kernel)
  exact node (add b105 (add b106 (add b107 (add b108 (add b109 (add b110 (add b104 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b119 : Covers (walk start2 [1471, 5503, 8191, 16381, 131071, 524287]) := by
  have b112 : Covers (walk start2 [1471, 5503, 8191, 16381, 131071, 524287, 4194271, 7995391, 16777183]) := node empty (by decide +kernel)
  have b114 : Covers (walk start2 [1471, 5503, 8191, 16381, 131071, 524287, 4194271, 7995391]) := node (add b112 empty) (by decide +kernel)
  have b115 : Covers (walk start2 [1471, 5503, 8191, 16381, 131071, 524287, 4194271, 9224191]) := node empty (by decide +kernel)
  have b116 : Covers (walk start2 [1471, 5503, 8191, 16381, 131071, 524287, 4194271, 5978143]) := node empty (by decide +kernel)
  have b113 : Covers (walk start2 [1471, 5503, 8191, 16381, 131071, 524287, 4194271, 12050431, 16777183]) := node empty (by decide +kernel)
  have b117 : Covers (walk start2 [1471, 5503, 8191, 16381, 131071, 524287, 4194271]) := node (add b114 (add b115 (add b116 (add b113 empty)))) (by decide +kernel)
  have b118 : Covers (walk start2 [1471, 5503, 8191, 16381, 131071, 524287, 7995391]) := node empty (by decide +kernel)
  exact node (add b117 (add b118 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b125 : Covers start2 := by
  have b120 : Covers (walk start2 [1471, 5503, 8191, 16381]) := node (add b119 empty) (by decide +kernel)
  have b123 : Covers (walk start2 [1471]) := node (add b120 empty) (by decide +kernel)
  have b124 : Covers (walk start2 [1747]) := node empty (by decide +kernel)
  have b121 : Covers (walk start2 [1951, 5503, 8191, 9007, 16381, 18013]) := node empty (by decide +kernel)
  have b122 : Covers (walk start2 [1951, 5503, 8191]) := node (add b121 empty) (by decide +kernel)
  exact node (add b123 (add b124 (add b122 empty))) (by decide +kernel)

theorem close2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro p hp high residue far T allowed balance st mem inv
  have whole : WindowCover.Closed [(1569690287603712,981419337065579,[751, 191, 127, 61, 43, 23, 19],751,5),
    (1018628803657728,636419729894723,[487, 191, 127, 47, 43, 23, 19],487,5),
    (1177267715702784,735737798625727,[563, 191, 127, 61, 43, 23, 19],563,6)] := (WindowCover.add b96 (WindowCover.add b111 (WindowCover.add b125 WindowCover.empty)))
  exact whole st mem p hp high residue far T allowed balance inv
end Cover191B

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := Cover191B.close2
