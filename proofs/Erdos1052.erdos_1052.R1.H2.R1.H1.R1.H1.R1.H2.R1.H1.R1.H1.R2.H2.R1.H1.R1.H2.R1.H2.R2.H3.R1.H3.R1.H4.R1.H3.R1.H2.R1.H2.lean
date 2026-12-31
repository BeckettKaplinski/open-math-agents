import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/- Reconstruct the 9 states of H2 above 151. Each path reconstructs the original state before its kernel check. -/

open private WindowCover.Covers WindowCover.Closed WindowCover.add WindowCover.empty WindowCover.node
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1

namespace Cover151A

private abbrev Covers (s : ℕ × ℕ × List ℕ × ℕ × ℕ) : Prop := WindowCover.Covers s

private theorem empty : WindowCover.Closed [] := WindowCover.empty
private theorem add : type_of% @WindowCover.add := @WindowCover.add
private theorem node : type_of% @WindowCover.node := @WindowCover.node

private abbrev CutState := ℕ × ℕ × List ℕ × ℕ × ℕ
private def advance (s : CutState) (r : ℕ) : CutState :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
   r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (base : CutState) (xs : List ℕ) : CutState := xs.foldl advance base

private def start0 : CutState := (169771467276288, 106086939878401, [1951, 151, 127, 47, 43, 23], 1951, 4)
private def start1 : CutState := (66273492860928, 41379887876711, [761, 151, 61, 47, 43, 23], 761, 5)
private def start2 : CutState := (157595234992128, 98474345525261, [1811, 127, 61, 47, 43, 23], 1811, 5)
private def start3 : CutState := (89756226551808, 56061319843481, [1031, 151, 127, 61, 47, 23], 1031, 5)
private def start4 : CutState := (96018288869376, 59976368367953, [1103, 151, 127, 61, 47, 43], 1103, 5)
private def start5 : CutState := (100192997081088, 62586400717601, [1151, 151, 127, 61, 47, 43, 23], 1151, 6)
private def start6 : CutState := (65403761983488, 40836131137201, [751, 151, 127, 61, 43, 23], 751, 4)
private def start7 : CutState := (188035815702528, 117505831408111, [2161, 151, 127, 61, 43], 2161, 4)
private def start8 : CutState := (95496450342912, 59650114324247, [1097, 151, 127, 47, 43, 23], 1097, 6)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b54 : Covers (walk start0 [2207, 5503, 8191, 15607]) := by
  have b53 : Covers (walk start0 [2207, 5503, 8191, 15607, 28387]) := node empty (by decide +kernel)
  have b50 : Covers (walk start0 [2207, 5503, 8191, 15607, 16381, 35311, 70621, 131071, 499423, 524287, 1397761]) := node empty (by decide +kernel)
  have b51 : Covers (walk start0 [2207, 5503, 8191, 15607, 16381, 35311, 70621, 131071, 499423, 524287, 1048573]) := node empty (by decide +kernel)
  have b52 : Covers (walk start0 [2207, 5503, 8191, 15607, 16381, 35311, 70621, 131071]) := node (add b50 (add b51 empty)) (by decide +kernel)
  exact node (add b53 (add b52 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b41 : Covers (walk start0 [2207, 4831, 8191, 9661, 35311]) := by
  have b38 : Covers (walk start0 [2207, 4831, 8191, 9661, 35311, 131071, 249727]) := node empty (by decide +kernel)
  have b39 : Covers (walk start0 [2207, 4831, 8191, 9661, 35311, 131071]) := node (add b38 empty) (by decide +kernel)
  have b40 : Covers (walk start0 [2207, 4831, 8191, 9661, 35311, 115931]) := node empty (by decide +kernel)
  have b35 : Covers (walk start0 [2207, 4831, 8191, 9661, 35311, 70621, 131071, 524287]) := node empty (by decide +kernel)
  have b36 : Covers (walk start0 [2207, 4831, 8191, 9661, 35311, 70621, 131071]) := node (add b35 empty) (by decide +kernel)
  have b37 : Covers (walk start0 [2207, 4831, 8191, 9661, 35311, 70621, 249727]) := node empty (by decide +kernel)
  exact node (add b39 (add b40 (add b36 (add b37 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b46 : Covers (walk start0 [2207, 4831, 8191]) := by
  have b44 : Covers (walk start0 [2207, 4831, 8191, 16381]) := node empty (by decide +kernel)
  have b42 : Covers (walk start0 [2207, 4831, 8191, 15607, 33023]) := node empty (by decide +kernel)
  have b43 : Covers (walk start0 [2207, 4831, 8191, 15607, 16381]) := node empty (by decide +kernel)
  have b45 : Covers (walk start0 [2207, 4831, 8191, 15607]) := node (add b42 (add b43 empty)) (by decide +kernel)
  exact node (add b44 (add b45 (add b41 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b47 : Covers (walk start0 [2207, 4831, 6143]) := by
  have b34 : Covers (walk start0 [2207, 4831, 6143, 15607]) := node empty (by decide +kernel)
  exact node (add b34 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b57 : Covers (walk start0 [2207, 6143, 8191, 15607]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b68 : Covers (walk start0 [2207]) := by
  have b49 : Covers (walk start0 [2207, 5503, 6143, 8191, 131071, 262111]) := node empty (by decide +kernel)
  have b48 : Covers (walk start0 [2207, 5503, 6143, 8191, 131071, 249727, 262111]) := node empty (by decide +kernel)
  have b55 : Covers (walk start0 [2207, 5503, 6143]) := node (add b49 (add b48 empty)) (by decide +kernel)
  have b56 : Covers (walk start0 [2207, 5503, 7247]) := node empty (by decide +kernel)
  have b58 : Covers (walk start0 [2207, 5503]) := node (add b55 (add b56 (add b54 empty))) (by decide +kernel)
  have b59 : Covers (walk start0 [2207, 4127]) := node empty (by decide +kernel)
  have b60 : Covers (walk start0 [2207, 3623]) := node empty (by decide +kernel)
  exact node (add b58 (add b59 (add b60 (add b46 (add b47 (add b57 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b33 : Covers (walk start0 [2161, 5503]) := by
  have b28 : Covers (walk start0 [2161, 5503, 7247, 8191, 69151, 131071, 249727]) := node empty (by decide +kernel)
  have b29 : Covers (walk start0 [2161, 5503, 7247]) := node (add b28 empty) (by decide +kernel)
  have b26 : Covers (walk start0 [2161, 5503, 6143, 8191, 262111]) := node empty (by decide +kernel)
  have b27 : Covers (walk start0 [2161, 5503, 6143, 8191]) := node (add b26 empty) (by decide +kernel)
  exact node (add b29 (add b27 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b25 : Covers (walk start0 [2161, 4831, 8191]) := by
  have b18 : Covers (walk start0 [2161, 4831, 8191, 9661, 33023]) := node empty (by decide +kernel)
  have b19 : Covers (walk start0 [2161, 4831, 8191, 9661, 66047]) := node empty (by decide +kernel)
  have b17 : Covers (walk start0 [2161, 4831, 8191, 9661, 69151, 115931]) := node empty (by decide +kernel)
  have b23 : Covers (walk start0 [2161, 4831, 8191, 9661]) := node (add b18 (add b19 (add b17 empty))) (by decide +kernel)
  have b20 : Covers (walk start0 [2161, 4831, 8191, 15607, 16381, 131071, 154591, 499423, 524287, 699007]) := node empty (by decide +kernel)
  have b21 : Covers (walk start0 [2161, 4831, 8191, 15607, 16381, 131071, 154591, 499423]) := node (add b20 empty) (by decide +kernel)
  have b22 : Covers (walk start0 [2161, 4831, 8191, 15607, 16381]) := node (add b21 empty) (by decide +kernel)
  exact node (add b23 (add b22 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b69 : Covers (walk start0 [2161]) := by
  have b16 : Covers (walk start0 [2161, 3623, 8191, 15607]) := node empty (by decide +kernel)
  have b14 : Covers (walk start0 [2161, 3623, 8191, 16381, 131071, 231871, 463741, 524287, 14839711]) := node empty (by decide +kernel)
  have b15 : Covers (walk start0 [2161, 3623, 8191, 16381, 131071, 231871, 463741]) := node (add b14 empty) (by decide +kernel)
  have b31 : Covers (walk start0 [2161, 3623]) := node (add b16 (add b15 empty)) (by decide +kernel)
  have b32 : Covers (walk start0 [2161, 4127]) := node empty (by decide +kernel)
  have b24 : Covers (walk start0 [2161, 4831, 6143]) := node empty (by decide +kernel)
  have b30 : Covers (walk start0 [2161, 6143, 8191]) := node empty (by decide +kernel)
  exact node (add b31 (add b32 (add b33 (add b24 (add b25 (add b30 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b12 : Covers (walk start0 [2063, 6143]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b1 : Covers (walk start0 [2063, 4831, 8191, 9661, 94207, 131071, 524287]) := by
  have b0 : Covers (walk start0 [2063, 4831, 8191, 9661, 94207, 131071, 524287, 2112511, 16777183]) := node empty (by decide +kernel)
  exact node (add b0 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b8 : Covers (walk start0 [2063, 4831, 8191, 9661]) := by
  have b6 : Covers (walk start0 [2063, 4831, 8191, 9661, 115931]) := node empty (by decide +kernel)
  have b2 : Covers (walk start0 [2063, 4831, 8191, 9661, 131071, 249727, 262111, 524221]) := node empty (by decide +kernel)
  have b3 : Covers (walk start0 [2063, 4831, 8191, 9661, 131071, 249727]) := node (add b2 empty) (by decide +kernel)
  have b4 : Covers (walk start0 [2063, 4831, 8191, 9661, 131071, 262111]) := node empty (by decide +kernel)
  have b5 : Covers (walk start0 [2063, 4831, 8191, 9661, 131071, 141311]) := node empty (by decide +kernel)
  have b7 : Covers (walk start0 [2063, 4831, 8191, 9661, 131071]) := node (add b3 (add b4 (add b5 empty))) (by decide +kernel)
  exact node (add b6 (add b7 (add b1 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b13 : Covers (walk start0 [2063, 4831]) := by
  have b11 : Covers (walk start0 [2063, 4831, 6143]) := node empty (by decide +kernel)
  have b9 : Covers (walk start0 [2063, 4831, 8191, 8831]) := node empty (by decide +kernel)
  have b10 : Covers (walk start0 [2063, 4831, 8191, 15607]) := node empty (by decide +kernel)
  exact node (add b11 (add b8 (add b9 (add b10 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b70 : Covers start0 := by
  have b63 : Covers (walk start0 [4831, 5503, 6143, 8191, 8831, 16381]) := node empty (by decide +kernel)
  have b64 : Covers (walk start0 [4831, 5503, 6143, 8191, 8831]) := node (add b63 empty) (by decide +kernel)
  have b62 : Covers (walk start0 [4831, 5503, 6143, 8191, 8647, 15607]) := node empty (by decide +kernel)
  have b65 : Covers (walk start0 [4831, 5503, 6143, 8191, 8647]) := node (add b62 empty) (by decide +kernel)
  have b66 : Covers (walk start0 [4831]) := node (add b64 (add b65 empty)) (by decide +kernel)
  have b61 : Covers (walk start0 [3623, 5503, 6143, 8191, 8647, 17293]) := node empty (by decide +kernel)
  have b67 : Covers (walk start0 [3623]) := node (add b61 empty) (by decide +kernel)
  exact node (add b66 (add b67 (add b68 (add b69 (add b12 (add b13 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b79 : Covers (walk start1 [8191, 131071, 262111, 499711]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b88 : Covers (walk start1 [8191, 131071, 262111]) := by
  have b77 : Covers (walk start1 [8191, 131071, 262111, 524221]) := node empty (by decide +kernel)
  have b73 : Covers (walk start1 [8191, 131071, 262111, 524287, 1048573, 1816831]) := node empty (by decide +kernel)
  have b74 : Covers (walk start1 [8191, 131071, 262111, 524287, 1048573]) := node (add b73 empty) (by decide +kernel)
  have b72 : Covers (walk start1 [8191, 131071, 262111, 524287, 770047, 4194271]) := node empty (by decide +kernel)
  have b75 : Covers (walk start1 [8191, 131071, 262111, 524287, 770047]) := node (add b72 empty) (by decide +kernel)
  have b76 : Covers (walk start1 [8191, 131071, 262111, 524287, 786431]) := node empty (by decide +kernel)
  have b78 : Covers (walk start1 [8191, 131071, 262111, 524287]) := node (add b74 (add b75 (add b76 empty))) (by decide +kernel)
  exact node (add b77 (add b78 (add b79 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b89 : Covers (walk start1 [8191, 131071, 185683]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b90 : Covers (walk start1 [8191, 131071, 292223]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b91 : Covers (walk start1 [8191, 131071, 374783]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b92 : Covers (walk start1 [8191, 131071, 183487]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b93 : Covers (walk start1 [8191, 131071, 196337]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b94 : Covers (walk start1 [8191, 131071, 335743]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b95 : Covers (walk start1 [8191, 131071, 359167]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b80 : Covers (walk start1 [8191, 131071, 294751, 524287]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b96 : Covers (walk start1 [8191, 131071]) := by
  have b85 : Covers (walk start1 [8191, 131071, 524287]) := node empty (by decide +kernel)
  have b81 : Covers (walk start1 [8191, 131071, 499711, 524287, 770047]) := node empty (by decide +kernel)
  have b82 : Covers (walk start1 [8191, 131071, 499711, 524287, 786431]) := node empty (by decide +kernel)
  have b83 : Covers (walk start1 [8191, 131071, 499711, 524287, 1048447]) := node empty (by decide +kernel)
  have b84 : Covers (walk start1 [8191, 131071, 499711, 524287, 889087]) := node empty (by decide +kernel)
  have b86 : Covers (walk start1 [8191, 131071, 499711]) := node (add b81 (add b82 (add b83 (add b84 empty)))) (by decide +kernel)
  have b87 : Covers (walk start1 [8191, 131071, 196583]) := node empty (by decide +kernel)
  exact node (add b85 (add b86 (add b87 (add b88 (add b89 (add b90 (add b91 (add b92 (add b93 (add b94 (add b95 (add b80 empty)))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b100 : Covers start1 := by
  have b71 : Covers (walk start1 [8191, 94207, 524287]) := node empty (by decide +kernel)
  have b97 : Covers (walk start1 [8191, 94207]) := node (add b71 empty) (by decide +kernel)
  have b98 : Covers (walk start1 [8191, 262111]) := node empty (by decide +kernel)
  have b99 : Covers (walk start1 [8191]) := node (add b96 (add b97 (add b98 empty))) (by decide +kernel)
  exact node (add b99 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b109 : Covers (walk start2 [1951, 5503, 8191, 16381, 115903]) := by
  have b106 : Covers (walk start2 [1951, 5503, 8191, 16381, 115903, 131071, 524287, 770047]) := node empty (by decide +kernel)
  have b107 : Covers (walk start2 [1951, 5503, 8191, 16381, 115903, 131071, 524287]) := node (add b106 empty) (by decide +kernel)
  exact node (add b107 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b111 : Covers (walk start2 [1951, 5503, 8191]) := by
  have b102 : Covers (walk start2 [1951, 5503, 8191, 15607, 131071, 262111, 524221]) := node empty (by decide +kernel)
  have b101 : Covers (walk start2 [1951, 5503, 8191, 15607, 131071, 262111, 499423, 524287]) := node empty (by decide +kernel)
  have b103 : Covers (walk start2 [1951, 5503, 8191, 15607, 131071, 262111]) := node (add b102 (add b101 empty)) (by decide +kernel)
  have b104 : Covers (walk start2 [1951, 5503, 8191, 15607, 131071]) := node (add b103 empty) (by decide +kernel)
  have b105 : Covers (walk start2 [1951, 5503, 8191, 15607, 115903]) := node empty (by decide +kernel)
  have b110 : Covers (walk start2 [1951, 5503, 8191, 15607]) := node (add b104 (add b105 empty)) (by decide +kernel)
  have b108 : Covers (walk start2 [1951, 5503, 8191, 16381, 94207]) := node empty (by decide +kernel)
  exact node (add b110 (add b108 (add b109 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b119 : Covers start2 := by
  have b117 : Covers (walk start2 [2161]) := node empty (by decide +kernel)
  have b114 : Covers (walk start2 [1951, 6143]) := node empty (by decide +kernel)
  have b112 : Covers (walk start2 [1951, 7243, 8191, 15607]) := node empty (by decide +kernel)
  have b113 : Covers (walk start2 [1951, 7243, 8191, 8647]) := node empty (by decide +kernel)
  have b115 : Covers (walk start2 [1951, 7243]) := node (add b112 (add b113 empty)) (by decide +kernel)
  have b116 : Covers (walk start2 [1951, 8191]) := node empty (by decide +kernel)
  have b118 : Covers (walk start2 [1951]) := node (add b114 (add b115 (add b116 (add b111 empty)))) (by decide +kernel)
  exact node (add b117 (add b118 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b127 : Covers (walk start3 [4831, 8191, 15493]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b128 : Covers (walk start3 [4831]) := by
  have b120 : Covers (walk start3 [4831, 8191, 8647, 65983, 131071, 154591, 499711]) := node empty (by decide +kernel)
  have b124 : Covers (walk start3 [4831, 8191, 8647]) := node (add b120 empty) (by decide +kernel)
  have b121 : Covers (walk start3 [4831, 8191, 9661, 65983]) := node empty (by decide +kernel)
  have b122 : Covers (walk start3 [4831, 8191, 9661, 31231]) := node empty (by decide +kernel)
  have b123 : Covers (walk start3 [4831, 8191, 9661, 35327]) := node empty (by decide +kernel)
  have b125 : Covers (walk start3 [4831, 8191, 9661]) := node (add b121 (add b122 (add b123 empty))) (by decide +kernel)
  have b126 : Covers (walk start3 [4831, 8191, 8831]) := node empty (by decide +kernel)
  exact node (add b124 (add b125 (add b126 (add b127 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b130 : Covers start3 := by
  have b129 : Covers (walk start3 [3623]) := node empty (by decide +kernel)
  exact node (add b128 (add b129 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b136 : Covers start4 := by
  have b135 : Covers (walk start4 [5503]) := node empty (by decide +kernel)
  have b132 : Covers (walk start4 [4831, 6143, 8191, 24571, 131071]) := node empty (by decide +kernel)
  have b133 : Covers (walk start4 [4831, 6143]) := node (add b132 empty) (by decide +kernel)
  have b131 : Covers (walk start4 [4831, 5503, 8191, 103681]) := node empty (by decide +kernel)
  have b134 : Covers (walk start4 [4831, 5503]) := node (add b131 empty) (by decide +kernel)
  exact node (add b135 (add b133 (add b134 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b141 : Covers start5 := by
  have b138 : Covers (walk start5 [4831, 5503, 8191, 16381, 131071]) := node empty (by decide +kernel)
  have b139 : Covers (walk start5 [4831, 8191, 8647]) := node empty (by decide +kernel)
  have b140 : Covers (walk start5 [4831]) := node (add b138 (add b139 empty)) (by decide +kernel)
  have b137 : Covers (walk start5 [4603, 4831]) := node empty (by decide +kernel)
  exact node (add b140 (add b137 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b143 : Covers start6 := by
  have b142 : Covers (walk start6 [9011]) := node empty (by decide +kernel)
  exact node (add b142 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b144 : Covers start7 := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b145 : Covers start8 := by
  exact node empty (by decide +kernel)

theorem close2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro p hp high residue far T allowed balance st mem inv
  have whole : WindowCover.Closed [(169771467276288,106086939878401,[1951, 151, 127, 47, 43, 23],1951,4),
    (66273492860928,41379887876711,[761, 151, 61, 47, 43, 23],761,5),
    (157595234992128,98474345525261,[1811, 127, 61, 47, 43, 23],1811,5),
    (89756226551808,56061319843481,[1031, 151, 127, 61, 47, 23],1031,5),
    (96018288869376,59976368367953,[1103, 151, 127, 61, 47, 43],1103,5),
    (100192997081088,62586400717601,[1151, 151, 127, 61, 47, 43, 23],1151,6),
    (65403761983488,40836131137201,[751, 151, 127, 61, 43, 23],751,4),
    (188035815702528,117505831408111,[2161, 151, 127, 61, 43],2161,4),
    (95496450342912,59650114324247,[1097, 151, 127, 47, 43, 23],1097,6)] := (WindowCover.add b70 (WindowCover.add b100 (WindowCover.add b119 (WindowCover.add b130 (WindowCover.add b136 (WindowCover.add b141 (WindowCover.add b143 (WindowCover.add b144 (WindowCover.add b145 WindowCover.empty)))))))))
  exact whole st mem p hp high residue far T allowed balance inv
end Cover151A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := Cover151A.close2
