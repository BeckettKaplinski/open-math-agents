import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/- Reconstruct the 3 states of H1 above 151. Each path reconstructs the original state before its kernel check. -/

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

private def start0 : CutState := (128024385159168, 79986616381921, [1471, 151, 127, 61, 47, 43], 1471, 4)
private def start1 : CutState := (132546985721856, 82814151427373, [1523, 151, 61, 47, 43, 23], 1523, 5)
private def start2 : CutState := (179512453103616, 112177015360913, [2063, 151, 127, 61, 47, 23], 2063, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b83 : Covers (walk start0 [4831, 5503, 6143, 8191, 16381]) := by
  have b74 : Covers (walk start0 [4831, 5503, 6143, 8191, 16381, 36857]) := node empty (by decide +kernel)
  have b75 : Covers (walk start0 [4831, 5503, 6143, 8191, 16381, 31231]) := node empty (by decide +kernel)
  have b71 : Covers (walk start0 [4831, 5503, 6143, 8191, 16381, 70607, 131071, 154591, 282427, 524287, 1048573]) := node empty (by decide +kernel)
  have b72 : Covers (walk start0 [4831, 5503, 6143, 8191, 16381, 70607, 131071, 154591, 282427, 524287, 1236727]) := node empty (by decide +kernel)
  have b73 : Covers (walk start0 [4831, 5503, 6143, 8191, 16381, 70607, 131071, 154591, 282427]) := node (add b71 (add b72 empty)) (by decide +kernel)
  exact node (add b74 (add b75 (add b73 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b84 : Covers (walk start0 [4831, 5503, 6143, 8191, 11467]) := by
  have b70 : Covers (walk start0 [4831, 5503, 6143, 8191, 11467, 131071]) := node empty (by decide +kernel)
  exact node (add b70 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b85 : Covers (walk start0 [4831, 5503, 6143, 8191]) := by
  have b77 : Covers (walk start0 [4831, 5503, 6143, 8191, 24571, 31231, 131071, 154591, 262111, 524221, 524287, 786271]) := node empty (by decide +kernel)
  have b76 : Covers (walk start0 [4831, 5503, 6143, 8191, 24571, 31231, 131071, 154591, 262111, 524221, 524287, 770047, 786271]) := node empty (by decide +kernel)
  have b78 : Covers (walk start0 [4831, 5503, 6143, 8191, 24571, 31231, 131071, 154591, 262111, 524221, 524287, 770047]) := node (add b76 empty) (by decide +kernel)
  have b79 : Covers (walk start0 [4831, 5503, 6143, 8191, 24571, 31231, 131071, 154591, 262111, 524221]) := node (add b77 (add b78 empty)) (by decide +kernel)
  have b80 : Covers (walk start0 [4831, 5503, 6143, 8191, 24571, 31231, 131071, 154591, 262111, 524287]) := node empty (by decide +kernel)
  have b81 : Covers (walk start0 [4831, 5503, 6143, 8191, 24571, 31231, 131071, 154591]) := node (add b79 (add b80 empty)) (by decide +kernel)
  have b82 : Covers (walk start0 [4831, 5503, 6143, 8191, 24571]) := node (add b81 empty) (by decide +kernel)
  exact node (add b82 (add b83 (add b84 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b90 : Covers (walk start0 [1811]) := by
  have b0 : Covers (walk start0 [1811, 8191, 16381, 70607]) := node empty (by decide +kernel)
  have b1 : Covers (walk start0 [1811, 8191, 16381]) := node (add b0 empty) (by decide +kernel)
  have b2 : Covers (walk start0 [1811, 8191]) := node (add b1 empty) (by decide +kernel)
  exact node (add b2 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b11 : Covers (walk start0 [1951, 5503, 15607, 131071]) := by
  have b9 : Covers (walk start0 [1951, 5503, 15607, 131071, 524287, 770047]) := node empty (by decide +kernel)
  have b10 : Covers (walk start0 [1951, 5503, 15607, 131071, 524287]) := node (add b9 empty) (by decide +kernel)
  have b6 : Covers (walk start0 [1951, 5503, 15607, 131071, 499423, 524287, 1816831]) := node empty (by decide +kernel)
  have b5 : Covers (walk start0 [1951, 5503, 15607, 131071, 499423, 524287, 1048573, 67108351]) := node empty (by decide +kernel)
  have b4 : Covers (walk start0 [1951, 5503, 15607, 131071, 499423, 524287, 1048573, 63926143, 283185151]) := node empty (by decide +kernel)
  have b7 : Covers (walk start0 [1951, 5503, 15607, 131071, 499423, 524287, 1048573]) := node (add b5 (add b4 empty)) (by decide +kernel)
  have b8 : Covers (walk start0 [1951, 5503, 15607, 131071, 499423, 524287]) := node (add b6 (add b7 empty)) (by decide +kernel)
  exact node (add b10 (add b8 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 499423, 927743]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b20 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 499423, 699007]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b43 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 499423]) := by
  have b12 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 499423, 770047, 12050431]) := node empty (by decide +kernel)
  have b15 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 499423, 770047]) := node (add b12 empty) (by decide +kernel)
  have b13 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 499423, 786431, 12050431]) := node empty (by decide +kernel)
  have b14 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 499423, 786431, 5978143]) := node empty (by decide +kernel)
  have b16 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 499423, 786431]) := node (add b13 (add b14 empty)) (by decide +kernel)
  have b17 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 499423, 1816831]) := node empty (by decide +kernel)
  have b18 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 499423, 1155071]) := node empty (by decide +kernel)
  exact node (add b15 (add b16 (add b17 (add b18 (add b19 (add b20 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b37 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 786431]) := by
  have b27 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 786431, 4194271]) := node empty (by decide +kernel)
  have b28 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 786431, 12050431]) := node empty (by decide +kernel)
  exact node (add b27 (add b28 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b38 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 1048573]) := by
  have b31 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 1048573, 2097023]) := node empty (by decide +kernel)
  have b29 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 1048573, 4194271, 6291437]) := node empty (by decide +kernel)
  have b30 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 1048573, 4194271, 5978143]) := node empty (by decide +kernel)
  have b32 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 1048573, 4194271]) := node (add b29 (add b30 empty)) (by decide +kernel)
  have b33 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 1048573, 3079627]) := node empty (by decide +kernel)
  have b34 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 1048573, 2069503]) := node empty (by decide +kernel)
  exact node (add b31 (add b32 (add b33 (add b34 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b39 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 1155071]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b40 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 699007]) := by
  have b21 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 699007, 16777183]) := node empty (by decide +kernel)
  exact node (add b21 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b41 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 829643]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b42 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 927743]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b44 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287]) := by
  have b23 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 770047, 12050431, 16777183]) := node empty (by decide +kernel)
  have b24 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 770047, 12050431]) := node (add b23 empty) (by decide +kernel)
  have b22 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 770047, 4194271, 79152991]) := node empty (by decide +kernel)
  have b25 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 770047, 4194271]) := node (add b22 empty) (by decide +kernel)
  have b26 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 770047, 5978143]) := node empty (by decide +kernel)
  have b35 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 770047]) := node (add b24 (add b25 (add b26 empty))) (by decide +kernel)
  have b36 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 524287, 780287]) := node empty (by decide +kernel)
  exact node (add b35 (add b36 (add b37 (add b38 (add b39 (add b40 (add b41 (add b42 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b58 : Covers (walk start0 [1951, 8191, 15607, 18047]) := by
  have b49 : Covers (walk start0 [1951, 8191, 15607, 18047, 131071, 262111, 499423, 524287, 1048573]) := node empty (by decide +kernel)
  have b50 : Covers (walk start0 [1951, 8191, 15607, 18047, 131071, 262111]) := node (add b49 empty) (by decide +kernel)
  have b51 : Covers (walk start0 [1951, 8191, 15607, 18047, 131071, 288751]) := node empty (by decide +kernel)
  exact node (add b50 (add b51 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b56 : Covers (walk start0 [1951, 8191, 15607, 28387, 56773]) := by
  have b52 : Covers (walk start0 [1951, 8191, 15607, 28387, 56773, 131071, 262111, 454183]) := node empty (by decide +kernel)
  have b53 : Covers (walk start0 [1951, 8191, 15607, 28387, 56773, 131071, 262111]) := node (add b52 empty) (by decide +kernel)
  have b54 : Covers (walk start0 [1951, 8191, 15607, 28387, 56773, 131071, 196583]) := node empty (by decide +kernel)
  have b55 : Covers (walk start0 [1951, 8191, 15607, 28387, 56773, 131071]) := node (add b53 (add b54 empty)) (by decide +kernel)
  exact node (add b55 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b60 : Covers (walk start0 [1951, 8191, 15607]) := by
  have b45 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071, 528383]) := node empty (by decide +kernel)
  have b46 : Covers (walk start0 [1951, 8191, 15607, 16381, 131071]) := node (add b43 (add b44 (add b45 empty))) (by decide +kernel)
  have b47 : Covers (walk start0 [1951, 8191, 15607, 16381, 144383]) := node empty (by decide +kernel)
  have b48 : Covers (walk start0 [1951, 8191, 15607, 16381, 195071]) := node empty (by decide +kernel)
  have b57 : Covers (walk start0 [1951, 8191, 15607, 16381]) := node (add b46 (add b47 (add b48 empty))) (by decide +kernel)
  exact node (add b57 (add b58 (add b56 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b91 : Covers (walk start0 [1951]) := by
  have b61 : Covers (walk start0 [1951, 6143]) := node empty (by decide +kernel)
  have b62 : Covers (walk start0 [1951, 4127]) := node empty (by decide +kernel)
  have b63 : Covers (walk start0 [1951, 5503]) := node (add b11 empty) (by decide +kernel)
  have b3 : Covers (walk start0 [1951, 4831, 33023, 131071, 154591]) := node empty (by decide +kernel)
  have b64 : Covers (walk start0 [1951, 4831]) := node (add b3 empty) (by decide +kernel)
  have b59 : Covers (walk start0 [1951, 8191, 16381, 28387]) := node empty (by decide +kernel)
  exact node (add b61 (add b62 (add b63 (add b64 (add b60 (add b59 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b69 : Covers (walk start0 [2927, 4831]) := by
  have b66 : Covers (walk start0 [2927, 4831, 8191, 16381, 46831, 131071, 154591, 524287, 1236727]) := node empty (by decide +kernel)
  have b67 : Covers (walk start0 [2927, 4831, 8191, 16381, 46831, 131071, 154591, 524287]) := node (add b66 empty) (by decide +kernel)
  have b68 : Covers (walk start0 [2927, 4831, 8191]) := node (add b67 empty) (by decide +kernel)
  exact node (add b68 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b93 : Covers start0 := by
  have b87 : Covers (walk start0 [4127]) := node empty (by decide +kernel)
  have b65 : Covers (walk start0 [2063, 8191]) := node empty (by decide +kernel)
  have b88 : Covers (walk start0 [2063]) := node (add b65 empty) (by decide +kernel)
  have b86 : Covers (walk start0 [4831, 6143]) := node empty (by decide +kernel)
  have b89 : Covers (walk start0 [4831]) := node (add b86 (add b85 empty)) (by decide +kernel)
  have b92 : Covers (walk start0 [3623]) := node empty (by decide +kernel)
  exact node (add b87 (add b88 (add b89 (add b90 (add b91 (add b92 (add b69 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b133 : Covers (walk start1 [1951]) := by
  have b94 : Covers (walk start1 [1951, 8191, 15607]) := node empty (by decide +kernel)
  have b95 : Covers (walk start1 [1951, 8191]) := node (add b94 empty) (by decide +kernel)
  have b96 : Covers (walk start1 [1951, 4831]) := node empty (by decide +kernel)
  have b97 : Covers (walk start1 [1951, 6091]) := node empty (by decide +kernel)
  exact node (add b95 (add b96 (add b97 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b134 : Covers (walk start1 [2207]) := by
  have b105 : Covers (walk start1 [2207, 4831]) := node empty (by decide +kernel)
  have b103 : Covers (walk start1 [2207, 6091, 8191, 35311, 70621, 131071, 524287]) := node empty (by decide +kernel)
  have b104 : Covers (walk start1 [2207, 6091, 8191, 35311, 70621]) := node (add b103 empty) (by decide +kernel)
  have b106 : Covers (walk start1 [2207, 6091]) := node (add b104 empty) (by decide +kernel)
  exact node (add b105 (add b106 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b114 : Covers (walk start1 [4831, 5503, 6091, 8191, 9661, 131071]) := by
  have b107 : Covers (walk start1 [4831, 5503, 6091, 8191, 9661, 131071, 194911, 524287]) := node empty (by decide +kernel)
  have b111 : Covers (walk start1 [4831, 5503, 6091, 8191, 9661, 131071, 194911]) := node (add b107 empty) (by decide +kernel)
  have b109 : Covers (walk start1 [4831, 5503, 6091, 8191, 9661, 131071, 262111, 524287]) := node empty (by decide +kernel)
  have b110 : Covers (walk start1 [4831, 5503, 6091, 8191, 9661, 131071, 262111, 499711]) := node empty (by decide +kernel)
  have b108 : Covers (walk start1 [4831, 5503, 6091, 8191, 9661, 131071, 262111, 524221, 524287, 7995391]) := node empty (by decide +kernel)
  have b112 : Covers (walk start1 [4831, 5503, 6091, 8191, 9661, 131071, 262111]) := node (add b109 (add b110 (add b108 empty))) (by decide +kernel)
  have b113 : Covers (walk start1 [4831, 5503, 6091, 8191, 9661, 131071, 499711]) := node empty (by decide +kernel)
  exact node (add b111 (add b112 (add b113 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b123 : Covers (walk start1 [4831, 5503, 6091]) := by
  have b115 : Covers (walk start1 [4831, 5503, 6091, 8191, 9661, 94207]) := node empty (by decide +kernel)
  have b117 : Covers (walk start1 [4831, 5503, 6091, 8191, 9661]) := node (add b114 (add b115 empty)) (by decide +kernel)
  have b116 : Covers (walk start1 [4831, 5503, 6091, 8191, 16381, 31231]) := node empty (by decide +kernel)
  have b118 : Covers (walk start1 [4831, 5503, 6091, 8191, 16381]) := node (add b116 empty) (by decide +kernel)
  exact node (add b117 (add b118 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b124 : Covers (walk start1 [4831, 5503, 6143]) := by
  have b122 : Covers (walk start1 [4831, 5503, 6143, 8191, 9661]) := node empty (by decide +kernel)
  have b120 : Covers (walk start1 [4831, 5503, 6143, 8191, 16381, 24571, 131071, 154591, 524287, 770047]) := node empty (by decide +kernel)
  have b119 : Covers (walk start1 [4831, 5503, 6143, 8191, 16381, 24571, 131071, 154591, 524287, 786271, 1048573]) := node empty (by decide +kernel)
  have b121 : Covers (walk start1 [4831, 5503, 6143, 8191, 16381, 24571, 131071, 154591, 524287]) := node (add b120 (add b119 empty)) (by decide +kernel)
  exact node (add b122 (add b121 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b135 : Covers (walk start1 [4831]) := by
  have b130 : Covers (walk start1 [4831, 6091, 8191]) := node empty (by decide +kernel)
  have b125 : Covers (walk start1 [4831, 6091, 6143, 8191, 8647, 131071, 154591, 194911]) := node empty (by decide +kernel)
  have b128 : Covers (walk start1 [4831, 6091, 6143, 8191, 8647]) := node (add b125 empty) (by decide +kernel)
  have b127 : Covers (walk start1 [4831, 6091, 6143, 8191, 16381, 24571]) := node empty (by decide +kernel)
  have b129 : Covers (walk start1 [4831, 6091, 6143, 8191, 16381]) := node (add b127 empty) (by decide +kernel)
  have b126 : Covers (walk start1 [4831, 6091, 6143, 8191, 15823, 24571]) := node empty (by decide +kernel)
  have b131 : Covers (walk start1 [4831, 6091]) := node (add b130 (add b128 (add b129 (add b126 empty)))) (by decide +kernel)
  exact node (add b131 (add b123 (add b124 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b137 : Covers (walk start1 [2161]) := by
  have b101 : Covers (walk start1 [2161, 6091]) := node empty (by decide +kernel)
  have b100 : Covers (walk start1 [2161, 5503, 8191, 69151, 131071, 524287]) := node empty (by decide +kernel)
  have b102 : Covers (walk start1 [2161, 5503]) := node (add b100 empty) (by decide +kernel)
  exact node (add b101 (add b102 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b140 : Covers start1 := by
  have b99 : Covers (walk start1 [2063, 6091, 8191, 94207]) := node empty (by decide +kernel)
  have b98 : Covers (walk start1 [2063, 6091, 8191, 131071, 194911]) := node empty (by decide +kernel)
  have b132 : Covers (walk start1 [2063]) := node (add b99 (add b98 empty)) (by decide +kernel)
  have b136 : Covers (walk start1 [3623]) := node empty (by decide +kernel)
  have b138 : Covers (walk start1 [5503]) := node empty (by decide +kernel)
  have b139 : Covers (walk start1 [4127]) := node empty (by decide +kernel)
  exact node (add b132 (add b133 (add b134 (add b135 (add b136 (add b137 (add b138 (add b139 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b143 : Covers start2 := by
  have b142 : Covers (walk start2 [2161, 4831, 8191]) := node empty (by decide +kernel)
  have b141 : Covers (walk start2 [2161, 4831, 6143, 8191, 131071]) := node empty (by decide +kernel)
  exact node (add b142 (add b141 empty)) (by decide +kernel)

theorem close1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro p hp high residue far T allowed balance st mem inv
  have whole : WindowCover.Closed [(128024385159168,79986616381921,[1471, 151, 127, 61, 47, 43],1471,4),
    (132546985721856,82814151427373,[1523, 151, 61, 47, 43, 23],1523,5),
    (179512453103616,112177015360913,[2063, 151, 127, 61, 47, 23],2063,5)] := (WindowCover.add b93 (WindowCover.add b140 (WindowCover.add b143 WindowCover.empty)))
  exact whole st mem p hp high residue far T allowed balance inv
end Cover151A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := Cover151A.close1
