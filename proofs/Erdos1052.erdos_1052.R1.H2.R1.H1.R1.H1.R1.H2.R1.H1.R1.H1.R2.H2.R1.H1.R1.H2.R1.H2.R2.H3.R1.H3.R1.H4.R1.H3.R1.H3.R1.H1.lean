import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Five initial states above 191. Each path reconstructs the original state before its kernel check. -/

open private WindowCover.Covers WindowCover.Closed WindowCover.add WindowCover.empty WindowCover.node
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1

namespace Window191

private abbrev Covers (s : ℕ × ℕ × List ℕ × ℕ × ℕ) : Prop := WindowCover.Covers s

private theorem empty : WindowCover.Closed [] := WindowCover.empty
private theorem add : type_of% @WindowCover.add := @WindowCover.add
private theorem node : type_of% @WindowCover.node := @WindowCover.node

private abbrev CutState := ℕ × ℕ × List ℕ × ℕ × ℕ
private def advance (s : CutState) (r : ℕ) : CutState :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
   r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (base : CutState) (xs : List ℕ) : CutState := xs.foldl advance base

private def start0 : CutState := (1269111296360448, 793237733154203, [607, 191, 127, 61, 47, 43, 23], 607, 5)
private def start1 : CutState := (801543976648704, 500510793736507, [383, 191, 127, 61, 47, 43, 23, 19], 383, 6)
private def start2 : CutState := (768146310955008, 479601726635243, [367, 191, 127, 61, 47, 43, 19], 367, 5)
private def start3 : CutState := (1590563828662272, 994487504003869, [761, 191, 61, 47, 43, 23, 19], 761, 6)
private def start4 : CutState := (1903666944540672, 1190510008078219, [911, 191, 127, 61, 47, 43, 23], 911, 6)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b39 : Covers (walk start0 [1213, 6143, 8191, 16381, 131071, 308101]) := by
  have b28 : Covers (walk start0 [1213, 6143, 8191, 16381, 131071, 308101, 524287, 9859231]) := node empty (by decide +kernel)
  have b27 : Covers (walk start0 [1213, 6143, 8191, 16381, 131071, 308101, 524287, 7995391, 16777183]) := node empty (by decide +kernel)
  have b29 : Covers (walk start0 [1213, 6143, 8191, 16381, 131071, 308101, 524287]) := node (add b28 (add b27 empty)) (by decide +kernel)
  exact node (add b29 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b40 : Covers (walk start0 [1213, 6143, 8191, 16381, 131071, 388111]) := by
  have b30 : Covers (walk start0 [1213, 6143, 8191, 16381, 131071, 388111, 524287, 1572607]) := node empty (by decide +kernel)
  have b31 : Covers (walk start0 [1213, 6143, 8191, 16381, 131071, 388111, 524287]) := node (add b30 empty) (by decide +kernel)
  have b32 : Covers (walk start0 [1213, 6143, 8191, 16381, 131071, 388111, 770047]) := node empty (by decide +kernel)
  exact node (add b31 (add b32 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b45 : Covers (walk start0 [1213, 6143, 8191, 16381]) := by
  have b36 : Covers (walk start0 [1213, 6143, 8191, 16381, 131071, 417271]) := node empty (by decide +kernel)
  have b34 : Covers (walk start0 [1213, 6143, 8191, 16381, 131071, 499711, 524287, 1048573]) := node empty (by decide +kernel)
  have b33 : Covers (walk start0 [1213, 6143, 8191, 16381, 131071, 499711, 524287, 770047, 16777183]) := node empty (by decide +kernel)
  have b37 : Covers (walk start0 [1213, 6143, 8191, 16381, 131071, 499711]) := node (add b34 (add b33 empty)) (by decide +kernel)
  have b35 : Covers (walk start0 [1213, 6143, 8191, 16381, 131071, 524287, 553471]) := node empty (by decide +kernel)
  have b38 : Covers (walk start0 [1213, 6143, 8191, 16381, 131071, 524287]) := node (add b35 empty) (by decide +kernel)
  have b41 : Covers (walk start0 [1213, 6143, 8191, 16381, 131071]) := node (add b36 (add b37 (add b38 (add b39 (add b40 empty))))) (by decide +kernel)
  exact node (add b41 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b49 : Covers (walk start0 [1213, 6143]) := by
  have b25 : Covers (walk start0 [1213, 6143, 8191, 15823, 131071, 524287, 1048573]) := node empty (by decide +kernel)
  have b26 : Covers (walk start0 [1213, 6143, 8191, 15823, 131071, 524287, 1048447]) := node empty (by decide +kernel)
  have b43 : Covers (walk start0 [1213, 6143, 8191, 15823]) := node (add b25 (add b26 empty)) (by decide +kernel)
  have b44 : Covers (walk start0 [1213, 6143, 8191, 20983]) := node empty (by decide +kernel)
  have b42 : Covers (walk start0 [1213, 6143, 8191, 24571, 94207]) := node empty (by decide +kernel)
  have b46 : Covers (walk start0 [1213, 6143, 8191, 24571]) := node (add b42 empty) (by decide +kernel)
  exact node (add b43 (add b44 (add b45 (add b46 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : Covers (walk start0 [1213, 5503, 8191, 31231]) := by
  have b16 : Covers (walk start0 [1213, 5503, 8191, 31231, 131071]) := node empty (by decide +kernel)
  have b14 : Covers (walk start0 [1213, 5503, 8191, 31231, 94207, 131071, 388111]) := node empty (by decide +kernel)
  have b15 : Covers (walk start0 [1213, 5503, 8191, 31231, 94207, 131071]) := node (add b14 empty) (by decide +kernel)
  exact node (add b16 (add b15 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : Covers (walk start0 [1213, 5503, 8191, 36671]) := by
  have b17 : Covers (walk start0 [1213, 5503, 8191, 36671, 94207]) := node empty (by decide +kernel)
  exact node (add b17 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b23 : Covers (walk start0 [1213, 5503, 8191]) := by
  have b11 : Covers (walk start0 [1213, 5503, 8191, 22447, 131071, 524287, 1048447]) := node empty (by decide +kernel)
  have b10 : Covers (walk start0 [1213, 5503, 8191, 22447, 131071, 524287, 1048573, 17149507]) := node empty (by decide +kernel)
  have b12 : Covers (walk start0 [1213, 5503, 8191, 22447, 131071, 524287]) := node (add b11 (add b10 empty)) (by decide +kernel)
  have b18 : Covers (walk start0 [1213, 5503, 8191, 22447]) := node (add b12 empty) (by decide +kernel)
  have b13 : Covers (walk start0 [1213, 5503, 8191, 26357, 131071, 262111]) := node empty (by decide +kernel)
  have b20 : Covers (walk start0 [1213, 5503, 8191, 26357]) := node (add b13 empty) (by decide +kernel)
  have b21 : Covers (walk start0 [1213, 5503, 8191, 25943]) := node empty (by decide +kernel)
  exact node (add b18 (add b19 (add b20 (add b21 (add b22 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b24 : Covers (walk start0 [1213, 5503, 6143]) := by
  have b8 : Covers (walk start0 [1213, 5503, 6143, 131071, 388111, 524287, 776221]) := node empty (by decide +kernel)
  have b9 : Covers (walk start0 [1213, 5503, 6143, 131071, 388111]) := node (add b8 empty) (by decide +kernel)
  exact node (add b9 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b93 : Covers (walk start0 [1213]) := by
  have b47 : Covers (walk start0 [1213, 8191, 8647, 16381]) := node empty (by decide +kernel)
  have b48 : Covers (walk start0 [1213, 8191]) := node (add b47 empty) (by decide +kernel)
  have b7 : Covers (walk start0 [1213, 4583, 8191, 94207]) := node empty (by decide +kernel)
  have b5 : Covers (walk start0 [1213, 4583, 8191, 131071, 293311]) := node empty (by decide +kernel)
  have b3 : Covers (walk start0 [1213, 4583, 8191, 131071, 262111, 293311]) := node empty (by decide +kernel)
  have b4 : Covers (walk start0 [1213, 4583, 8191, 131071, 262111, 308101]) := node empty (by decide +kernel)
  have b6 : Covers (walk start0 [1213, 4583, 8191, 131071, 262111]) := node (add b3 (add b4 empty)) (by decide +kernel)
  exact node (add b48 (add b49 (add b7 (add b5 (add b6 (add b23 (add b24 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b95 : Covers (walk start0 [1471]) := by
  have b50 : Covers (walk start0 [1471, 5503]) := node empty (by decide +kernel)
  have b51 : Covers (walk start0 [1471, 2927]) := node empty (by decide +kernel)
  have b52 : Covers (walk start0 [1471, 6143]) := node empty (by decide +kernel)
  exact node (add b50 (add b51 (add b52 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b92 : Covers (walk start0 [1951, 2207]) := by
  have b82 : Covers (walk start0 [1951, 2207, 8191, 19423, 35311, 131071, 262111]) := node empty (by decide +kernel)
  have b83 : Covers (walk start0 [1951, 2207, 8191, 19423, 35311, 131071, 388111]) := node empty (by decide +kernel)
  have b84 : Covers (walk start0 [1951, 2207, 8191, 19423, 35311, 131071, 282487]) := node empty (by decide +kernel)
  have b85 : Covers (walk start0 [1951, 2207, 8191, 19423, 35311, 131071]) := node (add b82 (add b83 (add b84 empty))) (by decide +kernel)
  have b86 : Covers (walk start0 [1951, 2207, 8191, 19423]) := node (add b85 empty) (by decide +kernel)
  have b87 : Covers (walk start0 [1951, 2207, 8191, 16381]) := node empty (by decide +kernel)
  exact node (add b86 (add b87 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b75 : Covers (walk start0 [1951, 2161, 8191, 19423, 69151, 131071, 262111, 388111]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b78 : Covers (walk start0 [1951, 2161, 8191, 19423, 69151, 131071]) := by
  have b72 : Covers (walk start0 [1951, 2161, 8191, 19423, 69151, 131071, 249727, 262111, 524287]) := node empty (by decide +kernel)
  have b74 : Covers (walk start0 [1951, 2161, 8191, 19423, 69151, 131071, 249727, 262111]) := node (add b72 empty) (by decide +kernel)
  have b73 : Covers (walk start0 [1951, 2161, 8191, 19423, 69151, 131071, 249727, 388111, 524287, 553207]) := node empty (by decide +kernel)
  have b76 : Covers (walk start0 [1951, 2161, 8191, 19423, 69151, 131071, 249727]) := node (add b74 (add b73 empty)) (by decide +kernel)
  have b69 : Covers (walk start0 [1951, 2161, 8191, 19423, 69151, 131071, 155383, 524287]) := node empty (by decide +kernel)
  have b70 : Covers (walk start0 [1951, 2161, 8191, 19423, 69151, 131071, 155383, 388111]) := node empty (by decide +kernel)
  have b71 : Covers (walk start0 [1951, 2161, 8191, 19423, 69151, 131071, 155383, 262111]) := node empty (by decide +kernel)
  exact node (add b76 (add b69 (add b70 (add b71 (add b75 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b68 : Covers (walk start0 [1951, 2161, 8191, 16381, 69151, 131071]) := by
  have b61 : Covers (walk start0 [1951, 2161, 8191, 16381, 69151, 131071, 524287, 2212831, 4194271, 33554167, 70810591]) := node empty (by decide +kernel)
  have b62 : Covers (walk start0 [1951, 2161, 8191, 16381, 69151, 131071, 524287, 2212831, 4194271, 33554167]) := node (add b61 empty) (by decide +kernel)
  have b63 : Covers (walk start0 [1951, 2161, 8191, 16381, 69151, 131071, 524287, 2212831, 4194271, 33548287]) := node empty (by decide +kernel)
  have b64 : Covers (walk start0 [1951, 2161, 8191, 16381, 69151, 131071, 524287, 2212831, 4194271]) := node (add b62 (add b63 empty)) (by decide +kernel)
  have b65 : Covers (walk start0 [1951, 2161, 8191, 16381, 69151, 131071, 524287, 2212831, 3995647]) := node empty (by decide +kernel)
  have b66 : Covers (walk start0 [1951, 2161, 8191, 16381, 69151, 131071, 524287, 2212831]) := node (add b64 (add b65 empty)) (by decide +kernel)
  have b67 : Covers (walk start0 [1951, 2161, 8191, 16381, 69151, 131071, 524287]) := node (add b66 empty) (by decide +kernel)
  exact node (add b67 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b81 : Covers (walk start0 [1951, 2161, 8191]) := by
  have b59 : Covers (walk start0 [1951, 2161, 8191, 15607, 69151, 388111]) := node empty (by decide +kernel)
  have b60 : Covers (walk start0 [1951, 2161, 8191, 15607, 69151]) := node (add b59 empty) (by decide +kernel)
  have b79 : Covers (walk start0 [1951, 2161, 8191, 15607]) := node (add b60 empty) (by decide +kernel)
  have b77 : Covers (walk start0 [1951, 2161, 8191, 19423, 69151, 116537]) := node empty (by decide +kernel)
  have b80 : Covers (walk start0 [1951, 2161, 8191, 19423]) := node (add b77 (add b78 empty)) (by decide +kernel)
  exact node (add b79 (add b80 (add b68 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b57 : Covers (walk start0 [1951, 2063, 8191]) := by
  have b54 : Covers (walk start0 [1951, 2063, 8191, 19423, 131071, 524287, 770047, 1048447]) := node empty (by decide +kernel)
  have b55 : Covers (walk start0 [1951, 2063, 8191, 19423, 131071, 524287]) := node (add b54 empty) (by decide +kernel)
  have b56 : Covers (walk start0 [1951, 2063, 8191, 19423, 131071]) := node (add b55 empty) (by decide +kernel)
  exact node (add b56 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b97 : Covers (walk start0 [1951]) := by
  have b88 : Covers (walk start0 [1951, 4583, 5503, 8191, 15607, 16381]) := node empty (by decide +kernel)
  have b90 : Covers (walk start0 [1951, 4583]) := node (add b88 empty) (by decide +kernel)
  have b89 : Covers (walk start0 [1951, 5503, 6143, 8191, 15607, 16381]) := node empty (by decide +kernel)
  have b91 : Covers (walk start0 [1951, 5503]) := node (add b89 empty) (by decide +kernel)
  have b58 : Covers (walk start0 [1951, 2161, 5503, 69151, 131071]) := node empty (by decide +kernel)
  exact node (add b90 (add b91 (add b92 (add b81 (add b58 (add b57 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b98 : Covers start0 := by
  have b2 : Covers (walk start0 [1031, 8191, 16381]) := node empty (by decide +kernel)
  have b0 : Covers (walk start0 [1031, 8191, 19423, 65983, 131071]) := node empty (by decide +kernel)
  have b1 : Covers (walk start0 [1031, 8191, 19423, 65983]) := node (add b0 empty) (by decide +kernel)
  have b94 : Covers (walk start0 [1031]) := node (add b2 (add b1 empty)) (by decide +kernel)
  have b53 : Covers (walk start0 [1523, 5503]) := node empty (by decide +kernel)
  have b96 : Covers (walk start0 [1523]) := node (add b53 empty) (by decide +kernel)
  exact node (add b93 (add b94 (add b95 (add b96 (add b97 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b111 : Covers (walk start1 [8191, 15823]) := by
  have b103 : Covers (walk start1 [8191, 15823, 98047]) := node empty (by decide +kernel)
  exact node (add b103 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b102 : Covers (walk start1 [8191, 11467, 131071]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b112 : Covers (walk start1 [8191]) := by
  have b108 : Covers (walk start1 [8191, 27967]) := node empty (by decide +kernel)
  have b104 : Covers (walk start1 [8191, 16381, 34591]) := node empty (by decide +kernel)
  have b105 : Covers (walk start1 [8191, 16381, 37087]) := node empty (by decide +kernel)
  have b106 : Covers (walk start1 [8191, 16381, 31231]) := node empty (by decide +kernel)
  have b107 : Covers (walk start1 [8191, 16381, 41077]) := node empty (by decide +kernel)
  have b109 : Covers (walk start1 [8191, 16381]) := node (add b104 (add b105 (add b106 (add b107 empty)))) (by decide +kernel)
  have b110 : Covers (walk start1 [8191, 20983]) := node empty (by decide +kernel)
  exact node (add b108 (add b109 (add b110 (add b111 (add b102 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b113 : Covers start1 := by
  have b99 : Covers (walk start1 [5503, 34591, 131071, 524287, 1048573]) := node empty (by decide +kernel)
  have b100 : Covers (walk start1 [5503, 34591]) := node (add b99 empty) (by decide +kernel)
  have b101 : Covers (walk start1 [5503, 31231]) := node empty (by decide +kernel)
  exact node (add b112 (add b100 (add b101 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b116 : Covers start2 := by
  have b114 : Covers (walk start2 [11743, 131071]) := node empty (by decide +kernel)
  have b115 : Covers (walk start2 [11743]) := node (add b114 empty) (by decide +kernel)
  exact node (add b115 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b117 : Covers start3 := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b118 : Covers start4 := by
  exact node empty (by decide +kernel)

theorem close1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro p hp high residue far T allowed balance st mem inv
  have whole : WindowCover.Closed [(1269111296360448,793237733154203,[607, 191, 127, 61, 47, 43, 23],607,5),
    (801543976648704,500510793736507,[383, 191, 127, 61, 47, 43, 23, 19],383,6),
    (768146310955008,479601726635243,[367, 191, 127, 61, 47, 43, 19],367,5),
    (1590563828662272,994487504003869,[761, 191, 61, 47, 43, 23, 19],761,6),
    (1903666944540672,1190510008078219,[911, 191, 127, 61, 47, 43, 23],911,6)] := (WindowCover.add b98 (WindowCover.add b113 (WindowCover.add b116 (WindowCover.add b117 (WindowCover.add b118 WindowCover.empty)))))
  exact whole st mem p hp high residue far T allowed balance inv
end Window191

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := Window191.close1
