import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-! The states in H1 of the exact window through 257.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private Post127No37Hard127257.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1

namespace Window257H1

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := Post127No37Hard127257.Covers s

-- The saved paths never have 9 ∣ r+1. Each generated state is checked independently.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (1705368304484352, 1067340824191781, [607, 257, 127, 61, 47, 23], 607, 5)

private theorem empty : ∀ s ∈ ([] : List State), Covers s := by
  intro s h
  exact (List.not_mem_nil h).elim

private theorem add {s : State} {xs : List State} (h : Covers s)
    (hs : ∀ t ∈ xs, Covers t) : ∀ t ∈ s :: xs, Covers t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

private theorem check : type_of% @Post127No37Hard127257.of_check := @Post127No37Hard127257.of_check

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b54 : Covers (walk [751, 1951, 3083]) := by
  have b5 : Covers (walk [751, 1951, 3083, 6007, 8191, 19423, 131071, 262111]) := check empty (by decide +kernel)
  exact check (add b5 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b46 : Covers (walk [751, 1951, 4111, 8191, 8221, 15607, 16381, 19423, 94207]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b47 : Covers (walk [751, 1951, 4111, 8191, 8221, 15607]) := by
  have b42 : Covers (walk [751, 1951, 4111, 8191, 8221, 15607, 16381, 19423, 131071, 499423, 524287, 756331]) := check empty (by decide +kernel)
  have b43 : Covers (walk [751, 1951, 4111, 8191, 8221, 15607, 16381, 19423, 131071, 499423]) := check (add b42 empty) (by decide +kernel)
  have b44 : Covers (walk [751, 1951, 4111, 8191, 8221, 15607, 16381, 19423, 131071, 155383]) := check empty (by decide +kernel)
  have b39 : Covers (walk [751, 1951, 4111, 8191, 8221, 15607, 16381, 19423, 131071, 263071, 524287, 1048573, 4194271, 6152191, 33554167, 49217527]) := check empty (by decide +kernel)
  have b40 : Covers (walk [751, 1951, 4111, 8191, 8221, 15607, 16381, 19423, 131071, 263071, 524287, 1048573, 4194271]) := check (add b39 empty) (by decide +kernel)
  have b41 : Covers (walk [751, 1951, 4111, 8191, 8221, 15607, 16381, 19423, 131071, 263071, 524287]) := check (add b40 empty) (by decide +kernel)
  have b45 : Covers (walk [751, 1951, 4111, 8191, 8221, 15607, 16381, 19423, 131071]) := check (add b43 (add b44 (add b41 empty))) (by decide +kernel)
  exact check (add b45 (add b46 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b34 : Covers (walk [751, 1951, 4111, 6143, 8191, 8221, 94207]) := by
  have b29 : Covers (walk [751, 1951, 4111, 6143, 8191, 8221, 94207, 131071, 262111, 263071, 524287, 2104567, 4194271]) := check empty (by decide +kernel)
  have b30 : Covers (walk [751, 1951, 4111, 6143, 8191, 8221, 94207, 131071, 262111, 263071, 524287, 2104567]) := check (add b29 empty) (by decide +kernel)
  have b31 : Covers (walk [751, 1951, 4111, 6143, 8191, 8221, 94207, 131071, 262111, 263071, 524287]) := check (add b30 empty) (by decide +kernel)
  have b32 : Covers (walk [751, 1951, 4111, 6143, 8191, 8221, 94207, 131071, 262111, 263071]) := check (add b31 empty) (by decide +kernel)
  have b33 : Covers (walk [751, 1951, 4111, 6143, 8191, 8221, 94207, 131071, 262111]) := check (add b32 empty) (by decide +kernel)
  have b28 : Covers (walk [751, 1951, 4111, 6143, 8191, 8221, 94207, 131071, 249727, 262111]) := check empty (by decide +kernel)
  have b27 : Covers (walk [751, 1951, 4111, 6143, 8191, 8221, 94207, 131071, 249727, 263071, 524287]) := check empty (by decide +kernel)
  exact check (add b33 (add b28 (add b27 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b51 : Covers (walk [751, 1951, 4111, 6143]) := by
  have b35 : Covers (walk [751, 1951, 4111, 6143, 8191, 19423]) := check empty (by decide +kernel)
  have b36 : Covers (walk [751, 1951, 4111, 6143, 8191, 15607]) := check empty (by decide +kernel)
  have b26 : Covers (walk [751, 1951, 4111, 6143, 8191, 8221, 55843, 131071, 524287]) := check empty (by decide +kernel)
  exact check (add b35 (add b36 (add b34 (add b26 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b17 : Covers (walk [751, 1951, 4111, 6007, 8191, 8221, 94207]) := by
  have b7 : Covers (walk [751, 1951, 4111, 6007, 8191, 8221, 94207, 131071, 263071, 524287, 2104567, 4194271]) := check empty (by decide +kernel)
  have b8 : Covers (walk [751, 1951, 4111, 6007, 8191, 8221, 94207, 131071, 263071, 524287, 2104567]) := check (add b7 empty) (by decide +kernel)
  have b9 : Covers (walk [751, 1951, 4111, 6007, 8191, 8221, 94207, 131071, 263071]) := check (add b8 empty) (by decide +kernel)
  have b10 : Covers (walk [751, 1951, 4111, 6007, 8191, 8221, 94207, 131071, 262111]) := check empty (by decide +kernel)
  have b6 : Covers (walk [751, 1951, 4111, 6007, 8191, 8221, 94207, 131071, 249727, 524287]) := check empty (by decide +kernel)
  have b11 : Covers (walk [751, 1951, 4111, 6007, 8191, 8221, 94207, 131071]) := check (add b9 (add b10 (add b6 empty))) (by decide +kernel)
  exact check (add b11 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b23 : Covers (walk [751, 1951, 4111, 6007, 8191, 15607]) := by
  have b20 : Covers (walk [751, 1951, 4111, 6007, 8191, 15607, 19423, 94207, 131071]) := check empty (by decide +kernel)
  have b21 : Covers (walk [751, 1951, 4111, 6007, 8191, 15607, 19423]) := check (add b20 empty) (by decide +kernel)
  have b19 : Covers (walk [751, 1951, 4111, 6007, 8191, 15607, 16381, 94207, 131071, 524287]) := check empty (by decide +kernel)
  exact check (add b21 (add b19 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b25 : Covers (walk [751, 1951, 4111, 6007, 8191]) := by
  have b13 : Covers (walk [751, 1951, 4111, 6007, 8191, 8221, 131071, 144167]) := check empty (by decide +kernel)
  have b12 : Covers (walk [751, 1951, 4111, 6007, 8191, 8221, 131071, 249727, 262111, 263071, 524221, 524287, 1048573]) := check empty (by decide +kernel)
  have b14 : Covers (walk [751, 1951, 4111, 6007, 8191, 8221, 131071, 249727]) := check (add b12 empty) (by decide +kernel)
  have b15 : Covers (walk [751, 1951, 4111, 6007, 8191, 8221, 131071, 141311]) := check empty (by decide +kernel)
  have b16 : Covers (walk [751, 1951, 4111, 6007, 8191, 8221, 131071]) := check (add b13 (add b14 (add b15 empty))) (by decide +kernel)
  have b18 : Covers (walk [751, 1951, 4111, 6007, 8191, 8221, 58271]) := check empty (by decide +kernel)
  have b22 : Covers (walk [751, 1951, 4111, 6007, 8191, 8221]) := check (add b16 (add b17 (add b18 empty))) (by decide +kernel)
  exact check (add b22 (add b23 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b55 : Covers (walk [751, 1951, 4111]) := by
  have b37 : Covers (walk [751, 1951, 4111, 8191, 8221, 8831, 15607, 131071]) := check empty (by decide +kernel)
  have b48 : Covers (walk [751, 1951, 4111, 8191, 8221, 8831]) := check (add b37 empty) (by decide +kernel)
  have b38 : Covers (walk [751, 1951, 4111, 8191, 8221, 9011, 15607, 131071]) := check empty (by decide +kernel)
  have b49 : Covers (walk [751, 1951, 4111, 8191]) := check (add b47 (add b48 (add b38 empty))) (by decide +kernel)
  have b50 : Covers (walk [751, 1951, 4111, 7283]) := check empty (by decide +kernel)
  have b24 : Covers (walk [751, 1951, 4111, 6007, 8221]) := check empty (by decide +kernel)
  exact check (add b49 (add b50 (add b51 (add b24 (add b25 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b56 : Covers (walk [751, 1951]) := by
  have b2 : Covers (walk [751, 1951, 2207, 8191, 19423, 35311, 131071]) := check empty (by decide +kernel)
  have b3 : Covers (walk [751, 1951, 2207, 8191, 19423]) := check (add b2 empty) (by decide +kernel)
  have b1 : Covers (walk [751, 1951, 2207, 8191, 16381, 35311, 131071, 249727]) := check empty (by decide +kernel)
  have b4 : Covers (walk [751, 1951, 2207, 8191, 16381]) := check (add b1 empty) (by decide +kernel)
  have b0 : Covers (walk [751, 1951, 2207, 8191, 15607, 35311, 131071]) := check empty (by decide +kernel)
  have b53 : Covers (walk [751, 1951, 2207]) := check (add b3 (add b4 (add b0 empty))) (by decide +kernel)
  have b52 : Covers (walk [751, 1951, 6007, 6143, 8191, 15607]) := check empty (by decide +kernel)
  exact check (add b53 (add b54 (add b55 (add b52 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b67 : Covers (walk [751, 1213, 6007, 8191, 16381, 131071, 263167]) := by
  have b62 : Covers (walk [751, 1213, 6007, 8191, 16381, 131071, 263167, 308101, 524287]) := check empty (by decide +kernel)
  exact check (add b62 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b69 : Covers (walk [751, 1213, 6007, 8191, 16381, 116447]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b78 : Covers (walk [751, 1213, 6007, 8191, 16381]) := by
  have b63 : Covers (walk [751, 1213, 6007, 8191, 16381, 131071, 141311]) := check empty (by decide +kernel)
  have b60 : Covers (walk [751, 1213, 6007, 8191, 16381, 131071, 144167, 524287, 2306671]) := check empty (by decide +kernel)
  have b64 : Covers (walk [751, 1213, 6007, 8191, 16381, 131071, 144167]) := check (add b60 empty) (by decide +kernel)
  have b61 : Covers (walk [751, 1213, 6007, 8191, 16381, 131071, 189151, 524287]) := check empty (by decide +kernel)
  have b65 : Covers (walk [751, 1213, 6007, 8191, 16381, 131071, 189151]) := check (add b61 empty) (by decide +kernel)
  have b66 : Covers (walk [751, 1213, 6007, 8191, 16381, 131071, 308101]) := check empty (by decide +kernel)
  have b68 : Covers (walk [751, 1213, 6007, 8191, 16381, 131071]) := check (add b63 (add b64 (add b65 (add b66 (add b67 empty))))) (by decide +kernel)
  exact check (add b68 (add b69 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b76 : Covers (walk [751, 1213, 6007, 8191, 16447, 131071]) := by
  have b73 : Covers (walk [751, 1213, 6007, 8191, 16447, 131071, 308101]) := check empty (by decide +kernel)
  have b70 : Covers (walk [751, 1213, 6007, 8191, 16447, 131071, 262111, 499711, 524221, 524287, 48228331]) := check empty (by decide +kernel)
  have b71 : Covers (walk [751, 1213, 6007, 8191, 16447, 131071, 262111, 499711]) := check (add b70 empty) (by decide +kernel)
  have b72 : Covers (walk [751, 1213, 6007, 8191, 16447, 131071, 262111, 524221]) := check empty (by decide +kernel)
  have b74 : Covers (walk [751, 1213, 6007, 8191, 16447, 131071, 262111]) := check (add b71 (add b72 empty)) (by decide +kernel)
  exact check (add b73 (add b74 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b80 : Covers (walk [751, 1213, 6143, 8191, 16381, 94207, 131071, 499711, 4194271]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b88 : Covers (walk [751, 1213, 6143, 8191, 16381, 94207]) := by
  have b85 : Covers (walk [751, 1213, 6143, 8191, 16381, 94207, 131071, 524287, 4194271, 7995391]) := check empty (by decide +kernel)
  have b82 : Covers (walk [751, 1213, 6143, 8191, 16381, 94207, 131071, 524287, 4194271, 6152191, 7995391]) := check empty (by decide +kernel)
  have b83 : Covers (walk [751, 1213, 6143, 8191, 16381, 94207, 131071, 524287, 4194271, 6152191, 16842751]) := check empty (by decide +kernel)
  have b81 : Covers (walk [751, 1213, 6143, 8191, 16381, 94207, 131071, 524287, 4194271, 6152191, 16777183, 16842751]) := check empty (by decide +kernel)
  have b84 : Covers (walk [751, 1213, 6143, 8191, 16381, 94207, 131071, 524287, 4194271, 6152191, 16777183]) := check (add b81 empty) (by decide +kernel)
  have b86 : Covers (walk [751, 1213, 6143, 8191, 16381, 94207, 131071, 524287, 4194271]) := check (add b85 (add b82 (add b83 (add b84 empty)))) (by decide +kernel)
  have b87 : Covers (walk [751, 1213, 6143, 8191, 16381, 94207, 131071, 524287, 3157501]) := check empty (by decide +kernel)
  exact check (add b86 (add b87 (add b80 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b91 : Covers (walk [751, 1213, 6143, 8191, 24571, 31231, 131071]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b99 : Covers (walk [751, 1213, 6143]) := by
  have b93 : Covers (walk [751, 1213, 6143, 8191, 16381]) := check (add b88 empty) (by decide +kernel)
  have b94 : Covers (walk [751, 1213, 6143, 8191, 15493]) := check empty (by decide +kernel)
  have b89 : Covers (walk [751, 1213, 6143, 8191, 16447, 94207]) := check empty (by decide +kernel)
  have b95 : Covers (walk [751, 1213, 6143, 8191, 16447]) := check (add b89 empty) (by decide +kernel)
  have b90 : Covers (walk [751, 1213, 6143, 8191, 22447, 44893, 131071, 359143]) := check empty (by decide +kernel)
  have b96 : Covers (walk [751, 1213, 6143, 8191, 22447]) := check (add b90 empty) (by decide +kernel)
  have b92 : Covers (walk [751, 1213, 6143, 8191, 24571, 47287]) := check empty (by decide +kernel)
  exact check (add b93 (add b94 (add b95 (add b96 (add b92 (add b91 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b57 : Covers (walk [751, 1213, 4111, 8191]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b100 : Covers (walk [751, 1213]) := by
  have b77 : Covers (walk [751, 1213, 6007, 8191, 22447]) := check empty (by decide +kernel)
  have b58 : Covers (walk [751, 1213, 6007, 8191, 15493, 131071, 524287]) := check empty (by decide +kernel)
  have b59 : Covers (walk [751, 1213, 6007, 8191, 15493, 131071]) := check (add b58 empty) (by decide +kernel)
  have b79 : Covers (walk [751, 1213, 6007, 8191, 15493]) := check (add b59 empty) (by decide +kernel)
  have b75 : Covers (walk [751, 1213, 6007, 8191, 16447, 94207]) := check empty (by decide +kernel)
  have b97 : Covers (walk [751, 1213, 6007]) := check (add b77 (add b78 (add b79 (add b75 (add b76 empty))))) (by decide +kernel)
  have b98 : Covers (walk [751, 1213, 8191]) := check empty (by decide +kernel)
  exact check (add b97 (add b98 (add b99 (add b57 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b127 : Covers (walk [751, 1471, 6007, 6143]) := by
  have b125 : Covers (walk [751, 1471, 6007, 6143, 8191, 19423, 131071]) := check empty (by decide +kernel)
  have b126 : Covers (walk [751, 1471, 6007, 6143, 8191, 24571, 131071, 262111]) := check empty (by decide +kernel)
  exact check (add b125 (add b126 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b116 : Covers (walk [751, 1471, 4111, 8191, 8221, 70607]) := by
  have b103 : Covers (walk [751, 1471, 4111, 8191, 8221, 70607, 131071, 524287, 4194271]) := check empty (by decide +kernel)
  have b104 : Covers (walk [751, 1471, 4111, 8191, 8221, 70607, 131071, 524287]) := check (add b103 empty) (by decide +kernel)
  have b105 : Covers (walk [751, 1471, 4111, 8191, 8221, 70607, 131071]) := check (add b104 empty) (by decide +kernel)
  exact check (add b105 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b113 : Covers (walk [751, 1471, 4111, 8191, 8221, 131071, 190753]) := by
  have b108 : Covers (walk [751, 1471, 4111, 8191, 8221, 131071, 190753, 262111, 263071, 524287, 1048573]) := check empty (by decide +kernel)
  have b109 : Covers (walk [751, 1471, 4111, 8191, 8221, 131071, 190753, 262111]) := check (add b108 empty) (by decide +kernel)
  exact check (add b109 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b110 : Covers (walk [751, 1471, 4111, 8191, 8221, 131071, 262111, 263071, 288383]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b121 : Covers (walk [751, 1471, 4111, 8191, 8221]) := by
  have b106 : Covers (walk [751, 1471, 4111, 8191, 8221, 91621, 131071, 524287, 732967, 1048447, 1048573]) := check empty (by decide +kernel)
  have b107 : Covers (walk [751, 1471, 4111, 8191, 8221, 91621, 131071, 524287]) := check (add b106 empty) (by decide +kernel)
  have b114 : Covers (walk [751, 1471, 4111, 8191, 8221, 91621]) := check (add b107 empty) (by decide +kernel)
  have b115 : Covers (walk [751, 1471, 4111, 8191, 8221, 48767]) := check empty (by decide +kernel)
  have b117 : Covers (walk [751, 1471, 4111, 8191, 8221, 58271]) := check empty (by decide +kernel)
  have b111 : Covers (walk [751, 1471, 4111, 8191, 8221, 131071, 195071]) := check empty (by decide +kernel)
  have b112 : Covers (walk [751, 1471, 4111, 8191, 8221, 131071, 179461]) := check empty (by decide +kernel)
  exact check (add b114 (add b115 (add b116 (add b117 (add b111 (add b112 (add b113 (add b110 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b124 : Covers (walk [751, 1471, 4111, 8191]) := by
  have b118 : Covers (walk [751, 1471, 4111, 8191, 16381, 19423, 32887]) := check empty (by decide +kernel)
  have b119 : Covers (walk [751, 1471, 4111, 8191, 16381, 19423, 70607]) := check empty (by decide +kernel)
  have b120 : Covers (walk [751, 1471, 4111, 8191, 16381]) := check (add b118 (add b119 empty)) (by decide +kernel)
  exact check (add b120 (add b121 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b131 : Covers (walk [751, 1471]) := by
  have b128 : Covers (walk [751, 1471, 6143, 8191, 16381, 16447, 19423, 24571, 131071, 524287, 786271, 1048573, 4194271]) := check empty (by decide +kernel)
  have b129 : Covers (walk [751, 1471, 6143]) := check (add b128 empty) (by decide +kernel)
  have b101 : Covers (walk [751, 1471, 3083, 8191, 19423, 131071, 499711, 524287, 1048447]) := check empty (by decide +kernel)
  have b102 : Covers (walk [751, 1471, 3083, 8191, 19423, 131071]) := check (add b101 empty) (by decide +kernel)
  have b130 : Covers (walk [751, 1471, 3083]) := check (add b102 empty) (by decide +kernel)
  have b122 : Covers (walk [751, 1471, 4111, 6007]) := check empty (by decide +kernel)
  have b123 : Covers (walk [751, 1471, 4111, 6143]) := check empty (by decide +kernel)
  exact check (add b129 (add b130 (add b127 (add b122 (add b123 (add b124 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b139 : Covers (walk [751, 1103]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b140 : Covers (walk [751, 4111]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b141 : Covers (walk [751, 2927]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b142 : Covers (walk [751, 3083]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b143 : Covers (walk [751, 6007]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b144 : Covers (walk [751]) := by
  have b134 : Covers (walk [751, 1523, 6007, 6091, 8191, 19423]) := check empty (by decide +kernel)
  have b133 : Covers (walk [751, 1523, 6007, 6091, 8191, 16381, 131071]) := check empty (by decide +kernel)
  have b135 : Covers (walk [751, 1523, 6007, 6091, 8191, 16381]) := check (add b133 empty) (by decide +kernel)
  have b136 : Covers (walk [751, 1523, 6007]) := check (add b134 (add b135 empty)) (by decide +kernel)
  have b132 : Covers (walk [751, 1523, 4111, 8191]) := check empty (by decide +kernel)
  have b137 : Covers (walk [751, 1523]) := check (add b136 (add b132 empty)) (by decide +kernel)
  have b138 : Covers (walk [751, 2207]) := check empty (by decide +kernel)
  exact check (add b56 (add b100 (add b131 (add b137 (add b138 (add b139 (add b140 (add b141 (add b142 (add b143 empty)))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b169 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 262111, 263071, 524287]) := by
  have b165 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 262111, 263071, 524287, 1048573, 5739841]) := check empty (by decide +kernel)
  have b166 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 262111, 263071, 524287, 1048573, 8418271]) := check empty (by decide +kernel)
  have b167 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 262111, 263071, 524287, 1048573, 6291437]) := check empty (by decide +kernel)
  have b162 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 262111, 263071, 524287, 1048573, 4194271, 33554167, 255721471]) := check empty (by decide +kernel)
  have b163 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 262111, 263071, 524287, 1048573, 4194271, 33554167, 228393343]) := check empty (by decide +kernel)
  have b164 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 262111, 263071, 524287, 1048573, 4194271, 33554167]) := check (add b162 (add b163 empty)) (by decide +kernel)
  have b168 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 262111, 263071, 524287, 1048573]) := check (add b165 (add b166 (add b167 (add b164 empty)))) (by decide +kernel)
  exact check (add b168 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b188 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 262111]) := by
  have b173 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 262111, 366787]) := check empty (by decide +kernel)
  have b172 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 262111, 524221, 524287, 770047]) := check empty (by decide +kernel)
  have b174 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 262111, 524221]) := check (add b172 empty) (by decide +kernel)
  have b175 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 262111, 263071]) := check (add b169 empty) (by decide +kernel)
  have b170 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 262111, 308101, 524287, 770047]) := check empty (by decide +kernel)
  have b171 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 262111, 308101, 524287]) := check (add b170 empty) (by decide +kernel)
  exact check (add b173 (add b174 (add b175 (add b171 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b183 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 263071, 288767]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b184 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 263071, 524287]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b181 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 263071, 308101, 524287]) := by
  have b177 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 263071, 308101, 524287, 1048573, 2104567, 4194271, 9859231]) := check empty (by decide +kernel)
  have b178 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 263071, 308101, 524287, 1048573, 2104567, 4194271]) := check (add b177 empty) (by decide +kernel)
  have b179 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 263071, 308101, 524287, 1048573]) := check (add b178 empty) (by decide +kernel)
  have b176 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 263071, 308101, 524287, 1048447, 2104567]) := check empty (by decide +kernel)
  have b180 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 263071, 308101, 524287, 1048447]) := check (add b176 empty) (by decide +kernel)
  exact check (add b179 (add b180 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b158 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 249727, 524287]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b159 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 249727, 262111]) := by
  have b149 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 249727, 262111, 524287, 1052287, 16777183, 67108351]) := check empty (by decide +kernel)
  have b150 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 249727, 262111, 524287, 1052287]) := check (add b149 empty) (by decide +kernel)
  exact check (add b150 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b160 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 249727, 263071]) := by
  have b152 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 249727, 263071, 524287, 1048573, 12050431, 127860223]) := check empty (by decide +kernel)
  have b153 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 249727, 263071, 524287, 1048573]) := check (add b152 empty) (by decide +kernel)
  have b151 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 249727, 263071, 524287, 1048447, 12050431]) := check empty (by decide +kernel)
  have b154 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 249727, 263071, 524287, 1048447]) := check (add b151 empty) (by decide +kernel)
  have b155 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 249727, 263071, 524287]) := check (add b153 (add b154 empty)) (by decide +kernel)
  exact check (add b155 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b161 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 249727, 308101]) := by
  have b156 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 249727, 308101, 524287, 1048447]) := check empty (by decide +kernel)
  have b157 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 249727, 308101, 524287, 1048573]) := check empty (by decide +kernel)
  exact check (add b156 (add b157 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b190 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071]) := by
  have b185 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 196583]) := check empty (by decide +kernel)
  have b147 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 144383, 524287, 1048447, 1048573]) := check empty (by decide +kernel)
  have b148 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 144383, 524287]) := check (add b147 empty) (by decide +kernel)
  have b186 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 144383]) := check (add b148 empty) (by decide +kernel)
  have b187 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 195071]) := check empty (by decide +kernel)
  have b189 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 308101]) := check empty (by decide +kernel)
  have b182 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 131071, 263071, 366787]) := check empty (by decide +kernel)
  exact check (add b185 (add b186 (add b187 (add b188 (add b189 (add b182 (add b183 (add b184 (add b181 (add b158 (add b159 (add b160 (add b161 empty))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b196 : Covers (walk [1213, 1471, 1951]) := by
  have b191 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 144383]) := check empty (by decide +kernel)
  have b146 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 116447, 131071]) := check empty (by decide +kernel)
  have b192 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 116447]) := check (add b146 empty) (by decide +kernel)
  have b193 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221, 249727]) := check empty (by decide +kernel)
  have b195 : Covers (walk [1213, 1471, 1951, 4111, 8191, 8221]) := check (add b190 (add b191 (add b192 (add b193 empty)))) (by decide +kernel)
  have b194 : Covers (walk [1213, 1471, 1951, 4111, 8191, 15607, 16381, 131071, 308101]) := check empty (by decide +kernel)
  exact check (add b195 (add b194 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b204 : Covers (walk [761]) := by
  have b203 : Covers (walk [761, 1471]) := check empty (by decide +kernel)
  exact check (add b203 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b205 : Covers (walk [1103]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b206 : Covers (walk [1523]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b207 : Covers (walk [1951]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b208 : Covers (walk [2161]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b209 : Covers (walk []) := by
  have b197 : Covers (walk [1213, 1951, 2161, 4111, 6143, 8191, 8221, 24571, 69151, 131071, 262111]) := check empty (by decide +kernel)
  have b198 : Covers (walk [1213, 1951, 2161, 4111, 6143, 8191, 8221, 24571, 69151, 131071]) := check (add b197 empty) (by decide +kernel)
  have b199 : Covers (walk [1213, 1951]) := check (add b198 empty) (by decide +kernel)
  have b200 : Covers (walk [1213, 1523]) := check empty (by decide +kernel)
  have b145 : Covers (walk [1213, 1471, 1523, 6091, 8191, 16381]) := check empty (by decide +kernel)
  have b201 : Covers (walk [1213]) := check (add b199 (add b200 (add b196 (add b145 empty)))) (by decide +kernel)
  have b202 : Covers (walk [1471]) := check empty (by decide +kernel)
  exact check (add b144 (add b201 (add b202 (add b204 (add b205 (add b206 (add b207 (add b208 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b209 empty)
  exact allRoots st member p hp high residue far T allowed balance inv

end Window257H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := Window257H1.solved
