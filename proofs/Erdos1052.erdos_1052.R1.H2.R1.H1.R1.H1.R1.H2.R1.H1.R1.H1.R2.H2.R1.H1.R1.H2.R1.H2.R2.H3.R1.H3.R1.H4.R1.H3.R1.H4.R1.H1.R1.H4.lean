import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! The states in H4 of the exact window through 227.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private Post127No37Hard127227.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1

namespace Window227H4

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := Post127No37Hard127227.Covers s

-- The saved paths never have 9 ∣ r+1. Each generated state is checked independently.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (2478733000704, 1553127693713, [227, 127, 61, 47, 43, 23], 227, 5)

private theorem empty : ∀ s ∈ ([] : List State), Covers s := by
  intro s h
  exact (List.not_mem_nil h).elim

private theorem add {s : State} {xs : List State} (h : Covers s)
    (hs : ∀ t ∈ xs, Covers t) : ∀ t ∈ s :: xs, Covers t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

private theorem check : type_of% @Post127No37Hard127227.of_check := @Post127No37Hard127227.of_check

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b13 : Covers (walk [487, 751, 8191, 15583, 16381, 58111]) := by
  have b11 : Covers (walk [487, 751, 8191, 15583, 16381, 58111, 131071, 1994623]) := check empty (by decide +kernel)
  have b8 : Covers (walk [487, 751, 8191, 15583, 16381, 58111, 131071, 1859551, 1994623, 6152191, 33548287]) := check empty (by decide +kernel)
  have b9 : Covers (walk [487, 751, 8191, 15583, 16381, 58111, 131071, 1859551, 1994623, 6152191]) := check (add b8 empty) (by decide +kernel)
  have b10 : Covers (walk [487, 751, 8191, 15583, 16381, 58111, 131071, 1859551, 1994623]) := check (add b9 empty) (by decide +kernel)
  exact check (add b11 (add b10 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b16 : Covers (walk [487, 751, 8191, 15583]) := by
  have b3 : Covers (walk [487, 751, 8191, 15583, 15823, 126583, 131071, 262111, 524287, 1012663, 1048573, 1994623, 4194271]) := check empty (by decide +kernel)
  have b4 : Covers (walk [487, 751, 8191, 15583, 15823, 126583, 131071, 262111, 524287, 1012663]) := check (add b3 empty) (by decide +kernel)
  have b5 : Covers (walk [487, 751, 8191, 15583, 15823, 126583, 131071, 262111, 524287]) := check (add b4 empty) (by decide +kernel)
  have b6 : Covers (walk [487, 751, 8191, 15583, 15823, 126583, 131071, 262111]) := check (add b5 empty) (by decide +kernel)
  have b7 : Covers (walk [487, 751, 8191, 15583, 15823, 126583, 131071]) := check (add b6 empty) (by decide +kernel)
  have b14 : Covers (walk [487, 751, 8191, 15583, 15823]) := check (add b7 empty) (by decide +kernel)
  have b12 : Covers (walk [487, 751, 8191, 15583, 16381, 94207]) := check empty (by decide +kernel)
  exact check (add b14 (add b12 (add b13 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b25 : Covers (walk [487, 907]) := by
  have b20 : Covers (walk [487, 907, 5503, 5843]) := check empty (by decide +kernel)
  have b19 : Covers (walk [487, 907, 5503, 8191, 8647]) := check empty (by decide +kernel)
  have b21 : Covers (walk [487, 907, 5503]) := check (add b20 (add b19 empty)) (by decide +kernel)
  have b22 : Covers (walk [487, 907, 6143]) := check empty (by decide +kernel)
  have b23 : Covers (walk [487, 907, 5441]) := check empty (by decide +kernel)
  exact check (add b21 (add b22 (add b23 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b26 : Covers (walk [487, 1471]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b27 : Covers (walk [487, 1361]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b28 : Covers (walk [487]) := by
  have b15 : Covers (walk [487, 751, 8191, 15823, 16381, 58111]) := check empty (by decide +kernel)
  have b17 : Covers (walk [487, 751, 8191]) := check (add b16 (add b15 empty)) (by decide +kernel)
  have b18 : Covers (walk [487, 751, 6007]) := check empty (by decide +kernel)
  have b0 : Covers (walk [487, 751, 5503, 15583, 58111, 131071, 524287, 1994623]) := check empty (by decide +kernel)
  have b1 : Covers (walk [487, 751, 5503, 15583, 58111, 131071, 524287, 1859551]) := check empty (by decide +kernel)
  have b2 : Covers (walk [487, 751, 5503, 15583, 58111]) := check (add b0 (add b1 empty)) (by decide +kernel)
  have b24 : Covers (walk [487, 751]) := check (add b17 (add b18 (add b2 empty))) (by decide +kernel)
  exact check (add b24 (add b25 (add b26 (add b27 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b30 : Covers (walk [563]) := by
  have b29 : Covers (walk [563, 907, 2251]) := check empty (by decide +kernel)
  exact check (add b29 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b31 : Covers (walk [761]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b32 : Covers (walk [281]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b33 : Covers (walk [907]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b34 : Covers (walk [1031]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b35 : Covers (walk [1103]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b36 : Covers (walk [1361]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b37 : Covers (walk [1471]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b38 : Covers (walk [1523]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b28 (add b30 (add b31 (add b32 (add b33 (add b34 (add b35 (add b36 (add b37 (add b38 empty))))))))))
  exact allRoots st member p hp high residue far T allowed balance inv

end Window227H4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H4 := Window227H4.solved
