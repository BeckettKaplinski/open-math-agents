import OMAReductions.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a177356.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a177356.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @JB-EE

namespace OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1


/-!
An exact finite threshold and a reduction via binary carries.

Rows up to 5277 all vanish by modulus 155942. This is sharp on
both sides, with exactly two exceptional residues on row 5278.
See boundary_row, through_5277 and sharp_deadline. The kernel
checks containment between successive finite sets of residues.
Intervals use the increment in the modulus as elapsed time.

For the unbounded part, carries_iff characterizes termination by
eventual periodicity, using a strict descent in the period.
Theorem sparse_carry_iff leaves only the first odd representatives
of classes that have not merged with an even residue by step n.
H1 and H2 distinguish the two possible first carries.
Neither remaining hypothesis is assumed in the finite result.
-/


open OMA.S_oeis_a177356

/-- Restarting the process at its current modulus does not change its future. -/
lemma advance (b n x t k : ℕ) :
    rumorSeq b n x (t+k) = rumorSeq b (n+t) (rumorSeq b n x t) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, rumorSeq, ih]
    symm
    rw [rumorSeq]
    congr 1
    omega

lemma stay_zero (b n t : ℕ) : rumorSeq b n 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [rumorSeq, ih, Nat.mul_zero, Nat.zero_mod]

lemma at_level (b n x t : ℕ) (h : t ≠ 0 ∨ x ≤ n) : rumorSeq b n x t ≤ n+t := by
  cases t with
  | zero => exact h.resolve_left (by simp)
  | succ t =>
    rw [rumorSeq]
    have := Nat.mod_lt (b * rumorSeq b n x t) (show 0 < t+1+n by omega)
    omega

/-- A check on one row covers every earlier row. -/
lemma earlier_rows {b N M : ℕ} (hNM : N ≤ M)
    (h : ∀ x ≤ N, rumorSeq b N x (M-N) = 0)
    {n : ℕ} (hn : n ≤ N) (x : ℕ) (hx : n < N ∨ x ≤ n) :
    rumorSeq b n x (M-n) = 0 := by
  have le := at_level b n x (N-n) (by omega)
  rw [show M-n = N-n+(M-N) by omega, advance, show n+(N-n) = N by omega]
  exact h _ (by omega)

/-- A set bit marks an allowed residue. The kernel checks inclusion
    of each image in the next set of allowed residues. -/
lemma mask_pass (n k s t : ℕ)
    (h : ((List.range (n+1)).all fun x =>
      !s.testBit x || t.testBit (rumorSeq 2 n x k)) = true)
    (x : ℕ) (hx : x ≤ n ∧ s.testBit x = true) :
    rumorSeq 2 n x k ≤ n+k ∧ t.testBit (rumorSeq 2 n x k) = true := by
  have p := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  exact ⟨at_level _ _ _ _ (Or.inr hx.1), by simpa [hx.2] using p⟩

lemma mask_start (n k t : ℕ)
    (h : ((List.range (n+1)).all fun x =>
      (x == 109 || x == 1429) || t.testBit (rumorSeq 2 n x k)) = true)
    (x : ℕ) (hx : x ≤ n ∧ x ≠ 109 ∧ x ≠ 1429) :
    rumorSeq 2 n x k ≤ n+k ∧ t.testBit (rumorSeq 2 n x k) = true := by
  have p := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  exact ⟨at_level _ _ _ _ (Or.inr hx.1), by simpa [hx.2.1, hx.2.2] using p⟩

lemma mask_finish (n k s : ℕ) (t : List ℕ)
    (h : ((List.range (n+1)).all fun x =>
      !s.testBit x || t.contains (rumorSeq 2 n x k)) = true)
    (x : ℕ) (hx : x ≤ n ∧ s.testBit x = true) :
    rumorSeq 2 n x k ∈ t := by
  have p := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  simpa [hx.2] using p

lemma list_pass (n k : ℕ) (s t : List ℕ)
    (h : (s.all fun x => t.contains (rumorSeq 2 n x k)) = true)
    (x : ℕ) (hx : x ∈ s) :
    rumorSeq 2 n x k ∈ t := by
  simpa using List.all_eq_true.mp h x hx

/- Three individual trajectories, with checkpoints at most 3500 updates apart. -/
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_155752 : rumorSeq 2 155752 20224 189 = 77971 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_152252 : rumorSeq 2 152252 105606 3689 = 77971 := by
  rw [show 3689 = 3500 + 189 by rfl, advance,
    show rumorSeq 2 152252 105606 3500 = 20224 by decide +kernel]
  exact lastHit_155752

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_148752 : rumorSeq 2 148752 112674 7189 = 77971 := by
  rw [show 7189 = 3500 + 3689 by rfl, advance,
    show rumorSeq 2 148752 112674 3500 = 105606 by decide +kernel]
  exact lastHit_152252

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_145252 : rumorSeq 2 145252 73644 10689 = 77971 := by
  rw [show 10689 = 3500 + 7189 by rfl, advance,
    show rumorSeq 2 145252 73644 3500 = 112674 by decide +kernel]
  exact lastHit_148752

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_141752 : rumorSeq 2 141752 134576 14189 = 77971 := by
  rw [show 14189 = 3500 + 10689 by rfl, advance,
    show rumorSeq 2 141752 134576 3500 = 73644 by decide +kernel]
  exact lastHit_145252

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_138252 : rumorSeq 2 138252 30356 17689 = 77971 := by
  rw [show 17689 = 3500 + 14189 by rfl, advance,
    show rumorSeq 2 138252 30356 3500 = 134576 by decide +kernel]
  exact lastHit_141752

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_134752 : rumorSeq 2 134752 56640 21189 = 77971 := by
  rw [show 21189 = 3500 + 17689 by rfl, advance,
    show rumorSeq 2 134752 56640 3500 = 30356 by decide +kernel]
  exact lastHit_138252

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_131252 : rumorSeq 2 131252 95878 24689 = 77971 := by
  rw [show 24689 = 3500 + 21189 by rfl, advance,
    show rumorSeq 2 131252 95878 3500 = 56640 by decide +kernel]
  exact lastHit_134752

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_127752 : rumorSeq 2 127752 87968 28189 = 77971 := by
  rw [show 28189 = 3500 + 24689 by rfl, advance,
    show rumorSeq 2 127752 87968 3500 = 95878 by decide +kernel]
  exact lastHit_131252

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_124252 : rumorSeq 2 124252 62628 31689 = 77971 := by
  rw [show 31689 = 3500 + 28189 by rfl, advance,
    show rumorSeq 2 124252 62628 3500 = 87968 by decide +kernel]
  exact lastHit_127752

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_120752 : rumorSeq 2 120752 81880 35189 = 77971 := by
  rw [show 35189 = 3500 + 31689 by rfl, advance,
    show rumorSeq 2 120752 81880 3500 = 62628 by decide +kernel]
  exact lastHit_124252

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_117252 : rumorSeq 2 117252 79506 38689 = 77971 := by
  rw [show 38689 = 3500 + 35189 by rfl, advance,
    show rumorSeq 2 117252 79506 3500 = 81880 by decide +kernel]
  exact lastHit_120752

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_113752 : rumorSeq 2 113752 70208 42189 = 77971 := by
  rw [show 42189 = 3500 + 38689 by rfl, advance,
    show rumorSeq 2 113752 70208 3500 = 79506 by decide +kernel]
  exact lastHit_117252

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_110252 : rumorSeq 2 110252 65236 45689 = 77971 := by
  rw [show 45689 = 3500 + 42189 by rfl, advance,
    show rumorSeq 2 110252 65236 3500 = 70208 by decide +kernel]
  exact lastHit_113752

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_106752 : rumorSeq 2 106752 20520 49189 = 77971 := by
  rw [show 49189 = 3500 + 45689 by rfl, advance,
    show rumorSeq 2 106752 20520 3500 = 65236 by decide +kernel]
  exact lastHit_110252

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_103252 : rumorSeq 2 103252 87546 52689 = 77971 := by
  rw [show 52689 = 3500 + 49189 by rfl, advance,
    show rumorSeq 2 103252 87546 3500 = 20520 by decide +kernel]
  exact lastHit_106752

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_99752 : rumorSeq 2 99752 61362 56189 = 77971 := by
  rw [show 56189 = 3500 + 52689 by rfl, advance,
    show rumorSeq 2 99752 61362 3500 = 87546 by decide +kernel]
  exact lastHit_103252

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_96252 : rumorSeq 2 96252 3932 59689 = 77971 := by
  rw [show 59689 = 3500 + 56189 by rfl, advance,
    show rumorSeq 2 96252 3932 3500 = 61362 by decide +kernel]
  exact lastHit_99752

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_92752 : rumorSeq 2 92752 3280 63189 = 77971 := by
  rw [show 63189 = 3500 + 59689 by rfl, advance,
    show rumorSeq 2 92752 3280 3500 = 3932 by decide +kernel]
  exact lastHit_96252

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_89252 : rumorSeq 2 89252 56572 66689 = 77971 := by
  rw [show 66689 = 3500 + 63189 by rfl, advance,
    show rumorSeq 2 89252 56572 3500 = 3280 by decide +kernel]
  exact lastHit_92752

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_85752 : rumorSeq 2 85752 28754 70189 = 77971 := by
  rw [show 70189 = 3500 + 66689 by rfl, advance,
    show rumorSeq 2 85752 28754 3500 = 56572 by decide +kernel]
  exact lastHit_89252

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_82252 : rumorSeq 2 82252 62020 73689 = 77971 := by
  rw [show 73689 = 3500 + 70189 by rfl, advance,
    show rumorSeq 2 82252 62020 3500 = 28754 by decide +kernel]
  exact lastHit_85752

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_78752 : rumorSeq 2 78752 13282 77189 = 77971 := by
  rw [show 77189 = 3500 + 73689 by rfl, advance,
    show rumorSeq 2 78752 13282 3500 = 62020 by decide +kernel]
  exact lastHit_82252

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_75252 : rumorSeq 2 75252 10724 80689 = 77971 := by
  rw [show 80689 = 3500 + 77189 by rfl, advance,
    show rumorSeq 2 75252 10724 3500 = 13282 by decide +kernel]
  exact lastHit_78752

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_71752 : rumorSeq 2 71752 56426 84189 = 77971 := by
  rw [show 84189 = 3500 + 80689 by rfl, advance,
    show rumorSeq 2 71752 56426 3500 = 10724 by decide +kernel]
  exact lastHit_75252

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_68252 : rumorSeq 2 68252 8860 87689 = 77971 := by
  rw [show 87689 = 3500 + 84189 by rfl, advance,
    show rumorSeq 2 68252 8860 3500 = 56426 by decide +kernel]
  exact lastHit_71752

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_64752 : rumorSeq 2 64752 61432 91189 = 77971 := by
  rw [show 91189 = 3500 + 87689 by rfl, advance,
    show rumorSeq 2 64752 61432 3500 = 8860 by decide +kernel]
  exact lastHit_68252

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_61252 : rumorSeq 2 61252 33366 94689 = 77971 := by
  rw [show 94689 = 3500 + 91189 by rfl, advance,
    show rumorSeq 2 61252 33366 3500 = 61432 by decide +kernel]
  exact lastHit_64752

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_57752 : rumorSeq 2 57752 8722 98189 = 77971 := by
  rw [show 98189 = 3500 + 94689 by rfl, advance,
    show rumorSeq 2 57752 8722 3500 = 33366 by decide +kernel]
  exact lastHit_61252

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_54252 : rumorSeq 2 54252 7042 101689 = 77971 := by
  rw [show 101689 = 3500 + 98189 by rfl, advance,
    show rumorSeq 2 54252 7042 3500 = 8722 by decide +kernel]
  exact lastHit_57752

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_50752 : rumorSeq 2 50752 16426 105189 = 77971 := by
  rw [show 105189 = 3500 + 101689 by rfl, advance,
    show rumorSeq 2 50752 16426 3500 = 7042 by decide +kernel]
  exact lastHit_54252

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_47252 : rumorSeq 2 47252 16246 108689 = 77971 := by
  rw [show 108689 = 3500 + 105189 by rfl, advance,
    show rumorSeq 2 47252 16246 3500 = 16426 by decide +kernel]
  exact lastHit_50752

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_43752 : rumorSeq 2 43752 39442 112189 = 77971 := by
  rw [show 112189 = 3500 + 108689 by rfl, advance,
    show rumorSeq 2 43752 39442 3500 = 16246 by decide +kernel]
  exact lastHit_47252

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_40252 : rumorSeq 2 40252 30132 115689 = 77971 := by
  rw [show 115689 = 3500 + 112189 by rfl, advance,
    show rumorSeq 2 40252 30132 3500 = 39442 by decide +kernel]
  exact lastHit_43752

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_36752 : rumorSeq 2 36752 15104 119189 = 77971 := by
  rw [show 119189 = 3500 + 115689 by rfl, advance,
    show rumorSeq 2 36752 15104 3500 = 30132 by decide +kernel]
  exact lastHit_40252

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_33252 : rumorSeq 2 33252 22432 122689 = 77971 := by
  rw [show 122689 = 3500 + 119189 by rfl, advance,
    show rumorSeq 2 33252 22432 3500 = 15104 by decide +kernel]
  exact lastHit_36752

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma lastHit_29752 : rumorSeq 2 29752 27770 126189 = 77971 := by
  rw [show 126189 = 3500 + 122689 by rfl, advance,
    show rumorSeq 2 29752 27770 3500 = 22432 by decide +kernel]
  exact lastHit_33252

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_155780 : rumorSeq 2 155780 145046 162 = 2 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_152280 : rumorSeq 2 152280 147906 3662 = 2 := by
  rw [show 3662 = 3500 + 162 by rfl, advance,
    show rumorSeq 2 152280 147906 3500 = 145046 by decide +kernel]
  exact finalMiss_155780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_148780 : rumorSeq 2 148780 12062 7162 = 2 := by
  rw [show 7162 = 3500 + 3662 by rfl, advance,
    show rumorSeq 2 148780 12062 3500 = 147906 by decide +kernel]
  exact finalMiss_152280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_145280 : rumorSeq 2 145280 26200 10662 = 2 := by
  rw [show 10662 = 3500 + 7162 by rfl, advance,
    show rumorSeq 2 145280 26200 3500 = 12062 by decide +kernel]
  exact finalMiss_148780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_141780 : rumorSeq 2 141780 60198 14162 = 2 := by
  rw [show 14162 = 3500 + 10662 by rfl, advance,
    show rumorSeq 2 141780 60198 3500 = 26200 by decide +kernel]
  exact finalMiss_145280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_138280 : rumorSeq 2 138280 7754 17662 = 2 := by
  rw [show 17662 = 3500 + 14162 by rfl, advance,
    show rumorSeq 2 138280 7754 3500 = 60198 by decide +kernel]
  exact finalMiss_141780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_134780 : rumorSeq 2 134780 17028 21162 = 2 := by
  rw [show 21162 = 3500 + 17662 by rfl, advance,
    show rumorSeq 2 134780 17028 3500 = 7754 by decide +kernel]
  exact finalMiss_138280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_131280 : rumorSeq 2 131280 70610 24662 = 2 := by
  rw [show 24662 = 3500 + 21162 by rfl, advance,
    show rumorSeq 2 131280 70610 3500 = 17028 by decide +kernel]
  exact finalMiss_134780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_127780 : rumorSeq 2 127780 4216 28162 = 2 := by
  rw [show 28162 = 3500 + 24662 by rfl, advance,
    show rumorSeq 2 127780 4216 3500 = 70610 by decide +kernel]
  exact finalMiss_131280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_124280 : rumorSeq 2 124280 106688 31662 = 2 := by
  rw [show 31662 = 3500 + 28162 by rfl, advance,
    show rumorSeq 2 124280 106688 3500 = 4216 by decide +kernel]
  exact finalMiss_127780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_120780 : rumorSeq 2 120780 55748 35162 = 2 := by
  rw [show 35162 = 3500 + 31662 by rfl, advance,
    show rumorSeq 2 120780 55748 3500 = 106688 by decide +kernel]
  exact finalMiss_124280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_117280 : rumorSeq 2 117280 89498 38662 = 2 := by
  rw [show 38662 = 3500 + 35162 by rfl, advance,
    show rumorSeq 2 117280 89498 3500 = 55748 by decide +kernel]
  exact finalMiss_120780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_113780 : rumorSeq 2 113780 104370 42162 = 2 := by
  rw [show 42162 = 3500 + 38662 by rfl, advance,
    show rumorSeq 2 113780 104370 3500 = 89498 by decide +kernel]
  exact finalMiss_117280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_110280 : rumorSeq 2 110280 69128 45662 = 2 := by
  rw [show 45662 = 3500 + 42162 by rfl, advance,
    show rumorSeq 2 110280 69128 3500 = 104370 by decide +kernel]
  exact finalMiss_113780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_106780 : rumorSeq 2 106780 18082 49162 = 2 := by
  rw [show 49162 = 3500 + 45662 by rfl, advance,
    show rumorSeq 2 106780 18082 3500 = 69128 by decide +kernel]
  exact finalMiss_110280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_103280 : rumorSeq 2 103280 60344 52662 = 2 := by
  rw [show 52662 = 3500 + 49162 by rfl, advance,
    show rumorSeq 2 103280 60344 3500 = 18082 by decide +kernel]
  exact finalMiss_106780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_99780 : rumorSeq 2 99780 87372 56162 = 2 := by
  rw [show 56162 = 3500 + 52662 by rfl, advance,
    show rumorSeq 2 99780 87372 3500 = 60344 by decide +kernel]
  exact finalMiss_103280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_96280 : rumorSeq 2 96280 33146 59662 = 2 := by
  rw [show 59662 = 3500 + 56162 by rfl, advance,
    show rumorSeq 2 96280 33146 3500 = 87372 by decide +kernel]
  exact finalMiss_99780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_92780 : rumorSeq 2 92780 77334 63162 = 2 := by
  rw [show 63162 = 3500 + 59662 by rfl, advance,
    show rumorSeq 2 92780 77334 3500 = 33146 by decide +kernel]
  exact finalMiss_96280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_89280 : rumorSeq 2 89280 31776 66662 = 2 := by
  rw [show 66662 = 3500 + 63162 by rfl, advance,
    show rumorSeq 2 89280 31776 3500 = 77334 by decide +kernel]
  exact finalMiss_92780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_85780 : rumorSeq 2 85780 21034 70162 = 2 := by
  rw [show 70162 = 3500 + 66662 by rfl, advance,
    show rumorSeq 2 85780 21034 3500 = 31776 by decide +kernel]
  exact finalMiss_89280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_82280 : rumorSeq 2 82280 64274 73662 = 2 := by
  rw [show 73662 = 3500 + 70162 by rfl, advance,
    show rumorSeq 2 82280 64274 3500 = 21034 by decide +kernel]
  exact finalMiss_85780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_78780 : rumorSeq 2 78780 33414 77162 = 2 := by
  rw [show 77162 = 3500 + 73662 by rfl, advance,
    show rumorSeq 2 78780 33414 3500 = 64274 by decide +kernel]
  exact finalMiss_82280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_75280 : rumorSeq 2 75280 51538 80662 = 2 := by
  rw [show 80662 = 3500 + 77162 by rfl, advance,
    show rumorSeq 2 75280 51538 3500 = 33414 by decide +kernel]
  exact finalMiss_78780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_71780 : rumorSeq 2 71780 11434 84162 = 2 := by
  rw [show 84162 = 3500 + 80662 by rfl, advance,
    show rumorSeq 2 71780 11434 3500 = 51538 by decide +kernel]
  exact finalMiss_75280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_68280 : rumorSeq 2 68280 22746 87662 = 2 := by
  rw [show 87662 = 3500 + 84162 by rfl, advance,
    show rumorSeq 2 68280 22746 3500 = 11434 by decide +kernel]
  exact finalMiss_71780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_64780 : rumorSeq 2 64780 38626 91162 = 2 := by
  rw [show 91162 = 3500 + 87662 by rfl, advance,
    show rumorSeq 2 64780 38626 3500 = 22746 by decide +kernel]
  exact finalMiss_68280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_61280 : rumorSeq 2 61280 56264 94662 = 2 := by
  rw [show 94662 = 3500 + 91162 by rfl, advance,
    show rumorSeq 2 61280 56264 3500 = 38626 by decide +kernel]
  exact finalMiss_64780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_57780 : rumorSeq 2 57780 55862 98162 = 2 := by
  rw [show 98162 = 3500 + 94662 by rfl, advance,
    show rumorSeq 2 57780 55862 3500 = 56264 by decide +kernel]
  exact finalMiss_61280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_54280 : rumorSeq 2 54280 39552 101662 = 2 := by
  rw [show 101662 = 3500 + 98162 by rfl, advance,
    show rumorSeq 2 54280 39552 3500 = 55862 by decide +kernel]
  exact finalMiss_57780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_50780 : rumorSeq 2 50780 9368 105162 = 2 := by
  rw [show 105162 = 3500 + 101662 by rfl, advance,
    show rumorSeq 2 50780 9368 3500 = 39552 by decide +kernel]
  exact finalMiss_54280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_47280 : rumorSeq 2 47280 35960 108662 = 2 := by
  rw [show 108662 = 3500 + 105162 by rfl, advance,
    show rumorSeq 2 47280 35960 3500 = 9368 by decide +kernel]
  exact finalMiss_50780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_43780 : rumorSeq 2 43780 40180 112162 = 2 := by
  rw [show 112162 = 3500 + 108662 by rfl, advance,
    show rumorSeq 2 43780 40180 3500 = 35960 by decide +kernel]
  exact finalMiss_47280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_40280 : rumorSeq 2 40280 28562 115662 = 2 := by
  rw [show 115662 = 3500 + 112162 by rfl, advance,
    show rumorSeq 2 40280 28562 3500 = 40180 by decide +kernel]
  exact finalMiss_43780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_36780 : rumorSeq 2 36780 16304 119162 = 2 := by
  rw [show 119162 = 3500 + 115662 by rfl, advance,
    show rumorSeq 2 36780 16304 3500 = 28562 by decide +kernel]
  exact finalMiss_40280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_33280 : rumorSeq 2 33280 10138 122662 = 2 := by
  rw [show 122662 = 3500 + 119162 by rfl, advance,
    show rumorSeq 2 33280 10138 3500 = 16304 by decide +kernel]
  exact finalMiss_36780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_29780 : rumorSeq 2 29780 3672 126162 = 2 := by
  rw [show 126162 = 3500 + 122662 by rfl, advance,
    show rumorSeq 2 29780 3672 3500 = 10138 by decide +kernel]
  exact finalMiss_33280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_26280 : rumorSeq 2 26280 9266 129662 = 2 := by
  rw [show 129662 = 3500 + 126162 by rfl, advance,
    show rumorSeq 2 26280 9266 3500 = 3672 by decide +kernel]
  exact finalMiss_29780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_22780 : rumorSeq 2 22780 15298 133162 = 2 := by
  rw [show 133162 = 3500 + 129662 by rfl, advance,
    show rumorSeq 2 22780 15298 3500 = 9266 by decide +kernel]
  exact finalMiss_26280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_19280 : rumorSeq 2 19280 2896 136662 = 2 := by
  rw [show 136662 = 3500 + 133162 by rfl, advance,
    show rumorSeq 2 19280 2896 3500 = 15298 by decide +kernel]
  exact finalMiss_22780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_15780 : rumorSeq 2 15780 8138 140162 = 2 := by
  rw [show 140162 = 3500 + 136662 by rfl, advance,
    show rumorSeq 2 15780 8138 3500 = 2896 by decide +kernel]
  exact finalMiss_19280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_12280 : rumorSeq 2 12280 7178 143662 = 2 := by
  rw [show 143662 = 3500 + 140162 by rfl, advance,
    show rumorSeq 2 12280 7178 3500 = 8138 by decide +kernel]
  exact finalMiss_15780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_8780 : rumorSeq 2 8780 2188 147162 = 2 := by
  rw [show 147162 = 3500 + 143662 by rfl, advance,
    show rumorSeq 2 8780 2188 3500 = 7178 by decide +kernel]
  exact finalMiss_12280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma finalMiss_5280 : rumorSeq 2 5280 436 150662 = 2 := by
  rw [show 150662 = 3500 + 147162 by rfl, advance,
    show rumorSeq 2 5280 436 3500 = 2188 by decide +kernel]
  exact finalMiss_8780

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma exampleLate_26277 : rumorSeq 2 26277 16899 3475 = 27770 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma exampleLate_22777 : rumorSeq 2 22777 19376 6975 = 27770 := by
  rw [show 6975 = 3500 + 3475 by rfl, advance,
    show rumorSeq 2 22777 19376 3500 = 16899 by decide +kernel]
  exact exampleLate_26277

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma exampleLate_19277 : rumorSeq 2 19277 1379 10475 = 27770 := by
  rw [show 10475 = 3500 + 6975 by rfl, advance,
    show rumorSeq 2 19277 1379 3500 = 19376 by decide +kernel]
  exact exampleLate_22777

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma exampleLate_15777 : rumorSeq 2 15777 14788 13975 = 27770 := by
  rw [show 13975 = 3500 + 10475 by rfl, advance,
    show rumorSeq 2 15777 14788 3500 = 1379 by decide +kernel]
  exact exampleLate_19277

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma exampleLate_12277 : rumorSeq 2 12277 7919 17475 = 27770 := by
  rw [show 17475 = 3500 + 13975 by rfl, advance,
    show rumorSeq 2 12277 7919 3500 = 14788 by decide +kernel]
  exact exampleLate_15777

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma exampleLate_8777 : rumorSeq 2 8777 7488 20975 = 27770 := by
  rw [show 20975 = 3500 + 17475 by rfl, advance,
    show rumorSeq 2 8777 7488 3500 = 7919 by decide +kernel]
  exact exampleLate_12277

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma exampleLate_5277 : rumorSeq 2 5277 5015 24475 = 27770 := by
  rw [show 24475 = 3500 + 20975 by rfl, advance,
    show rumorSeq 2 5277 5015 3500 = 7488 by decide +kernel]
  exact exampleLate_8777

/- All remaining starts on row 5278 collapse to 0 or 27770 by row 29752. -/
lemma passage_29752 (x : ℕ) (hx : x ∈ ([0, 27770] : List ℕ)) :
    rumorSeq 2 29752 x 126190 = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact stay_zero _ _ _
  · rw [show 126190 = 126189 + 1 by rfl, advance, lastHit_29752]
    decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma passage_27500 (x : ℕ) (hx : x ∈ ([0, 1498, 20556] : List ℕ)) :
    rumorSeq 2 27500 x 128442 = 0 := by
  rw [show 128442 = 2252+126190 by rfl, advance]
  exact passage_29752 _ (list_pass 27500 2252 [0, 1498, 20556] [0, 27770] (by decide +kernel) x hx)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma passage_25500 (x : ℕ) (hx : x ∈ ([0, 5816, 21818] : List ℕ)) :
    rumorSeq 2 25500 x 130442 = 0 := by
  rw [show 130442 = 2000+128442 by rfl, advance]
  exact passage_27500 _ (list_pass 25500 2000 [0, 5816, 21818] [0, 1498, 20556] (by decide +kernel) x hx)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma passage_22500 (x : ℕ) (hx : x ∈ ([0, 4080, 8440] : List ℕ)) :
    rumorSeq 2 22500 x 133442 = 0 := by
  rw [show 133442 = 3000+130442 by rfl, advance]
  exact passage_25500 _ (list_pass 22500 3000 [0, 4080, 8440] [0, 5816, 21818] (by decide +kernel) x hx)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma passage_19500 (x : ℕ) (hx : x ∈ ([0, 1964, 4350] : List ℕ)) :
    rumorSeq 2 19500 x 136442 = 0 := by
  rw [show 136442 = 3000+133442 by rfl, advance]
  exact passage_22500 _ (list_pass 19500 3000 [0, 1964, 4350] [0, 4080, 8440] (by decide +kernel) x hx)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma passage_16384 (x : ℕ) (hx : x ∈ ([0, 24, 9560] : List ℕ)) :
    rumorSeq 2 16384 x 139558 = 0 := by
  rw [show 139558 = 3116+136442 by rfl, advance]
  exact passage_19500 _ (list_pass 16384 3116 [0, 24, 9560] [0, 1964, 4350] (by decide +kernel) x hx)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma passage_14750 (x : ℕ) (hx : x ∈ ([0, 378, 5328, 14374] : List ℕ)) :
    rumorSeq 2 14750 x 141192 = 0 := by
  rw [show 141192 = 1634+139558 by rfl, advance]
  exact passage_16384 _ (list_pass 14750 1634 [0, 378, 5328, 14374] [0, 24, 9560] (by decide +kernel) x hx)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma passage_12230 (x : ℕ) (hx : x ∈ ([0, 2, 162, 6600, 12070] : List ℕ)) :
    rumorSeq 2 12230 x 143712 = 0 := by
  rw [show 143712 = 2520+141192 by rfl, advance]
  exact passage_14750 _ (list_pass 12230 2520 [0, 2, 162, 6600, 12070] [0, 378, 5328, 14374] (by decide +kernel) x hx)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma passage_9374 (x : ℕ) (hx : x ∈ ([0, 378, 734, 1472, 8258, 8642, 8998] : List ℕ)) :
    rumorSeq 2 9374 x 146568 = 0 := by
  rw [show 146568 = 2856+143712 by rfl, advance]
  exact passage_12230 _ (list_pass 9374 2856 [0, 378, 734, 1472, 8258, 8642, 8998] [0, 2, 162, 6600, 12070] (by decide +kernel) x hx)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma passage_7326 (x : ℕ) (hx : x ∈ ([0, 352, 978, 1290, 3338, 3990, 4752, 5526, 6350] : List ℕ)) :
    rumorSeq 2 7326 x 148616 = 0 := by
  rw [show 148616 = 2048+146568 by rfl, advance]
  exact passage_9374 _ (list_pass 7326 2048 [0, 352, 978, 1290, 3338, 3990, 4752, 5526, 6350] [0, 378, 734, 1472, 8258, 8642, 8998] (by decide +kernel) x hx)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma passage_6302 (x : ℕ) (hx : x ∈ ([0, 26, 352, 494, 624, 1022, 1168, 1402, 1768, 2288, 2426, 3878, 4008, 4016, 4536, 4902, 5282, 5680, 5810, 5952, 5968, 6278] : List ℕ)) :
    rumorSeq 2 6302 x 149640 = 0 := by
  rw [show 149640 = 1024+148616 by rfl, advance]
  exact passage_7326 _ (list_pass 6302 1024 [0, 26, 352, 494, 624, 1022, 1168, 1402, 1768, 2288, 2426, 3878, 4008, 4016, 4536, 4902, 5282, 5680, 5810, 5952, 5968, 6278] [0, 352, 978, 1290, 3338, 3990, 4752, 5526, 6350] (by decide +kernel) x hx)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma passage_5790 (x : ℕ) (hx : x ≤ 5790 ∧ (0x1000000040000000000000000000000000000000000000000000001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000004040000000000000000000000000000000000000000000000000000000000000000010000000000000100000000000000000000000000000000000100000000000400000000000000000000000000000000010000000000040000000000400000000000000000000100000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000100000001010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010100000001000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000001000000000000000000000400000000004000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000001000000000000010000000000000000000000000000000000000000000000000000000000000000004040040000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000100000000000000000000000000000000000000000000004000000100000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000001 : ℕ).testBit x = true) :
    rumorSeq 2 5790 x 150152 = 0 := by
  rw [show 150152 = 512+149640 by rfl, advance]
  exact passage_6302 _ (mask_finish 5790 512 0x1000000040000000000000000000000000000000000000000000001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000004040000000000000000000000000000000000000000000000000000000000000000010000000000000100000000000000000000000000000000000100000000000400000000000000000000000000000000010000000000040000000000400000000000000000000100000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000100000001010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010100000001000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000001000000000000000000000400000000004000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000001000000000000010000000000000000000000000000000000000000000000000000000000000000004040040000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000100000000000000000000000000000000000000000000004000000100000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000001 [0, 26, 352, 494, 624, 1022, 1168, 1402, 1768, 2288, 2426, 3878, 4008, 4016, 4536, 4902, 5282, 5680, 5810, 5952, 5968, 6278] (by decide +kernel) x hx)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma passage_5534 (x : ℕ) (hx : x ≤ 5534 ∧ (0x10000400001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000004000000100000000000000000000040000000000000000000000000401000040000000000000004000000000000000000000000000400000000000000000000000410000000000000000000000000000000100000000000001000000400100000000000000000000000000000401000000000000000400000400000000000000000000000000010000000000000100014000000000000000000001010400000000000000000000010000000000000000000000000000010000000000000000000000000100000100000000000000000100000000000000000100000100000000000000000000000001000000000000000000000000000001000000000000000000000041010000000000000000000005000100000000000001000000000000000000000000000140000040000000000000010040000000000000000000000000000100040000010000000000000100000000000100000000000000000001040000000000000000000000040000000000000000000000000004000000000000000400010040000000000000000000000000400000000000000000000100000004000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400010400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000040001000000000000000100000001000000000000000000000101 : ℕ).testBit x = true) :
    rumorSeq 2 5534 x 150408 = 0 := by
  rw [show 150408 = 256+150152 by rfl, advance]
  exact passage_5790 _ (mask_pass 5534 256 0x10000400001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000004000000100000000000000000000040000000000000000000000000401000040000000000000004000000000000000000000000000400000000000000000000000410000000000000000000000000000000100000000000001000000400100000000000000000000000000000401000000000000000400000400000000000000000000000000010000000000000100014000000000000000000001010400000000000000000000010000000000000000000000000000010000000000000000000000000100000100000000000000000100000000000000000100000100000000000000000000000001000000000000000000000000000001000000000000000000000041010000000000000000000005000100000000000001000000000000000000000000000140000040000000000000010040000000000000000000000000000100040000010000000000000100000000000100000000000000000001040000000000000000000000040000000000000000000000000004000000000000000400010040000000000000000000000000400000000000000000000100000004000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400010400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000040001000000000000000100000001000000000000000000000101 0x1000000040000000000000000000000000000000000000000000001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000004040000000000000000000000000000000000000000000000000000000000000000010000000000000100000000000000000000000000000000000100000000000400000000000000000000000000000000010000000000040000000000400000000000000000000100000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000100000001010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010100000001000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000001000000000000000000000400000000004000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000001000000000000010000000000000000000000000000000000000000000000000000000000000000004040040000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000100000000000000000000000000000000000000000000004000000100000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000001 (by decide +kernel) x hx)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma passage_5406 (x : ℕ) (hx : x ≤ 5406 ∧ (0x400000000000000010000000000000000010000000004010000000000000000000000400000000004000000000000000000040001000501000000010001000004000000000000000001000100000000000000000000000000000400000100000000000001000000000000000100400000000100000000000100400000000004000000000400000001000000000001000400010000000000004040000000010000000000000001000000000100010000000000000404000000010000000000040141000001000001000001004000000000000000000000000400400001010004000100400000000000000000000100000040004400000100000000000000000000000000000000000100000000000001000400000000000100000005000400000000014000000100000000000001000000000040050001000100000000000000000000400000000040010000000000010004000000000400000000000000000001000100014004000000000100000000000001000000050000000000400140000001000000000000400100000000000001000000000000000000000000000000000001000000440004000001000000000000000000000401000040010100000400400000000000000000000000040100000100000100040105004000000000010000000040400000000000010101000000000100000000000000010000000004040000000000010000400100000000000100000000400000000040000000000401000000000001000000000401000000000000000100000000000001000000400000000000000000000000000001000100000000000000000040000100010000000101400100004000000000000000000040000000000400000000000000000000010040000000010000000000040000000000000000000000400000000001 : ℕ).testBit x = true) :
    rumorSeq 2 5406 x 150536 = 0 := by
  rw [show 150536 = 128+150408 by rfl, advance]
  exact passage_5534 _ (mask_pass 5406 128 0x400000000000000010000000000000000010000000004010000000000000000000000400000000004000000000000000000040001000501000000010001000004000000000000000001000100000000000000000000000000000400000100000000000001000000000000000100400000000100000000000100400000000004000000000400000001000000000001000400010000000000004040000000010000000000000001000000000100010000000000000404000000010000000000040141000001000001000001004000000000000000000000000400400001010004000100400000000000000000000100000040004400000100000000000000000000000000000000000100000000000001000400000000000100000005000400000000014000000100000000000001000000000040050001000100000000000000000000400000000040010000000000010004000000000400000000000000000001000100014004000000000100000000000001000000050000000000400140000001000000000000400100000000000001000000000000000000000000000000000001000000440004000001000000000000000000000401000040010100000400400000000000000000000000040100000100000100040105004000000000010000000040400000000000010101000000000100000000000000010000000004040000000000010000400100000000000100000000400000000040000000000401000000000001000000000401000000000000000100000000000001000000400000000000000000000000000001000100000000000000000040000100010000000101400100004000000000000000000040000000000400000000000000000000010040000000010000000000040000000000000000000000400000000001 0x10000400001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000004000000100000000000000000000040000000000000000000000000401000040000000000000004000000000000000000000000000400000000000000000000000410000000000000000000000000000000100000000000001000000400100000000000000000000000000000401000000000000000400000400000000000000000000000000010000000000000100014000000000000000000001010400000000000000000000010000000000000000000000000000010000000000000000000000000100000100000000000000000100000000000000000100000100000000000000000000000001000000000000000000000000000001000000000000000000000041010000000000000000000005000100000000000001000000000000000000000000000140000040000000000000010040000000000000000000000000000100040000010000000000000100000000000100000000000000000001040000000000000000000000040000000000000000000000000004000000000000000400010040000000000000000000000000400000000000000000000100000004000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400010400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000040001000000000000000100000001000000000000000000000101 (by decide +kernel) x hx)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma passage_5342 (x : ℕ) (hx : x ≤ 5342 ∧ (0x400014400000000000400004140010400000000000100010000000140000000000000000000000100004000000000004044000000000000000004000000000001000100000001000001400101000100000004440041000001000000400141400045000000010101000041000000410040400001000000010000040044000000000000040001000000000100000000000000000401004000400000000000050001040000010000040100404000010040400101010000000101050500404000004440054400000000000140010500000400000000000000010000000000000000000000000104010400000000000001000400000000000000010100000140000000000405000000000105000005000540000004040041000101000000000105440005000005410001000004000000000041000001000000000101000000000000000000000100010001000100000000000000000000010100000000010000010400000000004000010001044000014000454100010000010100010400404000000540014000014100000000014040000000000500000101000000000000000040010000000000000041004100000000000000000000000001000000000000000040000141000500000000000045400444000004040141410100000001010100040401000004040100400001000000410001400000000000040004010040000000000000000100000000010000400000000000004400400001000000010000040401040000010400010101000000014400050500040000010000010400444000000100010100050000010000000100010000000000004000000000000000004404000000000004000100000000000000000000000500000001000100000000000041000504000040000000000045000040000000000101 : ℕ).testBit x = true) :
    rumorSeq 2 5342 x 150600 = 0 := by
  rw [show 150600 = 64+150536 by rfl, advance]
  exact passage_5406 _ (mask_pass 5342 64 0x400014400000000000400004140010400000000000100010000000140000000000000000000000100004000000000004044000000000000000004000000000001000100000001000001400101000100000004440041000001000000400141400045000000010101000041000000410040400001000000010000040044000000000000040001000000000100000000000000000401004000400000000000050001040000010000040100404000010040400101010000000101050500404000004440054400000000000140010500000400000000000000010000000000000000000000000104010400000000000001000400000000000000010100000140000000000405000000000105000005000540000004040041000101000000000105440005000005410001000004000000000041000001000000000101000000000000000000000100010001000100000000000000000000010100000000010000010400000000004000010001044000014000454100010000010100010400404000000540014000014100000000014040000000000500000101000000000000000040010000000000000041004100000000000000000000000001000000000000000040000141000500000000000045400444000004040141410100000001010100040401000004040100400001000000410001400000000000040004010040000000000000000100000000010000400000000000004400400001000000010000040401040000010400010101000000014400050500040000010000010400444000000100010100050000010000000100010000000000004000000000000000004404000000000004000100000000000000000000000500000001000100000000000041000504000040000000000045000040000000000101 0x400000000000000010000000000000000010000000004010000000000000000000000400000000004000000000000000000040001000501000000010001000004000000000000000001000100000000000000000000000000000400000100000000000001000000000000000100400000000100000000000100400000000004000000000400000001000000000001000400010000000000004040000000010000000000000001000000000100010000000000000404000000010000000000040141000001000001000001004000000000000000000000000400400001010004000100400000000000000000000100000040004400000100000000000000000000000000000000000100000000000001000400000000000100000005000400000000014000000100000000000001000000000040050001000100000000000000000000400000000040010000000000010004000000000400000000000000000001000100014004000000000100000000000001000000050000000000400140000001000000000000400100000000000001000000000000000000000000000000000001000000440004000001000000000000000000000401000040010100000400400000000000000000000000040100000100000100040105004000000000010000000040400000000000010101000000000100000000000000010000000004040000000000010000400100000000000100000000400000000040000000000401000000000001000000000401000000000000000100000000000001000000400000000000000000000000000001000100000000000000000040000100010000000101400100004000000000000000000040000000000400000000000000000000010040000000010000000000040000000000000000000000400000000001 (by decide +kernel) x hx)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma passage_5310 (x : ℕ) (hx : x ≤ 5310 ∧ (0x40500410000040440400100000500450000044000400100010500040004040104000001454101000101010100000501050100400001004500000100400400000445044100000404414000000500404000000041440000004105000400050401000004000141004001014001000000000101000001414101400000014100000000450441000100004000010001054145000004010000000041050004000044410100040044010040000541004000010004440000000104040000000405000000044000410001000140000100050441010000044100400000414140000004404505000400044100000105010541000101040400400141454140000100010400000445004100000101414001000100414100010441040000000104410400054101000000010040000001010105010000010504000000014501000001040100010004450041000104044140000005044041000104014440010001004100000101450000000041410000010141010100000004010000000101054000410441000000004104410001050401000100050501000001040144400000410001000005054505000400404101000105410141000001044000400101440440000005050400000401044000010104414001000005000100010400044000000140400000004041000000004440010000040105400004010044004001010444000040014104000000010040000145054100010000040001000104414400000001050000000501050500000101000000000100050100040105000040000100414000400141040000004504000000040401400000050440400001044144400000400401000001440100000401014101400001010101000101054500000041004040004001410001000400044000014401400001000404404000010401404001 : ℕ).testBit x = true) :
    rumorSeq 2 5310 x 150632 = 0 := by
  rw [show 150632 = 32+150600 by rfl, advance]
  exact passage_5342 _ (mask_pass 5310 32 0x40500410000040440400100000500450000044000400100010500040004040104000001454101000101010100000501050100400001004500000100400400000445044100000404414000000500404000000041440000004105000400050401000004000141004001014001000000000101000001414101400000014100000000450441000100004000010001054145000004010000000041050004000044410100040044010040000541004000010004440000000104040000000405000000044000410001000140000100050441010000044100400000414140000004404505000400044100000105010541000101040400400141454140000100010400000445004100000101414001000100414100010441040000000104410400054101000000010040000001010105010000010504000000014501000001040100010004450041000104044140000005044041000104014440010001004100000101450000000041410000010141010100000004010000000101054000410441000000004104410001050401000100050501000001040144400000410001000005054505000400404101000105410141000001044000400101440440000005050400000401044000010104414001000005000100010400044000000140400000004041000000004440010000040105400004010044004001010444000040014104000000010040000145054100010000040001000104414400000001050000000501050500000101000000000100050100040105000040000100414000400141040000004504000000040401400000050440400001044144400000400401000001440100000401014101400001010101000101054500000041004040004001410001000400044000014401400001000404404000010401404001 0x400014400000000000400004140010400000000000100010000000140000000000000000000000100004000000000004044000000000000000004000000000001000100000001000001400101000100000004440041000001000000400141400045000000010101000041000000410040400001000000010000040044000000000000040001000000000100000000000000000401004000400000000000050001040000010000040100404000010040400101010000000101050500404000004440054400000000000140010500000400000000000000010000000000000000000000000104010400000000000001000400000000000000010100000140000000000405000000000105000005000540000004040041000101000000000105440005000005410001000004000000000041000001000000000101000000000000000000000100010001000100000000000000000000010100000000010000010400000000004000010001044000014000454100010000010100010400404000000540014000014100000000014040000000000500000101000000000000000040010000000000000041004100000000000000000000000001000000000000000040000141000500000000000045400444000004040141410100000001010100040401000004040100400001000000410001400000000000040004010040000000000000000100000000010000400000000000004400400001000000010000040401040000010400010101000000014400050500040000010000010400444000000100010100050000010000000100010000000000004000000000000000004404000000000004000100000000000000000000000500000001000100000000000041000504000040000000000045000040000000000101 (by decide +kernel) x hx)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma passage_5294 (x : ℕ) (hx : x ≤ 5294 ∧ (0x545400001454541000000000001054545000005454545410001054545000000000000054505400001454545050000044545400000000000010501410001054545414000014505000000000000010145450000050145454100010101450000000000000545454000004145454500000545454000000000000145454100010545454540000145454100000000000105454500000545454541000105454500000000000001454540000145454540000005454500000000000000454441000105454545400000414141000000000001050545000004454545410000054545000000000000054145400001050545450000050545400000000000014545410001014545454000014545410000000000010545450000054545454100010545450000000000000545444000014545454400000545454000000000000101450100010545454500000105454000000000000005454100000145454541000101450100000000000005454540000045454545000004454540000000000001454541000105454545400001454541000000000001054545000005454545010001054545000000000000054541400001454541410000054505400000000000014545400001054545444000014541410000000000010505040000054545454100010445440000000000000145454000010545454500000545450000000000000145454100010545454540000145454100000000000105454500000545454541000105454500000000000005454540000145454504000005454540000000000001450101000105454501400001454501000000000000014145000005054545410001050141000000000000054544400001414545450000054145400000000000014545410001054545454000014545410000000000010545450000054545 : ℕ).testBit x = true) :
    rumorSeq 2 5294 x 150648 = 0 := by
  rw [show 150648 = 16+150632 by rfl, advance]
  exact passage_5310 _ (mask_pass 5294 16 0x545400001454541000000000001054545000005454545410001054545000000000000054505400001454545050000044545400000000000010501410001054545414000014505000000000000010145450000050145454100010101450000000000000545454000004145454500000545454000000000000145454100010545454540000145454100000000000105454500000545454541000105454500000000000001454540000145454540000005454500000000000000454441000105454545400000414141000000000001050545000004454545410000054545000000000000054145400001050545450000050545400000000000014545410001014545454000014545410000000000010545450000054545454100010545450000000000000545444000014545454400000545454000000000000101450100010545454500000105454000000000000005454100000145454541000101450100000000000005454540000045454545000004454540000000000001454541000105454545400001454541000000000001054545000005454545010001054545000000000000054541400001454541410000054505400000000000014545400001054545444000014541410000000000010505040000054545454100010445440000000000000145454000010545454500000545450000000000000145454100010545454540000145454100000000000105454500000545454541000105454500000000000005454540000145454504000005454540000000000001450101000105454501400001454501000000000000014145000005054545410001050141000000000000054544400001414545450000054145400000000000014545410001054545454000014545410000000000010545450000054545 0x40500410000040440400100000500450000044000400100010500040004040104000001454101000101010100000501050100400001004500000100400400000445044100000404414000000500404000000041440000004105000400050401000004000141004001014001000000000101000001414101400000014100000000450441000100004000010001054145000004010000000041050004000044410100040044010040000541004000010004440000000104040000000405000000044000410001000140000100050441010000044100400000414140000004404505000400044100000105010541000101040400400141454140000100010400000445004100000101414001000100414100010441040000000104410400054101000000010040000001010105010000010504000000014501000001040100010004450041000104044140000005044041000104014440010001004100000101450000000041410000010141010100000004010000000101054000410441000000004104410001050401000100050501000001040144400000410001000005054505000400404101000105410141000001044000400101440440000005050400000401044000010104414001000005000100010400044000000140400000004041000000004440010000040105400004010044004001010444000040014104000000010040000145054100010000040001000104414400000001050000000501050500000101000000000100050100040105000040000100414000400141040000004504000000040401400000050440400001044144400000400401000001440100000401014101400001010101000101054500000041004040004001410001000400044000014401400001000404404000010401404001 (by decide +kernel) x hx)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
lemma passage_5278 (x : ℕ) (hx : x ≤ 5278 ∧ x ≠ 109 ∧ x ≠ 1429) :
    rumorSeq 2 5278 x 150664 = 0 := by
  rw [show 150664 = 16+150648 by rfl, advance]
  exact passage_5294 _ (mask_start 5278 16 0x545400001454541000000000001054545000005454545410001054545000000000000054505400001454545050000044545400000000000010501410001054545414000014505000000000000010145450000050145454100010101450000000000000545454000004145454500000545454000000000000145454100010545454540000145454100000000000105454500000545454541000105454500000000000001454540000145454540000005454500000000000000454441000105454545400000414141000000000001050545000004454545410000054545000000000000054145400001050545450000050545400000000000014545410001014545454000014545410000000000010545450000054545454100010545450000000000000545444000014545454400000545454000000000000101450100010545454500000105454000000000000005454100000145454541000101450100000000000005454540000045454545000004454540000000000001454541000105454545400001454541000000000001054545000005454545010001054545000000000000054541400001454541410000054505400000000000014545400001054545444000014541410000000000010505040000054545454100010445440000000000000145454000010545454500000545450000000000000145454100010545454540000145454100000000000105454500000545454541000105454500000000000005454540000145454504000005454540000000000001450101000105454501400001454501000000000000014145000005054545410001050141000000000000054544400001414545450000054145400000000000014545410001054545454000014545410000000000010545450000054545 (by decide +kernel) x hx)

/-- The exceptional starts at row 5278. -/
theorem boundary_row (x : ℕ) (hx : x ≤ 5278) :
    rumorSeq 2 5278 x 150664 = if x = 109 ∨ x = 1429 then 2 else 0 := by
  split
  · rename_i h
    rw [show 150664 = 2+150662 by rfl, advance]
    have e : rumorSeq 2 5278 x 2 = 436 := by
      rcases h with rfl | rfl <;> decide +kernel
    rw [e]
    exact finalMiss_5280
  · exact passage_5278 x (by omega)

lemma norm_initial (b n x t : ℕ) (ht : 0 < t) :
    rumorSeq b n x t = rumorSeq b n (x % (n+1)) t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [Nat.succ_eq_add_one, Nat.add_comm k, advance, advance b n (x % (n+1))]
  have h1 : rumorSeq b n x 1 = rumorSeq b n (x % (n+1)) 1 := by
    change (b * x) % (1+n) = (b * (x % (n+1))) % (1+n)
    rw [Nat.add_comm 1 n, Nat.mul_mod_mod]
  rw [h1]

/-- At any even row the successors from the preceding row are even.
    The two exceptions above are both odd. -/
lemma row_5277 (x : ℕ) : rumorSeq 2 5277 x 150665 = 0 := by
  rw [show 150665 = 1+150664 by rfl, advance]
  change rumorSeq 2 5278 ((2*x)%5278) 150664 = 0
  rw [boundary_row _ (by omega), if_neg (by omega)]

/-- All natural starting values, with a common deadline at modulus 155942. -/
theorem through_5277 (n x : ℕ) (hn : n ≤ 5277) :
    rumorSeq 2 n x (155942-n) = 0 := by
  rw [norm_initial 2 n x _ (by omega)]
  exact earlier_rows (N := 5277) (M := 155942) (by decide)
    (fun y _ => row_5277 y) hn _ (Or.inr (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))))

/-- This witness is still nonzero one step before the deadline. -/
theorem late_witness : rumorSeq 2 5277 5015 150664 = 77971 := by
  rw [show 150664 = 24475 + 126189 by rfl, advance, exampleLate_5277]
  exact lastHit_29752

lemma prior_nonzero {b n x u : ℕ} (hu : rumorSeq b n x u ≠ 0)
    (v : ℕ) (hv : v ≤ u) : rumorSeq b n x v ≠ 0 := by
  intro hz
  apply hu
  rw [show u = v + (u-v) by omega, advance, hz, stay_zero]

theorem sharp_deadline :
    (∀ n x : ℕ, 0 < n → n ≤ 5277 → ∃ t, n + t ≤ 155942 ∧ rumorSeq 2 n x t = 0) ∧
    (∀ t : ℕ, 5277 + t < 155942 → rumorSeq 2 5277 5015 t ≠ 0) ∧
    (∀ t : ℕ, 5278 + t ≤ 155942 → rumorSeq 2 5278 1429 t ≠ 0) := by
  refine ⟨fun n x _ hn => ⟨155942-n, by omega, through_5277 n x hn⟩, ?_, ?_⟩
  · exact fun t ht => prior_nonzero (ne_of_eq_of_ne late_witness (by decide)) t (by omega)
  · have h : rumorSeq 2 5278 1429 150664 ≠ 0 := by
      rw [boundary_row _ (by decide)]
      decide
    exact fun t ht => prior_nonzero h t (by omega)



/-- A positive gap cannot double forever between linearly bounded sequences.
The weaker lower bound 2t+2 after t+1 steps already gives a contradiction. -/
private lemma gap_cannot_double (f g : ℕ → ℕ) (i M : ℕ) (hf : ∀ k, f k ≤ k+M)
    (hstep : ∀ k ≥ i, g k < f k → g (k+1) + 2*f k ≤ f (k+1) + 2*g k) :
    f i ≤ g i := by
  by_contra! h
  have grow (t : ℕ) : g (i+t+1) + 2*t + 2 ≤ f (i+t+1) := by
    induction t with
    | zero =>
      have := hstep i le_rfl h
      change g (i+1) + 2 ≤ f (i+1)
      omega
    | succ t ih =>
      have := hstep (i+t+1) (by omega) (by omega)
      rw [← Nat.add_assoc i t 1]
      omega
  have := grow (i+M)
  specialize hf (i+(i+M)+1)
  omega

/-- Comparing states one period apart, the gap lies strictly between
zero and the period. Equality at either end forces a positive sequence
to double on the entire tail. -/
private lemma periodic_gap {z : ℕ → ℕ} {n d N : ℕ} (hd : 0 < d)
    (hz : ∀ k, 0 < z k ∧ z k ≤ k+n)
    (hstep : ∀ k ≥ N,
      (z (k+1) = 2*z k ∧ z (k+d+1) = 2*z (k+d)) ∨
      (z (k+1) + (k+1+n) = 2*z k ∧ z (k+d+1) + (k+d+1+n) = 2*z (k+d))) :
    ∀ i ≥ N, z i < z (i+d) ∧ z (i+d) < z i + d := by
  have hlo (i : ℕ) (hi : N ≤ i) : z i ≤ z (i+d) := by
    apply gap_cannot_double z (fun k => z (k+d)) i n (fun k => (hz k).2)
    intro k hk _
    rw [show k+1+d = k+d+1 by omega]
    have := hstep k (by omega)
    omega
  have hhi (i : ℕ) (hi : N ≤ i) : z (i+d) ≤ z i + d := by
    apply gap_cannot_double (fun k => z (k+d)) (fun k => z k + d) i (n+d)
      (fun k => by have := hz (k+d); omega)
    intro k hk _
    rw [show k+1+d = k+d+1 by omega]
    have := hstep k (by omega)
    omega
  intro i hi
  constructor
  · by_contra! h
    have eq (k : ℕ) (hk : i ≤ k) : z k = z (k+d) := by
      induction k, hk using Nat.le_induction with
      | base => exact Nat.le_antisymm (hlo i hi) h
      | succ k hk ih =>
        have hb := hlo (k+1) (by omega)
        rw [show k+1+d = k+d+1 by omega] at hb ⊢
        have := hstep k (by omega)
        omega
    have hzero : z i ≤ 0 := by
      apply gap_cannot_double z (fun _ => 0) i n (fun k => (hz k).2)
      intro k hk _
      have h₁ := eq k hk
      have h₂ := eq (k+1) (by omega)
      rw [show k+1+d = k+d+1 by omega] at h₂
      have := hstep k (by omega)
      omega
    exact (hz i).1.not_ge hzero
  · by_contra! h
    have eq (k : ℕ) (hk : i ≤ k) : z (k+d) = z k + d := by
      induction k, hk using Nat.le_induction with
      | base => exact Nat.le_antisymm (hhi i hi) h
      | succ k hk ih =>
        have hb := hhi (k+1) (by omega)
        rw [show k+1+d = k+d+1 by omega] at hb ⊢
        have := hstep k (by omega)
        omega
    have hzero : i+n+2-z i ≤ 0 := by
      apply gap_cannot_double (fun k => k+n+2-z k) (fun _ => 0) i (n+2)
        (fun k => by omega)
      intro k hk _
      have h₁ := eq k hk
      have h₂ := eq (k+1) (by omega)
      rw [show k+1+d = k+d+1 by omega] at h₂
      have h₃ := hz k
      have := hstep k (by omega)
      omega
    specialize hz i
    omega

/-- An interior gap determines both the next carry and the next gap.
Only d-1 different gaps are available, so the carry period shortens. -/
private lemma shorten_period {r : ℕ → ℕ} {b : ℕ → Prop} {d N : ℕ} (hd : 0 < d)
    (hr : ∀ i ≥ N, 0 < r i ∧ r i < d)
    (hstep : ∀ i ≥ N,
      (b i ∧ r (i+1) + d = 2*r i) ∨ (¬ b i ∧ r (i+1) = 2*r i)) :
    ∃ q < d, 0 < q ∧ ∃ a, ∀ i ≥ a, (b i ↔ b (i+q)) := by
  have hdet (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) (he : r i = r j) :
      (b i ↔ b j) ∧ r (i+1) = r (j+1) := by
    have hl := hr (i+1) (by omega)
    have hu := hr (j+1) (by omega)
    rcases hstep i hi with ⟨h₁,t₁⟩ | ⟨h₁,t₁⟩ <;>
      rcases hstep j hj with ⟨h₂,t₂⟩ | ⟨h₂,t₂⟩
    · exact ⟨iff_of_true h₁ h₂,by omega⟩
    · omega
    · omega
    · exact ⟨iff_of_false h₁ h₂,by omega⟩
  have hc : (Finset.range (d-1)).card < (Finset.range d).card := by
    rw [Finset.card_range,Finset.card_range]
    omega
  have hm : Set.MapsTo (fun k => r (N+k) - 1)
      (↑(Finset.range d) : Set ℕ) (↑(Finset.range (d-1)) : Set ℕ) := by
    intro k _
    apply Finset.mem_range.mpr
    have := hr (N+k) (by omega)
    change r (N+k) - 1 < d-1
    omega
  obtain ⟨u,hu,v,hv,hne,he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  rw [Finset.mem_range] at hu hv
  have hu' := hr (N+u) (by omega)
  have hv' := hr (N+v) (by omega)
  change r (N+u) - 1 = r (N+v) - 1 at he
  have hh : ∃ a q : ℕ, N ≤ a ∧ q < d ∧ 0 < q ∧ r a = r (a+q) := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine ⟨N+u,v-u,by omega,by omega,by omega,?_⟩
      rw [show N+u+(v-u) = N+v by omega]
      omega
    · refine ⟨N+v,u-v,by omega,by omega,by omega,?_⟩
      rw [show N+v+(u-v) = N+u by omega]
      omega
  obtain ⟨a,q,ha,hq,hq',heq⟩ := hh
  refine ⟨q,hq,hq',a,?_⟩
  have rep (i : ℕ) (hi : a ≤ i) : r i = r (i+q) := by
    induction i, hi using Nat.le_induction with
    | base => exact heq
    | succ i hi ih =>
      rw [show i+1+q = i+q+1 by omega]
      exact (hdet i (i+q) (by omega) (by omega) ih).2
  intro i hi
  exact (hdet i (i+q) (by omega) (by omega) (rep i hi)).1

/-- On a binary trajectory the carries are eventually periodic precisely
when the trajectory reaches zero. This is the nontrivial implication. -/
lemma periodic_kills (n x : ℕ) (hx : x ≤ n)
    (hp : ∃ d : ℕ, 0 < d ∧ ∃ N : ℕ, ∀ i ≥ N,
      (2 * rumorSeq 2 n x i ≥ i+1+n ↔ 2 * rumorSeq 2 n x (i+d) ≥ (i+d)+1+n)) :
    ∃ t, rumorSeq 2 n x t = 0 := by
  classical
  by_contra h
  let z := rumorSeq 2 n x
  let b := fun i => 2*z i ≥ i+1+n
  change ∃ d : ℕ, 0 < d ∧ ∃ N : ℕ, ∀ i ≥ N, (b i ↔ b (i+d)) at hp
  let d := Nat.find hp
  obtain ⟨hd,N,hp'⟩ := Nat.find_spec hp
  change 0 < d at hd
  change ∀ i ≥ N, (b i ↔ b (i+d)) at hp'
  have hz (k : ℕ) : 0 < z k ∧ z k ≤ k+n := by
    constructor
    · exact Nat.pos_of_ne_zero (fun hk => h ⟨k,hk⟩)
    cases k with
    | zero => simpa [z,rumorSeq] using hx
    | succ k =>
      have ht := Nat.mod_lt (2 * rumorSeq 2 n x k) (show 0 < k+1+n by omega)
      unfold z
      rw [rumorSeq]
      omega
  have next (i : ℕ) :
      (b i ∧ z (i+1) + (i+1+n) = 2*z i) ∨ (¬ b i ∧ z (i+1) = 2*z i) := by
    have e : z (i+1) = 2*z i % (i+1+n) := by rw [show z = rumorSeq 2 n x from rfl,rumorSeq]
    by_cases hb : 2*z i ≥ i+1+n
    · refine Or.inl ⟨hb,?_⟩
      have := hz i
      rw [e,Nat.mod_eq_sub_mod hb,Nat.mod_eq_of_lt (by omega)]
      omega
    · exact Or.inr ⟨hb,e.trans (Nat.mod_eq_of_lt (by omega))⟩
  have step (i : ℕ) (hi : N ≤ i) :
      (z (i+1) = 2*z i ∧ z (i+d+1) = 2*z (i+d)) ∨
      (z (i+1) + (i+1+n) = 2*z i ∧ z (i+d+1) + (i+d+1+n) = 2*z (i+d)) := by
    rcases next i with ⟨h₁,e₁⟩ | ⟨h₁,e₁⟩ <;>
      rcases next (i+d) with ⟨h₂,e₂⟩ | ⟨h₂,e₂⟩
    · exact Or.inr ⟨e₁,e₂⟩
    · exact (h₂ ((hp' i hi).mp h₁)).elim
    · exact (h₁ ((hp' i hi).mpr h₂)).elim
    · exact Or.inl ⟨e₁,e₂⟩
  have bounds := periodic_gap hd hz step
  let r := fun i => z (i+d) - z i
  have hr (i : ℕ) (hi : N ≤ i) : 0 < r i ∧ r i < d := by
    have := bounds i hi
    unfold r
    omega
  have hs (i : ℕ) (hi : N ≤ i) :
      (b i ∧ r (i+1) + d = 2*r i) ∨ (¬ b i ∧ r (i+1) = 2*r i) := by
    have h₁ := bounds i hi
    have h₂ := bounds (i+1) (by omega)
    unfold r
    rw [show i+1+d = i+d+1 by omega] at h₂ ⊢
    have := step i hi
    rcases next i with ⟨h₃,e₃⟩ | ⟨h₃,e₃⟩
    · exact Or.inl ⟨h₃,by omega⟩
    · exact Or.inr ⟨h₃,by omega⟩
  obtain ⟨q,hq,hq'⟩ := shorten_period hd hr hs
  exact Nat.find_min hp hq hq'


/-- Coincident states at the same modulus have identical futures. -/
lemma merge_zero {n x y k : ℕ} (h : rumorSeq 2 n x k = rumorSeq 2 n y k)
    (p : ∃ t, rumorSeq 2 n y t = 0) : ∃ t, rumorSeq 2 n x t = 0 := by
  obtain ⟨t, ht⟩ := p
  refine ⟨k+t, ?_⟩
  rw [advance, h, ← advance, Nat.add_comm k t, advance, ht, stay_zero]

/-- Only the least odd entry in each class of trajectories meeting
    after n steps can need a fresh argument. Even predecessors are free. -/
theorem sparse_suffices
    (core : ∀ n x : ℕ, 5277 < n → n%2 = 0 → x < n → x%2 = 1 →
      (∀ y < n, y%2 = 0 ∨ y < x → rumorSeq 2 n y n ≠ rumorSeq 2 n x n) →
      ∃ t, rumorSeq 2 n x t = 0) :
    ∀ n x : ℕ, ∃ t, rumorSeq 2 n x t = 0 := by
  have reduced (n x : ℕ) (hx : x < n) : ∃ t, rumorSeq 2 n x t = 0 := by
    induction n using Nat.strongRecOn generalizing x with
    | ind n hrow =>
      by_cases hs : n ≤ 5277
      · exact ⟨155942-n, through_5277 n x hs⟩
      have direct (z : ℕ) (hz : z < n) (par : n%2 = 1 ∨ z%2 = 0)
          (ok : n%2 = 0 ∨ z ≠ n-2) :
          ∃ t, rumorSeq 2 n z t = 0 := by
        have pick : ∃ y < n-1, 2*y % n = z := by
          by_cases he : z%2 = 0
          · refine ⟨z/2, by omega, ?_⟩
            rw [show 2*(z/2) = z by omega, Nat.mod_eq_of_lt hz]
          · refine ⟨(z+n)/2, by omega, ?_⟩
            rw [show 2*((z+n)/2) = z+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
        obtain ⟨y, hy, hyz⟩ := pick
        obtain ⟨t, ht⟩ := hrow (n-1) (by omega) y (by omega)
        cases t with
        | zero =>
          have : y = 0 := ht
          subst y
          simp at hyz
          exact ⟨0, hyz.symm⟩
        | succ t =>
          rw [Nat.add_comm t, advance] at ht
          have e : rumorSeq 2 (n-1) y 1 = z := by
            change 2*y % (1+(n-1)) = z
            rwa [show 1+(n-1) = n by omega]
          rw [e, show n-1+1 = n by omega] at ht
          exact ⟨t, ht⟩
      have prev (z : ℕ) (hz : z < n) (par : n%2 = 1 ∨ z%2 = 0) :
          ∃ t, rumorSeq 2 n z t = 0 := by
        by_cases ok : n%2 = 0 ∨ z ≠ n-2
        · exact direct z hz par ok
        -- When n is odd and z = n-2 the only predecessor is the
        -- endpoint n-1. Instead merge after one step with a smaller z.
        let w := (n-5)/2
        have hm : rumorSeq 2 n z 1 = rumorSeq 2 n w 1 := by
          change 2*z % (1+n) = 2*w % (1+n)
          rw [show 2*z = 2*w + (1+n) by unfold w; omega, Nat.add_mod_right]
        exact merge_zero hm (direct w (by unfold w; omega) (by omega) (by unfold w; omega))
      induction x using Nat.strongRecOn with
      | ind x hsmall =>
        by_cases par : n%2 = 1 ∨ x%2 = 0
        · exact prev x hx par
        by_cases h : ∃ y < n, (y%2 = 0 ∨ y < x) ∧ rumorSeq 2 n y n = rumorSeq 2 n x n
        · obtain ⟨y, hy, he | hl, hm⟩ := h
          · exact merge_zero hm.symm (prev y hy (Or.inr he))
          · exact merge_zero hm.symm (hsmall y hl hy)
        exact core n x (by omega) (by omega) hx (by omega)
          (fun y hy e hm => h ⟨y, hy, e, hm⟩)
  intro n x
  have hl : rumorSeq 2 n x 1 < n+1 := by
    rw [rumorSeq, Nat.add_comm 1 n]
    exact Nat.mod_lt _ (by omega)
  obtain ⟨t, ht⟩ := reduced (n+1) _ hl
  exact ⟨1+t, by rw [advance, ht]⟩


/-- An orbit terminates exactly when its sequence of carries is eventually
    periodic. Once the orbit reaches zero, the period can be taken to be 1. -/
theorem carries_iff (n x : ℕ) (hx : x ≤ n) :
    (∃ t, rumorSeq 2 n x t = 0) ↔
    (∃ d : ℕ, 0 < d ∧ ∃ N : ℕ, ∀ i ≥ N,
      (2 * rumorSeq 2 n x i ≥ i+1+n ↔ 2 * rumorSeq 2 n x (i+d) ≥ (i+d)+1+n)) := by
  refine ⟨?_, periodic_kills n x hx⟩
  rintro ⟨t, ht⟩
  have zero (i : ℕ) (hi : t ≤ i) : rumorSeq 2 n x i = 0 := by
    rw [show i = t + (i-t) by omega, advance, ht, stay_zero]
  refine ⟨1, by decide, t, ?_⟩
  intro i hi
  rw [zero i hi, zero (i+1) (by omega)]
  omega

/-- A necessary and sufficient condition for the full binary conjecture.
    Only odd residues on even rows beyond the sharp cutoff are needed.
    On those rows, test the smallest representative after n steps of
    each class that is missed by all the even residues. -/
theorem sparse_carry_iff :
    (∀ n x : ℕ, 0 < n → ∃ t, rumorSeq 2 n x t = 0) ↔
    ∀ n x : ℕ, 5277 < n → n%2 = 0 → x < n → x%2 = 1 →
      (∀ y < n, y%2 = 0 ∨ y < x → rumorSeq 2 n y n ≠ rumorSeq 2 n x n) →
      ∃ d : ℕ, 0 < d ∧ ∃ N : ℕ, ∀ i ≥ N,
        (2 * rumorSeq 2 n x i ≥ i+1+n ↔ 2 * rumorSeq 2 n x (i+d) ≥ (i+d)+1+n) := by
  constructor
  · intro all n x hn _ hx _ _
    exact (carries_iff n x (by omega)).mp (all n x (by omega))
  · intro h n x _
    refine sparse_suffices ?_ n x
    intro m y hm he hy ho hmin
    exact periodic_kills m y (by omega) (h m y hm he hy ho hmin)

/-- Eventual periodicity for the representatives whose first carry is 0. -/
def H1 : Prop :=
  ∀ n x : ℕ, 5277 < n → n%2 = 0 → x < n → x%2 = 1 →
    (∀ y < n, y%2 = 0 ∨ y < x → rumorSeq 2 n y n ≠ rumorSeq 2 n x n) →
    2*x < 1+n →
    ∃ d : ℕ, 0 < d ∧ ∃ N : ℕ, ∀ i ≥ N,
      (2 * rumorSeq 2 n x i ≥ i+1+n ↔ 2 * rumorSeq 2 n x (i+d) ≥ (i+d)+1+n)

/-- Eventual periodicity for the representatives whose first carry is 1. -/
def H2 : Prop :=
  ∀ n x : ℕ, 5277 < n → n%2 = 0 → x < n → x%2 = 1 →
    (∀ y < n, y%2 = 0 ∨ y < x → rumorSeq 2 n y n ≠ rumorSeq 2 n x n) →
    2*x ≥ 1+n →
    ∃ d : ℕ, 0 < d ∧ ∃ N : ℕ, ∀ i ≥ N,
      (2 * rumorSeq 2 n x i ≥ i+1+n ↔ 2 * rumorSeq 2 n x (i+d) ≥ (i+d)+1+n)

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ n z hn _ _
  refine sparse_carry_iff.mpr ?_ n z (by omega)
  intro m x hm he hx ho hc
  rcases lt_or_ge (2*x) (1+m) with h | h
  · exact h₁ m x hm he hx ho hc h
  · exact h₂ m x hm he hx ho hc h

end OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
