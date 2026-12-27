import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H3_R1
open Nat

-- Step PerfectNumbers.odd_perfect_number.lower_bound.R1.H1.R1.H1.R1.H3.R1.H1
-- Credit: @TurtlesMaster1

private abbrev NoOddPerf (n : ℕ) : Prop :=
  n % 2 = 0 ∨ (∑ d ∈ n.properDivisors, d) ≠ n

theorem ckd1 (ν0 ν1 : _) (h : ∀ k < ν0, NoOddPerf (ν1 + k) := by decide +kernel) :
    ∀ k < ν0, NoOddPerf (ν1 + k) := h

private def nop_0 := ckd1 50 0
private def nop_1 := ckd1 50 50
private def nop_2 := ckd1 50 100
private def nop_3 := ckd1 50 150
private def nop_4 := ckd1 50 200
private def nop_5 := ckd1 51 250

private lemma no_odd_perf_le_300 (n : ℕ) (hn : n ≤ 300) : NoOddPerf n := by
  by_cases h0 : n < 50
  · exact Eq.mp (congrArg NoOddPerf (by omega)) (nop_0 n h0)
  · by_cases h1 : n < 100
    · exact Eq.mp (congrArg NoOddPerf (by omega)) (nop_1 (n - 50) (by omega))
    · by_cases h2 : n < 150
      · exact Eq.mp (congrArg NoOddPerf (by omega)) (nop_2 (n - 100) (by omega))
      · by_cases h3 : n < 200
        · exact Eq.mp (congrArg NoOddPerf (by omega)) (nop_3 (n - 150) (by omega))
        · by_cases h4 : n < 250
          · exact Eq.mp (congrArg NoOddPerf (by omega)) (nop_4 (n - 200) (by omega))
          · exact Eq.mp (congrArg NoOddPerf (by omega)) (nop_5 (n - 250) (by omega))

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro n hle hodd hperf _ _
  have hm2 : n % 2 = 1 := odd_iff.1 hodd
  have hsum : (∑ d ∈ n.properDivisors, d) = n := hperf.1
  rcases no_odd_perf_le_300 n hle with hev | hne
  · omega
  · exact absurd hsum hne
