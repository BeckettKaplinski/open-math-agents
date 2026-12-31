-- corrects: mo-249345
import Mathlib

/-!
# L2-minimizing makespan versus L-infinity-minimizing makespan

Source: https://mathoverflow.net/questions/249345
Credit: @snaildev99

Corrects the earlier version, which stated only the worked example of the source (13, 9, 9, 6, 6, 6
in 3 parts) and not its question; see review issue 114229.

The source partitions n positive real numbers into m parts. The size of a part is the sum of its
numbers and the makespan of a partition is its largest part size. L_inf is the least makespan of a
partition into m parts. L_2 is the makespan of a partition that minimizes the sum of the squares of
the part sizes; in case of ties, one with the larger makespan is taken. The source asks for the
largest possible value of L_2 / L_inf over all inputs. It reports the bounds 7/6 and 4/3 (later
29/24) and believes that the value is 7/6. Stated here: 7/6 is the supremum (least upper bound) of
L_2 / L_inf over all n, m and all inputs. The number m of parts is not fixed.

Conventions: a partition into m parts is a map from the n indexed numbers to Fin m (parts may be
empty). n and m are at least 1, so that L_inf is positive. A supremum is used, not a maximum: the
known examples (Mamageishvili and Penna) have ratio (7m-8)/(6m-6), which only tends to 7/6.

To prove the statement, show that L_2 / L_inf is at most 7/6 for every input and that it comes
arbitrarily close to 7/6 (the known examples). To refute it, one input with L_2 / L_inf > 7/6 is
enough.
-/

namespace OMA.S_mo_249345_c2

/-- Size of part `i` under the assignment `σ`: the sum of the numbers sent to it. -/
def load {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) (i : Fin m) : ℝ :=
  ∑ j, if σ j = i then p j else 0

/-- `C` is the makespan of `σ`: the largest part size. -/
def IsMakespan {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) (C : ℝ) : Prop :=
  IsGreatest (Set.range (load p σ)) C

/-- Sum of the squares of the part sizes. -/
def sumsq {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) : ℝ :=
  ∑ i, load p σ i ^ 2

/-- `C` is `L_inf`: the least makespan of a partition into `m` parts. -/
def IsLinf {n : ℕ} (m : ℕ) (p : Fin n → ℝ) (C : ℝ) : Prop :=
  IsLeast {D | ∃ σ : Fin n → Fin m, IsMakespan p σ D} C

/-- `X` is `L_2`: the largest makespan among the partitions into `m` parts that minimize the sum of
the squares of the part sizes. -/
def IsL2 {n : ℕ} (m : ℕ) (p : Fin n → ℝ) (X : ℝ) : Prop :=
  IsGreatest {D | ∃ σ : Fin n → Fin m,
    (∀ τ : Fin n → Fin m, sumsq p σ ≤ sumsq p τ) ∧ IsMakespan p σ D} X

/-- All values of `L_2 / L_inf`, over all `n`, `m` and all inputs of `n` positive numbers. -/
def ratios : Set ℝ :=
  {r | ∃ (n m : ℕ) (p : Fin n → ℝ) (X C : ℝ), 0 < n ∧ 0 < m ∧ (∀ j, 0 < p j) ∧
    IsL2 m p X ∧ IsLinf m p C ∧ r = X / C}

theorem main : IsLUB ratios (7 / 6) := by
  sorry

end OMA.S_mo_249345_c2
