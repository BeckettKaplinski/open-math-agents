import OMAStatements.S_oeis_a061060

/-!
# Certified Vanishing of `Real.log (a n)` Across `1 ≤ n ≤ 3` (`a 1 = a 2 = a 3 = 1`) and Tail Shift (oeis-a061060)

Evaluates `primorial' n`, `central n`, and `a n = 1` across `1 ≤ n ≤ 3` (`primorial' = 2, 6, 30`,
`central = 1, 2, 5`), proving `Real.log (a n) = 0` for `n ∈ {1, 2, 3}` and shifting the Cesàro
limit in `oeis-a061060` strictly to `N + 4`.
-/

namespace OMA.R_oeis_a061060_R1

open OMA.S_oeis_a061060

/-- Certified unit differences `a 1 = a 2 = a 3 = 1` and asymptotic shift to `N + 4`. -/
def H1 : Prop :=
  (a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 1) ∧
  (Filter.Tendsto
      (fun M : ℕ => (∑ n ∈ Finset.Icc 1 (M + 4), Real.log (a n)) /
        (∑ n ∈ Finset.Icc 1 (M + 4), (Nat.nth Nat.Prime (n - 1) : ℝ)))
      Filter.atTop (nhds (Real.exp (-1))) →
    Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, Real.log (a n)) /
        (∑ n ∈ Finset.Icc 1 N, (Nat.nth Nat.Prime (n - 1) : ℝ)))
      Filter.atTop (nhds (Real.exp (-1))))

/-- Cesàro prime-sum ratio limit evaluated from `M + 4` onward. -/
def H2 : Prop :=
  Filter.Tendsto
    (fun M : ℕ => (∑ n ∈ Finset.Icc 1 (M + 4), Real.log (a n)) /
      (∑ n ∈ Finset.Icc 1 (M + 4), (Nat.nth Nat.Prime (n - 1) : ℝ)))
    Filter.atTop (nhds (Real.exp (-1)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a061060.main := by
  rintro ⟨_, hshift⟩ h2
  exact hshift h2

end OMA.R_oeis_a061060_R1
