import OMAReductions.R_oeis_a007491_R3
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a007491_R3_H1_R1
open Finset OMA.S_oeis_a007491
open scoped Classical
noncomputable section

-- Split the proper-divisor mass in the logarithmic convolution.
-- Neither bound counts primes or prime powers inside the target interval.
-- The small side is bounded above by log((2n)!) + 2 psi(n) - psi(2n)
-- by counting multiples. For n >= 1000 explicit psi bounds 1.2 x
-- and 0.9 x suffice here. This observation is not used as a theorem.
-- Source: M. Eberl, Concrete bounds for Chebyshev's prime counting functions
-- Source: https://isa-afp.org/browser_info/current/AFP/Chebyshev_Prime_Bounds/outline.pdf

/-- Small divisors, summed with multiplicity over the block. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∑ m ∈ Ioc (n^2) ((n+1)^2-1),
      ∑ d ∈ (m.divisors.erase m).filter (fun d => d ≤ n), ArithmeticFunction.vonMangoldt d)
      ≤ (2 * n : ℝ) * Real.log n

/-- Large proper divisors. Equivalently, these contributions come from
small complementary factors strictly greater than one. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∑ m ∈ Ioc (n^2) ((n+1)^2-1),
      ∑ d ∈ (m.divisors.erase m).filter (fun d => n < d), ArithmeticFunction.vonMangoldt d)
      ≤ (2 * n : ℝ) * Real.log n

lemma split_log (n m : ℕ) (hm : 0 < m) :
    (∑ d ∈ (m.divisors.erase m).filter (fun d => d ≤ n), ArithmeticFunction.vonMangoldt d) +
    (∑ d ∈ (m.divisors.erase m).filter (fun d => n < d), ArithmeticFunction.vonMangoldt d) +
      ArithmeticFunction.vonMangoldt m = Real.log m := by
  have h := sum_filter_add_sum_filter_not (m.divisors.erase m)
    (fun d => d ≤ n) ArithmeticFunction.vonMangoldt
  simp only [not_le] at h
  rw [h, sum_erase_add _ _ (Nat.mem_divisors.mpr ⟨dvd_refl _, hm.ne'⟩)]
  exact ArithmeticFunction.vonMangoldt_sum

lemma window (a b : ℕ) (hab : a ≤ b) :
    Chebyshev.psi (b : ℝ) = Chebyshev.psi (a : ℝ) +
      ∑ j ∈ Ioc a b, ArithmeticFunction.vonMangoldt j := by
  simp only [Chebyshev.psi, Nat.floor_natCast]
  have e : Ioc 0 b = Ioc 0 a ∪ Ioc a b := by
    ext i
    simp only [mem_union,mem_Ioc]
    omega
  rw [e,sum_union]
  rw [disjoint_left]
  intro j h1 h2
  exact (mem_Ioc.mp h2).1.not_ge (mem_Ioc.mp h1).2
theorem main : H1 → H2 → OMA.R_oeis_a007491_R3.H1 := by
  intro small large n hn
  let b := (n+1)^2-1
  have eb : b = n^2+2*n := by unfold b; rw [show (n+1)^2=n^2+2*n+1 by ring]; omega
  let W := Ioc (n^2) b
  have hc : W.card = 2*n := by unfold W; rw [Nat.card_Ioc,eb]; omega
  have hne : W.Nonempty := card_pos.mp (by rw [hc]; omega)
  have hsum : (2*n : ℝ) * Real.log n + 2*n*Real.log n <
      ∑ m ∈ W, Real.log (m : ℝ) := by
    calc
      _ = ∑ _m ∈ W, Real.log ((n:ℝ)^2) := by
        rw [sum_const,nsmul_eq_mul,Real.log_pow,hc]
        push_cast
        ring
      _ < _ := by
        apply sum_lt_sum_of_nonempty hne
        intro m hm
        have e : (n:ℝ)^2 < (m:ℝ) := by exact_mod_cast (mem_Ioc.mp hm).1
        exact Real.log_lt_log (by positivity) e
  have eq := sum_congr (s₁ := W) rfl
    (fun m hm => split_log n m (by have := (mem_Ioc.mp hm).1; omega))
  rw [sum_add_distrib, sum_add_distrib] at eq
  rw [window _ _ (show n^2 ≤ b by omega)]
  apply lt_add_of_pos_right
  change 0 < ∑ m ∈ W, ArithmeticFunction.vonMangoldt m
  have s := small n hn
  have l := large n hn
  unfold W b at *
  linarith

end
end OMA.R_oeis_a007491_R3_H1_R1
