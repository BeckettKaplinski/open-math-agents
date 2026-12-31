import OMAReductions.R_oeis_a014076_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a014076_R1_H1_R1
open Finset OMA.S_oeis_a014076
open scoped Classical
noncomputable section

-- A single Buchstab step with the least divisor used to avoid
-- counting a shifted prime more than once. The estimates are open.

/-- Sift only to the fourth root, on arbitrarily late intervals. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    (5/2 : ℝ) * N / (Real.log N)^2 <
    (((Ioc N (2*N)).filter fun p => p.Prime ∧
      2*N+2 < (p+2).minFac ^ 4).card : ℝ)

/-- A bilinear count. Choose a prime d in the intervening band,
then a cofactor s with no smaller prime divisor and ds-2 prime. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    ((((Icc 2 (2*N+2) ×ˢ Icc 2 (2*N+2)).filter fun a =>
      let d := a.1
      let s := a.2
      d.Prime ∧ 2*N+2 < d^4 ∧ d^3 ≤ 2*N+2 ∧ d ≤ s.minFac ∧
        N < d*s-2 ∧ d*s-2 ≤ 2*N ∧ (d*s-2).Prime).card : ℝ)) ≤
        N / (Real.log N)^2

lemma lift_pair (N p : ℕ) (h : N < p) (hu : p ≤ 2*N)
    (hlo : 2*N+2 < (p+2).minFac ^ 4) (hhi : (p+2).minFac ^ 3 ≤ 2*N+2) :
    ∃ d s : ℕ, d ∈ Icc 2 (2*N+2) ∧ s ∈ Icc 2 (2*N+2) ∧
      d.Prime ∧ 2*N+2 < d^4 ∧ d^3 ≤ 2*N+2 ∧ d ≤ s.minFac ∧ d*s = p+2 := by
  let d := (p+2).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hd2 := hd.two_le
  obtain ⟨s,he⟩ := Nat.minFac_dvd (p+2)
  change p+2 = d*s at he
  change d^3 ≤ 2*N+2 at hhi
  have e : 2*d ≤ d^3 := by
    nlinarith [Nat.mul_le_mul_right d (show 2 ≤ d^2 by nlinarith)]
  have hs : 2 ≤ s := by
    by_contra! c
    have : d*s ≤ d*1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hs' : s ≤ d*s := Nat.le_mul_of_pos_left _ hd.pos
  refine ⟨d,s,mem_Icc.mpr ⟨hd2,by omega⟩,mem_Icc.mpr ⟨hs,by omega⟩,hd,hlo,hhi,?_,he.symm⟩
  exact Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
    (dvd_trans (Nat.minFac_dvd _) (dvd_of_mul_left_eq d he.symm))
theorem main : H1 → H2 → OMA.R_oeis_a014076_R1.H1 := by
  rintro low ⟨A,high⟩ B
  obtain ⟨N,hN,hl⟩ := low (A+B+1)
  have hh := high N (by omega)
  let P := (Ioc N (2*N)).filter fun p => p.Prime ∧ 2*N+2 < (p+2).minFac^4
  let T := (Ioc N (2*N)).filter fun p => p.Prime ∧ 2*N+2 < (p+2).minFac^3
  let U := (Icc 2 (2*N+2) ×ˢ Icc 2 (2*N+2)).filter fun a =>
    let d := a.1
    let s := a.2
    d.Prime ∧ 2*N+2 < d^4 ∧ d^3 ≤ 2*N+2 ∧ d ≤ s.minFac ∧
      N < d*s-2 ∧ d*s-2 ≤ 2*N ∧ (d*s-2).Prime
  have sub : P ⊆ T ∪ U.image (fun a => a.1*a.2-2) := by
    intro p hp
    obtain ⟨hi,pp,h4⟩ := mem_filter.mp hp
    by_cases h3 : 2*N+2 < (p+2).minFac^3
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,pp,h3⟩)
    obtain ⟨h,hu⟩ := mem_Ioc.mp hi
    obtain ⟨d,s,hd,hs,dp,hlo,hhi,hm,he⟩ := lift_pair N p h hu h4 (le_of_not_gt h3)
    have eq : d*s-2 = p := by omega
    apply mem_union_right
    refine mem_image.mpr ⟨(d,s),mem_filter.mpr ⟨mem_product.mpr ⟨hd,hs⟩,?_,?_,?_,?_,?_,?_,?_⟩,eq⟩
    · exact dp
    · exact hlo
    · exact hhi
    · exact hm
    · exact eq.symm ▸ h
    · exact eq.symm ▸ hu
    · exact eq.symm ▸ pp
  have cnt : P.card ≤ T.card + U.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
  have cr : (P.card:ℝ) ≤ T.card + (U.card:ℝ) := by exact_mod_cast cnt
  refine ⟨N,by omega,?_⟩
  change (3/2:ℝ)*N/(Real.log N)^2 < T.card
  change (5/2:ℝ)*N/(Real.log N)^2 < P.card at hl
  change (U.card:ℝ) ≤ N/(Real.log N)^2 at hh
  rw [mul_div_assoc] at hl ⊢
  linarith

end
end OMA.R_oeis_a014076_R1_H1_R1
