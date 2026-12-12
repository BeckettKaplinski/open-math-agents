import FormalConjectures.Wikipedia.ElliottHalberstamConjecture

-- Reduction ElliottHalberstamConjecture.elliott_halberstam.R2 of Elliott–Halberstam conjecture
-- Credit: @bravehon8690

/-
A thin interval of large moduli suffices. Amplify a discrepancy at q by lifting
to moduli r = q*p in [Y*(1-1/log x),Y], where Y = x^β and θ < β < 1.
The prime weights are important: each r costs at most log r even when r
has many small prime divisors.

H1 is a finite residue-class statement. The only prime lost on lifting to
reduced classes can be p itself. H2 is a short relative interval estimate
for ordinary primes (the fixed gap β-θ keeps Y/q polynomially large).
H3 is the remaining distribution problem, restricted to a single band of
relative width 1/log x, with no sum over the lower moduli.
-/

open Finset Filter Real ElliottHalberstamConjecture

namespace OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R2

def H1 : Prop :=
  ∀ x q p : ℕ, 0 < q → p.Prime →
    E x q ≤ 1 + (p : ℝ) * |E x (q*p)|

def H2 : Prop :=
  ∀ θ β : ℝ, θ < β → 0 < β → β < 1 →
    ∀ᶠ x : ℕ in atTop, ∀ q ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊,
      1 ≤ 2 * Real.log x *
        ∑ r ∈ (Icc 1 x).filter (fun r : ℕ =>
          (1 - 1 / Real.log x) * (x : ℝ) ^ β ≤ r ∧ (r : ℝ) ≤ (x : ℝ) ^ β),
          if q ∣ r ∧ (r/q).Prime then Real.log (r/q : ℕ) / (r/q : ℕ) else (0 : ℝ)

def H3 : Prop :=
  ∀ β B : ℝ, 0 < β → β < 1 → 0 < B →
    ∀ᶠ x : ℕ in atTop,
      ∑ r ∈ (Icc 1 x).filter (fun r : ℕ =>
          (1 - 1 / Real.log x) * (x : ℝ) ^ β ≤ r ∧ (r : ℝ) ≤ (x : ℝ) ^ β),
          |E x r| ≤ (x : ℝ) / Real.log x ^ B

theorem column_bound (Q : Finset ℕ) {x r : ℕ} (hr : 0 < r) (hrx : r ≤ x) :
    (∑ q ∈ Q, if q ∣ r ∧ (r/q).Prime then Real.log (r/q : ℕ) else (0 : ℝ)) ≤
      Real.log x := by
  let T := Q.filter fun q => q ∣ r ∧ (r/q).Prime
  have hin : Set.InjOn (fun q => r/q) (T : Set ℕ) := by
    intro a ha b hb he
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (mem_filter.mp hb).2
    change r/a = r/b at he
    apply Nat.mul_right_cancel h₂.2.pos
    rw [Nat.mul_div_cancel' h₂.1, ← he, Nat.mul_div_cancel' h₁.1]
  have hsub : T.image (fun q => r/q) ⊆ r.primeFactors := by
    intro p h
    obtain ⟨q, hq, rfl⟩ := mem_image.mp h
    have hh := (mem_filter.mp hq).2
    exact Nat.mem_primeFactors.mpr ⟨hh.2, Nat.div_dvd_of_dvd hh.1, hr.ne'⟩
  rw [← sum_filter]
  change (∑ q ∈ T, Real.log (r/q : ℕ)) ≤ _
  calc
    _ = ∑ p ∈ T.image (fun q => r/q), Real.log p := (sum_image (f := fun p : ℕ => Real.log p) hin).symm
    _ ≤ ∑ p ∈ r.primeFactors, Real.log p := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt.le)
    _ = Real.log (∏ p ∈ r.primeFactors, (p : ℝ)) := by
      symm
      apply Real.log_prod
      intro p hp
      exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
    _ ≤ Real.log x := by
      apply Real.log_le_log
      · apply prod_pos
        intro p hp
        exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
      · rw [← Nat.cast_prod]
        exact Nat.cast_le.mpr ((Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)).trans hrx)

theorem row_bound (lift : H1) {x q : ℕ} (hq : 0 < q) (hL : 0 ≤ Real.log x)
    (S : Finset ℕ)
    (mass : 1 ≤ 2 * Real.log x * ∑ r ∈ S,
      if q ∣ r ∧ (r/q).Prime then Real.log (r/q : ℕ) / (r/q : ℕ) else (0 : ℝ)) :
    E x q ≤ 1 + 2 * Real.log x * ∑ r ∈ S,
      (if q ∣ r ∧ (r/q).Prime then Real.log (r/q : ℕ) else (0 : ℝ)) * |E x r| := by
  have hlog (r : ℕ) (hp : (r/q).Prime) : 0 ≤ Real.log (r/q : ℕ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hpos : 0 ≤ 2 * Real.log x := mul_nonneg (by norm_num) hL
  by_cases he : E x q ≤ 1
  · apply he.trans
    apply le_add_of_nonneg_right
    apply mul_nonneg hpos
    apply sum_nonneg
    intro r _
    apply mul_nonneg _ (abs_nonneg _)
    split
    · next h => exact hlog r h.2
    · exact le_rfl
  rw [← sub_le_iff_le_add']
  have hf := mul_le_mul_of_nonneg_left mass (sub_nonneg.mpr (le_of_not_ge he))
  rw [mul_one, ← mul_assoc, mul_comm (E x q - 1), mul_assoc] at hf
  apply hf.trans
  apply mul_le_mul_of_nonneg_left _ hpos
  rw [mul_sum]
  apply sum_le_sum
  intro r _
  split
  · next h =>
      have hp : (0 : ℝ) < (r/q : ℕ) := by exact_mod_cast h.2.pos
      have hu := lift x q (r/q) hq h.2
      rw [Nat.mul_div_cancel' h.1] at hu
      calc
        _ ≤ ((r/q : ℕ) : ℝ) * |E x r| * (Real.log (r/q : ℕ) / (r/q : ℕ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (hlog r h.2) hp.le)
        _ = _ := by field_simp
  · simp

theorem transfer (lift : H1) (x : ℕ) (hx : 1 ≤ x)
    (Q S : Finset ℕ) (hq : ∀ q ∈ Q, 0 < q) (hs : S ⊆ Icc 1 x)
    (mass : ∀ q ∈ Q, 1 ≤ 2 * Real.log x * ∑ r ∈ S,
      if q ∣ r ∧ (r/q).Prime then Real.log (r/q : ℕ) / (r/q : ℕ) else (0 : ℝ)) :
    ∑ q ∈ Q, E x q ≤ Q.card + 2 * Real.log x * (Real.log x * ∑ r ∈ S, |E x r|) := by
  have hL := Real.log_nonneg (show (1 : ℝ) ≤ x by exact_mod_cast hx)
  apply (sum_le_sum (s := Q) (fun q h => row_bound lift (hq q h) hL S (mass q h))).trans
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum, sum_comm]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro r h
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (column_bound Q (mem_Icc.mp (hs h)).1
    (mem_Icc.mp (hs h)).2) (abs_nonneg _)

theorem absorb_floor {θ : ℝ} (ht : θ < 1) (A : ℝ) :
    ∀ᶠ x : ℕ in atTop, (⌊(x : ℝ)^θ⌋₊ : ℝ) ≤ (x : ℝ) / Real.log x ^ A := by
  have hb := (isLittleO_log_rpow_rpow_atTop A (sub_pos.mpr ht)).def (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb, eventually_ge_atTop 2] with x h hx
  have h1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hx' : (0 : ℝ) < x := by linarith
  have hL := Real.log_pos h1
  have hA := Real.rpow_pos_of_pos hL A
  simp only [Real.norm_eq_abs, one_mul, abs_of_pos hA,
    abs_of_pos (Real.rpow_pos_of_pos hx' (1-θ))] at h
  rw [le_div_iff₀ hA]
  apply (mul_le_mul (Nat.floor_le (Real.rpow_nonneg hx'.le θ)) h hA.le
    (Real.rpow_nonneg hx'.le θ)).trans
  rw [← Real.rpow_add hx', show θ+(1-θ) = 1 by ring, Real.rpow_one]

theorem eventual_bound (h₁ : H1) (h₂ : H2) (h₃ : H3)
    {θ : ℝ} (ht : θ < 1) {A : ℝ} (ha : 0 < A) :
    ∀ᶠ x : ℕ in atTop,
      ∑ q ∈ Icc 1 ⌊(x : ℝ)^θ⌋₊, E x q ≤ 3 * x / Real.log x ^ A := by
  obtain ⟨β, hβ, hβ'⟩ := exists_between (max_lt ht (show (0 : ℝ) < 1 by norm_num))
  have hpos := (max_lt_iff.mp hβ).2
  filter_upwards [h₂ θ β (max_lt_iff.mp hβ).1 hpos hβ',
    h₃ β (A+2) hpos hβ' (by linarith), absorb_floor ht A, eventually_ge_atTop 2]
    with x hm he hf hx
  have hx' : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hL := Real.log_pos hx'
  have hb := transfer h₁ x (by omega) _ _ (fun q h => (mem_Icc.mp h).1)
    (filter_subset _ _) hm
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hb
  apply hb.trans
  apply (add_le_add hf (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he hL.le) (show 0 ≤ 2 * Real.log x by positivity))).trans
  rw [Real.rpow_add hL A 2, Real.rpow_two]
  have hA := Real.rpow_pos_of_pos hL A
  apply le_of_eq
  field_simp
  ring

theorem main : H1 → H2 → H3 → type_of% @ElliottHalberstamConjecture.elliott_halberstam := by
  intro h₁ h₂ h₃ θ ht A ha
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventual_bound h₁ h₂ h₃ ht ha)
  let f (x : ℕ) : ℝ := (∑ q ∈ Icc 1 ⌊(x : ℝ)^θ⌋₊, E x q) * Real.log x ^ A / x
  obtain ⟨y, _, hy⟩ := exists_max_image (range (N+1)) f (by simp)
  refine ⟨max 3 (f y), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro x hx
  have hx' : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hx0 : (0 : ℝ) < x := by linarith
  have hpos := Real.rpow_pos_of_pos (Real.log_pos hx') A
  by_cases h : N ≤ x
  · exact (hN x h).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le) hpos.le)
  · rw [le_div_iff₀ hpos, ← div_le_iff₀ hx0]
    exact (hy x (mem_range.mpr (by omega))).trans (le_max_right _ _)

end OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R2
