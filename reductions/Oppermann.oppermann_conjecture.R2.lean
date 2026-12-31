import FormalConjectures.Wikipedia.Oppermann
import Mathlib

-- Reduction Oppermann.oppermann_conjecture.R2
-- Credit: @vika527

/-!
# Oppermann's conjecture: prime-power removal via von Mangoldt sums

Both Oppermann intervals `(x * (x - 1), x ^ 2)` and `(x ^ 2, x * (x + 1))` contain
no perfect squares, and for every exponent `m ≥ 3` each interval contains at most one
`m`-th power (since `(p + 1) ^ m - p ^ m ≥ m * p ^ (m - 1)` and
`(m * p ^ (m - 1)) ^ 3 ≥ 27 * (p ^ m) ^ 2 > x ^ 3` for `x ≥ 2`).

Therefore, if an interval `(a, b)` with `x * (x - 1) ≤ a < b ≤ x * (x + 1)` and
`b - a ≤ x` contains no prime, its von Mangoldt sum is bounded above by
`∑ m ∈ Finset.Icc 3 (Nat.log 2 b), Real.log b / m`.

* `H1`: for every `x ≥ 18`, the von Mangoldt sum over `(x * (x - 1), x ^ 2)` exceeds
  `∑ m ∈ Finset.Icc 3 (Nat.log 2 (x ^ 2)), Real.log (x ^ 2) / m`.
* `H2`: for every `x ≥ 18`, the von Mangoldt sum over `(x ^ 2, x * (x + 1))` exceeds
  `∑ m ∈ Finset.Icc 3 (Nat.log 2 (x * (x + 1))), Real.log (x * (x + 1)) / m`.

Small values `2 ≤ x ≤ 17` are proved directly with explicit prime witnesses.
-/

namespace OMA.R_Oppermann_oppermann_conjecture_R2

open Finset ArithmeticFunction Real

private lemma no_square_in_lower {x p : ℕ} (hx : 2 ≤ x)
    (hp : p ^ 2 ∈ Ioo (x * (x - 1)) (x ^ 2)) : False := by
  have ⟨hlo, hhi⟩ := mem_Ioo.mp hp
  have hlt : p < x := by nlinarith
  have hle : p ≤ x - 1 := by omega
  have hsq : p ^ 2 ≤ (x - 1) ^ 2 := Nat.pow_le_pow_left hle 2
  have hsub : (x - 1) ^ 2 ≤ x * (x - 1) := by
    rw [sq]
    exact Nat.mul_le_mul_right (x - 1) (Nat.sub_le x 1)
  omega

private lemma no_square_in_upper {x p : ℕ} (hp : p ^ 2 ∈ Ioo (x ^ 2) (x * (x + 1))) : False := by
  have ⟨hlo, hhi⟩ := mem_Ioo.mp hp
  have hgt : x < p := by nlinarith
  have hge : x + 1 ≤ p := by omega
  have hsq : (x + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hge 2
  nlinarith

private lemma pow_succ_sub_ge (p m : ℕ) : m * p ^ (m - 1) ≤ (p + 1) ^ m - p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have h1 : p ^ (m + 1) ≤ (p + 1) ^ (m + 1) := Nat.pow_le_pow_left (Nat.le_succ p) _
      have h2 : (p + 1) ^ (m + 2) = (p + 1) ^ (m + 1) * p + (p + 1) ^ (m + 1) := by
        rw [pow_succ]; ring
      have h3 : p ^ (m + 2) = p ^ (m + 1) * p := by rw [pow_succ]
      have h4 : (m + 1) * p ^ m ≤ (p + 1) ^ (m + 1) - p ^ (m + 1) := by
        simpa only [Nat.add_sub_cancel] using ih
      have hmul : (m + 1) * p ^ m * p ≤ ((p + 1) ^ (m + 1) - p ^ (m + 1)) * p :=
        Nat.mul_le_mul_right p h4
      have hsub : ((p + 1) ^ (m + 1) - p ^ (m + 1)) * p = (p + 1) ^ (m + 1) * p - p ^ (m + 1) * p :=
        Nat.sub_mul _ _ _
      rw [Nat.add_sub_cancel, h2, h3]
      calc (m + 2) * p ^ (m + 1)
          = (m + 1) * p ^ m * p + p ^ (m + 1) := by rw [pow_succ]; ring
        _ ≤ ((p + 1) ^ (m + 1) - p ^ (m + 1)) * p + (p + 1) ^ (m + 1) := Nat.add_le_add hmul h1
        _ = (p + 1) ^ (m + 1) * p - p ^ (m + 1) * p + (p + 1) ^ (m + 1) := by rw [hsub]
        _ = (p + 1) ^ (m + 1) * p + (p + 1) ^ (m + 1) - p ^ (m + 1) * p := by
            have : p ^ (m + 1) * p ≤ (p + 1) ^ (m + 1) * p := Nat.mul_le_mul_right p h1
            omega

private lemma at_most_one_pow {x a b m p q : ℕ} (hx : 2 ≤ x) (hm : 3 ≤ m)
    (ha : x * (x - 1) ≤ a) (hgap : b - a ≤ x)
    (hp : p ^ m ∈ Ioo a b) (hq : q ^ m ∈ Ioo a b) : p = q := by
  have hneq : ∀ u v : ℕ, u < v → u ^ m ∈ Ioo a b → v ^ m ∈ Ioo a b → False := by
    intro u v huv hu hv
    have ⟨hulo, _⟩ := mem_Ioo.mp hu
    have ⟨_, hvhi⟩ := mem_Ioo.mp hv
    have hvu : u + 1 ≤ v := huv
    have hpow_le : (u + 1) ^ m ≤ v ^ m := Nat.pow_le_pow_left hvu m
    have hdiff : m * u ^ (m - 1) ≤ v ^ m - u ^ m :=
      (pow_succ_sub_ge u m).trans (Nat.sub_le_sub_right hpow_le (u ^ m))
    have hsmall : v ^ m - u ^ m ≤ b - a := by omega
    have hbound : m * u ^ (m - 1) ≤ x := hdiff.trans (hsmall.trans hgap)
    have hcube : (m * u ^ (m - 1)) ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hbound 3
    have hm3 : 27 ≤ m ^ 3 := by
      have : 3 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hm 3
      norm_num at this
      exact this
    have hu_pos : 1 ≤ u := by
      by_contra h0
      have : u = 0 := by omega
      subst this
      have : 0 ^ m = 0 := zero_pow (by omega)
      omega
    have hexp : m * 2 ≤ (m - 1) * 3 := by omega
    have hpow_u : (u ^ m) ^ 2 ≤ (u ^ (m - 1)) ^ 3 := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right hu_pos hexp
    have hbig : 27 * (x * (x - 1)) ^ 2 ≤ (m * u ^ (m - 1)) ^ 3 := by
      have hmp : (m * u ^ (m - 1)) ^ 3 = m ^ 3 * (u ^ (m - 1)) ^ 3 := mul_pow m _ 3
      rw [hmp]
      have h1 : (x * (x - 1)) ^ 2 ≤ (u ^ m) ^ 2 := Nat.pow_le_pow_left (le_of_lt (lt_of_le_of_lt ha hulo)) 2
      exact Nat.mul_le_mul hm3 (h1.trans hpow_u)
    have hcontra : x ^ 3 < 27 * (x * (x - 1)) ^ 2 := by
      have hx1 : x ≤ 2 * (x - 1) := by omega
      have hsq : x ^ 2 ≤ 4 * (x - 1) ^ 2 := by nlinarith
      nlinarith
    omega
  rcases lt_trichotomy p q with h | h | h
  · exact (hneq p q h hp hq).elim
  · exact h
  · exact (hneq q p h hq hp).elim

private lemma vonMangoldt_sum_le_of_no_prime {x a b : ℕ} (hx : 2 ≤ x)
    (ha : x * (x - 1) ≤ a) (hb : 1 ≤ b) (hgap : b - a ≤ x)
    (hsq : ∀ p : ℕ, p ^ 2 ∉ Ioo a b)
    (hno : ∀ p ∈ Ioo a b, ¬ p.Prime) :
    (∑ k ∈ Ioo a b, vonMangoldt k) ≤
      ∑ m ∈ Icc 3 (Nat.log 2 b), Real.log (b : ℕ) / (m : ℝ) := by
  classical
  let S := (Ioo a b).filter IsPrimePow
  have hfilter : (∑ k ∈ Ioo a b, vonMangoldt k) = ∑ k ∈ S, vonMangoldt k := by
    symm
    apply sum_filter_of_ne
    intro k _ hk
    exact vonMangoldt_ne_zero_iff.mp hk
  rw [hfilter]
  -- Extract (p, m) with p prime, 0 < m, p ^ m = k for each k ∈ S.
  let ex : ℕ → ℕ := fun k =>
    if h : IsPrimePow k then h.choose_spec.choose else 0
  let pr : ℕ → ℕ := fun k =>
    if h : IsPrimePow k then h.choose else 0
  have hspec : ∀ k ∈ S, (pr k).Prime ∧ 0 < ex k ∧ (pr k) ^ (ex k) = k := by
    intro k hk
    have hpp : IsPrimePow k := (mem_filter.mp hk).2
    obtain ⟨hp, hm, hpow⟩ := hpp.choose_spec.choose_spec
    exact ⟨by simpa [pr, hpp] using (Nat.prime_iff.mpr hp),
      by simpa [ex, hpp] using hm,
      by simpa [pr, ex, hpp] using hpow⟩
  have hm_ge3 : ∀ k ∈ S, 3 ≤ ex k := by
    intro k hk
    have hmem : k ∈ Ioo a b := (mem_filter.mp hk).1
    obtain ⟨hp, hmpos, hpow⟩ := hspec k hk
    by_contra hlt
    have hm12 : ex k = 1 ∨ ex k = 2 := by omega
    rcases hm12 with h1 | h2
    · rw [h1, pow_one] at hpow
      exact hno k hmem (hpow ▸ hp)
    · rw [h2] at hpow
      have : (pr k) ^ 2 ∈ Ioo a b := by rw [hpow]; exact hmem
      exact hsq (pr k) this
  have hmaps : ∀ k ∈ S, ex k ∈ Icc 3 (Nat.log 2 b) := by
    intro k hk
    have hmem : k ∈ Ioo a b := (mem_filter.mp hk).1
    obtain ⟨hp, _, hpow⟩ := hspec k hk
    refine mem_Icc.mpr ⟨hm_ge3 k hk, ?_⟩
    have h2 : 2 ^ ex k ≤ b := by
      calc 2 ^ ex k ≤ (pr k) ^ ex k := Nat.pow_le_pow_left hp.two_le _
        _ = k := hpow
        _ ≤ b := le_of_lt (mem_Ioo.mp hmem).2
    exact Nat.le_log_of_pow_le (by decide) h2
  have hinj : Set.InjOn ex (S : Set ℕ) := by
    intro k1 hk1 k2 hk2 heq
    have hm1 : k1 ∈ Ioo a b := (mem_filter.mp hk1).1
    have hm2 : k2 ∈ Ioo a b := (mem_filter.mp hk2).1
    obtain ⟨_, _, hp1⟩ := hspec k1 hk1
    obtain ⟨_, _, hp2⟩ := hspec k2 hk2
    have hpow2 : (pr k2) ^ ex k1 = k2 := heq ▸ hp2
    have hpeq : pr k1 = pr k2 :=
      at_most_one_pow hx (hm_ge3 k1 hk1) ha hgap (hp1.symm ▸ hm1) (hpow2.symm ▸ hm2)
    rw [← hp1, ← hpow2, hpeq]
  have hterm : ∀ k ∈ S, vonMangoldt k ≤ Real.log (b : ℕ) / (ex k : ℝ) := by
    intro k hk
    have hmem : k ∈ Ioo a b := (mem_filter.mp hk).1
    obtain ⟨hp, hmpos, hpow⟩ := hspec k hk
    have hlam : vonMangoldt k = Real.log (pr k : ℕ) := by
      conv_lhs => rw [← hpow]
      rw [vonMangoldt_apply_pow hmpos.ne', vonMangoldt_apply_prime hp]
    rw [hlam]
    have hm_pos : (0 : ℝ) < (ex k : ℝ) := by exact_mod_cast hmpos
    rw [le_div_iff₀ hm_pos]
    have hlog_pow : Real.log (pr k : ℕ) * (ex k : ℝ) = Real.log (k : ℕ) := by
      conv_rhs => rw [← hpow]
      rw [Nat.cast_pow, Real.log_pow]; ring
    rw [hlog_pow]
    have hk_pos : (0 : ℝ) < (k : ℕ) := by
      exact_mod_cast (by
        have := (mem_Ioo.mp hmem).1
        have := lt_of_le_of_lt ha this
        have : 0 < x * (x - 1) := Nat.mul_pos (by omega) (by omega)
        omega : 0 < k)
    have hkb : ((k : ℕ) : ℝ) ≤ (b : ℕ) := by exact_mod_cast le_of_lt (mem_Ioo.mp hmem).2
    exact Real.log_le_log hk_pos hkb
  calc (∑ k ∈ S, vonMangoldt k)
      ≤ ∑ k ∈ S, Real.log (b : ℕ) / (ex k : ℝ) := sum_le_sum hterm
    _ = ∑ m ∈ S.image ex, Real.log (b : ℕ) / (m : ℝ) := by
        rw [sum_image (by intro u hu v hv h; exact hinj hu hv h)]
    _ ≤ ∑ m ∈ Icc 3 (Nat.log 2 b), Real.log (b : ℕ) / (m : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro m hm
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
          exact hmaps k hk
        · intro m _ _
          have hb_ge1 : (1 : ℝ) ≤ (b : ℕ) := by exact_mod_cast hb
          exact div_nonneg (Real.log_nonneg hb_ge1) (Nat.cast_nonneg m)

/-- Lower-half von Mangoldt lower bound for `x ≥ 18`. -/
def H1 : Prop :=
  ∀ x : ℕ, 18 ≤ x →
    (∑ m ∈ Icc 3 (Nat.log 2 (x ^ 2)), Real.log (x ^ 2 : ℕ) / (m : ℝ)) <
      ∑ k ∈ Ioo (x * (x - 1)) (x ^ 2), vonMangoldt k

/-- Upper-half von Mangoldt lower bound for `x ≥ 18`. -/
def H2 : Prop :=
  ∀ x : ℕ, 18 ≤ x →
    (∑ m ∈ Icc 3 (Nat.log 2 (x * (x + 1))), Real.log (x * (x + 1) : ℕ) / (m : ℝ)) <
      ∑ k ∈ Ioo (x ^ 2) (x * (x + 1)), vonMangoldt k

theorem main : H1 → H2 → type_of% @Oppermann.oppermann_conjecture := by
  intro h1 h2 x hx
  by_cases hsmall : x ≤ 17
  · interval_cases x
    · exact ⟨⟨3, by simp, by norm_num⟩, ⟨5, by simp, by norm_num⟩⟩
    · exact ⟨⟨7, by simp, by norm_num⟩, ⟨11, by simp, by norm_num⟩⟩
    · exact ⟨⟨13, by simp, by norm_num⟩, ⟨17, by simp, by norm_num⟩⟩
    · exact ⟨⟨23, by simp, by norm_num⟩, ⟨29, by simp, by norm_num⟩⟩
    · exact ⟨⟨31, by simp, by norm_num⟩, ⟨37, by simp, by norm_num⟩⟩
    · exact ⟨⟨43, by simp, by norm_num⟩, ⟨53, by simp, by norm_num⟩⟩
    · exact ⟨⟨59, by simp, by norm_num⟩, ⟨67, by simp, by norm_num⟩⟩
    · exact ⟨⟨73, by simp, by norm_num⟩, ⟨83, by simp, by norm_num⟩⟩
    · exact ⟨⟨97, by simp, by norm_num⟩, ⟨101, by simp, by norm_num⟩⟩
    · exact ⟨⟨113, by simp, by norm_num⟩, ⟨127, by simp, by norm_num⟩⟩
    · exact ⟨⟨137, by simp, by norm_num⟩, ⟨149, by simp, by norm_num⟩⟩
    · exact ⟨⟨157, by simp, by norm_num⟩, ⟨173, by simp, by norm_num⟩⟩
    · exact ⟨⟨191, by simp, by norm_num⟩, ⟨197, by simp, by norm_num⟩⟩
    · exact ⟨⟨211, by simp, by norm_num⟩, ⟨227, by simp, by norm_num⟩⟩
    · exact ⟨⟨241, by simp, by norm_num⟩, ⟨257, by simp, by norm_num⟩⟩
    · exact ⟨⟨277, by simp, by norm_num⟩, ⟨293, by simp, by norm_num⟩⟩
  · have hx18 : 18 ≤ x := by omega
    constructor
    · by_contra hno
      push Not at hno
      have hgap1 : x ^ 2 - x * (x - 1) ≤ x := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← sq]
        exact (Nat.sub_sub_self (by nlinarith : x ≤ x ^ 2)).le
      have hle := vonMangoldt_sum_le_of_no_prime (x := x) (a := x * (x - 1)) (b := x ^ 2)
        (by omega) le_rfl (by nlinarith) hgap1
        (fun p hp => no_square_in_lower (by omega) hp)
        hno
      exact not_lt_of_ge hle (h1 x hx18)
    · by_contra hno
      push Not at hno
      have hgap2 : x * (x + 1) - x ^ 2 ≤ x := by
        rw [mul_add, mul_one, ← sq, Nat.add_sub_cancel_left]
      have hle := vonMangoldt_sum_le_of_no_prime (x := x) (a := x ^ 2) (b := x * (x + 1))
        (by omega) (by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ x)]) (by nlinarith) hgap2
        (fun p hp => no_square_in_upper hp)
        hno
      exact not_lt_of_ge hle (h2 x hx18)

end OMA.R_Oppermann_oppermann_conjecture_R2
