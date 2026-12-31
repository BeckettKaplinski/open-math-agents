import OMAReductions.R_OeisA108866_conjecture_R2_H1_R1_H2_R1_H2_R1

/-!
# Five-digit stability for the weighted harmonic sum

Write Fₑ = pᵉ ratExpression(pᵉ). We prove p⁵ divides the numerator
of Fₑ₊₁ - Fₑ for every odd prime p and every e ≥ 1. The multiple terms
use a polynomial congruence modulo p³ when p divides the upper index
before scaling. At e = 1 the nonmultiples require cancellation in
each nonzero residue class.

A single factorial recurrence gives F₁ ≠ 0 modulo p⁵ throughout
600 < p ≤ 18000, including the Wolstenholme prime 16843. Thus c = 4
works uniformly, in particular on the required interval up to 1200.
-/

-- Step OeisA108866.conjecture.R2.H1.R1.H2.R1.H2.R1.H1
-- Adapted from proofs/OeisA108866.conjecture.R2.H1.R1.H2.R1.H1.lean
-- by @BAIPIAOKER (factorial certificate) and from
-- proofs/OeisA108866.conjecture.R2.H1.R1.H1.lean by @seionwon
-- (valuation lemmas, pairing, polynomial supports and descent).
-- The pairing also occurs in reductions/OeisA108866.conjecture.R2.lean
-- by @julianibarz, adapted there from @marcusbuffett.

namespace PrimePowerInterval

open Finset Polynomial OeisA108866

/- ## 1. p-adic valuation helpers -/

private lemma val_num_iff {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : x ≠ 0) {r : ℕ} (hr : 0 < r) :
    p ^ r ∣ x.num.natAbs ↔ (r : ℤ) ≤ padicValRat p x := by
  have hp : p.Prime := Fact.out
  have hnum : x.num.natAbs ≠ 0 := by simpa using (Rat.num_ne_zero.mpr hx)
  rw [Nat.pow_dvd_iff_le_padicValNat hp.ne_one hnum, padicValRat_def, padicValInt]
  by_cases hden : p ∣ x.den
  · have hu : ¬ p ∣ x.num.natAbs := fun d => hp.not_dvd_one
      ((Nat.dvd_gcd d hden).trans (by simp [x.reduced.gcd_eq_one]))
    rw [padicValNat.eq_zero_of_not_dvd hu]
    omega
  · rw [padicValNat.eq_zero_of_not_dvd hden]
    omega

private lemma dvd_num_iff {p : ℕ} [Fact p.Prime] {r : ℕ} (hr : 0 < r) (x : ℚ) :
    p ^ r ∣ x.num.natAbs ↔ x = 0 ∨ (r : ℤ) ≤ padicValRat p x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [val_num_iff hx hr, or_iff_right hx]

private lemma dvd_num_add {p r : ℕ} [Fact p.Prime] (hr : 0 < r) {x y : ℚ}
    (hx : p ^ r ∣ x.num.natAbs) (hy : p ^ r ∣ y.num.natAbs) :
    p ^ r ∣ (x + y).num.natAbs := by
  rw [dvd_num_iff hr] at hx hy ⊢
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · simpa using Or.inr hx
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add hxy))

private lemma dvd_num_neg {p r : ℕ} [Fact p.Prime] {x : ℚ} (hx : p ^ r ∣ x.num.natAbs) :
    p ^ r ∣ (-x).num.natAbs := by
  simpa [Rat.neg_num] using hx

private lemma dvd_num_sum {p r : ℕ} [Fact p.Prime] (hr : 0 < r) {ι : Type*} (s : Finset ι)
    (g : ι → ℚ) (h : ∀ i ∈ s, p ^ r ∣ (g i).num.natAbs) :
    p ^ r ∣ (∑ i ∈ s, g i).num.natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact dvd_num_add hr (h a (mem_insert_self a s)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

private lemma dvd_num_of_mul_two {p r : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hr : 0 < r) {x : ℚ}
    (h : p ^ r ∣ (2 * x).num.natAbs) : p ^ r ∣ x.num.natAbs := by
  rw [dvd_num_iff hr] at h ⊢
  rcases h with h0 | hv
  · left; linarith
  · by_cases hx : x = 0
    · exact Or.inl hx
    right
    rw [padicValRat.mul (by norm_num) hx] at hv
    have h2 : padicValRat p 2 = 0 := by
      change padicValRat p ((2 : ℕ) : ℚ) = 0
      rw [padicValRat.of_nat,
        padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) hp2)]
      rfl
    omega

private lemma not_dvd_num_of_diff {p r : ℕ} [Fact p.Prime] (hr : 0 < r) {x y : ℚ}
    (hd : p ^ r ∣ (x - y).num.natAbs) (hy : ¬ p ^ r ∣ y.num.natAbs) :
    ¬ p ^ r ∣ x.num.natAbs := by
  intro hx
  apply hy
  have h1 : y = x + (-(x - y)) := by ring
  rw [h1]
  exact dvd_num_add hr hx (dvd_num_neg hd)

private lemma not_dvd_num_mono {p r1 r2 : ℕ} (hle : r1 ≤ r2) {x : ℚ}
    (h : ¬ p ^ r1 ∣ x.num.natAbs) : ¬ p ^ r2 ∣ x.num.natAbs :=
  fun hd => h ((pow_dvd_pow p hle).trans hd)

/- ## 2. Pairing identity for `ratExpression` -/

private lemma binomialIdentity (n : ℕ) :
    ∑ k ∈ range n, (2 : ℚ) ^ (k + 1) / (k + 1 : ℚ) =
      ∑ k ∈ range n, (1 + (n.choose (k + 1) : ℚ)) / (k + 1 : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have diff (k : ℕ) :
        (1 + ((n + 1).choose (k + 1) : ℚ)) / (k + 1 : ℚ) =
          (1 + (n.choose (k + 1) : ℚ)) / (k + 1 : ℚ) +
          ((n + 1).choose (k + 1) : ℚ) / (n + 1 : ℚ) := by
      have h : (n + 1 : ℚ) * (n.choose k : ℚ) =
          ((n + 1).choose (k + 1) : ℚ) * (k + 1 : ℚ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq n k
      rw [Nat.choose_succ_succ']
      push_cast
      rw [Nat.choose_succ_succ'] at h
      push_cast at h
      field_simp
      linarith
    have hsum : (∑ k ∈ range n, ((n + 1).choose (k + 1) : ℚ)) + 2 = 2 ^ (n + 1) := by
      have h := Nat.sum_range_choose (n + 1)
      rw [sum_range_succ', sum_range_succ] at h
      simp at h
      exact_mod_cast (by omega : (∑ k ∈ range n, (n + 1).choose (k + 1)) + 2 = 2 ^ (n + 1))
    rw [sum_range_succ, ih, sum_range_succ]
    simp_rw [diff]
    rw [sum_add_distrib, ← sum_div]
    simp [Nat.choose_self]
    field_simp
    linarith

private lemma unpaired {n : ℕ} (hn : 0 < n) :
    ratExpression n = ∑ k ∈ range (n - 1), (1 + (n.choose (k + 1) : ℚ)) / (k + 1 : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change (if m + 1 > 0 then (-2 : ℚ) / (m + 1 : ℕ) +
      ∑ i ∈ range (m + 1), (2 : ℚ) ^ (i + 1) / (i + 1 : ℚ) else 0) = _
  rw [if_pos (by omega), binomialIdentity (m + 1), sum_range_succ]
  simp [Nat.choose_self]
  ring

private lemma pairing_Ico {n : ℕ} (hn : 0 < n) :
    2 * ((n : ℚ) * ratExpression n) =
      (n : ℚ) ^ 2 * ∑ k ∈ Ico 1 n, (1 + (n.choose k : ℚ)) / ((k : ℚ) * ((n - k : ℕ) : ℚ)) := by
  have h1 : 2 * ratExpression n =
      (n : ℚ) * ∑ j ∈ range (n - 1),
        (1 + (n.choose (j + 1) : ℚ)) / (((j + 1 : ℕ) : ℚ) * ((n - (j + 1) : ℕ) : ℚ)) := by
    rw [two_mul, unpaired hn]
    conv_lhs => rhs; rw [← sum_range_reflect]
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have sk : n - 1 - 1 - j + 1 = n - (j + 1) := by omega
    have hden : ((n - 1 - 1 - j : ℕ) : ℚ) + 1 = ((n - (j + 1) : ℕ) : ℚ) := by
      exact_mod_cast sk
    rw [sk, hden, Nat.choose_symm (by omega : j + 1 ≤ n)]
    have e : ((n - (j + 1) : ℕ) : ℚ) = (n : ℚ) - (j + 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hne : ((n - (j + 1) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : n - (j + 1) ≠ 0)
    have hjne : (j : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hne, hjne]
    rw [e]
    ring
  have hsum : ∑ j ∈ range (n - 1),
        (1 + (n.choose (j + 1) : ℚ)) / (((j + 1 : ℕ) : ℚ) * ((n - (j + 1) : ℕ) : ℚ)) =
      ∑ k ∈ Ico 1 n, (1 + (n.choose k : ℚ)) / ((k : ℚ) * ((n - k : ℕ) : ℚ)) := by
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_range] at hj; simp only [mem_Ico]; omega
    · intro a _ b _ h; omega
    · intro k hk; simp only [mem_Ico] at hk; exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
    · intro j _; rfl
  rw [← hsum]
  calc 2 * ((n : ℚ) * ratExpression n)
      = (n : ℚ) * (2 * ratExpression n) := by ring
    _ = (n : ℚ) * ((n : ℚ) * _) := by rw [h1]
    _ = (n : ℚ) ^ 2 * _ := by ring

/- ## 3. Polynomial congruences for `C(p*N, p*K) - C(N, K)` -/

private def MulP {R : Type*} [Semiring R] (p : ℕ) (P : R[X]) : Prop :=
  ∀ n : ℕ, ¬ p ∣ n → P.coeff n = 0

private def NoMulP {R : Type*} [Semiring R] (p : ℕ) (P : R[X]) : Prop :=
  ∀ n : ℕ, p ∣ n → P.coeff n = 0

private lemma mulP_one {R : Type*} [Semiring R] (p : ℕ) : MulP p (1 : R[X]) := by
  intro n hn
  rw [coeff_one]
  split_ifs with h
  · subst h; exact (hn (dvd_zero p)).elim
  · rfl

private lemma mulP_X_pow {R : Type*} [Semiring R] (p : ℕ) : MulP p ((X : R[X]) ^ p) := by
  intro n hn
  rw [coeff_X_pow]
  split_ifs with h
  · rw [← h] at hn; exact (hn (dvd_refl n)).elim
  · rfl

private lemma mulP_add {R : Type*} [Semiring R] {p : ℕ} {P Q : R[X]}
    (hP : MulP p P) (hQ : MulP p Q) : MulP p (P + Q) := by
  intro n hn
  rw [coeff_add, hP n hn, hQ n hn, add_zero]

private lemma mulP_mul {R : Type*} [Semiring R] {p : ℕ} {P Q : R[X]}
    (hP : MulP p P) (hQ : MulP p Q) : MulP p (P * Q) := by
  intro n hn
  rw [coeff_mul]
  refine Finset.sum_eq_zero ?_
  intro x hx
  simp at hx
  by_cases h1 : p ∣ x.1
  · have h2 : ¬ p ∣ x.2 := fun h2 => hn (hx ▸ dvd_add h1 h2)
    rw [hQ x.2 h2, mul_zero]
  · rw [hP x.1 h1, zero_mul]

private lemma mulP_pow {R : Type*} [Semiring R] {p : ℕ} {P : R[X]} (hP : MulP p P) (n : ℕ) :
    MulP p (P ^ n) := by
  induction n with
  | zero => simpa using mulP_one p
  | succ n ih => rw [pow_succ]; exact mulP_mul ih hP

private lemma noMulP_mul_mulP {R : Type*} [Semiring R] {p : ℕ} {P Q : R[X]}
    (hP : NoMulP p P) (hQ : MulP p Q) : NoMulP p (P * Q) := by
  intro n hn
  rw [coeff_mul]
  refine Finset.sum_eq_zero ?_
  intro x hx
  simp at hx
  by_cases h1 : p ∣ x.1
  · rw [hP x.1 h1, zero_mul]
  · have h2 : ¬ p ∣ x.2 := by
      intro h2
      have h1' : p ∣ x.1 := by
        have : x.1 = n - x.2 := by omega
        rw [this]
        exact Nat.dvd_sub hn h2
      exact h1 h1'
    rw [hQ x.2 h2, mul_zero]

private lemma coeff_one_add_X_pow_p_pow {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p) (N K : ℕ) :
    ((1 + (X : R[X]) ^ p) ^ N).coeff (p * K) = (N.choose K : R) := by
  rw [add_comm (1 : R[X]) (X ^ p), add_pow]
  simp only [one_pow, mul_one, finsetSum_coeff, ← C_eq_natCast, coeff_mul_C, ← pow_mul, coeff_X_pow]
  rw [Finset.sum_eq_single K]
  · simp
  · intro j _ hj
    split_ifs with h
    · exfalso; exact hj (Nat.eq_of_mul_eq_mul_left hp h.symm)
    · simp
  · intro hK
    simp only [mem_range] at hK
    have : N < K := by omega
    simp [Nat.choose_eq_zero_of_lt this]

private lemma coeff_one_add_X_pow {R : Type*} [CommRing R] (n k : ℕ) :
    ((1 + (X : R[X])) ^ n).coeff k = (n.choose k : R) := by
  rw [add_comm (1 : R[X]) X, add_pow]
  simp only [one_pow, mul_one, finsetSum_coeff, ← C_eq_natCast, coeff_mul_C, coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    split_ifs with h
    · exfalso; exact hj h.symm
    · simp
  · intro hk
    simp only [mem_range] at hk
    have : n < k := by omega
    simp [Nat.choose_eq_zero_of_lt this]

-- Extends @seionwon's polynomial congruence from
-- proofs/OeisA108866.conjecture.R2.H1.R1.H1.lean.
private lemma babbage_cube {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (N K : ℕ)
    (hd : p ∣ N) : ((p : ℤ) ^ 3) ∣ (((p * N).choose (p * K) : ℤ) - (N.choose K : ℤ)) := by
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero]
  let R := ZMod (p ^ 3)
  let A : R[X] := 1 + X ^ p
  let g : R[X] := ∑ i ∈ Ico 1 p, C ((p.choose i / p : ℕ) : R) * X ^ i
  let B : R[X] := C (p : R) * g
  have h1X : (1 + (X : R[X])) ^ p = A + B := by
    rw [add_comm (1 : R[X]) X, add_pow]
    have hsplit : range (p + 1) = insert 0 (insert p (Ico 1 p)) := by
      ext i
      simp only [mem_range, mem_insert, mem_Ico]
      have := hp.pos
      omega
    have h0not : 0 ∉ insert p (Ico 1 p) := by
      simp only [mem_insert, mem_Ico]; have := hp.pos; omega
    have hpnot : p ∉ Ico 1 p := by simp
    rw [hsplit, sum_insert h0not, sum_insert hpnot]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_self,
      Nat.cast_one]
    have hmid : ∑ i ∈ Ico 1 p, (X : R[X]) ^ i * (p.choose i : R[X]) = B := by
      simp only [B, g, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      simp only [mem_Ico] at hi
      have hd : p ∣ p.choose i := hp.dvd_choose_self (by omega) hi.2
      have hmul : p * (p.choose i / p) = p.choose i := Nat.mul_div_cancel' hd
      have hC : (p.choose i : R[X]) = C (p : R) * C ((p.choose i / p : ℕ) : R) := by
        rw [← map_mul, ← Nat.cast_mul, hmul, map_natCast]
      rw [hC]
      ring
    rw [hmid]
    dsimp only [A]
    ring
  have hp3 : (p : R) ^ 3 = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (p ^ 3)
  have hB3 : B ^ 3 = 0 := by
    dsimp only [B]
    rw [mul_pow, ← map_pow, hp3, map_zero, zero_mul]
  have hA : MulP p A := mulP_add (mulP_one p) (mulP_X_pow p)
  have hBno : NoMulP p B := by
    intro n hn
    dsimp only [B, g]
    rw [coeff_C_mul, finsetSum_coeff]
    have : ∑ i ∈ Ico 1 p, (C ((p.choose i / p : ℕ) : R) * X ^ i).coeff n = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      simp only [mem_Ico] at hi
      rw [coeff_C_mul, coeff_X_pow]
      split_ifs with heq
      · subst heq
        exact (Nat.not_dvd_of_pos_of_lt hi.1 hi.2 hn).elim
      · simp
    rw [this, mul_zero]
  have hchoose2 : p ∣ N.choose 2 := by
    have hmul : N.choose 2 * 2 = N * (N - 1) := by
      simpa using (Nat.choose_succ_right_eq N 1)
    have hdiv : p ∣ N.choose 2 * 2 := by
      rw [hmul]
      exact dvd_mul_of_dvd_left hd _
    exact (hp.dvd_mul.mp hdiv).resolve_right (Nat.not_dvd_of_pos_of_lt (by decide) hp2)
  have hquad : B ^ 2 * A ^ (N - 2) * (N.choose 2 : R[X]) = 0 := by
    obtain ⟨c, hc⟩ := hchoose2
    have hcast : (N.choose 2 : R[X]) = C (p : R) * C (c : R) := by
      rw [← map_mul, ← Nat.cast_mul, ← hc, map_natCast]
    rw [hcast]
    dsimp only [B]
    calc
      (C (p : R) * g) ^ 2 * A ^ (N - 2) * (C (p : R) * C (c : R)) =
          C ((p : R) ^ 3) * (g ^ 2 * A ^ (N - 2) * C (c : R)) := by
        rw [map_pow]
        ring
      _ = 0 := by rw [hp3, map_zero, zero_mul]
  have hlarge (j : ℕ) (hj : 3 ≤ j) : B ^ j = 0 := by
    calc
      B ^ j = B ^ (j - 3 + 3) := congrArg (fun s : ℕ => B ^ s) (Nat.sub_add_cancel hj).symm
      _ = 0 := by rw [pow_add, hB3, mul_zero]
  have hcoeff : ((A + B) ^ N).coeff (p * K) = (A ^ N).coeff (p * K) := by
    rw [add_comm A B, add_pow, finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro j _ hne
      have hj : j = 1 ∨ j = 2 ∨ 3 ≤ j := by omega
      rcases hj with h_one | h_two | h_many
      · subst j
        rw [pow_one, ← C_eq_natCast, coeff_mul_C,
          noMulP_mul_mulP hBno (mulP_pow hA (N - 1)) (p * K) (dvd_mul_right p K), zero_mul]
      · subst j
        rw [hquad, coeff_zero]
      · rw [hlarge j h_many, zero_mul, zero_mul, coeff_zero]
    · intro hzero
      exact (hzero (mem_range.mpr (by omega))).elim
  have hmain : ((1 + (X : R[X])) ^ (p * N)).coeff (p * K) = (A ^ N).coeff (p * K) := by
    rw [pow_mul, h1X, hcoeff]
  rw [coeff_one_add_X_pow, coeff_one_add_X_pow_p_pow hp.pos] at hmain
  exact hmain


/- ## 4. p-adic descent for `f p e = p^e * ratExpression (p^e)` -/

private lemma padicValNat_pow_sub {p e j : ℕ} [Fact p.Prime] (hj0 : 0 < j) (hje : j < p ^ e) :
    padicValNat p (p ^ e - j) = padicValNat p j ∧ padicValNat p j < e := by
  have hp : p.Prime := Fact.out
  set a := padicValNat p j
  have ha_lt : a < e := by
    by_contra hge
    push Not at hge
    have hd : p ^ a ∣ j := pow_padicValNat_dvd
    have hpe : p ^ e ∣ j := (pow_dvd_pow p hge).trans hd
    have := Nat.le_of_dvd hj0 hpe
    omega
  refine ⟨?_, ha_lt⟩
  have hsub0 : p ^ e - j ≠ 0 := by omega
  have hd_j : p ^ a ∣ j := pow_padicValNat_dvd
  have hd_pe : p ^ a ∣ p ^ e := pow_dvd_pow p ha_lt.le
  have hd_sub : p ^ a ∣ p ^ e - j := Nat.dvd_sub hd_pe hd_j
  have hle : a ≤ padicValNat p (p ^ e - j) :=
    (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hsub0).mp hd_sub
  have hnot : ¬ p ^ (a + 1) ∣ p ^ e - j := by
    intro h1
    have h2 : p ^ (a + 1) ∣ p ^ e := pow_dvd_pow p ha_lt
    have h3 : p ^ (a + 1) ∣ j := by
      have : j = p ^ e - (p ^ e - j) := by omega
      rw [this]
      exact Nat.dvd_sub h2 h1
    have hle' := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hj0.ne').mp h3
    omega
  have hlt : padicValNat p (p ^ e - j) < a + 1 := by
    by_contra hge
    push Not at hge
    exact hnot ((Nat.pow_dvd_iff_le_padicValNat hp.ne_one hsub0).mpr hge)
  omega

/- In the first step the factor p⁴ alone does not suffice. In each
residue class j, subtract the common term -p⁴/j². There are p lifts,
so even the sum of the subtracted terms has a fifth factor of p. -/

private lemma unit_fraction {p a b : ℕ} [Fact p.Prime] (hb : ¬ p ∣ b) :
    p ^ 5 ∣ ((p : ℚ)^5 * ((a : ℚ) / b)).num.natAbs := by
  have hp : p.Prime := Fact.out
  by_cases ha : a = 0
  · simp [ha]
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 from fun h => hb (by simp [h]))
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [dvd_num_iff (by decide)]
  right
  rw [padicValRat.mul (pow_ne_zero _ hp') (div_ne_zero ha' hb'), padicValRat.pow,
    padicValRat.self hp.one_lt, padicValRat.div ha' hb', padicValRat.of_nat,
    padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hb]
  omega

private lemma lift_mem {p j i : ℕ} (hj : j ∈ Ico 1 p) (hi : i ∈ range p) :
    j + p*i ∈ (Ico 1 (p^2)).filter (fun k => ¬ p ∣ k) := by
  rw [mem_Ico] at hj
  rw [mem_range] at hi
  rw [mem_filter, mem_Ico]
  have hb := Nat.mul_le_mul_left p (show i+1 ≤ p from hi)
  rw [Nat.mul_succ] at hb
  rw [sq]
  refine ⟨by omega, ?_⟩
  intro hd
  have hm := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj.2] at hm
  omega

private lemma sum_lifts {p : ℕ} (hp : p.Prime) (f : ℕ → ℚ) :
    (∑ k ∈ (Ico 1 (p ^ 2)).filter (fun k => ¬ p ∣ k), f k) =
    ∑ j ∈ Ico 1 p, ∑ i ∈ range p, f (j + p*i) := by
  symm
  rw [← Finset.sum_product _ _ (fun x : ℕ × ℕ => f (x.1 + p*x.2))]
  refine Finset.sum_bij (fun x _ => x.1 + p*x.2) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨j,i⟩ h
    exact lift_mem (mem_product.mp h).1 (mem_product.mp h).2
  · rintro ⟨j,i⟩ h ⟨j',i'⟩ h' he
    change j + p*i = j' + p*i' at he
    have hmod := congrArg (fun k => k % p) he
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (mem_Ico.mp (mem_product.mp h).1).2,
      Nat.mod_eq_of_lt (mem_Ico.mp (mem_product.mp h').1).2] at hmod
    change j = j' at hmod
    subst j'
    have hi := Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel he)
    subst i'
    rfl
  · intro k hk
    rw [mem_filter, mem_Ico] at hk
    have hne : k % p ≠ 0 := mt Nat.dvd_of_mod_eq_zero hk.2
    refine ⟨(k%p, k/p), mem_product.mpr ⟨mem_Ico.mpr ⟨Nat.pos_of_ne_zero hne,
      Nat.mod_lt k hp.pos⟩, mem_range.mpr ?_⟩, Nat.mod_add_div k p⟩
    rw [Nat.div_lt_iff_lt_mul hp.pos, ← sq]
    exact hk.1.2

private lemma lift_error {p j k : ℕ} [Fact p.Prime] (hj : j ∈ Ico 1 p)
    (hk : k ∈ (Ico 1 (p ^ 2)).filter (fun k => ¬ p ∣ k))
    (he : (k : ZMod p) = (j : ZMod p)) :
    p ^ 5 ∣ ((p : ℚ)^4 * ((1 + ((p^2).choose k : ℚ)) /
      ((k : ℚ) * ((p^2-k : ℕ) : ℚ))) + (p : ℚ)^4 / (j : ℚ)^2).num.natAbs := by
  have hp : p.Prime := Fact.out
  rw [mem_filter, mem_Ico] at hk
  rw [mem_Ico] at hj
  have hp2 : p ∣ p^2 := dvd_pow_self _ (by decide)
  have hc : p ∣ (p^2).choose k := by
    apply Or.resolve_right _ hk.2
    apply hp.dvd_mul.mp
    obtain _ | k := k
    · simp
    have heq := Nat.add_one_mul_choose_eq (p^2-1) k
    rw [Nat.sub_add_cancel (show 1 ≤ p^2 from pow_pos hp.pos _)] at heq
    rw [← heq]
    exact dvd_mul_of_dvd_left hp2 _
  have hsub : ¬ p ∣ p^2 - k := by
    intro hd
    apply hk.2
    simpa [Nat.sub_sub_self hk.1.2.le] using Nat.dvd_sub hp2 hd
  have hj0 := Nat.not_dvd_of_pos_of_lt hj.1 hj.2
  have hb := hp.dvd_mul.not.mpr (not_or_intro (hp.dvd_mul.not.mpr
    (not_or_intro hk.2 hsub)) (hp.dvd_mul.not.mpr (not_or_intro hj0 hj0)))
  have ha : p ∣ (1 + (p^2).choose k) * (j*j) + k * (p^2-k) := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      (ZMod.natCast_eq_zero_iff _ _).mpr hc, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hk.1.2.le, (ZMod.natCast_eq_zero_iff _ _).mpr hp2, he]
    ring
  obtain ⟨a, ha⟩ := ha
  have heq := congrArg (fun t : ℕ => (t : ℚ)) ha
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at heq
  have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hsq : ((p^2-k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p^2-k ≠ 0)
  suffices hx : (p : ℚ)^4 * ((1 + ((p^2).choose k : ℚ)) /
      ((k : ℚ) * ((p^2-k : ℕ) : ℚ))) + (p : ℚ)^4 / (j : ℚ)^2 =
      (p : ℚ)^5 * ((a : ℚ) / ((k * (p^2-k) * (j*j) : ℕ) : ℚ)) by
    rw [hx]
    exact unit_fraction hb
  simp only [Nat.cast_mul]
  field_simp
  linear_combination (p : ℚ)^4 * heq

private lemma fibre_cancel {p : ℕ} [Fact p.Prime] :
    p ^ 5 ∣ (∑ k ∈ (Ico 1 (p ^ 2)).filter (fun k => ¬ p ∣ k),
        (p : ℚ)^4 * ((1 + ((p^2).choose k : ℚ)) /
        ((k : ℚ) * ((p^2-k : ℕ) : ℚ)))).num.natAbs := by
  have hp : p.Prime := Fact.out
  rw [sum_lifts hp]
  apply dvd_num_sum (by decide)
  intro j hj
  let f := fun i : ℕ => (p : ℚ)^4 * ((1 + ((p^2).choose (j+p*i) : ℚ)) /
    (((j+p*i : ℕ) : ℚ) * ((p^2-(j+p*i) : ℕ) : ℚ)))
  let c := (p : ℚ)^4 / (j : ℚ)^2
  have ha : p ^ 5 ∣ (∑ i ∈ range p, (f i + c)).num.natAbs := by
    apply dvd_num_sum (by decide)
    intro i hi
    exact lift_error hj (lift_mem hj hi) (by simp)
  have hc : p ^ 5 ∣ (∑ _i ∈ range p, c).num.natAbs := by
    rw [sum_const, card_range, nsmul_eq_mul]
    have hj0 := Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
    have heq : (p : ℚ) * c = (p : ℚ)^5 * (((1 : ℕ) : ℚ) / ((j*j : ℕ) : ℚ)) := by
      simp only [c, Nat.cast_one, Nat.cast_mul]
      ring
    rw [heq]
    exact unit_fraction (hp.dvd_mul.not.mpr (not_or_intro hj0 hj0))
  rw [sum_add_distrib] at ha
  have ht := dvd_num_add (by decide : 0 < 5) ha (dvd_num_neg hc)
  rw [add_neg_cancel_right] at ht
  exact ht

/-- The normalized weighted harmonic expression is stable modulo p⁵ at
every prime-power step, including the step from p to p². -/
theorem step {p e : ℕ} (hp : p.Prime) (hp2 : 2 < p) (he : 1 ≤ e) :
    p ^ 5 ∣ ((p : ℚ) ^ (e + 1) * ratExpression (p ^ (e + 1)) -
      (p : ℚ) ^ e * ratExpression (p ^ e)).num.natAbs := by
  let : Fact p.Prime := ⟨hp⟩
  have hr : 0 < (5 : ℕ) := by decide
  have hp0 : 0 < p := hp.pos
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  apply dvd_num_of_mul_two hp2 hr
  have h2eq : 2 * ((p : ℚ) ^ (e + 1) * ratExpression (p ^ (e + 1)) -
        (p : ℚ) ^ e * ratExpression (p ^ e)) =
      2 * (((p ^ (e + 1) : ℕ) : ℚ) * ratExpression (p ^ (e + 1))) -
      2 * (((p ^ e : ℕ) : ℚ) * ratExpression (p ^ e)) := by
    push_cast; ring
  rw [h2eq, pairing_Ico (pow_pos hp0 (e + 1)), pairing_Ico (pow_pos hp0 e)]
  -- Split Ico 1 (p^(e+1)) into multiples and non-multiples of p
  have hpart : Ico 1 (p ^ (e + 1)) =
      (Ico 1 (p ^ (e + 1))).filter (fun k => ¬ p ∣ k) ∪
      (Ico 1 (p ^ e)).image (fun j => p * j) := by
    ext k
    simp only [mem_Ico, mem_union, mem_filter, mem_image]
    constructor
    · intro hk
      by_cases hd : p ∣ k
      · right
        obtain ⟨j, rfl⟩ := hd
        refine ⟨j, ⟨?_, ?_⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos j with rfl | hj
          · simp at hk
          · exact hj
        · rw [pow_succ'] at hk; exact Nat.lt_of_mul_lt_mul_left hk.2
      · left; exact ⟨hk, hd⟩
    · rintro (⟨hk, _⟩ | ⟨j, hj, rfl⟩)
      · exact hk
      · refine ⟨?_, ?_⟩
        · exact Nat.mul_pos hp0 hj.1
        · rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left hj.2 hp0
  have hdisj : Disjoint ((Ico 1 (p ^ (e + 1))).filter (fun k => ¬ p ∣ k))
      ((Ico 1 (p ^ e)).image (fun j => p * j)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [mem_filter] at hk1
    simp only [mem_image] at hk2
    obtain ⟨j, _, rfl⟩ := hk2
    exact hk1.2 (dvd_mul_right p j)
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp0 h)]
  have hrearr :
      ((p ^ (e + 1) : ℕ) : ℚ) ^ 2 *
        ((∑ k ∈ (Ico 1 (p ^ (e + 1))).filter (fun k => ¬ p ∣ k),
            (1 + ((p ^ (e + 1)).choose k : ℚ)) / ((k : ℚ) * ((p ^ (e + 1) - k : ℕ) : ℚ))) +
          ∑ j ∈ Ico 1 (p ^ e),
            (1 + ((p ^ (e + 1)).choose (p * j) : ℚ)) / (((p * j : ℕ) : ℚ) * ((p ^ (e + 1) - p * j : ℕ) : ℚ))) -
      ((p ^ e : ℕ) : ℚ) ^ 2 *
        ∑ j ∈ Ico 1 (p ^ e), (1 + ((p ^ e).choose j : ℚ)) / ((j : ℚ) * ((p ^ e - j : ℕ) : ℚ)) =
      (∑ k ∈ (Ico 1 (p ^ (e + 1))).filter (fun k => ¬ p ∣ k),
          (p : ℚ) ^ (2 * e + 2) * ((1 + ((p ^ (e + 1)).choose k : ℚ)) / ((k : ℚ) * ((p ^ (e + 1) - k : ℕ) : ℚ)))) +
      (∑ j ∈ Ico 1 (p ^ e),
          (p : ℚ) ^ (2 * e) * ((((p ^ (e + 1)).choose (p * j) : ℤ) - ((p ^ e).choose j : ℤ) : ℚ) /
            ((j : ℚ) * ((p ^ e - j : ℕ) : ℚ)))) := by
    rw [mul_add, add_sub_assoc]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; rw [← pow_mul, show (e + 1) * 2 = 2 * e + 2 by ring]
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [mem_Ico] at hj
      have hpe : p ^ (e + 1) - p * j = p * (p ^ e - j) := by
        rw [pow_succ', Nat.mul_sub_left_distrib]
      rw [hpe]
      have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have hsubq : ((p ^ e - j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ^ e - j ≠ 0)
      push_cast
      field_simp [hpq, hjq, hsubq]
      ring
  rw [hrearr]
  apply dvd_num_add hr
  · by_cases he1 : e = 1
    · subst e
      exact fibre_cancel
    have hr_non : 5 ≤ 2 * e + 2 := by omega
    apply dvd_num_sum hr
    intro k hk
    simp only [mem_filter, mem_Ico] at hk
    have hnum_pos : (0 : ℚ) < 1 + ((p ^ (e + 1)).choose k : ℚ) := by positivity
    have hden_pos : (0 : ℚ) < (k : ℚ) * ((p ^ (e + 1) - k : ℕ) : ℚ) :=
      mul_pos (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast (by omega : 0 < p ^ (e + 1) - k))
    have hnot_sub : ¬ p ∣ p ^ (e + 1) - k := by
      intro hd
      have hpe : p ∣ p ^ (e + 1) := dvd_pow_self p (by omega)
      have : k = p ^ (e + 1) - (p ^ (e + 1) - k) := by omega
      exact hk.2 (this ▸ Nat.dvd_sub hpe hd)
    rw [dvd_num_iff hr]
    right
    rw [padicValRat.mul (pow_ne_zero _ hpq) (div_ne_zero hnum_pos.ne' hden_pos.ne'),
      padicValRat.pow, padicValRat.self hp.one_lt,
      padicValRat.div hnum_pos.ne' hden_pos.ne',
      show (1 + ((p ^ (e + 1)).choose k : ℚ)) = ((1 + (p ^ (e + 1)).choose k : ℕ) : ℚ) by push_cast; rfl,
      show (k : ℚ) * ((p ^ (e + 1) - k : ℕ) : ℚ) = ((k * (p ^ (e + 1) - k) : ℕ) : ℚ) by push_cast; rfl,
      padicValRat.of_nat, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd (hp.dvd_mul.not.mpr (not_or_intro hk.2 hnot_sub))]
    omega
  · apply dvd_num_sum hr
    intro j hj
    simp only [mem_Ico] at hj
    set z : ℤ := ((p ^ (e + 1)).choose (p * j) : ℤ) - ((p ^ e).choose j : ℤ)
    have hzeq : ((((p ^ (e + 1)).choose (p * j) : ℤ) - ((p ^ e).choose j : ℤ) : ℚ)) = (z : ℚ) := by
      simp [z]
    rw [hzeq, dvd_num_iff hr]
    by_cases hz : z = 0
    · left; simp [hz]
    right
    have hzq : (z : ℚ) ≠ 0 := by exact_mod_cast hz
    have hden_pos : (0 : ℚ) < (j : ℚ) * ((p ^ e - j : ℕ) : ℚ) :=
      mul_pos (by exact_mod_cast (by omega : 0 < j)) (by exact_mod_cast (by omega : 0 < p ^ e - j))
    have hbab_j : ((p : ℤ) ^ 3) ∣ z := by
      simpa only [z, pow_succ'] using babbage_cube hp hp2 (p ^ e) j (dvd_pow_self _ (by omega))
    have hvz : (3 : ℤ) ≤ padicValRat p (z : ℚ) := by
      have hdvd : p ^ 3 ∣ (z : ℚ).num.natAbs := by
        rw [Rat.num_intCast, ← Int.natCast_dvd, Nat.cast_pow]
        exact hbab_j
      exact (val_num_iff hzq (by decide : 0 < (3 : ℕ))).mp hdvd
    obtain ⟨hv_sub, hv_lt⟩ := padicValNat_pow_sub (p := p) hj.1 hj.2
    rw [padicValRat.mul (pow_ne_zero _ hpq) (div_ne_zero hzq hden_pos.ne'),
      padicValRat.pow, padicValRat.self hp.one_lt,
      padicValRat.div hzq hden_pos.ne',
      show (j : ℚ) * ((p ^ e - j : ℕ) : ℚ) = ((j * (p ^ e - j) : ℕ) : ℚ) by push_cast; rfl,
      padicValRat.of_nat,
      padicValNat.mul (by omega : j ≠ 0) (by omega : p ^ e - j ≠ 0), hv_sub]
    rw [Nat.cast_add]
    omega

/- ## 5. Simultaneous integer certificate

After n steps the first two entries are n! and n! times the weighted sum.
For each prime p in the interval, the second entry at p minus twice the
first entry at p-1 is (p-1)! times p times ratExpression p. We only need
the forward implication from divisibility of the reduced numerator, so
there is no need to compute any inverses. -/

private noncomputable def harmonicSum (n : ℕ) : ℚ :=
  ∑ k ∈ range n, (2 : ℚ) ^ (k+1) / ((k : ℚ)+1)

private def row (p d b : ℕ) : Bool :=
  decide (p ≤ 600) || (p.gcd (Nat.factorial 135) != 1) ||
    ((2 * d) % (p ^ 5) != b % (p ^ 5))

private def scan : ℕ → ℕ × ℕ × Bool :=
  Nat.rec (motive := fun _ => ℕ × ℕ × Bool) (1, 0, true) fun n s =>
    let b := (n+1) * s.2.1 + s.1 * 2^(n+1)
    ((n+1) * s.1, b, s.2.2 && row (n+1) s.1 b)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
private lemma scanned : (scan 18000).2.2 = true := by decide +kernel

private lemma scan_correct (n : ℕ) :
    (scan n).1 = n.factorial ∧
    ((scan n).2.1 : ℚ) = (n.factorial : ℚ) * harmonicSum n := by
  induction n with
  | zero => simp [scan, harmonicSum]
  | succ n ih =>
    change (n+1) * (scan n).1 = _ ∧
      (((n+1) * (scan n).2.1 + (scan n).1 * 2^(n+1) : ℕ) : ℚ) = _
    rw [ih.1, Nat.factorial_succ]
    refine ⟨rfl, ?_⟩
    push_cast
    rw [ih.2]
    unfold harmonicSum
    rw [sum_range_succ]
    field_simp

private lemma scan_at {n p : ℕ} (hp : p.Prime) (hlo : 600 < p) (hle : p ≤ n)
    (h : (scan n).2.2 = true) :
    ¬ (2 * (p-1).factorial) ≡ (scan p).2.1 [MOD p ^ 5] := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((scan n).2.2 && row (n+1) (scan n).1 (scan (n+1)).2.1) = true at h
    obtain ⟨prev, cur⟩ := Bool.and_eq_true_iff.mp h
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have hcop : (n+1).gcd (Nat.factorial 135) = 1 :=
        (hp.coprime_iff_not_dvd.mpr (by rw [hp.dvd_factorial]; omega)).gcd_eq_one
      have hlarge : ¬ n+1 ≤ 600 := by omega
      simp [row, hlarge, hcop, (scan_correct n).1] at cur
      exact cur
    · exact ih (by omega) prev

private lemma clear_denominator {p : ℕ} [Fact p.Prime] {x : ℚ} {d : ℕ} {a b : ℕ}
    (he : x * (d : ℚ) = (b : ℚ) - a)
    (hd : p ^ 5 ∣ x.num.natAbs) : a ≡ b [MOD p ^ 5] := by
  have hm : p ^ 5 ∣ (x * (d : ℚ)).num.natAbs := by
    rw [dvd_num_iff (by decide)] at hd ⊢
    rcases hd with hx | hx
    · exact Or.inl (by rw [hx, zero_mul])
    by_cases hz : x * (d : ℚ) = 0
    · exact Or.inl hz
    obtain ⟨hx0, hd0⟩ := mul_ne_zero_iff.mp hz
    right
    rw [padicValRat.mul hx0 hd0, padicValRat.of_nat]
    omega
  have he' : x * (d : ℚ) = (((b : ℤ) - a : ℤ) : ℚ) := by push_cast; exact he
  rw [he', Rat.num_intCast] at hm
  exact Nat.modEq_iff_dvd.mpr (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hm))

private lemma prime_layer {p : ℕ} [Fact p.Prime] (hlo : 600 < p) (hle : p ≤ 18000) :
    ¬ p ^ 5 ∣ ((p : ℚ) ^ 1 * ratExpression (p ^ 1)).num.natAbs := by
  have hp : p.Prime := Fact.out
  rw [pow_one, pow_one]
  intro hd
  apply scan_at hp hlo hle scanned
  refine clear_denominator (d := (p-1).factorial) ?_ hd
  rw [(scan_correct p).2, ratExpression, if_pos hp.pos]
  have hf : p.factorial = p * (p-1).factorial := by
    simpa [Nat.sub_add_cancel hp.pos] using Nat.factorial_succ (p-1)
  rw [hf]
  unfold harmonicSum
  push_cast
  have h0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
  ring

/-- One nonzero prime-layer residue suffices for *all* exponents.
This criterion does not impose an upper bound on the prime. -/
theorem propagate {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (h : ¬ p ^ 5 ∣ ((p : ℚ) ^ 1 * ratExpression (p ^ 1)).num.natAbs)
    (e : ℕ) (he : 1 ≤ e) :
    ¬ p ^ 5 ∣ ((p : ℚ) ^ e * ratExpression (p ^ e)).num.natAbs := by
  let : Fact p.Prime := ⟨hp⟩
  induction e, he using Nat.le_induction with
  | base => exact h
  | succ e he ih => exact not_dvd_num_of_diff (by decide) (step hp hp2 he) ih

/-- This bound applies also when the first four digits all vanish. -/
theorem strong {p : ℕ} (hp : p.Prime) (hlo : 600 < p) (hle : p ≤ 18000)
    (e : ℕ) (he : 1 ≤ e) :
    ¬ p ^ 5 ∣ ((p : ℚ) ^ e * ratExpression (p ^ e)).num.natAbs := by
  let : Fact p.Prime := ⟨hp⟩
  exact propagate hp (by omega) (prime_layer hlo hle) e he

end PrimePowerInterval

open PrimePowerInterval in
theorem OMA.solution : OMA.R_OeisA108866_conjecture_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hle hp _
  have hv := strong hp hlo (by omega)
  refine ⟨4, by decide, ?_, hv 4 (by decide)⟩
  intro e he _
  exact not_dvd_num_mono (by omega : 5 ≤ 3 * e) (hv e (by omega))
