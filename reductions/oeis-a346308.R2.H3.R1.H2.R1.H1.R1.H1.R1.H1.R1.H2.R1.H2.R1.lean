import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Finset Real
open scoped Classical

/-!
## Counting samples by integer records

For q positive let D(q) be the maximum distance of q/√2 and q/√3 from
the integers. The integer T(q) below is the floor of 1/D(q). To compute
one coordinate, round q/√d to p and rationalize the reciprocal distance
as (q√d + dp) / |q² - dp²|. The denominator is a positive integer, so
the numerator can be rounded down before division.

Take the running maximum of T, clipped to [2^⌊n/2⌋, 5·2^n]. Each
sample counted in the target belongs to a strict jump from v to u.
Its integer scale s satisfies v ≤ s, u ≤ 5s and 5s ≤ 4(u+1).
If k samples belong to this jump and m = 65536, comparing the first
and last samples gives the following rounding bound.

    2^k max(5v,u)^m ≤ 16 max(5v,4u)^m.

Multiply over the jumps. The product of u/v telescopes. The ratio 5/4
saves 21092 ticks per jump after rounding. For u/v below 5/4 we
multiply the upper bound by 5v/(4u) raised to the m-th power.
For u/v above 5 we divide it by the m-th power of u/(5v).
The three remaining bounds concern the number
of records and the products over those two disjoint classes.
-/

private lemma rate (n r k : ℕ) (hn : 100000 ≤ n) (hr : 77*n ≤ 125*r)
    (hk : k + 21092*r + 65536 * (253*n / 10000 + n/2)
        ≤ 65536 * (347*n / 10000 + n + 3)) :
    10000*k ≤ 3113 * (65536*n) := by
  omega

private lemma power_swap (a r m : ℕ) : (a^r)^m = (a^m)^r := by
  rw [← pow_mul, ← pow_mul, Nat.mul_comm r m]

private lemma product_budget (m w k p q r a b l h : ℕ)
    (hp : 0 < p)
    (hc : 2^w * 16 * 4^m ≤ 5^m)
    (ht : 2^l * q ≤ 2^h * p)
    (hb : 2^k * (2^b * (5^r * p))^m ≤ 16^r * (2^a * (4^r * q))^m) :
    k + w*r + (b+l)*m ≤ (a+h)*m := by
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  apply Nat.le_of_mul_le_mul_right (c:=16^r * (4^r * p)^m) _ (by positivity)
  calc
    _ = 2^k * ((2^b)^m * ((2^w * 16 * 4^m)^r * p^m)) * (2^l)^m := by
      rw [pow_add, pow_add, pow_mul, pow_mul, pow_add, mul_pow, mul_pow, mul_pow, mul_pow,
        power_swap 4 r m]
      ring
    _ ≤ 2^k * ((2^b)^m * ((5^m)^r * p^m)) * (2^l)^m := by
      gcongr
    _ = 2^k * (2^b * (5^r * p))^m * (2^l)^m := by
      rw [mul_pow,mul_pow,power_swap 5 r m]
    _ ≤ 16^r * (2^a * (4^r * q))^m * (2^l)^m := Nat.mul_le_mul_right _ hb
    _ = 16^r * (2^a * (4^r * (2^l * q)))^m := by
      simp only [mul_pow]
      ring
    _ ≤ 16^r * (2^a * (4^r * (2^h * p)))^m := by gcongr
    _ = _ := by
      rw [pow_mul,pow_add]
      simp only [mul_pow]
      ring

private lemma chain_bound (U : ℕ → ℕ) (mono : Monotone U) (N : ℕ) :
    let R := (range N).filter fun i => U i < U (i+1)
    U 0 * (∏ i ∈ R, U (i+1)) = U N * ∏ i ∈ R, U i := by
  induction N with
  | zero => simp
  | succ N ih =>
    dsimp only at ih ⊢
    rw [range_add_one,filter_insert]
    split
    · rw [prod_insert,prod_insert,mul_left_comm (U 0),ih]
      · simp
      · simp
    · next h =>
        rw [show U (N+1) = U N by exact le_antisymm (le_of_not_gt h) (mono (by omega))]
        exact ih

private lemma sandwich_powers {a b m x y u v : ℕ}
    (h : a*x^m ≤ b*y^m) (hl : u ≤ x) (hr : y ≤ v) :
    a*u^m ≤ b*v^m :=
  (Nat.mul_le_mul_left a (Nat.pow_le_pow_left hl m)).trans
    (h.trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_left hr m)))

-- Combine the interval bounds, then cancel the common factors via chain_bound.
private lemma count_budget (U : ℕ → ℕ) (mono : Monotone U) (N n : ℕ)
    (hn : 100000 ≤ n) (h0 : 2^(n/2) ≤ U 0) (he : U N ≤ 5 * 2^n)
    (k : ℕ → ℕ) :
    let R := (range N).filter fun i => U i < U (i+1)
    77*n ≤ 125 * #R →
    (∏ i ∈ R, max (5 * U i) (4 * U (i+1))) ≤
      2^(347*n / 10000) * ∏ i ∈ R, 4 * U (i+1) →
    2^(253*n / 10000) * (∏ i ∈ R, 5 * U i) ≤
      (∏ i ∈ R, max (5 * U i) (U (i+1))) →
    (∀ i ∈ R, 2^(k i) * (max (5*U i) (U (i+1)))^65536 ≤
      16 * (max (5*U i) (4*U (i+1)))^65536) →
    10000 * (∑ i ∈ R, k i) ≤ 3113 * (65536*n) := by
  intro R hr hs hl h
  let p := ∏ i ∈ R, U i
  let q := ∏ i ∈ R, U (i+1)
  have hp : 0 < p := Finset.prod_pos fun i _ =>
    (show 0 < (2:ℕ)^(n/2) by positivity).trans_le (h0.trans (mono (Nat.zero_le _)))
  have ht : 2^(n/2) * q ≤ 2^(n+3) * p := by
    calc
      _ ≤ U 0 * q := Nat.mul_le_mul_right _ h0
      _ = U N * p := chain_bound U mono N
      _ ≤ _ := Nat.mul_le_mul_right _ (he.trans (by rw [pow_add,mul_comm]; gcongr; decide))
  have hprod := Finset.prod_le_prod' h
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow,prod_mul_distrib,prod_const,prod_pow] at hprod
  rw [prod_mul_distrib,prod_const] at hs hl
  have hb := sandwich_powers hprod hl hs
  have hc : 2^21092 * 16 * 4^65536 ≤ (5:ℕ)^65536 := by decide +kernel
  have hfinal := product_budget 65536 21092 _ p q #R _ _ _ _ hp hc ht hb
  apply rate n #R _ hn hr
  rwa [Nat.mul_comm (253*n/10000 + n/2),Nat.mul_comm (347*n/10000 + (n+3)),← Nat.add_assoc (347*n/10000) n 3] at hfinal

-- Bernoulli estimate from the defining reduction by @MonMothma1ABY, PR 417005.
-- https://github.com/lefttosolve2/open-math-agents/pull/417005
private lemma ratio_pow (x : ℝ) (m : ℕ) (hx : 2*(m:ℝ) ≤ x) :
    (x+1)^m ≤ 2*x^m := by
  have hx0 : 0 ≤ x := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hp : 0 < x+1 := by linarith
  have h : -2 ≤ (-1:ℝ)/(x+1) := (le_div_iff₀ hp).mpr (by linarith)
  have h1 : (1:ℝ)/2 ≤ 1 + (m:ℝ) * (-1/(x+1)) := by
    rw [← mul_div_assoc]
    have : -(1:ℝ)/2 ≤ (m:ℝ)*(-1)/(x+1) := (le_div_iff₀ hp).mpr (by linarith)
    linarith
  have h2 := h1.trans (one_add_mul_le_pow h m)
  rw [show 1 + (-1:ℝ)/(x+1) = x/(x+1) by field_simp; ring, div_pow,
    le_div_iff₀ (pow_pos hp m)] at h2
  linarith

private lemma step_power (x m : ℕ) (hx : 2*m ≤ x) :
    (x+1)^m ≤ 2*x^m := by
  exact_mod_cast ratio_pow x m (by exact_mod_cast hx)

private lemma endpoint (y m u : ℕ) (hy : 5*y ≤ 4*(u+1)) (hu : 2*m ≤ u) :
    (5*(y+1))^m ≤ 8*(4*u)^m := by
  have hs : (u+3)^m ≤ 8*u^m := by
    have h1 := step_power u m hu
    have h2 := step_power (u+1) m (by omega)
    have h3 := step_power (u+2) m (by omega)
    rw [show u+1+1 = u+2 by omega] at h2
    rw [show u+2+1 = u+3 by omega] at h3
    omega
  calc
    _ ≤ (4*(u+3))^m := Nat.pow_le_pow_left (by omega) m
    _ = 4^m * (u+3)^m := mul_pow _ _ _
    _ ≤ 4^m * (8*u^m) := Nat.mul_le_mul_left _ hs
    _ = _ := by rw [mul_pow, mul_left_comm]

-- The set of samples need not be an interval. The first and last suffice.
private lemma width_bound (m v u : ℕ) (hu : 2*m ≤ u) (J : Finset ℕ)
    (h : ∀ j ∈ J, ∃ s : ℕ, s^m ≤ 2^j ∧ 2^j < (s+1)^m ∧
      v ≤ s ∧ u ≤ 5*s ∧ 5*s ≤ 4*(u+1)) :
    2^(#J) * (max (5*v) u)^m ≤ 16 * (max (5*v) (4*u))^m := by
  rcases J.eq_empty_or_nonempty with he|hne
  · rw [he,card_empty,pow_zero,one_mul]
    refine le_trans (Nat.pow_le_pow_left ?_ _) (Nat.le_mul_of_pos_left _ (by decide))
    omega
  let a := J.min' hne
  let b := J.max' hne
  obtain ⟨s,hs,_,hv,hu',_⟩ := h a (min'_mem _ _)
  obtain ⟨y,_,hy,_,_,h4⟩ := h b (max'_mem _ _)
  have hsub : J ⊆ Icc a b := fun j hj => mem_Icc.mpr ⟨min'_le _ _ hj, le_max' _ _ hj⟩
  have hj := card_le_card hsub
  rw [Nat.card_Icc] at hj
  have hab : a ≤ b := min'_le _ _ (max'_mem _ _)
  have hlow : (max (5*v) u)^m ≤ 5^m * 2^a := by
    refine (Nat.pow_le_pow_left (show max (5*v) u ≤ 5*s by omega) m).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ hs
  have hhigh : 2^b * 5^m ≤ 8*(4*u)^m := by
    refine (Nat.mul_le_mul_right _ hy.le).trans ?_
    rw [mul_comm,← mul_pow]
    exact endpoint y m u h4 hu
  apply Nat.le_of_mul_le_mul_right (c:=2^a) _ (by positivity)
  calc
    _ = 2^(#J+a) * (max (5*v) u)^m := by rw [pow_add]; ring
    _ ≤ 2^(b+1) * (5^m * 2^a) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hlow
    _ = 2 * (2^b * 5^m) * 2^a := by rw [pow_succ]; ring
    _ ≤ 2 * (8*(4*u)^m) * 2^a := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc 2 8, show 2*8 = 16 by decide]
      gcongr
      exact le_max_right _ _

-- The root and folding estimates and joint_bin use the private lemmas of
-- @MonMothma1ABY, PRs 415678 and 417005.
-- https://github.com/lefttosolve2/open-math-agents/pull/415678
private lemma scaled_root_bin (n M q : ℕ) (hn : 0 < n) :
    let v := Nat.sqrt ((M*q)^2 / n)
    (v:ℝ) ≤ (M:ℝ) * (q * (1/√(n:ℝ))) ∧
      (M:ℝ) * (q * (1/√(n:ℝ))) < v + 1 := by
  intro v
  have hlo : v^2 * n ≤ (M*q)^2 :=
    (Nat.le_div_iff_mul_le hn).mp (by rw [sq]; exact Nat.sqrt_le _)
  have hhi : (M*q)^2 < (v+1)^2 * n :=
    (Nat.div_lt_iff_lt_mul hn).mp (by rw [sq (v+1)]; exact Nat.lt_succ_sqrt _)
  have hlo' : (v:ℝ)^2 * n ≤ ((M:ℝ)*q)^2 := by exact_mod_cast hlo
  have hhi' : ((M:ℝ)*q)^2 < ((v:ℝ)+1)^2 * n := by exact_mod_cast hhi
  rw [← mul_assoc, ← div_eq_mul_one_div]
  have hp : 0 < √(n:ℝ) := by positivity
  rw [le_div_iff₀ hp, div_lt_iff₀ hp]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rwa [mul_pow (_+1 : ℝ), Real.sq_sqrt (by positivity)]

private lemma scaled_fold (M v : ℕ) (hM : 0 < M) (x : ℝ) (h : (v:ℝ) < M*x)
    (h' : (M:ℝ)*x < v + 1) :
    let r := v % M
    let t := min r (M - 1 - r)
    (t:ℝ) < M * |x - ⌊x + 1/2⌋| ∧ M * |x - ⌊x + 1/2⌋| < t + 1 := by
  intro r t
  let m := v / M
  have hr : r < M := Nat.mod_lt _ hM
  have hc : (↑(M - 1 - r) : ℝ) + 1 + r = (M:ℝ) := by
    exact_mod_cast (show M - 1 - r + 1 + r = M by omega)
  have hv : (r:ℝ) + M * (m:ℝ) = v := by exact_mod_cast Nat.mod_add_div v M
  have hp : (0:ℝ) < M := by positivity
  let y := (M:ℝ) * (x - m)
  have h1 : (r:ℝ) < y := by dsimp only [y]; linarith
  have h2 : y < r + 1 := by dsimp only [y]; linarith
  have h3 : (↑(M-1-r):ℝ) < M - y := by linarith
  have h4 : (M:ℝ) - y < ↑(M-1-r) + 1 := by linarith
  have hx : (m:ℝ) < x := by
    apply lt_of_mul_lt_mul_left _ hp.le
    dsimp only [y] at h1
    linarith [(Nat.cast_nonneg (α:=ℝ) r)]
  have hx' : x < (m:ℝ)+1 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    dsimp only [y] at h3
    linarith [(Nat.cast_nonneg (α:=ℝ) (M-1-r))]
  have he : (M:ℝ) * |x - ⌊x + 1/2⌋| = min y (M-y) := by
    by_cases hmid : x < (m:ℝ)+1/2
    · have hz : ⌊x + 1/2⌋ = (m:ℤ) := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      rw [hz,Int.cast_natCast, abs_of_pos (by linarith : 0 < x - m), min_eq_left]
      dsimp only [y]
      nlinarith
    · have hz : ⌊x + 1/2⌋ = (m:ℤ)+1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      rw [hz,Int.cast_add,Int.cast_natCast,Int.cast_one,abs_of_neg (by linarith : x - (m+1:ℝ) < 0),
        min_eq_right]
      · dsimp only [y]; ring
      dsimp only [y]
      nlinarith
  rw [he]
  dsimp only [t]
  rw [Nat.cast_min, ← min_add_add_right]
  exact ⟨lt_min ((min_le_left _ _).trans_lt h1) ((min_le_right _ _).trans_lt h3),
    lt_min ((min_le_left _ _).trans_lt h2) ((min_le_right _ _).trans_lt h4)⟩

private lemma residual_bin (n M q : ℕ) (hn : 0 < n)
    (hi : Irrational √(n:ℝ)) (hM : 0 < M) (hq : 0 < q) :
    let x := (q:ℝ) * (1/√(n:ℝ))
    let r := Nat.sqrt ((M*q)^2 / n) % M
    let t := min r (M - 1 - r)
    (t:ℝ) < M * |x - ⌊x + 1/2⌋| ∧ M * |x - ⌊x + 1/2⌋| < t + 1 := by
  intro x r t
  have hx : Irrational x := by
    dsimp only [x]
    rw [one_div]
    exact hi.inv.natCast_mul hq.ne'
  obtain ⟨hl,hu⟩ := scaled_root_bin n M q hn
  exact scaled_fold M _ hM x (hl.lt_of_ne ((hx.natCast_mul hM.ne').ne_nat _).symm) hu

private lemma joint_bin (s q : ℕ) (hs : 0 < s) (hq : 0 < q) :
    let M := 5 * s
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((M*q)^2 / d) % M
      min r (M - 1 - r)
    let v := max (e 2) (e 3)
    let u := fun t : ℝ => q*t - ⌊q*t+1/2⌋
    let D := max |u (1/√2)| |u (1/√3)|
    (v:ℝ) < 5 * (s * D) ∧ 5 * (s * D) < v + 1 := by
  intro M e v u D
  have hm : 0 < M := by dsimp [M]; positivity
  have ha := residual_bin 2 M q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  have hb := residual_bin 3 M q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  norm_num only [Nat.cast_ofNat] at ha hb
  change ((e 2:ℝ) < M * |u (1/√2)| ∧ M * |u (1/√2)| < e 2 + 1) at ha
  change ((e 3:ℝ) < M * |u (1/√3)| ∧ M * |u (1/√3)| < e 3 + 1) at hb
  have hM : (M:ℝ) = 5 * s := by dsimp only [M]; push_cast; rfl
  rw [← mul_assoc, ← hM]
  dsimp only [v,D]
  rw [Nat.cast_max, mul_max_of_nonneg _ _ (by positivity), ← max_add_add_right]
  exact ⟨max_lt (ha.1.trans_le (le_max_left _ _)) (hb.1.trans_le (le_max_right _ _)),
    max_lt (ha.2.trans_le (le_max_left _ _)) (hb.2.trans_le (le_max_right _ _))⟩

private lemma rounded_double (k : ℕ) (x : ℝ) (hl : (k:ℝ) ≤ 2*x) (hu : 2*x < k+1) :
    ⌊x+1/2⌋ = (↑((k+1)/2 : ℕ) : ℤ) := by
  let p := (k+1)/2
  have h1 : 2*(p:ℝ) ≤ k+1 := by exact_mod_cast (show 2*p ≤ k+1 by dsimp [p]; omega)
  have h2 : (k:ℝ) ≤ 2*p := by exact_mod_cast (show k ≤ 2*p by dsimp [p]; omega)
  apply Int.floor_eq_iff.mpr
  rw [Int.cast_natCast]
  change (p:ℝ) ≤ x+1/2 ∧ x+1/2 < p+1
  constructor <;> linarith

private lemma dist_nat (a b : ℕ) : (↑(Nat.dist a b):ℝ) = |(a:ℝ)-b| := by
  rcases le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

private lemma reciprocal_floor (L H : ℕ) (e z : ℝ)
    (he : 0 < e) (hz : 0 < z) (heq : e*z = H) (hl : (L:ℝ) ≤ z) (hu : z < L+1) :
    (↑(L/H):ℝ)*e ≤ 1 ∧ 1 < ((↑(L/H):ℝ)+1)*e := by
  have hH : 0 < H := by
    have hh : 0 < (H:ℝ) := heq ▸ mul_pos he hz
    exact_mod_cast hh
  have h₁ : (↑(L/H):ℝ)*H ≤ L := by exact_mod_cast Nat.div_mul_le_self L H
  have h₂ : (L:ℝ)+1 ≤ ((↑(L/H):ℝ)+1)*H := by
    exact_mod_cast (show L+1 ≤ (L/H+1)*H from
      (Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_self _))
  constructor
  · apply le_of_mul_le_mul_right _ hz
    rw [mul_assoc,heq,one_mul]
    exact h₁.trans hl
  · apply lt_of_mul_lt_mul_right _ hz.le
    rw [mul_assoc,heq,one_mul]
    exact hu.trans_le h₂

-- Multiply by the conjugate and retain both sides of the integer division.
private lemma coordinate (q d : ℕ) (hq : 0 < q) (hd : 0 < d) (hi : Irrational √(d:ℝ)) :
    let p := (Nat.sqrt ((2*q)^2/d)+1)/2
    let w := (Nat.sqrt ((d*q)^2/d) + d*p) / Nat.dist (q^2) (d*p^2)
    let x := (q:ℝ)*(1/√(d:ℝ))
    let e := |x - ⌊x+1/2⌋|
    (w:ℝ)*e ≤ 1 ∧ 1 < ((w:ℝ)+1)*e := by
  intro p w x e
  have hx : Irrational x := by
    dsimp only [x]
    rw [one_div]
    exact hi.inv.natCast_mul hq.ne'
  obtain ⟨ha,hb⟩ := scaled_root_bin d 2 q hd
  norm_num only [Nat.cast_ofNat] at ha hb
  have hp : ⌊x+1/2⌋ = (p:ℤ) := rounded_double _ x ha hb
  have hxpos : 0 < x := by dsimp only [x]; positivity
  have he : 0 < e := abs_pos.mpr (sub_ne_zero.mpr (hx.ne_int _))
  let z := (d:ℝ)*x + d*p
  have hz : 0 < z := by dsimp only [z]; positivity
  have hx2 : (d:ℝ)*x^2 = (q:ℝ)^2 := by
    dsimp only [x]
    rw [mul_pow,div_pow,Real.sq_sqrt (by positivity)]
    field_simp
  have heq : e*z = (↑(Nat.dist (q^2) (d*p^2)):ℝ) := by
    rw [dist_nat]
    push_cast
    dsimp only [e]
    rw [hp,Int.cast_natCast,← abs_of_pos hz, ← abs_mul]
    congr 1
    dsimp only [z]
    rw [← hx2]
    ring
  obtain ⟨h1,h2⟩ := scaled_root_bin d d q hd
  apply reciprocal_floor _ _ e z he hz heq
  · push_cast
    exact add_le_add_left h1 _
  · push_cast
    dsimp only [z,x]
    linarith only [h2]

private lemma inverse_pair (a b : ℝ) (v w : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : (v:ℝ)*a ≤ 1 ∧ 1 < ((v:ℝ)+1)*a)
    (hw : (w:ℝ)*b ≤ 1 ∧ 1 < ((w:ℝ)+1)*b) :
    (↑(min v w):ℝ)*max a b ≤ 1 ∧ 1 < ((↑(min v w):ℝ)+1)*max a b := by
  constructor
  · rw [mul_max_of_nonneg _ _ (by positivity)]
    exact max_le ((mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left v w) ha).trans hv.1)
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right v w) hb).trans hw.1)
  · rcases le_total v w with h|h
    · rw [min_eq_left h]
      exact hv.2.trans_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    · rw [min_eq_right h]
      exact hw.2.trans_le (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

private lemma hit_arithmetic (s v t : ℕ) (d : ℝ)
    (hbin : (v:ℝ) < 5*(s*d) ∧ 5*(s*d) < v+1)
    (hrec : (t:ℝ)*d ≤ 1 ∧ 1 < ((t:ℝ)+1)*d) :
    (5 ≤ v → t ≤ s) ∧ (1 ≤ v → v < 4 → t ≤ 5*s ∧ 5*s ≤ 4*(t+1)) := by
  have hd : 0 < d := pos_of_mul_pos_right (by linarith only [hrec.2] :
    0 < ((t:ℝ)+1)*d) (by positivity)
  constructor
  · intro h
    have hv : (5:ℝ) ≤ v := by exact_mod_cast h
    have hh : (t:ℝ) ≤ s := le_of_mul_le_mul_right (by linarith) hd
    exact_mod_cast hh
  · intro h1 h2
    have hv : (1:ℝ) ≤ v := by exact_mod_cast h1
    have hw : (v:ℝ)+1 ≤ 4 := by exact_mod_cast (show v+1 ≤ 4 by omega)
    have hh : (t:ℝ) ≤ 5*s := le_of_mul_le_mul_right (by linarith) hd
    have hi : 5*(s:ℝ) ≤ 4*(t+1:ℝ) := le_of_mul_le_mul_right (by linarith) hd
    exact ⟨by exact_mod_cast hh,by exact_mod_cast hi⟩

private lemma exact_test (s q : ℕ) (hs : 0 < s) (hq : 0 < q) :
    let W := fun q d : ℕ =>
      let p := (Nat.sqrt ((2*q)^2/d)+1)/2
      (Nat.sqrt ((d*q)^2/d) + d*p) / Nat.dist (q^2) (d*p^2)
    let t := min (W q 2) (W q 3)
    let M := 5*s
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((M*q)^2 / d) % M
      min r (M-1-r)
    let v := max (e 2) (e 3)
    (5 ≤ v → t ≤ s) ∧ (1 ≤ v → v < 4 → t ≤ 5*s ∧ 5*s ≤ 4*(t+1)) := by
  intro W t M e v
  have ha := coordinate q 2 hq (by decide) (irrational_sqrt_natCast_iff.mpr (by decide +kernel))
  have hb := coordinate q 3 hq (by decide) (irrational_sqrt_natCast_iff.mpr (by decide +kernel))
  norm_num only [Nat.cast_ofNat] at ha hb
  exact hit_arithmetic s v t _ (joint_bin s q hs hq)
    (inverse_pair _ _ (W q 2) (W q 3) (abs_nonneg _) (abs_nonneg _) ha hb)
-- iter_floor and count_upper are from @MonMothma1ABY, PR 417005.
private lemma iter_floor (b j : ℕ) :
    let v := (Nat.sqrt^[b]) (2^j)
    v^(2^b) ≤ 2^j ∧ 2^j < (v+1)^(2^b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    let x := (Nat.sqrt^[b]) (2^j)
    have hl : (Nat.sqrt x)^2 ≤ x := by rw [sq]; exact Nat.sqrt_le _
    have hu : x+1 ≤ (Nat.sqrt x + 1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
    dsimp only
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, pow_mul]
    exact ⟨(Nat.pow_le_pow_left hl _).trans ih.1, ih.2.trans_le (Nat.pow_le_pow_left hu _)⟩

private lemma mesh_limits (n j m s : ℕ)
    (hj : j ∈ Ico (m*(n/2)) (m*n))
    (h : s^m ≤ 2^j ∧ 2^j < (s+1)^m) :
    2^(n/2) ≤ s ∧ s < 2^n := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hj
  constructor
  · by_contra! hbad
    apply h.2.not_ge
    calc
      (s+1)^m ≤ (2^(n/2))^m := Nat.pow_le_pow_left hbad _
      _ = 2^(m*(n/2)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide) ha
  · by_contra! hbad
    have he : (2:ℕ)^(m*n) ≤ 2^j := by
      rw [mul_comm m, pow_mul]
      exact (Nat.pow_le_pow_left hbad _).trans h.1
    exact hb.not_ge ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he)

-- Earlier denominators give at most s. The new value exceeds s as soon
-- as s > 4, and neither endpoint of the clipping changes that new value.
private lemma record_of_hit (T : ℕ → ℕ) (n s q : ℕ)
    (hs : 4 < s) (hl : 2^(n/2) ≤ s) (hu : s < 2^n)
    (hq : q ∈ Ioc 0 (s*s)) (ht : T q ≤ 5*s ∧ 5*s ≤ 4*(T q+1))
    (hp : ∀ i ∈ Ioo 0 q, T i ≤ s) :
    let U := fun i : ℕ => max (2^(n/2)) (min (5*2^n) ((range i).sup fun t => T (t+1)))
    ∃ i ∈ (range (2^n*2^n)).filter (fun i => U i < U (i+1)),
      U i ≤ s ∧ U (i+1) ≤ 5*s ∧ 5*s ≤ 4*(U (i+1)+1) := by
  intro U
  obtain ⟨hq0,hqs⟩ := mem_Ioc.mp hq
  cases q with
  | zero => omega
  | succ i =>
    have hprev : (range i).sup (fun t => T (t+1)) ≤ s := by
      apply Finset.sup_le
      intro t h
      have := mem_range.mp h
      exact hp (t+1) (mem_Ioo.mpr (by omega))
    have hle : U i ≤ s := max_le hl (min_le_of_right_le hprev)
    have heq : U (i+1) = T (i+1) := by
      dsimp only [U]
      rw [range_add_one,sup_insert]
      change max (2^(n/2)) (min (5*2^n) (max (T (i+1)) ((range i).sup fun t => T (t+1)))) = _
      omega
    have his : i < 2^n*2^n := lt_of_lt_of_le (show i < s*s from hqs)
      (Nat.mul_le_mul hu.le hu.le)
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr his,by omega⟩,hle,heq.symm ▸ ht⟩

private lemma record_mono (T : ℕ → ℕ) (n : ℕ) :
    Monotone (fun i : ℕ => max (2^(n/2)) (min (5*2^n) ((range i).sup fun t => T (t+1)))) := by
  intro i j hij
  refine max_le_max le_rfl (min_le_min le_rfl ?_)
  exact Finset.sup_le fun t ht => Finset.le_sup (f:=fun t => T (t+1)) (mem_range.mpr ((mem_range.mp ht).trans_le hij))

private lemma count_upper {s : Finset ℕ} {P : ℕ → Prop} {d e : DecidablePred P}
    {x : ℕ} (h : 10000 * #(@Finset.filter ℕ P d s) ≤ x) :
    10000 * #(@Finset.filter ℕ P e s) ≤ x := by
  rw [Subsingleton.elim e d]
  exact h

set_option maxHeartbeats 500000 in
private lemma window_bound (T : ℕ → ℕ) (V : ℕ → ℕ → ℕ)
    (test : ∀ s q : ℕ, 0 < s → 0 < q →
      (5 ≤ V s q → T q ≤ s) ∧
      (1 ≤ V s q → V s q < 4 → T q ≤ 5*s ∧ 5*s ≤ 4*(T q+1)))
    (S : ℕ → ℕ) (hmesh : ∀ j : ℕ, (S j)^65536 ≤ 2^j ∧ 2^j < (S j+1)^65536)
    (n : ℕ) (hn : 100000 ≤ n) :
    let U := fun i : ℕ => max (2^(n/2)) (min (5*2^n) ((range i).sup fun t => T (t+1)))
    let R := (range (2^n*2^n)).filter fun i => U i < U (i+1)
    let C := fun s : ℕ => ∃ q ∈ Ioc 0 (s*s), 1 ≤ V s q ∧ V s q < 4 ∧
      ∀ i ∈ Ioo 0 q, 5 ≤ V s i
    77*n ≤ 125 * #R →
    (∏ i ∈ R, max (5 * U i) (4 * U (i+1))) ≤
      2^(347*n / 10000) * ∏ i ∈ R, 4 * U (i+1) →
    2^(253*n / 10000) * (∏ i ∈ R, 5 * U i) ≤
      (∏ i ∈ R, max (5 * U i) (U (i+1))) →
    10000 * #((Ico (65536*(n/2)) (65536*n)).filter (fun j => C (S j))) ≤
      3113 * (65536*n) := by
  intro U R C hr hs hl
  let I := Ico (65536*(n/2)) (65536*n)
  let J := fun i => I.filter (fun j =>
    U i ≤ S j ∧ U (i+1) ≤ 5*S j ∧ 5*S j ≤ 4*(U (i+1)+1))
  have hbase : 2*65536 ≤ 2^(n/2) :=
    le_trans (by decide : 2*65536 ≤ (2:ℕ)^17) (Nat.pow_le_pow_right (by decide) (by omega))
  have sub : I.filter (fun j => C (S j)) ⊆ R.biUnion J := by
    intro j hj
    obtain ⟨hI,q,hq,h1,h4,hp⟩ := mem_filter.mp hj
    obtain ⟨ha,hb⟩ := mesh_limits n j 65536 (S j) hI (hmesh j)
    have hjpos : 0 < S j := by omega
    have ht := (test _ q hjpos (mem_Ioc.mp hq).1).2 h1 h4
    have prev (t : ℕ) (ht' : t ∈ Ioo 0 q) : T t ≤ S j :=
      (test _ t hjpos (mem_Ioo.mp ht').1).1 (hp t ht')
    obtain ⟨i,hi,hg⟩ := record_of_hit T n (S j) q (by omega) ha hb hq ht prev
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hI,hg⟩⟩
  have he : U (2^n*2^n) ≤ 5*2^n :=
    max_le ((Nat.pow_le_pow_right (by decide : 0 < 2) (show n/2 ≤ n by omega)).trans
      (Nat.le_mul_of_pos_left _ (by decide))) (min_le_left _ _)
  refine count_upper ((Nat.mul_le_mul_left 10000 ((card_le_card sub).trans card_biUnion_le)).trans ?_)
  refine count_budget U (record_mono T n) (2^n*2^n) n hn (le_max_left _ _) he
    (fun i => #(J i)) hr hs hl ?_
  intro i _
  apply width_bound 65536 (U i) (U (i+1)) (hbase.trans (le_max_left _ _)) (J i)
  intro j hj
  exact ⟨S j,(hmesh j).1,(hmesh j).2,(mem_filter.mp hj).2⟩

-- In each product the complementary factors agree on both sides.
private lemma isolate (R : Finset ℕ) (f g : ℕ → ℕ) :
    let A := R.filter fun i => g i < f i
    (∏ i ∈ R, max (f i) (g i)) = (∏ i ∈ A, f i) * ∏ i ∈ R with ¬ g i < f i, g i ∧
    (∏ i ∈ R, g i) = (∏ i ∈ A, g i) * ∏ i ∈ R with ¬ g i < f i, g i := by
  intro A
  have hh (p : ℕ → ℕ) := Finset.prod_filter_mul_prod_filter_not R (fun i => g i < f i) p
  refine ⟨?_,(hh g).symm⟩
  rw [← hh (fun i => max (f i) (g i))]
  congr 1
  · exact prod_congr rfl (fun i hi => max_eq_left (mem_filter.mp hi).2.le)
  · exact prod_congr rfl (fun i hi => max_eq_right (le_of_not_gt (mem_filter.mp hi).2))

private lemma short_product (R : Finset ℕ) (U : ℕ → ℕ) (a : ℕ) :
    let A := R.filter fun i => 4*U (i+1) < 5*U i
    (∏ i ∈ A, 5*U i) ≤ 2^a * (∏ i ∈ A, 4*U (i+1)) →
    (∏ i ∈ R, max (5*U i) (4*U (i+1))) ≤ 2^a * ∏ i ∈ R, 4*U (i+1) := by
  intro A h
  obtain ⟨hx,hy⟩ := isolate R (fun i => 5*U i) (fun i => 4*U (i+1))
  rw [hx,hy,← mul_assoc]
  exact Nat.mul_le_mul_right _ h

private lemma large_product (R : Finset ℕ) (U : ℕ → ℕ) (b : ℕ) :
    let A := R.filter fun i => 5*U i < U (i+1)
    2^b * (∏ i ∈ A, 5*U i) ≤ (∏ i ∈ A, U (i+1)) →
    2^b * (∏ i ∈ R, 5*U i) ≤ ∏ i ∈ R, max (5*U i) (U (i+1)) := by
  intro A h
  obtain ⟨hx,hy⟩ := isolate R (fun i => U (i+1)) (fun i => 5*U i)
  simp only [max_comm (5*U _) (U _)]
  rw [hx,hy,← mul_assoc]
  exact Nat.mul_le_mul_right _ h

/-- A lower bound on the number of strict increases of the integer maximum. -/
def H1 : Prop :=
  let W := fun q d : ℕ =>
    let p := (Nat.sqrt ((2*q)^2/d)+1)/2
    (Nat.sqrt ((d*q)^2/d) + d*p) / Nat.dist (q^2) (d*p^2)
  let T := fun q => min (W q 2) (W q 3)
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    let U := fun i : ℕ => max (2^(n/2)) (min (5*2^n) ((range i).sup fun t => T (t+1)))
    let R := (range (2^n*2^n)).filter fun i => U i < U (i+1)
    77*n ≤ 125 * #R

/-- An upper bound on the product of the corrections from increases below a factor of 5/4. -/
def H2 : Prop :=
  let W := fun q d : ℕ =>
    let p := (Nat.sqrt ((2*q)^2/d)+1)/2
    (Nat.sqrt ((d*q)^2/d) + d*p) / Nat.dist (q^2) (d*p^2)
  let T := fun q => min (W q 2) (W q 3)
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    let U := fun i : ℕ => max (2^(n/2)) (min (5*2^n) ((range i).sup fun t => T (t+1)))
    let R := (range (2^n*2^n)).filter fun i => U i < U (i+1)
    let A := R.filter fun i => 4*U (i+1) < 5*U i
    (∏ i ∈ A, 5*U i) ≤ 2^(347*n/10000) * ∏ i ∈ A, 4*U (i+1)

/-- A lower bound on the product of the excess factors from increases above a factor of 5. -/
def H3 : Prop :=
  let W := fun q d : ℕ =>
    let p := (Nat.sqrt ((2*q)^2/d)+1)/2
    (Nat.sqrt ((d*q)^2/d) + d*p) / Nat.dist (q^2) (d*p^2)
  let T := fun q => min (W q 2) (W q 3)
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    let U := fun i : ℕ => max (2^(n/2)) (min (5*2^n) ((range i).sup fun t => T (t+1)))
    let R := (range (2^n*2^n)).filter fun i => U i < U (i+1)
    let A := R.filter fun i => 5*U i < U (i+1)
    2^(253*n/10000) * (∏ i ∈ A, 5*U i) ≤ ∏ i ∈ A, U (i+1)

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3
  obtain ⟨b₁,h₁⟩ := h1
  obtain ⟨b₂,h₂⟩ := h2
  obtain ⟨b₃,h₃⟩ := h3
  refine ⟨100000+b₁+b₂+b₃,?_⟩
  intro n hn
  let W := fun q d : ℕ =>
    let p := (Nat.sqrt ((2*q)^2/d)+1)/2
    (Nat.sqrt ((d*q)^2/d) + d*p) / Nat.dist (q^2) (d*p^2)
  let T := fun q => min (W q 2) (W q 3)
  let V := fun s q : ℕ =>
    let M := 5*s
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((M*q)^2 / d) % M
      min r (M-1-r)
    max (e 2) (e 3)
  let U := fun i : ℕ => max (2^(n/2)) (min (5*2^n) ((range i).sup fun t => T (t+1)))
  let R := (range (2^n*2^n)).filter fun i => U i < U (i+1)
  have small := short_product R U (347*n/10000) (h₂ n (by omega))
  have large := large_product R U (253*n/10000) (h₃ n (by omega))
  exact count_upper (window_bound T V exact_test (fun j => (Nat.sqrt^[16]) (2^j))
    (iter_floor 16) n (by omega) (h₁ n (by omega)) small large)

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
