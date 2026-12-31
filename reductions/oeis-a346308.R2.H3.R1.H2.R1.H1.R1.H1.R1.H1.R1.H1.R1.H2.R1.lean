import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Finset Real
open scoped Classical

/-!
## A bounded modular test for persistence

Write Z = 65536. When the first denominator q persists for the longer
lag, its error D is small at the far endpoint. At the near endpoint,
every earlier positive denominator has error at least 1/m.

Put i = k/Z - 7 with integer division. If q ≤ 4^i, the far endpoint
forces a hit at side 2^(i+9). H1 counts these scales only once each.
Outside them we have k/Z < log₂(q)/2 + 8, so it suffices to bound a
clipped weight. Removing six initial units ensures q > 2^n here.

For the other denominators write qα = p + e with p integral and e
centered, where α = (1/√2,1/√3). Choose j between 1 and q-1 using
only p modulo q, minimizing the sup norm of the centered residue v of
jp/q. Then x = v + (j/q)e and e-x represent jα and (q-j)α modulo
integers. Both have norm at least 1/m. Thus G, the smaller norm,
bounds the possible length from the near end. Two ticks suffice for
rounding the mesh and counting the integer endpoints.

The test in H2 uses a single rational point and its error for each q.
It does not require finding any earlier record of the irrational pair.
The two asymptotic estimates H1 and H2 remain open.
-/

-- The private estimates from round_factor through all_boxes are taken
-- from the defining reduction. The arrival_bounds proof below adapts
-- its arrival argument to keep the size and modular lower bounds.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/417312
-- Credit: @MonMothma1ABY

private lemma round_factor (z m : ℕ) (hm : 2*z ≤ m+1) :
    ((m:ℝ)+1)^z ≤ 2 * (m:ℝ)^z := by
  let a : ℝ := (m:ℝ)+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 2*(z:ℝ) ≤ a := by dsimp [a]; exact_mod_cast hm
  have hi : -2 ≤ -(1/a) := by
    have h : 1/a ≤ 2 := (div_le_iff₀ ha).mpr (by dsimp [a]; linarith [Nat.cast_nonneg (α:=ℝ) m])
    linarith
  have hd : 1/2 ≤ 1 + (z:ℝ) * -(1/a) := by
    field_simp
    linarith
  have he := hd.trans (one_add_mul_le_pow hi z)
  have he' := mul_le_mul_of_nonneg_right he (pow_nonneg ha.le z)
  rw [← mul_pow,show (1 + -(1/a))*a = (m:ℝ) by field_simp; dsimp [a]; ring] at he'
  change a^z ≤ 2*(m:ℝ)^z
  linarith

private lemma mesh_bounds (z k : ℕ) (hz : 0 < z) (hk : 17*z ≤ k) (hb : 2*z ≤ 2^17) :
    let m := Nat.nthRoot z (2^k) + 1
    0 < m ∧ 2^k < m^z ∧ m^z ≤ 2^(k+1) ∧ (∀ n : ℕ, k+1 ≤ n*z → m ≤ 2^n) := by
  let r := Nat.nthRoot z (2^k)
  intro m
  have hm : 2^k < m^z := (Nat.nthRoot_lt_iff hz.ne').mp (Nat.lt_succ_self _)
  have hp : r^z ≤ 2^k := (Nat.le_nthRoot_iff hz.ne').mp le_rfl
  have hh : (2^17:ℕ) < m := by
    apply (Nat.pow_lt_pow_iff_left hz.ne').mp
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) hk).trans_lt hm
  have hf : (r+1)^z ≤ 2*r^z := by
    exact_mod_cast round_factor z r (hb.trans hh.le)
  have hu : m^z ≤ 2^(k+1) := by
    rw [pow_succ, mul_comm]
    exact hf.trans (Nat.mul_le_mul_left _ hp)
  refine ⟨Nat.succ_pos _,hm,hu,?_⟩
  intro n hn
  apply (Nat.pow_le_pow_iff_left hz.ne').mp
  rw [← pow_mul]
  exact hu.trans (Nat.pow_le_pow_right (by decide) hn)

private lemma ticks (z k m : ℕ) (hm : 0 < m)
    (hl : 2^k < m^z) (hu : m^z ≤ 2^(k+1)) :
    (k:ℝ) < logb 2 m * (z:ℝ) ∧ logb 2 m * (z:ℝ) ≤ (k:ℝ)+1 := by
  have hl' : (2:ℝ)^k < (m:ℝ)^z := by exact_mod_cast hl
  have hu' : (m:ℝ)^z ≤ (2:ℝ)^(k+1) := by exact_mod_cast hu
  have h1 := Real.logb_lt_logb (b:=2) (by norm_num) (by positivity) hl'
  have h2 := (Real.logb_le_logb (b:=2) (by norm_num) (by positivity) (by positivity)).mpr hu'
  have h : logb 2 2 = 1 := by
    rw [Real.logb,div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  rw [Real.logb_pow,Real.logb_pow,h,mul_one,mul_comm (z:ℝ)] at h1 h2
  exact ⟨h1,by push_cast at h2; exact h2⟩


private lemma log_comparison (m d : ℝ) (hm : 0 < m) (hd : 0 < d) :
    m*d < 1 ↔ logb 2 m < -logb 2 d := by
  rw [← not_le, ← Real.logb_le_logb (b:=2) (by norm_num) (by norm_num) (by positivity),
    Real.logb_one,Real.logb_mul hm.ne' hd.ne']
  constructor <;> intro h <;> linarith

-- Inserting m*m+1 makes this minimum a finite expression for all inputs.
-- The Dirichlet witness proves that the inserted value is never selected.
private lemma least_hit (D : ℕ → ℝ) (V : ℕ → ℕ → ℕ)
    (hit : ∀ m : ℕ, 0 < m → ∃ q ∈ Ioc 0 (m*m), (m:ℝ)*D q < 1)
    (bin : ∀ m q : ℕ, 0 < m → 0 < q → (V m q = 0 ↔ (m:ℝ)*D q < 1))
    (m : ℕ) (hm : 0 < m) :
    let S := (Ioc 0 (m*m)).filter (fun q => V m q = 0)
    let q := (insert (m*m+1) S).min' (insert_nonempty _ _)
    0 < q ∧ q ≤ m*m ∧ (m:ℝ)*D q < 1 ∧
      ∀ i : ℕ, 0 < i → i < q → ¬ (m:ℝ)*D i < 1 := by
  intro S q
  obtain ⟨j,hj,h⟩ := hit m hm
  have hmem : j ∈ S := mem_filter.mpr ⟨hj,(bin m j hm (mem_Ioc.mp hj).1).mpr h⟩
  have hq : q ≤ m*m :=
    ((insert (m*m+1) S).min'_le j (mem_insert_of_mem hmem)).trans (mem_Ioc.mp hj).2
  have hqmem : q ∈ insert (m*m+1) S := min'_mem _ _
  have hs := (mem_insert.mp hqmem).resolve_left (by omega)
  obtain ⟨hq',hv⟩ := mem_filter.mp hs
  have hqp := (mem_Ioc.mp hq').1
  refine ⟨hqp,hq,(bin m q hm hqp).mp hv,?_⟩
  intro i hi hiq h'
  have hiS : i ∈ S := mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨hi,hiq.le.trans hq⟩,(bin m i hm hi).mpr h'⟩
  exact hiq.not_ge ((insert (m*m+1) S).min'_le i (mem_insert_of_mem hiS))

open OMA.R_oeis_a346308_R2_H3_R1_H2_R1

-- The following three private lemmas through residual_bin are from the parent.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/415678
-- Credit: @MonMothma1ABY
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

private lemma box_test :
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let r := fun (s : ℝ) (q : ℕ) => q*s - ⌊q*s+1/2⌋
  let D := fun q => max |r a q| |r b q|
  let V := fun m q : ℕ =>
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((m*q)^2/d) % m
      min r (m-1-r)
    max (e 2) (e 3)
  ∀ m q : ℕ, 0 < m → 0 < q → (V m q = 0 ↔ (m:ℝ)*D q < 1) := by
  intro a b r D V m q hm hq
  let e := fun d : ℕ =>
    let u := Nat.sqrt ((m*q)^2/d) % m
    min u (m-1-u)
  have ha := residual_bin 2 m q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  have hb := residual_bin 3 m q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  norm_num only [Nat.cast_ofNat] at ha hb
  change ((e 2:ℝ) < m * |r a q| ∧ m * |r a q| < e 2 + 1) at ha
  change ((e 3:ℝ) < m * |r b q| ∧ m * |r b q| < e 3 + 1) at hb
  have test {i : ℕ} {x : ℝ} (h : (i:ℝ) < x ∧ x < i+1) : i = 0 ↔ x < 1 := by
    constructor
    · rintro rfl
      simpa using h.2
    · intro hx
      have h' : i < 1 := by exact_mod_cast h.1.trans hx
      omega
  change max (e 2) (e 3) = 0 ↔ (m:ℝ)*max |r a q| |r b q| < 1
  rw [mul_max_of_nonneg _ _ (by positivity),max_lt_iff,← test ha,← test hb]
  omega

-- Adapted from distance_facts in the defining reduction by @MonMothma1ABY.
-- The estimates here use every integer side length, including 1.
private lemma all_boxes :
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let r := fun (s : ℝ) (q : ℕ) => q*s - ⌊q*s+1/2⌋
  let D := fun q => max |r a q| |r b q|
  D 0 = 0 ∧ (∀ q, 0 < q → 0 < D q) ∧
    (∀ m : ℕ, 0 < m → ∃ q ∈ Ioc 0 (m*m), (m:ℝ)*D q < 1) := by
  intro a b r D
  refine ⟨?_,?_,?_⟩
  · norm_num [D,r]
  · intro q hq
    have ha : Irrational a := by
      dsimp only [a]
      rw [one_div]
      exact (irrational_sqrt_two).inv
    exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr
      ((ha.natCast_mul hq.ne').ne_int ⌊q*a+1/2⌋))) (le_max_left _ _)
  · intro m hm
    obtain ⟨q,hq,hb,⟨z,hz⟩,⟨v,hv⟩⟩ := OMA.R_oeis_a346308_R2_H3_R1.joint a b m hm
    refine ⟨q,mem_Ioc.mpr ⟨hq,hb⟩,(lt_div_iff₀' (by positivity : 0 < (m:ℝ))).mp ?_⟩
    exact max_lt ((round_nearest (q*a) z).trans_lt hz) ((round_nearest (q*b) v).trans_lt hv)
private lemma tick_span (f : ℕ → ℝ)
    (S : Finset ℕ) (q : ℕ) (h : ∀ k ∈ S, f q ≤ (k:ℝ)+1)
    (t : ℝ) (hu : ∀ k ∈ S, (k:ℝ) < t) :
    (#S:ℝ) ≤ max 0 (t+2 - f q) := by
  rcases S.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  let l := S.min' hs
  let u := S.max' hs
  have hlu : l ≤ u := S.min'_le _ (S.max'_mem hs)
  have hsub : S ⊆ Ico l (u+1) := fun i hi =>
    mem_Ico.mpr ⟨S.min'_le i hi, Nat.lt_succ_of_le (S.le_max' i hi)⟩
  have hc := card_le_card hsub
  rw [Nat.card_Ico] at hc
  have hc' : (S.card:ℝ) + l ≤ (u:ℝ)+1 := by
    exact_mod_cast (show S.card + l ≤ u+1 by omega)
  apply le_max_of_le_right
  linarith [h l (S.min'_mem hs),hu u (S.max'_mem hs)]

private lemma count_by_denominator (S A : Finset ℕ) (Q : ℕ → ℕ) (lo hi : ℕ → ℝ)
    (hs : ∀ k ∈ S, Q k ∈ A ∧ lo (Q k) ≤ (k:ℝ)+1 ∧ (k:ℝ) < hi (Q k)) :
    (S.card:ℝ) ≤ ∑ q ∈ A, max 0 (hi q+2-lo q) := by
  calc
    (S.card:ℝ) = ∑ _k ∈ S, (1:ℝ) := by simp
    _ = ∑ q ∈ A, ∑ _k ∈ S with Q _k = q, (1:ℝ) :=
      (sum_fiberwise_of_maps_to (fun k hk => (hs k hk).1) _).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro q _
      rw [sum_const, nsmul_eq_mul, mul_one]
      apply tick_span
      · intro k hk
        obtain ⟨hs0,rfl⟩ := mem_filter.mp hk
        exact (hs k hs0).2.1
      · intro k hk
        obtain ⟨hs0,rfl⟩ := mem_filter.mp hk
        exact (hs k hs0).2.2

private lemma sum_spans (S : Finset ℕ) (Q : ℕ → ℕ) (b t P : ℕ → ℝ) (n : ℕ)
    (hs : ∀ k ∈ S, Q k ∈ Ioc (2^n) (2^(n+n)) ∧
      max (b (Q k)) (P (Q k))*65536 ≤ (k:ℝ)+1 ∧
      (k:ℝ)+152169 < t (Q k)*65536 ∧ (k:ℝ) < (b (Q k)+8)*65536) :
    (S.card:ℝ) ≤ 65536 * ∑ q ∈ Ioc (2^n) (2^(n+n)),
      min (max 0 (t q - 152167/65536 - max (b q) (P q))) 9 := by
  let A := Ioc (2^n) (2^(n+n))
  let lo := fun q => max (b q) (P q)*65536
  let hi := fun q => min (t q*65536 - 152169) ((b q+8)*65536)
  have bound : (S.card:ℝ) ≤ ∑ q ∈ A, max 0 (hi q + 2 - lo q) := by
    refine count_by_denominator S A Q lo hi ?_
    intro k hk
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs k hk
    exact ⟨h₁,h₂,lt_min (lt_sub_iff_add_lt.mpr h₃) h₄⟩
  apply bound.trans
  rw [mul_sum]
  refine sum_le_sum ?_
  intro q _
  dsimp only [hi,lo]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 65536),
    mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 65536),mul_zero]
  apply le_min
  · apply max_le_max le_rfl
    linarith only [min_le_left (t q * 65536 - 152169) ((b q + 8) * 65536)]
  · apply max_le (by norm_num)
    linarith only [min_le_right (t q * 65536 - 152169) ((b q + 8) * 65536),
      le_max_left (b q) (P q)]

private lemma first_ticks (n : ℕ) (S : Finset ℕ)
    (hs : ∀ k ∈ S, (n/2+2)*65536 ≤ k) :
    S.card ≤ 6*65536 + (S.filter fun k => (n/2+8)*65536 ≤ k).card := by
  have hsub : S ⊆ (Ico ((n/2+2)*65536) ((n/2+8)*65536)) ∪
      S.filter (fun k => (n/2+8)*65536 ≤ k) := by
    intro k hk
    rcases lt_or_ge k ((n/2+8)*65536) with h | h
    · exact mem_union_left _ (mem_Ico.mpr ⟨hs k hk,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hk,h⟩)
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Ico] at h
  omega

private lemma log_two_two : logb 2 2 = 1 := by
  rw [Real.logb, div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

private lemma lower_endpoint {m k q : ℕ} {G : ℕ → ℝ}
    (h0 : 0 < q) (hq : q ≤ m*m) (hm : 0 < m)
    (mt : logb 2 m * 65536 ≤ (k:ℝ)+1)
    (pair : 1/(m:ℝ) ≤ G q) :
    max (logb 2 q / 2) (-logb 2 (G q))*65536 ≤ (k:ℝ)+1 := by
  have hm' : 0 < (m:ℝ) := by positivity
  have hg : 0 < G q := lt_of_lt_of_le (by positivity) pair
  have hi := (Real.logb_le_logb (b:=2) (by norm_num) (by positivity) hg).mpr pair
  rw [one_div, Real.logb_inv] at hi
  have hj : (q:ℝ) ≤ (m:ℝ)^2 := by rw [sq]; exact_mod_cast hq
  have hd := (Real.logb_le_logb (b:=2) (by norm_num) (by positivity) (by positivity)).mpr hj
  rw [Real.logb_pow] at hd
  norm_num only [Nat.cast_ofNat] at hd
  exact le_trans (mul_le_mul_of_nonneg_right (max_le (by linarith) (by linarith)) (by norm_num)) mt

-- Choose a denominator using only the rational point and arithmetic modulo q.
private lemma choose_short (R : ℕ → ℝ) (q : ℕ) (hq : 1 < q) :
    let I := Ico 1 q
    let S := I.filter (fun j => ∀ i ∈ I, R j ≤ R i)
    (insert q S).min' (insert_nonempty _ _) ∈ I := by
  intro I S
  obtain ⟨j,hj,hm⟩ := exists_min_image I R ⟨1,mem_Ico.mpr ⟨le_rfl,hq⟩⟩
  have hjs : j ∈ S := mem_filter.mpr ⟨hj,hm⟩
  let x := (insert q S).min' (insert_nonempty _ _)
  have hx : x < q := lt_of_le_of_lt (min'_le _ _ (mem_insert_of_mem hjs)) (mem_Ico.mp hj).2
  have hx' : x ∈ insert q S := min'_mem _ _
  exact (mem_filter.mp ((mem_insert.mp hx').resolve_left hx.ne)).1

-- The two vectors used below are representatives modulo the integer lattice
-- of j times the original vector and of (q-j) times that vector.
private lemma modular_pair (a : ℝ) (q j : ℕ) (hq : 0 < q) (hj : j ≤ q) :
    let p : ℤ := ⌊q*a + 1/2⌋
    let e := q*a-p
    let v := (j:ℝ)/q*p
    let x := v - ⌊v+1/2⌋ + (j:ℝ)/q*e
    |j*a - ⌊j*a+1/2⌋| ≤ |x| ∧
      |(↑(q-j:ℕ):ℝ)*a - ⌊(↑(q-j:ℕ):ℝ)*a+1/2⌋| ≤ |e-x| := by
  intro p e v x
  let z : ℤ := ⌊v+1/2⌋
  have hp : (q:ℝ) ≠ 0 := by positivity
  have hx : x = (j:ℝ)*a - z := by
    change v - (z:ℝ) + j / (q:ℝ) * e = _
    dsimp only [v,e]
    field_simp
    ring
  have hy : e-x = (↑(q-j:ℕ):ℝ)*a - ↑(p-z : ℤ) := by
    rw [hx,Nat.cast_sub hj,Int.cast_sub]
    dsimp only [e]
    ring
  constructor
  · rw [hx]
    exact round_nearest _ z
  · rw [hy]
    exact round_nearest _ (p-z)

private lemma level_bounds (n k : ℕ) (hl : (n/2+8)*65536 ≤ k)
    (hr : k < (n-1)*65536) :
    let i := k/65536 - 7
    i < n ∧ n ≤ i+i ∧ (i+9)*65536 ≤ k+152169 ∧ k < (i+8)*65536 := by
  intro i
  dsimp only [i]
  omega

-- A dyadic scale can account for at most one block, no matter how many
-- exceptionally accurate denominators it contains.
private lemma scale_charge (S E : Finset ℕ)
    (h : ∀ k ∈ S, 7 ≤ k/65536) :
    S.card ≤ E.card * 65536 + (S.filter fun k => k/65536-7 ∉ E).card := by
  let f := fun k : ℕ => (k/65536-7,k%65536)
  let T := S.filter fun k => k/65536-7 ∈ E
  have hm : Set.MapsTo f ↑T ↑(E ×ˢ range 65536) := by
    intro k hk
    exact mem_product.mpr ⟨(mem_filter.mp hk).2, mem_range.mpr (Nat.mod_lt k (by decide))⟩
  have hinj : Set.InjOn f ↑T := by
    intro k hk l hl he
    have hk' := h k (mem_filter.mp hk).1
    have hl' := h l (mem_filter.mp hl).1
    have h₁ : k/65536-7 = l/65536-7 := congrArg Prod.fst he
    have h₂ : k%65536 = l%65536 := congrArg Prod.snd he
    omega
  have hc := card_le_card_of_injOn f hm hinj
  rw [card_product,card_range] at hc
  have he := card_filter_add_card_filter_not (s:=S) (fun k => k/65536-7 ∈ E)
  dsimp only [T] at hc
  omega

private lemma regular_size {q k i n : ℕ}
    (h1 : n ≤ i+i) (h2 : k < (i+8)*65536) (h3 : 2^(i+i) < q) :
    2^n < q ∧ (k:ℝ) < (logb 2 q / 2 + 8)*65536 := by
  refine ⟨lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h1) h3, ?_⟩
  have he : (2:ℝ)^(i+i) < (q:ℝ) := by exact_mod_cast h3
  have hl := Real.logb_lt_logb (b:=2) (by norm_num) (by positivity) he
  rw [Real.logb_pow, log_two_two,mul_one,Nat.cast_add] at hl
  have hh : (k:ℝ) < ((i:ℝ)+8)*65536 := by exact_mod_cast h2
  linarith

private lemma deep_hit (D : ℕ → ℝ) (V : ℕ → ℕ → ℕ)
    (pos : ∀ q, 0 < q → 0 < D q)
    (bin : ∀ m q : ℕ, 0 < m → 0 < q → (V m q = 0 ↔ (m:ℝ)*D q < 1))
    {i q k : ℕ} (hq : 0 < q) (hl : (i+9)*65536 ≤ k+152169)
    (hu : (k:ℝ)+152169 < -logb 2 (D q)*65536) :
    V (2^(i+9)) q = 0 := by
  have hm : 0 < 2^(i+9) := by positivity
  rw [bin _ _ hm hq,log_comparison _ _ (by positivity) (pos q hq)]
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,log_two_two,mul_one]
  have h : ((↑(i+9:ℕ)):ℝ)*65536 ≤ (k:ℝ)+152169 := by exact_mod_cast hl
  linarith

private lemma projected_test :
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let p := fun (s : ℝ) (q : ℕ) => ⌊q*s+1/2⌋
  let e := fun (s : ℝ) (q : ℕ) => q*s - p s q
  let D := fun q => max |e a q| |e b q|
  let v := fun (s : ℝ) (q j : ℕ) =>
    let u := (j:ℝ)/q * p s q
    u - ⌊u+1/2⌋
  let R := fun q j => max |v a q j| |v b q j|
  let J := fun q : ℕ =>
    let I := Ico 1 q
    let S := I.filter (fun j => ∀ i ∈ I, R q j ≤ R q i)
    (insert q S).min' (insert_nonempty _ _)
  let x := fun s q => v s q (J q) + (J q:ℝ)/q * e s q
  let G := fun q => min (max |x a q| |x b q|)
    (max |e a q-x a q| |e b q-x b q|)
  ∀ q : ℕ, 1 < q → ∀ m : ℕ, 0 < m →
    (∀ i, 0 < i → i < q → ¬ (m:ℝ)*D i < 1) → 1/(m:ℝ) ≤ G q := by
  intro a b p e D v R J x G q hq m hm earlier
  have hj : J q ∈ Ico 1 q := choose_short (R q) q hq
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  have less (i : ℕ) (hi : 0 < i) (hi' : i < q) : 1/(m:ℝ) ≤ D i :=
    (div_le_iff₀' (by positivity : 0 < (m:ℝ))).mpr (le_of_not_gt (earlier i hi hi'))
  have ha := modular_pair a q (J q) (by omega) hj₂.le
  have hb := modular_pair b q (J q) (by omega) hj₂.le
  exact le_min ((less _ hj₁ hj₂).trans (max_le_max ha.1 hb.1))
    ((less (q-J q) (by omega) (by omega)).trans (max_le_max ha.2 hb.2))

private lemma arrival_bounds (D G : ℕ → ℝ) (V : ℕ → ℕ → ℕ)
    (pos : ∀ q, 0 < q → 0 < D q)
    (hit : ∀ m : ℕ, 0 < m → ∃ q ∈ Ioc 0 (m*m), (m:ℝ)*D q < 1)
    (bin : ∀ m q : ℕ, 0 < m → 0 < q → (V m q = 0 ↔ (m:ℝ)*D q < 1))
    (pair : ∀ q : ℕ, 1 < q → ∀ m : ℕ, 0 < m →
      (∀ i, 0 < i → i < q → ¬ (m:ℝ)*D i < 1) → 1/(m:ℝ) ≤ G q)
    (k : ℕ) (hk : 17*65536 ≤ k) :
    let m := Nat.nthRoot 65536 (2^k) + 1
    let S := (Ioc 0 (m*m)).filter (fun q => V m q = 0)
    let q := (insert (m*m+1) S).min' (insert_nonempty _ _)
    0 < q ∧ (∀ n : ℕ, k+1 ≤ n*65536 → q ≤ 2^(n+n)) ∧
    (k:ℝ) < -logb 2 (D q) * 65536 ∧
    (1 < q → max (logb 2 q / 2) (-logb 2 (G q)) * 65536 ≤ (k:ℝ)+1) := by
  intro m S q
  have mb := mesh_bounds 65536 k (by decide) hk (by decide)
  have hq := least_hit D V hit bin m mb.1
  have mt := ticks _ _ _ mb.1 mb.2.1 mb.2.2.1
  norm_num only [Nat.cast_ofNat] at mt
  have hm : 0 < (m:ℝ) := by exact_mod_cast mb.1
  refine ⟨hq.1,?_,?_,?_⟩
  · intro n hn
    have hb := mb.2.2.2 n hn
    rw [pow_add]
    exact hq.2.1.trans (Nat.mul_le_mul hb hb)
  · have hd : logb 2 m < -logb 2 (D q) := (log_comparison _ _ hm (pos q hq.1)).mp hq.2.2.1
    exact mt.1.trans (mul_lt_mul_of_pos_right hd (by norm_num))
  · intro h
    exact lower_endpoint hq.1 hq.2.1 mb.1 mt.2 (pair q h _ mb.1 hq.2.2.2)

private lemma collect (n : ℕ) (hn : 60000 ≤ n) (S T : Finset ℕ)
    (E : Finset ℕ) (g : ℝ)
    (hS : S.card ≤ 6*65536 + (E.card * 65536 + T.card))
    (hE : 10000 * E.card ≤ n)
    (hT : (T.card:ℝ) ≤ 65536*g) (hG : 10000*g ≤ 262*(n:ℝ)) :
    10000 * S.card ≤ 264 * 65536 * n := by
  have ht : 10000 * T.card ≤ 262 * 65536 * n := by
    have hr : 10000*(T.card:ℝ) ≤ 262*65536*(n:ℝ) := by linarith only [hT,hG]
    exact_mod_cast hr
  omega
-- Convert the two estimates into a tick count, without a limiting exchange.
private lemma transfer (n : ℕ) (hn : 60000 ≤ n) (Q : ℕ → ℕ) (D G : ℕ → ℝ)
    (V : ℕ → ℕ → ℕ)
    (pos : ∀ q, 0 < q → 0 < D q)
    (bin : ∀ m q : ℕ, 0 < m → 0 < q → (V m q = 0 ↔ (m:ℝ)*D q < 1))
    (arr : ∀ k : ℕ, 17*65536 ≤ k →
      0 < Q k ∧ (∀ r : ℕ, k+1 ≤ r*65536 → Q k ≤ 2^(r+r)) ∧
      (k:ℝ) < -logb 2 (D (Q k)) * 65536 ∧
      (1 < Q k → max (logb 2 (Q k) / 2) (-logb 2 (G (Q k))) * 65536 ≤ (k:ℝ)+1))
    (he : 10000 * ((range n).filter fun i =>
      ∃ q ∈ Ioc 0 (2^(i+i)), V (2^(i+9)) q = 0).card ≤ n)
    (hg : 10000 * (∑ q ∈ Ioc (2^n) (2^(n+n)),
      min (max 0 (-logb 2 (D q) - 152167/65536 -
        max (logb 2 q / 2) (-logb 2 (G q)))) 9) ≤ 262*(n:ℝ)) :
    let W := Ico ((n/2+2)*65536) ((n-1)*65536)
    10000 * (W.filter fun k => Q k = Q (k+152169)).card ≤ 264 * 65536 * n := by
  intro W
  let S := W.filter fun k => Q k = Q (k+152169)
  let E := (range n).filter fun i => ∃ q ∈ Ioc 0 (2^(i+i)), V (2^(i+9)) q = 0
  let A := S.filter fun k => (n/2+8)*65536 ≤ k
  let T := A.filter fun k => k/65536-7 ∉ E
  have first : S.card ≤ 6*65536 + A.card :=
    first_ticks n S (fun k hk => (mem_Ico.mp (mem_filter.mp hk).1).1)
  have paid : A.card ≤ E.card * 65536 + T.card := by
    apply scale_charge A E
    intro k hk
    have h := (mem_filter.mp hk).2
    omega
  refine collect n hn S T E _ (first.trans (Nat.add_le_add_left paid _)) he ?_ hg
  apply sum_spans T Q (fun q => logb 2 q / 2) (fun q => -logb 2 (D q))
    (fun q => -logb 2 (G q)) n
  intro k hk
  obtain ⟨ha,hnE⟩ := mem_filter.mp hk
  obtain ⟨hs,hl⟩ := mem_filter.mp ha
  obtain ⟨hw,heq⟩ := mem_filter.mp hs
  obtain ⟨_,hr⟩ := mem_Ico.mp hw
  let i := k/65536 - 7
  obtain ⟨hi,hin,hlo,hhi⟩ := level_bounds n k hl hr
  have hk0 : 17*65536 ≤ k := by
    have h17 : 17 ≤ n/2+8 := by
      clear * - hn
      omega
    exact (Nat.mul_le_mul_right 65536 h17).trans hl
  obtain ⟨hq,hsize,_,hlow⟩ := arr k hk0
  have high := (arr (k+152169) (hk0.trans (Nat.le_add_right _ _))).2.2.1
  rw [← heq, Nat.cast_add,Nat.cast_ofNat] at high
  have hlarge : 2^(i+i) < Q k := by
    by_contra! hsmall
    apply hnE
    simp only [E,mem_filter,mem_range]
    exact ⟨hi,Q k,mem_Ioc.mpr ⟨hq,hsmall⟩,deep_hit D V pos bin hq hlo high⟩
  have hreg := regular_size hin hhi hlarge
  have hq1 : 1 < Q k := lt_of_le_of_lt (show 1 ≤ 2^n from Nat.succ_le_of_lt (by positivity : (0:ℕ) < 2^n)) hreg.1
  exact ⟨mem_Ioc.mpr ⟨hreg.1,hsize n ((Nat.succ_le_of_lt hr).trans
    (Nat.mul_le_mul_right _ (Nat.sub_le n 1)))⟩,hlow hq1,high,hreg.2⟩

/-- At most one exceptional dyadic level per ten thousand, eventually. -/
def H1 : Prop :=
  let V := fun m q : ℕ =>
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((m*q)^2/d) % m
      min r (m-1-r)
    max (e 2) (e 3)
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    10000 * ((range n).filter fun i =>
      ∃ q ∈ Ioc 0 (2^(i+i)), V (2^(i+9)) q = 0).card ≤ n

/-- A bounded sum depending only on each rounded rational point, its
error, and the shortest centered multiple modulo its denominator. -/
def H2 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let p := fun (s : ℝ) (q : ℕ) => ⌊q*s+1/2⌋
  let e := fun (s : ℝ) (q : ℕ) => q*s - p s q
  let D := fun q => max |e a q| |e b q|
  let v := fun (s : ℝ) (q j : ℕ) =>
    let u := (j:ℝ)/q * p s q
    u - ⌊u+1/2⌋
  let R := fun q j => max |v a q j| |v b q j|
  let J := fun q : ℕ =>
    let I := Ico 1 q
    let S := I.filter (fun j => ∀ i ∈ I, R q j ≤ R q i)
    (insert q S).min' (insert_nonempty _ _)
  let x := fun s q => v s q (J q) + (J q:ℝ)/q * e s q
  let G := fun q => min (max |x a q| |x b q|)
    (max |e a q-x a q| |e b q-x b q|)
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    10000 * (∑ q ∈ Ioc (2^n) (2^(n+n)),
      min (max 0 (-logb 2 (D q) - 152167/65536 -
        max (logb 2 q / 2) (-logb 2 (G q)))) 9) ≤ 262*(n:ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨b₁,h₁⟩ ⟨b₂,h₂⟩
  refine ⟨b₁+b₂+60000,?_⟩
  intro n hn
  have hn₁ : b₁ ≤ n := by omega
  have hn₂ : b₂ ≤ n := by omega
  have hn' : 60000 ≤ n := by omega
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let p := fun (s : ℝ) (q : ℕ) => ⌊q*s+1/2⌋
  let e := fun (s : ℝ) (q : ℕ) => q*s - p s q
  let D := fun q => max |e a q| |e b q|
  let v := fun (s : ℝ) (q j : ℕ) =>
    let u := (j:ℝ)/q * p s q
    u - ⌊u+1/2⌋
  let R := fun q j => max |v a q j| |v b q j|
  let J := fun q : ℕ =>
    let I := Ico 1 q
    let S := I.filter (fun j => ∀ i ∈ I, R q j ≤ R q i)
    (insert q S).min' (insert_nonempty _ _)
  let x := fun s q => v s q (J q) + (J q:ℝ)/q * e s q
  let G := fun q => min (max |x a q| |x b q|)
    (max |e a q-x a q| |e b q-x b q|)
  let V := fun m q : ℕ =>
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((m*q)^2/d) % m
      min r (m-1-r)
    max (e 2) (e 3)
  let Q := fun k : ℕ =>
    let m := Nat.nthRoot 65536 (2^k) + 1
    let S := (Ioc 0 (m*m)).filter (fun q => V m q = 0)
    (insert (m*m+1) S).min' (insert_nonempty _ _)
  exact transfer n hn' Q D G V all_boxes.2.1 box_test
    (arrival_bounds D G V all_boxes.2.1 all_boxes.2.2 box_test projected_test)
    (h₁ n hn₁) (h₂ n hn₂)

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
