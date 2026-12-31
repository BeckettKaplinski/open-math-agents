import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Real Finset Filter
open scoped Classical
open OMA.R_oeis_a346308_R2_H3_R1_H2_R1

/-!
Short records of a fixed pair of real errors

Let D be the largest of the two distances to the nearest integer. Let P
be the previous minimum, initially one, and R = P / D. Select a record if
1 + D ≤ R ≤ 1.249. This selection is independent of the precision n.

H1 asks for bounds on the number of selected records down to error 2^(-n).
H2 asks for bounds on the geometric mean of R over initial segments in
denominator order. Both estimates are open. For instance a limiting count
per n above 0.3984 and a limiting mean log ratio below 0.1039 would suffice.

Dirichlet bounds the denominator of every selected record down to 2^(-n)
by M = 4^n. These records form a prefix even in denominator order. Removing
the prefix at floor(n/2) leaves at least 0.1992 n records. The removed
prefix has at most twice as many records as the remainder, so the mean
log ratio in the remainder is at most 3u - 2l.

On this band M D^2 ≥ 1. The gap P - D ≥ D^2 thus prevents a rounded tie.
The two integer levels approximate M P and M D to within one. A bound
on the error in the integer square root and a rational lower bound for
log give a saving of at least 21099.999 - 94744 log R per selected record.
The resulting rate is at least 2242.21460208.
-/

-- The bin lemmas through stride_bin are from the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/419650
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

-- root_bounds and fixed_stride from the imported reduction
-- reductions/oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.lean
-- Credit: @MonMothma1ABY
private lemma root_bounds {d : ℕ} (hd : 0 < d) (y : ℕ) :
    let z := Nat.sqrt (y^2 / d)
    z^2*d ≤ y^2 ∧ y^2 < (z+1)^2*d ∧ z ≤ y := by
  intro z
  have h : z^2*d ≤ y^2 := (Nat.le_div_iff_mul_le hd).mp (by
    rw [sq]
    exact Nat.sqrt_le _)
  refine ⟨h,(Nat.div_lt_iff_lt_mul hd).mp ?_, ?_⟩
  · rw [sq (z+1)]
    exact Nat.lt_succ_sqrt _
  · by_contra! hl
    have h1 : y^2 < z^2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hl
    exact h1.not_ge (le_trans (Nat.le_mul_of_pos_right _ hd) h)

private lemma fixed_stride (M H q d : ℕ) (hM : 0 < M) (hH : 0 < H)
    (hq : 0 < q) (h : q ≤ H) (hd : 0 < d) (hd' : d ≤ 3) :
    let L := 16*M*H^2
    let A := Nat.sqrt ((M*L)^2/d)
    q*(A+1) / L = Nat.sqrt ((M*q)^2/d) := by
  intro L A
  let B := Nat.sqrt ((M*q)^2/d)
  have hL : 0 < L := by dsimp only [L]; positivity
  have hA : A^2*d ≤ (M*L)^2 ∧ (M*L)^2 < (A+1)^2*d ∧ A ≤ M*L := root_bounds hd _
  have hB : B^2*d ≤ (M*q)^2 ∧ (M*q)^2 < (B+1)^2*d ∧ B ≤ M*q := root_bounds hd _
  have hlow : (B*L)^2*d < (q*(A+1))^2*d := by
    calc
      _ = B^2*d * L^2 := by ring
      _ ≤ (M*q)^2 * L^2 := Nat.mul_le_mul_right _ hB.1
      _ = (M*L)^2 * q^2 := by ring
      _ < (A+1)^2*d * q^2 := Nat.mul_lt_mul_of_pos_right hA.2.1 (by positivity)
      _ = _ := by ring
  have he : (2*A+1)*d*q^2 < L^2 := by
    calc
      _ ≤ (3*(M*L))*3*H^2 := by
        have hsmall : 2*A+1 ≤ 3*(M*L) := by
          have h₁ := hA.2.2
          have h₂ : 0 < M*L := by positivity
          omega
        gcongr
      _ = 9*M*H^2*L := by ring
      _ < 16*M*H^2*L := by gcongr; norm_num
      _ = L^2 := (sq L).symm
  have hhigh : (q*(A+1))^2*d < ((B+1)*L)^2*d := by
    calc
      _ = A^2*d*q^2 + (2*A+1)*d*q^2 := by ring
      _ < (M*L)^2*q^2 + L^2 := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hA.1) he
      _ = ((M*q)^2+1)*L^2 := by ring
      _ ≤ (B+1)^2*d*L^2 := Nat.mul_le_mul_right _ hB.2.1
      _ = _ := by ring
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hL]
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (lt_of_mul_lt_mul_right hhigh (by omega))
  · apply (Nat.le_div_iff_mul_le hL).mpr
    exact ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (lt_of_mul_lt_mul_right hlow (by omega))).le

-- joint_bin from the same reduction, adapted to any positive integral scale.
-- Credit: @MonMothma1ABY
private lemma joint_bin (M q : ℕ) (hm : 0 < M) (hq : 0 < q) :
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((M*q)^2 / d) % M
      min r (M - 1 - r)
    let v := max (e 2) (e 3)
    let u := fun t : ℝ => q*t - ⌊q*t+1/2⌋
    let D := max |u (1/√2)| |u (1/√3)|
    (v:ℝ) < M * D ∧ M * D < v + 1 := by
  intro e v u D
  have ha := residual_bin 2 M q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  have hb := residual_bin 3 M q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  norm_num only [Nat.cast_ofNat] at ha hb
  change ((e 2:ℝ) < M * |u (1/√2)| ∧ M * |u (1/√2)| < e 2 + 1) at ha
  change ((e 3:ℝ) < M * |u (1/√3)| ∧ M * |u (1/√3)| < e 3 + 1) at hb
  dsimp only [v,D]
  rw [Nat.cast_max, mul_max_of_nonneg _ _ (by positivity), ← max_add_add_right]
  exact ⟨max_lt (ha.1.trans_le (le_max_left _ _)) (hb.1.trans_le (le_max_right _ _)),
    max_lt (ha.2.trans_le (le_max_left _ _)) (hb.2.trans_le (le_max_right _ _))⟩

private lemma stride_bin (M : ℕ) (hm : 0 < M) :
    let L := 16*M*M^2
    let A := fun d : ℕ => Nat.sqrt ((M*L)^2/d)+1
    let V := fun q : ℕ =>
      let e := fun d : ℕ =>
        let r := q*A d/L % M
        min r (M-1-r)
      max (e 2) (e 3)
    let u := fun (t : ℝ) (q : ℕ) => q*t - ⌊q*t+1/2⌋
    let D := fun q => max |u (1/√2) q| |u (1/√3) q|
    ∀ q, 0 < q → q ≤ M → (V q:ℝ) < M * D q ∧ M * D q < V q+1 := by
  intro L A V u D q hq h
  have h₂ : q*A 2/L = Nat.sqrt ((M*q)^2/2) :=
    fixed_stride M M q 2 hm hm hq h (by decide) (by decide)
  have h₃ : q*A 3/L = Nat.sqrt ((M*q)^2/3) :=
    fixed_stride M M q 3 hm hm hq h (by decide) (by decide)
  dsimp only [V]
  rw [h₂,h₃]
  exact joint_bin M q hm hq

private lemma root_estimate (u v d x : ℝ) (hv : 10 ≤ v) (hu : v ≤ u)
    (hd : v ≤ d) (hs : d^2 ≤ u*v) (hs' : u*v < (d+1)^2)
    (hx : 1 ≤ x) (hx' : x ≤ 2) (h : u ≤ x^2*v+3) :
    (u-v)*x ≤ (x^2-1)*d + 15 := by
  have h₀ : 0 < u := by linarith
  have h₁ : u-3 ≤ x*(d+1) := by
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (by linarith))
    rw [mul_pow]
    nlinarith only [hu,hv,mul_le_mul_of_nonneg_right h h₀.le,
      mul_le_mul_of_nonneg_left hs'.le (sq_nonneg x)]
  have h₂ : u ≤ x*d + 5 := by linarith
  have h₃ : d ≤ x*v + 5 := by
    apply le_of_mul_le_mul_right _ (show 0 < d by linarith)
    nlinarith only [hs,hd,mul_le_mul_of_nonneg_right h₂ (show 0 ≤ v by linarith)]
  nlinarith only [h₃,hx',mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x by linarith)]

private lemma saving (u v : ℕ) (r : ℝ) (hv : 10000000000 ≤ v) (hu : v ≤ u)
    (hr : 1 ≤ r) (hr' : r ≤ 1249/1000) (hb : (u:ℝ) ≤ r*v + 3) :
    (21099999:ℝ)/1000 - 94549 * ((r-1)/√r) ≤
    ↑(21100 - 94549*(u-v)/Nat.sqrt (u*v) : ℕ) := by
  let d := Nat.sqrt (u*v)
  have hd : v ≤ d := Nat.le_sqrt.mpr (Nat.mul_le_mul_right _ hu)
  have hs : (d:ℝ)^2 ≤ (u:ℝ)*v := by
    exact_mod_cast (show d^2 ≤ u*v by rw [sq]; exact Nat.sqrt_le _)
  have hs' : (u:ℝ)*v < ((d:ℝ)+1)^2 := by
    exact_mod_cast (show u*v < (d+1)^2 by rw [sq]; exact Nat.lt_succ_sqrt _)
  have hvr : (10000000000:ℝ) ≤ v := by exact_mod_cast hv
  have hdr : (v:ℝ) ≤ d := by exact_mod_cast hd
  have hx : 1 ≤ √r := by simpa using Real.sqrt_le_sqrt hr
  have hx' : √r ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hr0 : 0 ≤ r := by linarith
  have h := root_estimate u v d √r (by linarith) (by exact_mod_cast hu) hdr hs hs' hx hx'
    (by rwa [Real.sq_sqrt hr0])
  rw [Real.sq_sqrt hr0] at h
  let k := 94549*(u-v)/d
  have hk : k*d ≤ 94549*(u-v) := Nat.div_mul_le_self _ _
  have hk' : (k:ℝ)*d ≤ 94549*((u:ℝ)-v) := by
    have : (k:ℝ)*d ≤ 94549*↑(u-v : ℕ) := by exact_mod_cast hk
    rwa [Nat.cast_sub hu] at this
  have hu' : (21100:ℝ) ≤ ↑(21100-k : ℕ)+(k:ℝ) := by
    exact_mod_cast (show 21100 ≤ 21100-k+k by omega)
  have hc : (k:ℝ) ≤ 94549*((r-1)/√r) + 1/1000 := by
    rw [← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ (show 0 < √r by linarith)]
    apply le_of_mul_le_mul_right _ (show 0 < (d:ℝ) by linarith)
    have hdx := mul_le_mul_of_nonneg_left hx (show 0 ≤ (d:ℝ) by linarith)
    nlinarith only [h,hdr,hvr,hdx,mul_le_mul_of_nonneg_right hk' (show 0 ≤ √r by linarith)]
  change _ ≤ (↑(21100-k : ℕ) : ℝ)
  linarith only [hu',hc]

-- The derivative of log minus the rational function has numerator (x-1)^4.
private lemma log_lower (x : ℝ) (hx : 1 ≤ x) :
    3*(x^2-1)/(x^2+4*x+1) ≤ log x := by
  let f := fun t : ℝ => log t - 3*(t^2-1)/(t^2+4*t+1)
  let g := fun t : ℝ => (t-1)^4 / (t*(t^2+4*t+1)^2)
  have der (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t) t := by
    have h := hasDerivAt_id' t
    have hp : t^2+4*t+1 ≠ 0 := by positivity
    have h₁ := ((h.pow 2).sub_const 1).const_mul 3
    have h₂ := ((h.pow 2).add (h.const_mul 4)).add_const 1
    have hh := (Real.hasDerivAt_log ht.ne').sub (h₁.div h₂ hp)
    convert hh using 1
    all_goals first | rfl | (norm_num [g]; field_simp; ring)
  have hm : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ici 1)
    · exact fun t ht => (der t (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt
    · exact fun t ht =>
        (der t (lt_of_lt_of_le zero_lt_one (interior_subset ht))).hasDerivWithinAt
    intro t ht
    have ht' : 0 < t := lt_of_lt_of_le zero_lt_one (interior_subset ht)
    dsimp [g]
    positivity
  have hv := hm (Set.self_mem_Ici) hx hx
  simpa [f] using hv

private lemma log_cost (r : ℝ) (hr : 1 ≤ r) (hr' : r ≤ 1249/1000) :
    94549 * ((r-1)/√r) ≤ 94744 * log r := by
  let x := √r
  have h₁ : 1 ≤ x := by simpa [x] using Real.sqrt_le_sqrt hr
  have h₂ : x ≤ 1397/1250 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hx : 0 < x := by linarith
  have hs : x^2 = r := Real.sq_sqrt (by linarith)
  have hl : 3*(r-1)/(x^2+4*x+1) ≤ log r / 2 := by
    have h := log_lower x h₁
    rw [← Real.log_sqrt (by linarith : 0 ≤ r)]
    simpa only [hs] using (show 3*(x^2-1)/(x^2+4*x+1) ≤ log x from h)
  have h₃ : 94549*(x^2+4*x+1) ≤ 94744*6*x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  change 94549 * ((r-1)/x) ≤ _
  calc
    _ ≤ 2*94744*(3*(r-1)/(x^2+4*x+1)) := by
      have he := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ r-1 by linarith)
      field_simp
      linarith
    _ ≤ _ := by linarith only [hl]

private lemma cutdown (D : ℕ → ℝ) (i : ℕ)
    (hv : 0 < D i)
    (hr : (1 + D i) ≤ (insert (1:ℝ) ((Ico 1 i).image D)).min' (insert_nonempty _ _) / D i)
    (j : ℕ) (hj : 0 < j) (h : j < i) :
    (1 + D i) * D i ≤ D j := by
  exact ((le_div_iff₀ hv).mp hr).trans (min'_le _ _ (mem_insert_of_mem
    (mem_image_of_mem _ (mem_Ico.mpr ⟨hj,h⟩))))

private lemma height (D : ℕ → ℝ)
    (hit : ∀ m : ℕ, 0 < m → ∃ j, 0 < j ∧ j ≤ m*m ∧ (m:ℝ)*D j < 1)
    (i n : ℕ) (h : 1 ≤ (2:ℝ)^n * D i)
    (hr : (1 + D i) ≤ (insert (1:ℝ) ((Ico 1 i).image D)).min' (insert_nonempty _ _) / D i) :
    i ≤ 2^(n+n) := by
  obtain ⟨j,hj,hj',hlt⟩ := hit (2^n) (by positivity)
  push_cast at hlt
  rw [pow_add]
  by_contra! ht
  have hv : 0 < D i := pos_of_mul_pos_right (by linarith : 0 < (2:ℝ)^n * D i) (by positivity)
  have hs : D i ≤ D j := by nlinarith [cutdown D i hv hr j hj (hj'.trans_lt ht)]
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ (2:ℝ)^n by positivity)]

-- The two minima need not be attained at the same denominator.
private lemma compare_min (M i : ℕ) (D : ℕ → ℝ) (V : ℕ → ℕ)
    (bin : ∀ j, 0 < j → j < i → (V j:ℝ) < M*D j ∧ (M:ℝ)*D j < V j+1) :
    let p := (insert M ((Ico 1 i).image V)).min' (insert_nonempty _ _)
    let a := (insert (1:ℝ) ((Ico 1 i).image D)).min' (insert_nonempty _ _)
    (p:ℝ) ≤ M*a ∧ (M:ℝ)*a < p+1 := by
  intro p a
  have le (j : ℕ) (hj : j ∈ Ico 1 i) : p ≤ V j :=
    min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ hj))
  have le' (j : ℕ) (hj : j ∈ Ico 1 i) : (M:ℝ)*a ≤ M*D j :=
    mul_le_mul_of_nonneg_left (min'_le _ _ (mem_insert_of_mem
      (mem_image_of_mem _ hj))) (by positivity)
  constructor
  · have ha : a ∈ insert (1:ℝ) ((Ico 1 i).image D) := min'_mem _ _
    rcases mem_insert.mp ha with h|h
    · rw [h,mul_one]
      exact_mod_cast (show p ≤ M from min'_le _ _ (mem_insert_self _ _))
    obtain ⟨j,hj,e⟩ := mem_image.mp h
    rw [← e]
    exact (Nat.cast_le.mpr (le j hj)).trans (bin j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2).1.le
  have hp : p ∈ insert M ((Ico 1 i).image V) := min'_mem _ _
  rcases mem_insert.mp hp with h|h
  · rw [h]
    have : a ≤ 1 := min'_le _ _ (mem_insert_self _ _)
    exact lt_add_of_le_of_pos (mul_le_of_le_one_right (by positivity) this) zero_lt_one
  obtain ⟨j,hj,e⟩ := mem_image.mp h
  rw [← e]
  exact (le' j hj).trans_lt (bin j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2).2

private lemma record_transfer (M t b p v : ℕ) (a x r : ℝ)
    (hM : (M:ℝ) = (t:ℝ)^2) (ht : 10000000000 ≤ t)
    (hb : (b:ℝ)*x < 1) (hx : 1 ≤ (t:ℝ)*x)
    (hp : (p:ℝ) ≤ M*a ∧ (M:ℝ)*a < p+1)
    (hv : (v:ℝ) < M*x ∧ (M:ℝ)*x < v+1)
    (hr : r = a/x) (hl : 1+x ≤ r) (hu : r ≤ 1249/1000) :
    (t ≤ v ∧ b*v < M ∧ v < p) ∧ 4*(p+1) < 5*v ∧
    (21099999:ℝ)/1000 - 94744 * log r ≤
      ↑(21100 - 94549*(p+1-v)/Nat.sqrt ((p+1)*v) : ℕ) := by
  have ht' : (10000000000:ℝ) ≤ t := by exact_mod_cast ht
  have hx' : 0 < x := pos_of_mul_pos_right (by linarith : 0 < (t:ℝ)*x) (by positivity)
  have hm : 0 < (M:ℝ) := by rw [hM]; have h : (0:ℝ) < t := by linarith
                            positivity
  have hr' : 1 ≤ r := by linarith
  have eq : (M:ℝ)*a = r*(M*x) := by rw [hr]; field_simp
  have hlow : (t:ℝ) ≤ M*x := by
    rw [hM]
    nlinarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) t)]
  have htv : t ≤ v := by
    by_contra! hf
    have : (v:ℝ)+1 ≤ t := by exact_mod_cast (show v+1 ≤ t by omega)
    linarith [hv.2]
  have htv' : (t:ℝ) ≤ v := by exact_mod_cast htv
  have hband : (b:ℝ)*v < M := by
    have hg := mul_le_mul_of_nonneg_left hv.1.le (Nat.cast_nonneg (α:=ℝ) b)
    nlinarith only [hg,mul_lt_mul_of_pos_left hb hm]
  have hx2 : 1 ≤ x*(M*x) := by
    rw [hM]
    nlinarith [show 1 ≤ ((t:ℝ)*x)^2 by nlinarith]
  have hprev : (v:ℝ) < p := by
    have hh := mul_le_mul_of_nonneg_right hl (mul_pos hm hx').le
    linarith only [hh,eq,hv.1,hp.2,hx2]
  have hb' : ((p+1:ℕ):ℝ) ≤ r*v + 3 := by
    push_cast
    have hh := mul_le_mul_of_nonneg_left hv.2.le (show 0 ≤ r by linarith)
    linarith only [hh,hp.1,eq,hu]
  have hclose : (4:ℝ)*((p+1:ℕ):ℝ) < 5*v := by
    linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) v)]
  have hlt : v < p := by exact_mod_cast hprev
  refine ⟨⟨htv,by exact_mod_cast hband,hlt⟩,by exact_mod_cast hclose,?_⟩
  exact le_trans (sub_le_sub_left (log_cost r hr' hu) _)
    (saving (p+1) v r (ht.trans htv) (by omega) hr' hu hb')

-- Use the last selected denominator as cutoff, or zero for an empty prefix.
private lemma make_prefix (D : ℕ → ℝ)
    (hit : ∀ m : ℕ, 0 < m → ∃ j, 0 < j ∧ j ≤ m*m ∧ (m:ℝ)*D j < 1) :
    let P := fun i => (insert (1:ℝ) ((Ico 1 i).image D)).min' (insert_nonempty _ _)
    let R := fun i => P i / D i
    let pick := fun i => 1 + D i ≤ R i ∧ R i ≤ 1249/1000
    let F := fun n : ℕ => (Ioc 0 (2^(n+n))).filter fun i => pick i ∧ 1 ≤ (2:ℝ)^n*D i
    let T := fun Q => (Ioc 0 Q).filter pick
    (∀ n i, i ∈ F n ↔ 0 < i ∧ pick i ∧ 1 ≤ (2:ℝ)^n*D i) ∧
    (∀ n, ∃ Q, F n = T Q) := by
  intro P R pick F T
  have spec (n i : ℕ) : i ∈ F n ↔ 0 < i ∧ pick i ∧ 1 ≤ (2:ℝ)^n*D i := by
    dsimp only [F]
    rw [mem_filter,mem_Ioc]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,
      fun h => ⟨⟨h.1,height D hit i n h.2.2 h.2.1.1⟩,h.2⟩⟩
  refine ⟨spec,fun n => ?_⟩
  by_cases hn : (F n).Nonempty
  · let Q := (F n).max' hn
    have hQ : Q ∈ F n := max'_mem _ _
    obtain ⟨_,hQp,hQx⟩ := (spec n Q).mp hQ
    have hpos : 0 < D Q :=
      pos_of_mul_pos_right (by linarith : 0 < (2:ℝ)^n * D Q) (by positivity)
    refine ⟨Q,?_⟩
    ext i
    constructor
    · intro hi
      obtain ⟨hi₀,hp,_⟩ := (spec n i).mp hi
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hi₀,le_max' _ i hi⟩,hp⟩
    intro hi
    obtain ⟨hm,hp⟩ := mem_filter.mp hi
    obtain ⟨hi₀,hiQ⟩ := mem_Ioc.mp hm
    rcases hiQ.eq_or_lt with e|l
    · rw [e]; exact hQ
    have hD : D Q ≤ D i := by nlinarith [cutdown D Q hpos hQp.1 i hi₀ l]
    exact (spec n i).mpr ⟨hi₀,hp,hQx.trans (mul_le_mul_of_nonneg_left hD (by positivity))⟩
  exact ⟨0,by simp [T,not_nonempty_iff_eq_empty.mp hn]⟩

private lemma grow (D : ℕ → ℝ) (pick : ℕ → Prop) (F : ℕ → Finset ℕ)
    (spec : ∀ n i, i ∈ F n ↔ 0 < i ∧ pick i ∧ 1 ≤ (2:ℝ)^n*D i)
    (n : ℕ) : F (n/2) ⊆ F n := by
  intro i hi
  obtain ⟨hp,hq,hx⟩ := (spec _ _).mp hi
  have hpos : 0 < D i :=
    pos_of_mul_pos_right (by linarith : 0 < (2:ℝ)^(n/2) * D i) (by positivity)
  exact (spec n i).mpr ⟨hp,hq,hx.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega)) hpos.le)⟩

private lemma band_arith (x y L K a b l u n m : ℝ)
    (hx : a*n ≤ x) (hy : y ≤ b*m) (hab : 3984/10000 ≤ 2*a-b) (hba : 3*b ≤ 4*a)
    (hb : 0 ≤ b) (hm : 2*m ≤ n) (hn : 0 ≤ n)
    (hl : l*y ≤ K) (hu : L ≤ u*x) (hlu : l ≤ u) (havg : 3*u-2*l ≤ 1039/10000) :
    2242*n ≤ (x-y)*(21099999/1000) - 94744*(L-K) := by
  have h₁ : y*2 ≤ b*n := by linarith [mul_le_mul_of_nonneg_left hm hb]
  have h₂ : 1992/10000*n ≤ x-y := by linarith [mul_le_mul_of_nonneg_right hab hn]
  have h₃ : 3*y ≤ 2*x := by linarith [mul_le_mul_of_nonneg_right hba hn]
  have h₄ : L-K ≤ (1039/10000)*(x-y) := by
    have hd : 0 ≤ x-y := by linarith
    have h₅ := mul_le_mul_of_nonneg_right havg hd
    have h₆ := mul_nonneg (sub_nonneg.mpr hlu) (sub_nonneg.mpr h₃)
    linarith only [hl,hu,h₅,h₆]
  linarith only [h₂,h₄,hn]

private lemma budget (R : ℕ → ℝ) (F T : ℕ → Finset ℕ)
    (init : ∀ n, ∃ Q, F n = T Q)
    (size : ∀ Q, (T Q).card ≤ Q)
    (pos : ∀ n, ∀ i ∈ F n, 0 < R i)
    (inc : ∀ n, F (n/2) ⊆ F n)
    (counts : ∃ a b : ℝ, 0 ≤ b ∧ 3984/10000 ≤ 2*a-b ∧ 3*b ≤ 4*a ∧
      ∀ᶠ n : ℕ in atTop, a*n ≤ ((F n).card:ℝ) ∧ ((F n).card:ℝ) ≤ b*n)
    (ratios : ∃ l u : ℝ, l ≤ u ∧ 3*u-2*l ≤ 1039/10000 ∧
      ∀ᶠ Q : ℕ in atTop, l*(T Q).card ≤ log (∏ i ∈ T Q, R i) ∧
        log (∏ i ∈ T Q, R i) ≤ u*(T Q).card) :
    ∀ᶠ n : ℕ in atTop, 2242*(n:ℝ) ≤
      ∑ i ∈ F n \ F (n/2), (21099999/1000 - 94744*log (R i)) := by
  obtain ⟨a,b,hb,hab,hba,h₁⟩ := counts
  obtain ⟨l,u,hlu,havg,h₂⟩ := ratios
  obtain ⟨K,hK⟩ := eventually_atTop.mp h₂
  have ha : (1:ℝ) ≤ 10*a := by linarith
  have hp : ∀ᶠ n : ℕ in atTop,
      (a*n ≤ ((F n).card:ℝ) ∧ ((F n).card:ℝ) ≤ b*n) ∧
      l*(F n).card ≤ (∑ i ∈ F n, log (R i)) ∧ (∑ i ∈ F n, log (R i)) ≤ u*(F n).card := by
    filter_upwards [h₁,eventually_ge_atTop (10*K)] with n h hn
    obtain ⟨Q,hQ⟩ := init n
    have hcard : K ≤ (F n).card := by
      have ht : (10:ℝ)*K ≤ n := by exact_mod_cast hn
      have : (K:ℝ) ≤ (F n).card := by
        linarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) n),h.1]
      exact_mod_cast this
    have hq : K ≤ Q := hcard.trans (hQ.symm ▸ size Q)
    have hr := hK Q hq
    rw [← hQ, Real.log_prod (fun i hi => (pos n i hi).ne')] at hr
    exact ⟨h,hr⟩
  filter_upwards [hp,(Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0)).eventually hp]
    with n h hn
  have ht := band_arith _ _ _ _ _ _ _ _ _ _ h.1.1 hn.1.2 hab hba hb
    (by exact_mod_cast (show 2*(n/2) ≤ n by omega)) (by positivity)
    hn.2.1 h.2.2 hlu havg
  have hcard : ((F n \ F (n/2)).card:ℝ) + (F (n/2)).card = (F n).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (inc n)
  have hsum := sum_sdiff (f:=fun i => log (R i)) (inc n)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  linarith only [ht, hcard, hsum]

private lemma collect (n : ℕ) (hn : 34 ≤ n) (D : ℕ → ℝ)
    (hit : ∀ m : ℕ, 0 < m → ∃ j, 0 < j ∧ j ≤ m*m ∧ (m:ℝ)*D j < 1)
    (V : ℕ → ℕ)
    (bin : ∀ j, 0 < j → j ≤ 2^(n+n) →
      (V j:ℝ) < ↑(2^(n+n):ℕ)*D j ∧ (↑(2^(n+n):ℕ):ℝ)*D j < V j+1) :
    let P := fun i => (insert (1:ℝ) ((Ico 1 i).image D)).min' (insert_nonempty _ _)
    let R := fun i => P i / D i
    let pick := fun i => 1 + D i ≤ R i ∧ R i ≤ 1249/1000
    let F := fun k : ℕ => (Ioc 0 (2^(k+k))).filter fun i => pick i ∧ 1 ≤ (2:ℝ)^k*D i
    let M := 2^(n+n)
    let p := fun i => (insert M ((Ico 1 i).image V)).min' (insert_nonempty _ _)
    let S := (Ioc 0 M).filter fun i => 2^n ≤ V i ∧ 2^(n/2)*V i < M ∧ V i < p i
    2242*(n:ℝ) ≤ ∑ i ∈ F n \ F (n/2), (21099999/1000 - 94744*log (R i)) →
    2242*n ≤ ∑ i ∈ S.filter (fun i => 4*(p i+1) < 5*V i),
      (21100 - 94549*(p i+1-V i)/Nat.sqrt ((p i+1)*V i)) := by
  intro P R pick F M p S h
  let G := S.filter fun i => 4*(p i+1) < 5*V i
  let W := fun i => 21100 - 94549*(p i+1-V i)/Nat.sqrt ((p i+1)*V i)
  have ht : 10000000000 ≤ (2:ℕ)^n :=
    (by decide : 10000000000 ≤ (2:ℕ)^34).trans (Nat.pow_le_pow_right (by decide) hn)
  have hm : (M:ℝ) = (↑(2^n:ℕ):ℝ)^2 := by unfold M; rw [pow_add, sq, Nat.cast_mul]
  have point (i) (hi : i ∈ F n \ F (n/2)) :
      i ∈ G ∧ 21099999/1000 - 94744*log (R i) ≤ (W i:ℝ) := by
    obtain ⟨hi₁,hi₂⟩ := mem_sdiff.mp hi
    obtain ⟨hi₀,hpick,hl⟩ := mem_filter.mp hi₁
    obtain ⟨hpos,hmax⟩ := mem_Ioc.mp hi₀
    have hb : (↑(2^(n/2):ℕ):ℝ)*D i < 1 := by
      push_cast
      exact lt_of_not_ge fun hu => hi₂ ((make_prefix D hit).1 (n/2) i |>.mpr ⟨hpos,hpick,hu⟩)
    have hp := compare_min M i D V (fun j hj he => bin j hj (he.le.trans hmax))
    have hx : 1 ≤ (↑(2^n:ℕ):ℝ)*D i := by push_cast; exact hl
    obtain ⟨hv,hshort,hgain⟩ := record_transfer M (2^n) (2^(n/2)) (p i) (V i)
      (P i) (D i) (R i) hm ht hb hx hp (bin i hpos hmax) rfl hpick.1 hpick.2
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hi₀,hv⟩,hshort⟩,hgain⟩
  have hsub : F n \ F (n/2) ⊆ G := fun i hi => (point i hi).1
  have hh : 2242*(n:ℝ) ≤ ∑ i ∈ G, (W i:ℝ) := by
    refine h.trans ((sum_le_sum (fun i hi => (point i hi).2)).trans ?_)
    exact sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => Nat.cast_nonneg _
  exact_mod_cast (show 2242*(n:ℝ) ≤ (↑(∑ i ∈ G, W i):ℝ) by rw [Nat.cast_sum]; exact hh)

/-- Frequency of separated short records above a single error threshold. -/
def H1 : Prop :=
  let e := fun (t : ℝ) (q : ℕ) => |q*t - ⌊q*t+1/2⌋|
  let D := fun q => max (e (1/√2) q) (e (1/√3) q)
  let P := fun i => (insert (1:ℝ) ((Ico 1 i).image D)).min' (insert_nonempty _ _)
  let R := fun i => P i / D i
  let pick := fun i => 1 + D i ≤ R i ∧ R i ≤ 1249/1000
  let E := fun n : ℕ => {i : ℕ | 0 < i ∧ pick i ∧ 1 ≤ (2:ℝ)^n*D i}
  ∃ a b : ℝ, 0 ≤ b ∧ 3984/10000 ≤ 2*a-b ∧ 3*b ≤ 4*a ∧
    ∀ᶠ n : ℕ in atTop, a*n ≤ ((E n).ncard:ℝ) ∧ ((E n).ncard:ℝ) ≤ b*n

/-- Geometric growth of the product of ratios in ordinary denominator order. -/
def H2 : Prop :=
  let e := fun (t : ℝ) (q : ℕ) => |q*t - ⌊q*t+1/2⌋|
  let D := fun q => max (e (1/√2) q) (e (1/√3) q)
  let P := fun i => (insert (1:ℝ) ((Ico 1 i).image D)).min' (insert_nonempty _ _)
  let R := fun i => P i / D i
  let pick := fun i => 1 + D i ≤ R i ∧ R i ≤ 1249/1000
  let T := fun Q => (Ioc 0 Q).filter pick
  ∃ l u : ℝ, l ≤ u ∧ 3*u-2*l ≤ 1039/10000 ∧
    ∀ᶠ Q : ℕ in atTop, l*(T Q).card ≤ log (∏ i ∈ T Q, R i) ∧
      log (∏ i ∈ T Q, R i) ≤ u*(T Q).card

theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h₁ h₂
  let e := fun (t : ℝ) (q : ℕ) => |q*t - ⌊q*t+1/2⌋|
  let D := fun q => max (e (1/√2) q) (e (1/√3) q)
  let P := fun i => (insert (1:ℝ) ((Ico 1 i).image D)).min' (insert_nonempty _ _)
  let R := fun i => P i / D i
  let pick := fun i => 1 + D i ≤ R i ∧ R i ≤ 1249/1000
  let E := fun n : ℕ => {i : ℕ | 0 < i ∧ pick i ∧ 1 ≤ (2:ℝ)^n*D i}
  let F := fun n : ℕ => (Ioc 0 (2^(n+n))).filter fun i => pick i ∧ 1 ≤ (2:ℝ)^n*D i
  let T := fun Q => (Ioc 0 Q).filter pick
  have hit (m : ℕ) (hm : 0 < m) : ∃ j : ℕ, 0 < j ∧ j ≤ m*m ∧ (m:ℝ)*D j < 1 := by
    obtain ⟨q,hq,hb,⟨z,hz⟩,⟨v,hv⟩⟩ := OMA.R_oeis_a346308_R2_H3_R1.joint (1/√2) (1/√3) m hm
    refine ⟨q,hq,hb,(lt_div_iff₀' (by positivity : 0 < (m:ℝ))).mp ?_⟩
    exact max_lt ((round_nearest (q*(1/√2)) z).trans_lt hz)
      ((round_nearest (q*(1/√3)) v).trans_lt hv)
  obtain ⟨spec,init⟩ := make_prefix D hit
  have eq (n : ℕ) : (E n).ncard = (F n).card := by
    have he : E n = (↑(F n) : Set ℕ) := Set.ext fun i => (spec n i).symm
    rw [he,Set.ncard_coe_finset]
  have size (Q : ℕ) : (T Q).card ≤ Q := by
    simpa using (card_filter_le (Ioc 0 Q) pick)
  have pos (n : ℕ) (i : ℕ) (hi : i ∈ F n) : 0 < R i := by
    have hp : 1+D i ≤ R i := ((spec n i).mp hi).2.1.1
    have : 0 ≤ D i := (abs_nonneg _).trans (le_max_left _ _)
    linarith
  obtain ⟨a,b,hb,hc,hd,hfreq⟩ := h₁
  have freq : ∀ᶠ n : ℕ in atTop, a*n ≤ ((F n).card:ℝ) ∧ ((F n).card:ℝ) ≤ b*n := by
    filter_upwards [hfreq] with n h
    rwa [← eq]
  have bound := budget R F T init size pos (grow D pick F spec) ⟨a,b,hb,hc,hd,freq⟩ h₂
  apply eventually_atTop.mp
  filter_upwards [bound,eventually_ge_atTop 34] with n hn hlarge
  let M := 2^(n+n)
  let L := 16*M*M^2
  let A := fun d : ℕ => Nat.sqrt ((M*L)^2/d)+1
  let V := fun q : ℕ =>
    let e := fun d : ℕ =>
      let r := q*A d/L % M
      min r (M-1-r)
    max (e 2) (e 3)
  exact collect n hlarge D hit V (stride_bin M (by unfold M; positivity)) hn

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
