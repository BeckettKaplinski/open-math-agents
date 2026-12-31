import OMAStatements.S_oeis_a060782_c2

open OMA.S_oeis_a060782_c2
open Filter Topology
noncomputable section

namespace A060782

/- 实投影与原距离分支。 -/
lemma length_sq (P A : Point) : length P A ^ 2 = sqDist P A :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma signs (f : Bool → Prop) : (∃ i, f i) ↔ f true ∨ f false := by
  constructor
  · rintro ⟨i, hi⟩
    cases i
    · exact Or.inr hi
    · exact Or.inl hi
  · rintro (h | h)
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩

lemma square_choices (P A : Point) (f : ℝ → Prop) :
    (∃ x, x^2 = sqDist P A ∧ f x) ↔ ∃ i, f (signed i (length P A)) := by
  rw [← length_sq, signs]
  simp only [sq_eq_sq_iff_eq_or_eq_neg, or_and_right, exists_or, exists_eq_left,
    signed, Bool.false_eq_true, ↓reduceIte]

lemma conjugates_zero (f : Bool → Bool → Bool → ℝ) :
    conjugates f = 0 ↔ ∃ i j k, f i j k = 0 := by
  simp only [conjugates, mul_eq_zero, signs]

lemma projection (n : ℕ) (A B C P : Point) :
    equation n A B C P = 0 ↔ projected n A B C P := by
  unfold projected
  simp_rw [square_choices]
  by_cases he : Even n
  · have es (i : Bool) (v : ℝ) : signed i v ^ n = v ^ n := by
      cases i <;> simp [signed, he.neg_pow]
    simp [equation, he, incidence, es]
  · have ho := Nat.not_even_iff_odd.mp he
    have os (i : Bool) (v : ℝ) : signed i v ^ n = signed i (v^n) := by
      cases i <;> simp [signed, ho.neg_pow]
    simp only [equation, he, if_false, conjugates_zero, incidence, os]

lemma includes_curve (n : ℕ) (A B C P : Point) (h : onCurve n A B C P) :
    projected n A B C P :=
  ⟨length P A, length_sq P A, length P B, length_sq P B, length P C, length_sq P C, h⟩

/- 每次添入一个平方已知的根，用二元函数同时记录它的两个符号。 -/
section Quadratic
variable {R : Type} [CommRing R] (S : Subring R) (x : R) (hx : x ^ 2 ∈ S)

def quad (hx : x ^ 2 ∈ S) : Subring (Bool → R) where
  carrier := {f | ∃ a ∈ S, ∃ b ∈ S, f true = a + b*x ∧ f false = a - b*x}
  one_mem' := ⟨1, S.one_mem, 0, S.zero_mem, by simp, by simp⟩
  zero_mem' := ⟨0, S.zero_mem, 0, S.zero_mem, by simp, by simp⟩
  neg_mem' := by
    rintro f ⟨a, ha, b, hb, hp, hm⟩
    refine ⟨-a, S.neg_mem ha, -b, S.neg_mem hb, ?_, ?_⟩ <;>
      simp only [Pi.neg_apply, hp, hm] <;> ring
  add_mem' := by
    rintro f g ⟨a, ha, b, hb, hp, hm⟩ ⟨c, hc, d, hd, gp, gm⟩
    refine ⟨a+c, S.add_mem ha hc, b+d, S.add_mem hb hd, ?_, ?_⟩ <;>
      simp only [Pi.add_apply, hp, hm, gp, gm] <;> ring
  mul_mem' := by
    rintro f g ⟨a, ha, b, hb, hp, hm⟩ ⟨c, hc, d, hd, gp, gm⟩
    refine ⟨a*c + b*d*x^2, S.add_mem (S.mul_mem ha hc) (S.mul_mem (S.mul_mem hb hd) hx),
      a*d + b*c, S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc), ?_, ?_⟩ <;>
      simp only [Pi.mul_apply, hp, hm, gp, gm] <;> ring

variable {S x}
lemma lift_mem (hx : x ^ 2 ∈ S) {a : R} (ha : a ∈ S) :
    (fun _ : Bool => a) ∈ quad S x hx :=
  ⟨a, ha, 0, S.zero_mem, by simp, by simp⟩

lemma root_mem (hx : x ^ 2 ∈ S) :
    (fun i : Bool => if i then x else -x) ∈ quad S x hx :=
  ⟨0, S.zero_mem, 1, S.one_mem, by simp, by simp⟩

lemma norm_mem (hx : x ^ 2 ∈ S) {f : Bool → R} (hf : f ∈ quad S x hx) :
    f true * f false ∈ S := by
  obtain ⟨a, ha, b, hb, hp, hm⟩ := hf
  rw [hp, hm, show (a+b*x)*(a-b*x) = a^2 - b^2*x^2 by ring]
  exact S.sub_mem (S.pow_mem ha 2) (S.mul_mem (S.pow_mem hb 2) hx)

lemma trip_mem {a b c u v w : R} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) : tripolar a b c u v w ∈ S :=
  S.sub_mem (S.mul_mem (S.mul_mem (S.sub_mem hu hb) (S.sub_mem hv hc)) (S.sub_mem hw ha))
    (S.mul_mem (S.mul_mem (S.sub_mem hu hc) (S.sub_mem hv ha)) (S.sub_mem hw hb))
end Quadratic

def polys : Subring (Point → ℝ) :=
  (RingHom.pi (fun P : Point => MvPolynomial.eval P)).range

lemma const_mem (a : ℝ) : (fun _ : Point => a) ∈ polys :=
  ⟨MvPolynomial.C a, funext fun _ => MvPolynomial.eval_C a⟩

lemma square_mem (A : Point) : (fun P => length P A) ^ 2 ∈ polys := by
  open MvPolynomial in
    refine ⟨(X false - C (A false))^2 + (X true - C (A true))^2, ?_⟩
  funext P
  change MvPolynomial.eval P _ = length P A ^ 2
  simp [length_sq, sqDist]

lemma power_square_mem (A : Point) (n : ℕ) :
    (fun P => length P A ^ n) ^ 2 ∈ polys := by
  change ((fun P => length P A) ^ n) ^ 2 ∈ polys
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact polys.pow_mem (square_mem A) n

lemma even_mem (A : Point) {n : ℕ} (hn : Even n) :
    (fun P => length P A ^ n) ∈ polys := by
  obtain ⟨k, hk⟩ := hn
  rw [hk, ← two_mul]
  change (fun P => length P A) ^ (2*k) ∈ polys
  rw [pow_mul]
  exact polys.pow_mem (square_mem A) k

lemma polynomial_eqn (A B C : Point) (n : ℕ) : equation n A B C ∈ polys := by
  by_cases he : Even n
  · have h := trip_mem (const_mem (length B C ^ n)) (const_mem (length C A ^ n))
      (const_mem (length A B ^ n)) (even_mem A he) (even_mem B he) (even_mem C he)
    convert h using 1
    funext P
    simp only [equation, he, if_true]
    rfl
  · have hx := power_square_mem A n
    have hy : (fun _ : Bool => fun P => length P B ^ n) ^ 2 ∈ quad _ _ hx :=
      lift_mem hx (power_square_mem B n)
    have hz : (fun _ _ : Bool => fun P => length P C ^ n) ^ 2 ∈ quad _ _ hy :=
      lift_mem hy (lift_mem hx (power_square_mem C n))
    have mem := trip_mem
      (lift_mem hz (lift_mem hy (lift_mem hx (const_mem (length B C ^ n)))))
      (lift_mem hz (lift_mem hy (lift_mem hx (const_mem (length C A ^ n)))))
      (lift_mem hz (lift_mem hy (lift_mem hx (const_mem (length A B ^ n)))))
      (lift_mem hz (lift_mem hy (root_mem hx))) (lift_mem hz (root_mem hy)) (root_mem hz)
    have h := norm_mem hx (norm_mem hy (norm_mem hz mem))
    convert h using 1
    funext P
    simp only [equation, he, if_false]
    rfl

/- 沿半径趋于无穷，用 t 表示半径的倒数。 -/
def unitDir (D : Point) : Prop := D false ^ 2 + D true ^ 2 = 1

def radial (f : Point → ℝ) (D : Point) (m : ℕ) (t : ℝ) : ℝ :=
  t ^ m * f (t⁻¹ • D)

def LimitAt (f : Point → ℝ) (D : Point) (m : ℕ) (l : ℝ) : Prop :=
  Tendsto (radial f D m) (𝓝[>] (0 : ℝ)) (𝓝 l)

lemma LimitAt.congr {f g : Point → ℝ} {D : Point} {m : ℕ} {l : ℝ}
    (hf : LimitAt f D m l) (h : ∀ P, f P = g P) : LimitAt g D m l :=
  (funext h : f = g) ▸ hf

lemma LimitAt.mul {f g : Point → ℝ} {D : Point} {m n : ℕ} {l r : ℝ}
    (hf : LimitAt f D m l) (hg : LimitAt g D n r) :
    LimitAt (fun P => f P * g P) D (m+n) (l*r) := by
  unfold LimitAt at *
  refine (hf.mul hg).congr' (Eventually.of_forall fun t => ?_)
  simp only [radial, pow_add]
  ring

lemma LimitAt.higher {f : Point → ℝ} {D : Point} {m n : ℕ} {l : ℝ}
    (hf : LimitAt f D m l) (hmn : m < n) : LimitAt f D n 0 := by
  have h : Tendsto (fun t : ℝ => t ^ (n-m)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (show n-m ≠ 0 by omega)] using
      (tendsto_nhdsWithin_of_tendsto_nhds
        (continuousAt_id.tendsto.pow (n-m)) :
        Tendsto (fun t : ℝ => t ^ (n-m)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (n-m))))
  unfold LimitAt at *
  have hh := h.mul hf
  rw [zero_mul] at hh
  refine hh.congr' (Eventually.of_forall fun t => ?_)
  simp only [radial, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hmn.le]

open MvPolynomial in
lemma homogeneous_scale (p : MvPolynomial Bool ℝ) (m : ℕ) (D : Point) (s : ℝ) :
    eval (s • D) (homogeneousComponent m p) =
      s ^ m * eval D (homogeneousComponent m p) := by
  rw [homogeneousComponent_apply, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have h := (Finset.mem_filter.mp he).2
  rw [eval_monomial, eval_monomial, ← h, Finsupp.degree_apply]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

open MvPolynomial in
lemma top_limit (p : MvPolynomial Bool ℝ) (D : Point) :
    LimitAt (fun P => eval P p) D p.totalDegree
      (eval D (homogeneousComponent p.totalDegree p)) := by
  let d := p.totalDegree
  let g (i : ℕ) (t : ℝ) := t ^ (d-i) * eval D (homogeneousComponent i p)
  have cont : Continuous (fun t => ∑ i ∈ Finset.range (d+1), g i t) := by
    unfold g
    fun_prop
  have h := cont.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)
  have hv : (∑ i ∈ Finset.range (d+1), g i 0) = eval D (homogeneousComponent d p) := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp [g]
    · intro i hi
      simp [g, zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi))]
  unfold ContinuousWithinAt at h
  simp only [hv] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ne_of_gt (show 0 < t from ht)
  change (∑ i ∈ Finset.range (d+1), g i t) = t^d * eval (t⁻¹ • D) p
  conv_rhs => arg 2; rw [← sum_homogeneousComponent p, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [homogeneous_scale, ← mul_assoc, inv_pow, ← pow_sub₀ _ ht' hi']

open MvPolynomial in
lemma exists_unit_top (p : MvPolynomial Bool ℝ) (hp : 0 < p.totalDegree) :
    ∃ D : Point, unitDir D ∧ eval D (homogeneousComponent p.totalDegree p) ≠ 0 := by
  let d := p.totalDegree
  have hne : homogeneousComponent d p ≠ 0 := by
    have h : p.support.Nonempty := by
      by_contra! he
      simp [totalDegree, he] at hp
    obtain ⟨e, he, hdeg⟩ := Finset.exists_mem_eq_sup p.support h (fun e => e.degree)
    have hd : e.degree = d := hdeg.symm
    intro h0
    have hh := coeff_homogeneousComponent d p e
    rw [h0, coeff_zero, if_pos hd] at hh
    exact (mem_support_iff.mp he) hh.symm
  obtain ⟨v, hv⟩ : ∃ v : Point, eval v (homogeneousComponent d p) ≠ 0 := by
    by_contra! h
    exact hne ((homogeneousComponent_isHomogeneous d p).eq_zero_of_forall_eval_eq_zero h)
  let r := Real.sqrt (v false ^ 2 + v true ^ 2)
  have r2 : r ^ 2 = v false ^ 2 + v true ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hr : r ≠ 0 := by
    intro h
    have hv0 : v = 0 := by
      funext i
      rw [h] at r2
      cases i <;> simp only [Pi.zero_apply] <;> nlinarith [sq_nonneg (v true), sq_nonneg (v false)]
    apply hv
    rw [show v = (0 : ℝ) • v by rw [zero_smul, hv0], homogeneous_scale, zero_pow hp.ne', zero_mul]
  refine ⟨r⁻¹ • v, ?_, ?_⟩
  · simp only [unitDir, Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [← mul_add, ← r2, ← mul_pow, inv_mul_cancel₀ hr, one_pow]
  · rw [homogeneous_scale]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hr)) hv

open MvPolynomial in
lemma degree_by_limits (f : Point → ℝ) (p : MvPolynomial Bool ℝ)
    (hp : ∀ P, eval P p = f P) (m : ℕ)
    (upper : ∀ D, unitDir D → ∃ l, LimitAt f D m l)
    (lower : ∃ D l, l ≠ 0 ∧ LimitAt f D m l) :
    p.totalDegree = m := by
  have top (D : Point) :
      LimitAt f D p.totalDegree (eval D (homogeneousComponent p.totalDegree p)) := by
    simpa only [hp] using top_limit p D
  apply le_antisymm
  · by_contra! h
    obtain ⟨D, hD, hn⟩ := exists_unit_top p (by omega)
    obtain ⟨l, hl⟩ := upper D hD
    exact hn (tendsto_nhds_unique (top D) (hl.higher h))
  · by_contra! h
    obtain ⟨D, l, hn, hl⟩ := lower
    exact hn (tendsto_nhds_unique hl ((top D).higher h))

/- 每个符号分支的无穷远展开。 -/
def dotP (D A : Point) : ℝ := D false * A false + D true * A true

def scaledDist (n : ℕ) (D A : Point) (t : ℝ) : ℝ := length D (t • A) ^ n

lemma scaledDist_zero (n : ℕ) {D : Point} (hd : unitDir D) (A : Point) :
    scaledDist n D A 0 = 1 := by
  unfold unitDir at hd
  simp [scaledDist, length, sqDist, hd]

lemma scaledDist_deriv (n : ℕ) {D : Point} (hd : unitDir D) (A : Point) :
    HasDerivAt (scaledDist n D A) (-(n : ℝ) * dotP D A) 0 := by
  unfold unitDir at hd
  have h (i : Bool) := (((hasDerivAt_id' (0 : ℝ)).mul_const (A i)).const_sub (D i)).fun_pow 2
  have h' := ((h false).add (h true)).sqrt (by simp [hd])
  have g := h'.fun_pow n
  change HasDerivAt (fun t : ℝ =>
    Real.sqrt ((D false - t * A false)^2 + (D true - t * A true)^2) ^ n) _ _
  convert! g using 1
  all_goals first | rfl | (simp [dotP, hd]; ring)

lemma scaledDist_pos (n : ℕ) (D A : Point) {t : ℝ} (ht : 0 < t) :
    scaledDist n D A t = t ^ n * length (t⁻¹ • D) A ^ n := by
  have h (i : Bool) : D i - t * A i = t * (t⁻¹ * D i - A i) := by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  unfold scaledDist length sqDist
  rw [← mul_pow]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h false, h true, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg t),
    Real.sqrt_sq ht.le]

def form (a b c w x y z : ℝ) : ℝ :=
  (b-a)*x*y + (c-b)*y*z + (a-c)*z*x +
    w * (a*(c-b)*x + b*(a-c)*y + c*(b-a)*z)

lemma rescale (a b c w x y z : ℝ) :
    w^2 * tripolar a b c x y z = form a b c w (w*x) (w*y) (w*z) := by
  unfold tripolar form
  ring

def branch (n : ℕ) (A B C : Point) (a b c i j k : ℝ) (P : Point) : ℝ :=
  tripolar a b c (i * length P A ^ n) (j * length P B ^ n) (k * length P C ^ n)

def rescaled (n : ℕ) (A B C D : Point) (a b c i j k t : ℝ) : ℝ :=
  form a b c (t^n) (i * scaledDist n D A t) (j * scaledDist n D B t)
    (k * scaledDist n D C t)

lemma radial_branch (n : ℕ) (A B C D : Point) (a b c i j k : ℝ) {t : ℝ} (ht : 0 < t) :
    radial (branch n A B C a b c i j k) D (2*n) t = rescaled n A B C D a b c i j k t := by
  unfold radial branch rescaled
  rw [Nat.mul_comm, pow_mul, rescale, scaledDist_pos n D A ht, scaledDist_pos n D B ht,
    scaledDist_pos n D C ht, mul_left_comm (t^n) i, mul_left_comm (t^n) j, mul_left_comm (t^n) k]

lemma branch_limit {n : ℕ} (hn : 1 ≤ n) (A B C : Point) {D : Point} (hd : unitDir D)
    (a b c i j k : ℝ) :
    LimitAt (branch n A B C a b c i j k) D (2*n) (form a b c 0 i j k) := by
  have hc : Continuous (rescaled n A B C D a b c i j k) := by
    unfold rescaled form scaledDist length sqDist
    simp only [Pi.smul_apply, smul_eq_mul]
    fun_prop
  have h := hc.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)
  unfold ContinuousWithinAt at h
  have hv : rescaled n A B C D a b c i j k 0 = form a b c 0 i j k := by
    simp [rescaled, scaledDist_zero n hd, zero_pow (show n ≠ 0 by omega)]
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (radial_branch n A B C D a b c i j k ht).symm

/- 同号时二次部分的常数项与一次部分的常数项同时消失。
   因而 t^n 的导数项即使在 n = 1 时也没有贡献。 -/
def proj (A B C D : Point) (a b c : ℝ) : ℝ :=
  (c-b) * dotP D A + (a-c) * dotP D B + (b-a) * dotP D C

set_option maxHeartbeats 600000 in
lemma same_deriv {n : ℕ} (hn : 1 ≤ n) (A B C : Point) {D : Point} (hd : unitDir D)
    (a b c s : ℝ) :
    HasDerivAt (rescaled n A B C D a b c s s s) (s^2 * n * proj A B C D a b c) 0 := by
  have hx := (scaledDist_deriv n hd A).const_mul s
  have hy := (scaledDist_deriv n hd B).const_mul s
  have hz := (scaledDist_deriv n hd C).const_mul s
  have hq := ((((hx.const_mul (b-a)).mul hy).add ((hy.const_mul (c-b)).mul hz)).add
    ((hz.const_mul (a-c)).mul hx))
  have hl := (((hx.const_mul (a*(c-b))).add (hy.const_mul (b*(a-c)))).add
    (hz.const_mul (c*(b-a))))
  have h := hq.add (((hasDerivAt_id' (0 : ℝ)).fun_pow n).mul hl)
  convert! h using 1
  all_goals
    first | rfl | (simp [proj, scaledDist_zero n hd, zero_pow (show n ≠ 0 by omega)]; ring)

lemma same_limit {n : ℕ} (hn : 1 ≤ n) (A B C : Point) {D : Point} (hd : unitDir D)
    (a b c s : ℝ) :
    LimitAt (branch n A B C a b c s s s) D (2*n-1) (s^2 * n * proj A B C D a b c) := by
  have hv : rescaled n A B C D a b c s s s 0 = 0 := by
    simp only [rescaled, form, scaledDist_zero n hd]
    ring
  have hl := (hasDerivAt_iff_tendsto_slope_left_right.mp (same_deriv hn A B C hd a b c s)).2
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpos : 0 < t := ht
  rw [slope_def_field, hv, sub_zero, sub_zero, ← radial_branch n A B C D a b c s s s hpos]
  unfold radial
  rw [pow_sub₀ t hpos.ne' (show 1 ≤ 2*n by omega), pow_one, div_eq_mul_inv]
  ring

lemma mixed_nonzero {a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    form a b c 0 1 1 (-1) ≠ 0 ∧ form a b c 0 1 (-1) 1 ≠ 0 ∧
    form a b c 0 1 (-1) (-1) ≠ 0 ∧ form a b c 0 (-1) 1 1 ≠ 0 ∧
    form a b c 0 (-1) 1 (-1) ≠ 0 ∧ form a b c 0 (-1) (-1) 1 ≠ 0 := by
  unfold form
  constructor
  · intro h; apply hab; linarith
  constructor
  · intro h; apply hca; linarith
  constructor
  · intro h; apply hbc; linarith
  constructor
  · intro h; apply hbc; linarith
  constructor
  · intro h; apply hca; linarith
  · intro h; apply hab; linarith

lemma proj_ne (A B C : Point) (h : General A B C) (a b c : ℝ) (hab : a ≠ b) :
    ∃ D, unitDir D ∧ proj A B C D a b c ≠ 0 := by
  let e : Point := fun i => if i then 0 else 1
  let f : Point := fun i => if i then 1 else 0
  by_contra! hn
  have he := hn e (by simp [unitDir, e])
  have hf := hn f (by simp [unitDir, f])
  simp only [proj, dotP, e, f, ↓reduceIte, Bool.false_eq_true, zero_mul, one_mul,
    add_zero, zero_add] at he hf
  have hh : (b-a) * ((B false - A false) * (C true - A true) -
      (C false - A false) * (B true - A true)) = 0 := by
    linear_combination (B false - A false) * hf - (B true - A true) * he
  exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hab)) (sub_ne_zero.mpr h.1) hh

lemma power_ne {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≠ y)
    {n : ℕ} (hn : 1 ≤ n) : x ^ n ≠ y ^ n :=
  mt (pow_left_inj₀ hx hy (show n ≠ 0 by omega)).mp h

/-- 在所有单位方向给出上界，投影不为零的方向还给出同样的下界。 -/
def ExactOn (f : Point → ℝ) (m : ℕ) (L : Point → ℝ) : Prop :=
  ∀ D, unitDir D → ∃ l, LimitAt f D m l ∧ (L D ≠ 0 → l ≠ 0)

lemma ExactOn.degree {f : Point → ℝ} {m : ℕ} {L : Point → ℝ}
    (h : ExactOn f m L) (p : MvPolynomial Bool ℝ) (hp : ∀ P, MvPolynomial.eval P p = f P)
    (hne : ∃ D, unitDir D ∧ L D ≠ 0) : p.totalDegree = m := by
  apply degree_by_limits f p hp m
  · intro D hd
    obtain ⟨l, hl, _⟩ := h D hd
    exact ⟨l, hl⟩
  · obtain ⟨D, hd, hD⟩ := hne
    obtain ⟨l, hl, hgood⟩ := h D hd
    exact ⟨D, l, hgood hD, hl⟩

lemma even_order (A B C : Point) {n : ℕ} (hn : 1 ≤ n) (he : Even n) :
    ExactOn (equation n A B C) (2*n-1)
      (fun D => proj A B C D (length B C ^ n) (length C A ^ n) (length A B ^ n)) := by
  intro D hd
  have h := same_limit hn A B C hd (length B C ^ n) (length C A ^ n) (length A B ^ n) 1
  have e : equation n A B C =
      branch n A B C (length B C ^ n) (length C A ^ n) (length A B ^ n) 1 1 1 := by
    funext P
    simp [equation, branch, he]
  rw [e]
  refine ⟨_, h, fun hp => mul_ne_zero ?_ hp⟩
  positivity

set_option maxHeartbeats 600000 in
lemma odd_order (A B C : Point) (hg : General A B C) {n : ℕ} (hn : 1 ≤ n) (ho : Odd n) :
    ExactOn (equation n A B C) (16*n-2)
      (fun D => proj A B C D (length B C ^ n) (length C A ^ n) (length A B ^ n)) := by
  intro D hd
  let a := length B C ^ n
  let b := length C A ^ n
  let c := length A B ^ n
  have nn (X Y : Point) : 0 ≤ length X Y := Real.sqrt_nonneg _
  have hab : a ≠ b := power_ne (nn B C) (nn C A) hg.2.1 hn
  have hbc : b ≠ c := power_ne (nn C A) (nn A B) hg.2.2.1 hn
  have hca : c ≠ a := power_ne (nn A B) (nn B C) hg.2.2.2 hn
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mixed_nonzero hab hbc hca
  have mixed := branch_limit hn A B C hd a b c
  have same := same_limit hn A B C hd a b c
  have h := (((same 1).mul (mixed 1 1 (-1))).mul
      ((mixed 1 (-1) 1).mul (mixed 1 (-1) (-1)))).mul
    (((mixed (-1) 1 1).mul (mixed (-1) 1 (-1))).mul
      ((mixed (-1) (-1) 1).mul (same (-1))))
  have count : (2*n-1 + 2*n + (2*n + 2*n)) + (2*n + 2*n + (2*n + (2*n-1))) = 16*n-2 := by
    omega
  rw [count] at h
  have he := Nat.not_even_iff_odd.mpr ho
  refine ⟨_, h.congr ?_, ?_⟩
  · intro P
    simp [equation, he, signed, conjugates, branch, a, b, c]
  · intro hp
    have hpos : (1 : ℝ)^2 * n * proj A B C D a b c ≠ 0 :=
      mul_ne_zero (by positivity) hp
    have hneg : (-1 : ℝ)^2 * n * proj A B C D a b c ≠ 0 := by
      simpa using hpos
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero hpos h1) (mul_ne_zero h2 h3))
      (mul_ne_zero (mul_ne_zero h4 h5) (mul_ne_zero h6 hneg))

end A060782

open A060782

theorem OMA.solution : type_of% @OMA.S_oeis_a060782_c2.main := by
  intro A B C hg n hn
  obtain ⟨p, hp⟩ := polynomial_eqn A B C n
  have hp' : ∀ P, MvPolynomial.eval P p = equation n A B C P := fun P => congrFun hp P
  have hab : length B C ^ n ≠ length C A ^ n :=
    power_ne (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hg.2.1 hn
  have hne := proj_ne A B C hg _ _ (length A B ^ n) hab
  have hproj (P : Point) : MvPolynomial.eval P p = 0 ↔ projected n A B C P := by
    rw [hp', projection]
  exact ⟨p, hp', fun P h => (hproj P).mpr (includes_curve n A B C P h), hproj,
    fun he => (even_order A B C hn he).degree p hp' hne,
    fun ho => (odd_order A B C hg hn ho).degree p hp' hne⟩

