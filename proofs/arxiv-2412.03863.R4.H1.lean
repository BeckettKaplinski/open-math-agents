import OMAReductions.R_arxiv_2412_03863_R4
import Mathlib

/-!
# Nagel's conjecture for the second frequency (k = 2)

A finite union-closed family whose ground set has at least two points has two points, each lying in
at least a third of its sets. This is the case k = 2 of Theorem 1.4 of S. Das and S. Wu, Frequent
elements in union-closed set families, arXiv 2412.03862 (version 3, July 2025). No priority is
claimed. The case k = 1, Frankl's union-closed sets conjecture, is not touched.

Method: the entropy argument of J. Gilmer, in the form used by Das and Wu. Remove a most frequent
point and compare the entropy of a random member with that of the union of two independent copies.
Families with at most five sets are settled by counting. One detail differs from the article: where
it uses a sharp entropy bound of W. Sawin, this file uses the weaker inequality
h(xy) >= (4/5)(x h(y) + y h(x)) for the binary entropy function h, which is enough here. Its
case y = x is a weaker form of an inequality proved by R. Alweiss, B. Huang and M. Sellke
(arXiv 2211.11731), who have the sharp constant there.

An open submission by another contributor treats the cases with k at least 3 by the same general
method. The writers of this file did not see it and nothing is taken from it.

Lean text by GPT-6.3 Astra; plan and assembly by Claude Opus 5.6.
-/

section
namespace Nagel
open Finset

/-- The two-variable inequality for the binary entropy function with the constant `4/5`. -/
def BinLaw : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    4 / 5 * (x * Real.binEntropy y + y * Real.binEntropy x) ≤ Real.binEntropy (x * y)

/-- Shannon entropy (natural logarithm) of a weight on the subsets of `U`. -/
noncomputable def shannon (U : Finset ℕ) (w : Finset ℕ → ℝ) : ℝ :=
  ∑ T ∈ U.powerset, Real.negMulLog (w T)

/-- The weight of the union of two independent sets that both have the weight `w`. -/
noncomputable def joinMass (U : Finset ℕ) (w : Finset ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  ∑ A ∈ U.powerset, ∑ B ∈ U.powerset, if A ∪ B = S then w A * w B else 0

/-- If every point is present with probability at most `1/3`, taking the union of two
independent copies multiplies the entropy by at least `16/15`. -/
def ChainLaw : Prop :=
  ∀ (U : Finset ℕ) (w : Finset ℕ → ℝ), (∀ T, 0 ≤ w T) → ∑ T ∈ U.powerset, w T = 1 →
    (∀ x ∈ U, ∑ T ∈ U.powerset.filter (fun T => x ∈ T), w T ≤ 1 / 3) →
    16 / 15 * shannon U w ≤ shannon U (joinMass U w)

/-- The second frequency: two points, each in at least a third of the sets. -/
def SecondLaw : Prop :=
  ∀ F : Finset (Finset ℕ), (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → 2 ≤ (F.biUnion id).card →
    ∃ S : Finset ℕ, S ⊆ F.biUnion id ∧ S.card = 2 ∧
      ∀ x ∈ S, F.card ≤ 3 * (F.filter (fun A => x ∈ A)).card

end Nagel
end

section
namespace Nagel.Bin
open Real Set

/- For the diagonal inequality we use the sharp constant. A negative value
between the prescribed zeros would give three ordered points at which the
third derivative is respectively nonnegative, negative, nonnegative. -/

private def Step (f g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ c, a < c ∧ c < b ∧ (f a ≤ f b → 0 ≤ g c) ∧ (f b ≤ f a → g c ≤ 0) ∧
    (f a < f b → 0 < g c) ∧ (f b < f a → g c < 0)

private lemma step {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) :
    Step f g a b := by
  obtain ⟨c, ⟨hac, hcb⟩, e⟩ := exists_hasDerivAt_eq_slope f g hab hc hd
  have h := sub_pos.mpr hab
  refine ⟨c, hac, hcb, ?_⟩
  rw [e]
  exact ⟨fun l => div_nonneg (sub_nonneg.mpr l) h.le,
    fun l => div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) h.le,
    fun l => div_pos (sub_pos.mpr l) h, fun l => div_neg_of_neg_of_pos (sub_neg.mpr l) h⟩

private lemma firstStep {f g : ℝ → ℝ} {r x : ℝ}
    (m : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 → Step f g a b)
    (hr : 0 < r) (hr' : r < 1) (f0 : f 0 = 0) (fr : f r = 0) (f1 : f 1 = 0)
    (gr : g r = 0) (hx : 0 < x) (hx' : x < 1) (bad : f x < 0) :
    ∃ u v w z, 0 < u ∧ u < v ∧ v < w ∧ w < z ∧ z < 1 ∧
      g u ≤ 0 ∧ 0 ≤ g v ∧ g w < g v ∧ g w ≤ g z := by
  rcases lt_trichotomy x r with h | h | h
  · obtain ⟨u, hu, hux, _, gu, _, _⟩ := m le_rfl hx hx'.le
    obtain ⟨v, hxv, hv, _, _, gv, _⟩ := m hx.le h hr'.le
    obtain ⟨z, hz, hz', gz, _, _, _⟩ := m hr.le hr' le_rfl
    have hv' := gv (bad.trans_eq fr.symm)
    exact ⟨u, v, r, z, hu, hux.trans hxv, hv, hz, hz', gu (bad.le.trans_eq f0.symm),
      hv'.le, gr.trans_lt hv', gr.trans_le (gz (fr.trans f1.symm).le)⟩
  · exact absurd (h ▸ bad : f r < 0) fr.ge.not_gt
  · obtain ⟨u, hu, hu', _, gu, _, _⟩ := m le_rfl hr hr'.le
    obtain ⟨w, hw, hw', _, _, _, gw⟩ := m hr.le h hx'.le
    obtain ⟨z, hz, hz', gz, _, _, _⟩ := m hx.le hx' le_rfl
    have hw'' := gw (bad.trans_eq fr.symm)
    exact ⟨u, r, w, z, hu, hu', hw, hw'.trans hz, hz', gu (fr.trans f0.symm).le,
      gr.ge, hw''.trans_eq gr.symm, hw''.le.trans (gz (bad.le.trans_eq f1.symm))⟩

private lemma threeSteps {f g h j : ℝ → ℝ} {r x : ℝ}
    (cf : ContinuousOn f (Icc 0 1)) (cg : ContinuousOn g (Ico 0 1))
    (df : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g x) x)
    (dg : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (h x) x)
    (dh : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt h (j x) x)
    (hr : 0 < r) (hr' : r < 1) (f0 : f 0 = 0) (fr : f r = 0) (f1 : f 1 = 0)
    (g0 : g 0 = 0) (gr : g r = 0) (hx : 0 < x) (hx' : x < 1) (bad : f x < 0) :
    ∃ a b c, 0 < a ∧ a < b ∧ b < c ∧ c < 1 ∧ 0 ≤ j a ∧ j b < 0 ∧ 0 ≤ j c := by
  have m₁ : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 → Step f g a b :=
    fun ha hab hb => step hab (cf.mono (Icc_subset_Icc ha hb))
      (fun y hy => df y ⟨ha.trans_lt hy.1, hy.2.trans_le hb⟩)
  have m₂ : ∀ {a b : ℝ}, 0 ≤ a → a < b → b < 1 → Step g h a b :=
    fun ha hab hb => step hab (cg.mono (fun _ hy => ⟨ha.trans hy.1, hy.2.trans_lt hb⟩))
      (fun y hy => dg y ⟨ha.trans_lt hy.1, hy.2.trans hb⟩)
  have m₃ : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 → Step h j a b :=
    fun ha hab hb => step hab
      (fun y hy => (dh y ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩).continuousAt.continuousWithinAt)
      (fun y hy => dh y ⟨ha.trans hy.1, hy.2.trans hb⟩)
  obtain ⟨u,v,w,z,hu,huv,hvw,hwz,hz,gu,gv,gw,gz⟩ :=
    firstStep m₁ hr hr' f0 fr f1 gr hx hx' bad
  have hv := hu.trans huv
  have hw := hv.trans hvw
  have hw' := hwz.trans hz
  have hv' := hvw.trans hw'
  obtain ⟨p,hp,hpu,_,hp',_,_⟩ := m₂ le_rfl hu (huv.trans hv')
  obtain ⟨q,huq,hq,hq',_,_,_⟩ := m₂ hu.le huv hv'
  obtain ⟨s,hs,hsw,_,_,_,hs'⟩ := m₂ hv.le hvw hw'
  obtain ⟨t,hwt,ht,ht',_,_,_⟩ := m₂ hw.le hwz hz
  obtain ⟨a,hpa,ha,ja,_,_,_⟩ := m₃ hp (hpu.trans huq) (hq.trans hv')
  obtain ⟨b,hqb,hb,_,_,_,jb⟩ := m₃ (hu.trans huq) (hq.trans hs) (hsw.trans hw')
  obtain ⟨c,hsc,hc,jc,_,_,_⟩ := m₃ (hv.trans hs) (hsw.trans hwt) (ht.trans hz)
  have hq0 := hq' (gu.trans gv)
  have hs0 := hs' gw
  exact ⟨a,b,c,hp.trans hpa,ha.trans hqb,hb.trans hsc,hc.trans (ht.trans hz),
    ja ((hp' (gu.trans_eq g0.symm)).trans hq0), jb (hs0.trans_le hq0),
    jc (hs0.le.trans (ht' gz))⟩

noncomputable section

private def gap (k x : ℝ) := binEntropy (x ^ 2) - k * (x * binEntropy x)

private def d₁ (k x : ℝ) :=
  2 * (x * log (1 - x ^ 2)) + (2 * k - 4) * (x * log x) -
    k * ((2 * x - 1) * log (1 - x))

private def d₂ (k x : ℝ) :=
  2 * log (1 - x ^ 2) + (2 * k - 4) * log x - 2 * k * log (1 - x) +
    (k * (1 + x) - 4) / (1 - x ^ 2)

private def cubic (k x : ℝ) := k * (2 - x) * (1 + x) ^ 2 - 4 * (1 + x ^ 2)

private def d₃ (k x : ℝ) := cubic k x / (x * (1 - x ^ 2) ^ 2)

private lemma entropyDeriv {x : ℝ} (h : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt binEntropy (log (1 - x) - log x) x := by
  rw [← deriv_binEntropy]
  exact (differentiableAt_binEntropy h.1.ne' h.2.ne).hasDerivAt

private lemma sqMem {x : ℝ} (h : x ∈ Ioo (0 : ℝ) 1) : x ^ 2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨pow_pos h.1 _, pow_lt_one₀ h.1.le h.2 (by decide)⟩

private lemma gapDeriv (k x : ℝ) (h : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (gap k) (d₁ k x) x := by
  have dx := hasDerivAt_id' x
  refine (((entropyDeriv (sqMem h)).comp_of_eq x (dx.fun_pow 2) rfl).sub
    ((dx.mul (entropyDeriv h)).const_mul k)).congr_deriv ?_
  rw [d₁, log_pow, binEntropy, log_inv, log_inv]
  ring

private lemma d₁Cont (k : ℝ) : ContinuousOn (d₁ k) (Ico 0 1) := by
  intro x hx
  have h : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hs : 1 - x ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hx.1 hx.2 (by decide))).ne'
  have hm : ContinuousAt (fun t => t * log t) x := continuous_mul_log.continuousAt
  apply ContinuousAt.continuousWithinAt
  unfold d₁
  fun_prop (disch := assumption)

private lemma d₁Deriv (k x : ℝ) (h : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (d₁ k) (d₂ k x) x := by
  have h₁ := (sub_pos.mpr h.2).ne'
  have h₂ := (sub_pos.mpr (sqMem h).2).ne'
  have dx := hasDerivAt_id' x
  have u := ((dx.fun_pow 2).const_sub 1).log h₂
  have v := (dx.const_sub 1).log h₁
  refine ((((dx.mul u).const_mul 2).add ((hasDerivAt_mul_log h.1.ne').const_mul
    (2 * k - 4))).sub ((((dx.const_mul 2).sub_const 1).mul v).const_mul k)).congr_deriv ?_
  unfold d₂
  field_simp
  ring

private lemma d₂Deriv (k x : ℝ) (h : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (d₂ k) (d₃ k x) x := by
  have h₀ := h.1.ne'
  have h₁ := (sub_pos.mpr h.2).ne'
  have h₂ := (sub_pos.mpr (sqMem h).2).ne'
  have dx := hasDerivAt_id' x
  have u := (dx.fun_pow 2).const_sub 1
  have v := (dx.const_sub 1).log h₁
  have w := ((dx.const_add 1).const_mul k).sub_const 4
  refine (((((u.log h₂).const_mul 2).add ((dx.log h₀).const_mul (2 * k - 4))).sub
    (v.const_mul (2 * k))).add (w.div u h₂)).congr_deriv ?_
  unfold d₃ cubic
  field_simp
  ring

private lemma cubicNonneg {k a b c : ℝ} (hk : 0 < k) (ha : 0 < a)
    (hab : a < b) (hbc : b < c) (hc : c < 1) (ja : 0 ≤ d₃ k a) (jc : 0 ≤ d₃ k c) :
    0 ≤ d₃ k b := by
  have pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < x * (1 - x ^ 2) ^ 2 :=
    fun x hx => mul_pos hx.1 (pow_pos (sub_pos.mpr (sqMem hx).2) _)
  have hb := ha.trans hab
  have hc' := hb.trans hbc
  rw [d₃, le_div_iff₀ (pos a ⟨ha, hab.trans (hbc.trans hc)⟩), zero_mul] at ja
  rw [d₃, le_div_iff₀ (pos c ⟨hc', hc⟩), zero_mul] at jc
  refine div_nonneg ?_ (pos b ⟨hb, hbc.trans hc⟩).le
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (hab.trans hbc))
  -- The cubic lies above its chord on the positive axis.
  have chord : (c - a) * cubic k b = (c - b) * cubic k a + (b - a) * cubic k c +
      (b - a) * (c - b) * (c - a) * (4 + k * (a + b + c)) := by
    unfold cubic
    ring
  rw [chord]
  have := sub_pos.mpr hab
  have := sub_pos.mpr hbc
  have := sub_pos.mpr (hab.trans hbc)
  positivity

private lemma sharp {r x : ℝ} (hr : 0 < r) (hr' : r < 1) (e : r ^ 2 = 1 - r)
    (hx : x ∈ Ioo (0 : ℝ) 1) : 0 ≤ gap (r + 1) x := by
  have f0 : gap (r + 1) 0 = 0 := by simp only [gap, zero_pow (by decide : 2 ≠ 0),
    binEntropy_zero, mul_zero, sub_zero]
  have f1 : gap (r + 1) 1 = 0 := by simp only [gap, one_pow, binEntropy_one, mul_zero, sub_zero]
  have fr : gap (r + 1) r = 0 := by
    rw [gap, e, binEntropy_one_sub, ← mul_assoc, show (r + 1) * r = 1 by nlinarith,
      one_mul, sub_self]
  have g0 : d₁ (r + 1) 0 = 0 := by
    simp only [d₁, zero_mul, mul_zero, sub_zero, log_one, add_zero]
  have gr : d₁ (r + 1) r = 0 := by
    rw [d₁, show 1 - r ^ 2 = r by linarith, ← e, log_pow, Nat.cast_ofNat]
    linear_combination -2 * log r * e
  have cf : Continuous (gap (r + 1)) := by unfold gap; fun_prop
  by_contra! bad
  obtain ⟨a,b,c,ha,hab,hbc,hc,ja,jb,jc⟩ :=
    threeSteps cf.continuousOn (d₁Cont _) (gapDeriv _) (d₁Deriv _) (d₂Deriv _)
      hr hr' f0 fr f1 g0 gr hx.1 hx.2 bad
  exact jb.not_ge (cubicNonneg (by positivity) ha hab hbc hc ja jc)

private lemma diagonal {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    8 / 5 * (x * binEntropy x) ≤ binEntropy (x ^ 2) := by
  let r := (√5 - 1) / 2
  have h5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hr : 3 / 5 ≤ r := by unfold r; nlinarith [Real.sqrt_nonneg (5 : ℝ)]
  have hr' : r < 1 := by unfold r; nlinarith
  have e : r ^ 2 = 1 - r := by unfold r; nlinarith
  have h := sharp (show 0 < r by linarith) hr' e hx
  exact (mul_le_mul_of_nonneg_right (by linarith : 8 / 5 ≤ r + 1)
    (mul_nonneg hx.1.le (binEntropy_pos hx.1 hx.2).le)).trans (sub_nonneg.mp h)

/- In the parameter t = log x, the derivative of H(x)/x is the negative
of a secant slope of log, with one endpoint fixed at 1. -/
private def scaled (t : ℝ) := binEntropy (exp t) / exp t

private lemma scaledDeriv {t : ℝ} (ht : t < 0) :
    HasDerivAt scaled (log (1 - exp t) / exp t) t := by
  have he := Real.hasDerivAt_exp t
  have hx := exp_pos t
  have dh := entropyDeriv (x := exp t) ⟨hx, exp_lt_one_iff.mpr ht⟩
  refine ((dh.comp t he).div he hx.ne').congr_deriv ?_
  simp only [Function.comp_apply, binEntropy, log_inv]
  field_simp
  ring

private lemma scaledConcave : ConcaveOn ℝ (Iio 0) scaled := by
  have hd : DifferentiableOn ℝ scaled (Iio 0) :=
    fun _ ht => (scaledDeriv ht).differentiableAt.differentiableWithinAt
  refine AntitoneOn.concaveOn_of_deriv (convex_Iio _) hd.continuousOn
    (hd.mono interior_subset) ?_
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  have hs' : s ∈ Iio (0 : ℝ) := interior_subset hs
  have ht' : t ∈ Iio (0 : ℝ) := interior_subset ht
  rw [(scaledDeriv ht').deriv, (scaledDeriv hs').deriv]
  have h := strictConcaveOn_log_Ioi.secant_strict_mono (zero_lt_one' ℝ)
    (sub_pos.mpr (exp_lt_one_iff.mpr ht')) (sub_pos.mpr (exp_lt_one_iff.mpr hs'))
    (sub_lt_self _ (exp_pos t)).ne (sub_lt_self _ (exp_pos s)).ne
    (sub_lt_sub_left (exp_lt_exp.mpr hst) 1)
  rw [log_one, sub_zero, sub_zero, show 1 - exp s - 1 = -exp s by ring,
    show 1 - exp t - 1 = -exp t by ring, div_neg, div_neg, neg_lt_neg_iff] at h
  exact h.le

private lemma interiorLaw {x y : ℝ} (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1) :
    4 / 5 * (x * binEntropy y + y * binEntropy x) ≤ binEntropy (x * y) := by
  have sx := log_neg hx hx'
  have sy := log_neg hy hy'
  let m := 1 / 2 * log x + 1 / 2 * log y
  let z := exp m
  have hz : 0 < z := exp_pos _
  have hz' : z < 1 := exp_lt_one_iff.mpr (show m < 0 by unfold m; linarith)
  have hzsq : z ^ 2 = x * y := by
    rw [show z = exp m from rfl, sq, ← exp_add, show m + m = log x + log y by unfold m; ring,
      exp_add, exp_log hx, exp_log hy]
  have mid := scaledConcave.2 sx sy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, scaled, exp_log hx, exp_log hy] at mid
  have bound : x * binEntropy y + y * binEntropy x ≤ 2 * (z * binEntropy z) := by
    calc
      _ = 2 * (x * y) * (1 / 2 * (binEntropy x / x) + 1 / 2 * (binEntropy y / y)) := by
        field_simp
        ring
      _ ≤ 2 * (x * y) * (binEntropy z / z) := mul_le_mul_of_nonneg_left mid (by positivity)
      _ = 2 * (z * binEntropy z) := by rw [← hzsq]; field_simp
  have d := diagonal (x := z) ⟨hz, hz'⟩
  rw [hzsq] at d
  linarith only [bound, d]

theorem binLaw : BinLaw := by
  intro x y hx hx' hy hy'
  rcases hx.eq_or_lt with rfl | hx
  · simp only [zero_mul, binEntropy_zero, mul_zero, add_zero, le_refl]
  rcases hy.eq_or_lt with rfl | hy
  · simp only [mul_zero, binEntropy_zero, zero_mul, add_zero, le_refl]
  rcases hx'.eq_or_lt with rfl | hx'
  · rw [one_mul, binEntropy_one, mul_zero, add_zero, one_mul]
    linarith [binEntropy_nonneg hy.le hy']
  rcases hy'.eq_or_lt with rfl | hy'
  · rw [binEntropy_one, mul_zero, one_mul, zero_add, mul_one]
    linarith [binEntropy_pos hx hx']
  exact interiorLaw hx hx' hy hy'

end

end Nagel.Bin
end

section
namespace Nagel.Chain
open Finset Real

private lemma jensen {ι : Type} (s : Finset ι) (v q : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i ∈ s, v i * binEntropy (q i) ≤
      (∑ i ∈ s, v i) * binEntropy ((∑ i ∈ s, v i * q i) / ∑ i ∈ s, v i) := by
  have hn : ∀ i ∈ s, 0 ≤ v i := fun i _ => hv i
  rcases (sum_nonneg hn).eq_or_lt with hz | hp
  · have hz' := (sum_eq_zero_iff_of_nonneg hn).mp hz.symm
    rw [← hz, zero_mul, sum_eq_zero (fun i hi => by rw [hz' i hi, zero_mul])]
  · have h := strictConcave_binEntropy.concaveOn.le_map_centerMass hn hp
      (p := q) (fun i _ => hq i)
    simp only [centerMass, smul_eq_mul, Function.comp_apply, inv_mul_eq_div] at h
    exact (div_le_iff₀' hp).mp h

private lemma join_nonneg (U : Finset ℕ) {w : Finset ℕ → ℝ}
    (hw : ∀ T, 0 ≤ w T) (S : Finset ℕ) : 0 ≤ joinMass U w S :=
  sum_nonneg fun A _ => sum_nonneg fun B _ =>
    ite_nonneg (mul_nonneg (hw A) (hw B)) le_rfl

private lemma join_jensen (U S : Finset ℕ) (v q : Finset ℕ → ℝ)
    (hv : ∀ T, 0 ≤ v T) (hq : ∀ T, q T ∈ Set.Icc (0 : ℝ) 1) :
    (∑ A ∈ U.powerset, ∑ B ∈ U.powerset,
      if A ∪ B = S then v A * v B * binEntropy (q A * q B) else 0) ≤
    joinMass U v S * binEntropy
      (joinMass U (fun T => v T * q T) S / joinMass U v S) := by
  let d := fun p : Finset ℕ × Finset ℕ =>
    if p.1 ∪ p.2 = S then v p.1 * v p.2 else 0
  let r := fun p : Finset ℕ × Finset ℕ => q p.1 * q p.2
  have hd : ∀ p, 0 ≤ d p := fun p =>
    ite_nonneg (mul_nonneg (hv p.1) (hv p.2)) le_rfl
  have hr : ∀ p, r p ∈ Set.Icc (0 : ℝ) 1 := fun p =>
    ⟨mul_nonneg (hq p.1).1 (hq p.2).1,
      mul_le_one₀ (hq p.1).2 (hq p.2).1 (hq p.2).2⟩
  have hj := jensen (U.powerset ×ˢ U.powerset) d r hd hr
  have he : ∀ A B, v A * v B * (q A * q B) = v A * q A * (v B * q B) :=
    fun A B => mul_mul_mul_comm _ _ _ _
  simpa only [sum_product, d, r, ite_mul, zero_mul, he, joinMass] using hj

private lemma gather (U : Finset ℕ) (f : Finset ℕ → Finset ℕ → ℝ) :
    (∑ S ∈ U.powerset, ∑ A ∈ U.powerset, ∑ B ∈ U.powerset,
      if A ∪ B = S then f A B else 0) =
    ∑ A ∈ U.powerset, ∑ B ∈ U.powerset, f A B := by
  rw [sum_comm]
  refine sum_congr rfl fun A hA => ?_
  rw [sum_comm]
  refine sum_congr rfl fun B hB => ?_
  have hm := mem_powerset.mpr (union_subset (mem_powerset.mp hA) (mem_powerset.mp hB))
  exact sum_ite_eq_of_mem _ _ _ hm

private lemma pair_bound (h : BinLaw) (s : Finset (Finset ℕ)) (v q : Finset ℕ → ℝ)
    (hv : ∀ T, 0 ≤ v T) (hq : ∀ T, q T ∈ Set.Icc (0 : ℝ) 1)
    (hm : 2 / 3 ≤ ∑ T ∈ s, v T * q T) :
    16 / 15 * (∑ T ∈ s, v T * binEntropy (q T)) ≤
      ∑ A ∈ s, ∑ B ∈ s, v A * v B * binEntropy (q A * q B) := by
  let H := ∑ T ∈ s, v T * binEntropy (q T)
  let m := ∑ T ∈ s, v T * q T
  have hH : 0 ≤ H := sum_nonneg fun T _ =>
    mul_nonneg (hv T) (binEntropy_nonneg (hq T).1 (hq T).2)
  calc
    16 / 15 * H ≤ 4 / 5 * (m * H + H * m) := by
      have hmul := mul_le_mul_of_nonneg_right hm hH
      change 2 / 3 * H ≤ m * H at hmul
      linarith only [hmul]
    _ = ∑ A ∈ s, ∑ B ∈ s, v A * v B *
        (4 / 5 * (q A * binEntropy (q B) + q B * binEntropy (q A))) := by
      unfold m H
      rw [sum_mul, sum_mul, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun A _ => ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun B _ => by ring
    _ ≤ _ := sum_le_sum fun A _ => sum_le_sum fun B _ =>
      mul_le_mul_of_nonneg_left
        (h _ _ (hq A).1 (hq A).2 (hq B).1 (hq B).2) (mul_nonneg (hv A) (hv B))

private lemma gain (h : BinLaw) (U : Finset ℕ) (v q : Finset ℕ → ℝ)
    (hv : ∀ T, 0 ≤ v T) (hq : ∀ T, q T ∈ Set.Icc (0 : ℝ) 1)
    (hm : 2 / 3 ≤ ∑ T ∈ U.powerset, v T * q T) :
    16 / 15 * (∑ T ∈ U.powerset, v T * binEntropy (q T)) ≤
    ∑ S ∈ U.powerset, joinMass U v S *
      binEntropy (joinMass U (fun T => v T * q T) S / joinMass U v S) := by
  apply le_trans (pair_bound h U.powerset v q hv hq hm)
  rw [← gather U (fun A B => v A * v B * binEntropy (q A * q B))]
  exact sum_le_sum fun S _ => join_jensen U S v q hv hq


private lemma recover {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) * (x / (x + y)) = x := by
  rcases (add_nonneg hx hy).eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    linarith
  · exact mul_div_cancel₀ x hp.ne'

private lemma ratio_mem {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x / (x + y) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hx (add_nonneg hx hy),
    div_le_one_of_le₀ (le_add_of_nonneg_right hy) (add_nonneg hx hy)⟩

private lemma split_entropy {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLog x + negMulLog y =
      negMulLog (x + y) + (x + y) * binEntropy (x / (x + y)) := by
  have h₁ := recover hx hy
  have h₂ : (x + y) * (1 - x / (x + y)) = y := by
    rw [mul_sub, mul_one, h₁, add_sub_cancel_left]
  calc
    _ = negMulLog ((x + y) * (x / (x + y))) +
        negMulLog ((x + y) * (1 - x / (x + y))) := by rw [h₁, h₂]
    _ = _ := by
      rw [negMulLog_mul, negMulLog_mul, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      ring

private lemma shannon_step {U : Finset ℕ} {a : ℕ} (ha : a ∉ U)
    (w v : Finset ℕ → ℝ) (hw : ∀ T, 0 ≤ w T)
    (hv : ∀ T ∈ U.powerset, v T = w T + w (insert a T)) :
    shannon (insert a U) w =
      shannon U v + ∑ T ∈ U.powerset, v T * binEntropy (w T / v T) := by
  unfold shannon
  rw [sum_powerset_insert ha, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun T hT => ?_
  rw [hv T hT]
  exact split_entropy (hw T) (hw _)

private lemma sum_four {U : Finset ℕ} {a : ℕ} (ha : a ∉ U)
    (f : Finset ℕ → Finset ℕ → ℝ) :
    (∑ A ∈ (insert a U).powerset, ∑ B ∈ (insert a U).powerset, f A B) =
    ∑ A ∈ U.powerset, ∑ B ∈ U.powerset,
      (f A B + f A (insert a B) + (f (insert a A) B + f (insert a A) (insert a B))) := by
  simp only [sum_powerset_insert ha, sum_add_distrib, add_assoc]

private lemma join_absent {U : Finset ℕ} {a : ℕ} (ha : a ∉ U)
    (w : Finset ℕ → ℝ) (S : Finset ℕ) (hS : S ∈ U.powerset) :
    joinMass (insert a U) w S = joinMass U w S := by
  unfold joinMass
  rw [sum_four ha]
  have ne : ∀ T : Finset ℕ, insert a T ≠ S := fun T he =>
    ha (mem_powerset.mp hS (he ▸ mem_insert_self a T))
  simp only [insert_union, union_insert, insert_idem, if_neg (ne _), add_zero]

private lemma join_step {U : Finset ℕ} {a : ℕ} (ha : a ∉ U)
    (w : Finset ℕ → ℝ) (S : Finset ℕ) (hS : S ∈ U.powerset) :
    joinMass U (fun T => w T + w (insert a T)) S =
      joinMass (insert a U) w S + joinMass (insert a U) w (insert a S) := by
  rw [join_absent ha w S hS]
  unfold joinMass
  rw [sum_four ha, ← sum_add_distrib]
  refine sum_congr rfl fun A hA => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun B hB => ?_
  have hAB : a ∉ A ∪ B :=
    notMem_mono (union_subset (mem_powerset.mp hA) (mem_powerset.mp hB)) ha
  have hne : A ∪ B ≠ insert a S := fun e => hAB (e.symm ▸ mem_insert_self a S)
  have he : insert a (A ∪ B) = insert a S ↔ A ∪ B = S := by
    constructor
    · intro e
      simpa only [erase_insert hAB, erase_insert (notMem_mono (mem_powerset.mp hS) ha)]
        using congrArg (fun T : Finset ℕ => T.erase a) e
    · exact congrArg (insert a)
  simp only [insert_union, union_insert, insert_idem, if_neg hne, he]
  split <;> ring


private lemma frequency {U : Finset ℕ} {a x : ℕ} (ha : a ∉ U) (hx : x ∈ U)
    (w : Finset ℕ → ℝ) :
    (∑ T ∈ U.powerset.filter (fun T => x ∈ T), (w T + w (insert a T))) =
    ∑ T ∈ (insert a U).powerset.filter (fun T => x ∈ T), w T := by
  have hne : x ≠ a := fun e => ha (e ▸ hx)
  rw [sum_filter, sum_filter, sum_powerset_insert ha, ← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  simp only [mem_insert, hne, false_or]
  by_cases h : x ∈ T <;> simp only [h, if_true, if_false, add_zero]

private lemma absent {U : Finset ℕ} {a : ℕ} (ha : a ∉ U) (w : Finset ℕ → ℝ)
    (ht : ∑ T ∈ (insert a U).powerset, w T = 1)
    (hp : ∑ T ∈ (insert a U).powerset.filter (fun T => a ∈ T), w T ≤ 1 / 3) :
    2 / 3 ≤ ∑ T ∈ U.powerset, w T := by
  rw [sum_powerset_insert ha] at ht
  rw [sum_filter, sum_powerset_insert ha] at hp
  have hz : (∑ T ∈ U.powerset, if a ∈ T then w T else 0) = 0 :=
    sum_eq_zero fun T hT => if_neg (notMem_mono (mem_powerset.mp hT) ha)
  simp only [hz, zero_add, mem_insert_self, if_true] at hp
  linarith only [ht, hp]

theorem chainLaw (h : BinLaw) : ChainLaw := by
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro w _ ht _
    simp only [powerset_empty, sum_singleton] at ht
    simp only [shannon, joinMass, powerset_empty, sum_singleton, empty_union,
      if_true, ht, one_mul, negMulLog_one, mul_zero, le_refl]
  | @insert a U ha ih =>
    intro w hw ht hp
    let v := fun T => w T + w (insert a T)
    let q := fun T => w T / v T
    have hv : ∀ T, 0 ≤ v T := fun T => add_nonneg (hw T) (hw _)
    have hq : ∀ T, q T ∈ Set.Icc (0 : ℝ) 1 :=
      fun T => ratio_mem (hw T) (hw _)
    have he : (fun T => v T * q T) = w := funext fun T => recover (hw T) (hw _)
    have hm : 2 / 3 ≤ ∑ T ∈ U.powerset, v T * q T := by
      rw [he]
      exact absent ha w ht (hp a (mem_insert_self a U))
    have hgain := gain h U v q hv hq hm
    rw [he] at hgain
    have htotal : ∑ T ∈ U.powerset, v T = 1 := by
      unfold v
      rw [sum_add_distrib, ← sum_powerset_insert ha]
      exact ht
    have hind := ih v hv htotal (fun x hx => by
      unfold v
      rw [frequency ha hx]
      exact hp x (mem_insert_of_mem hx))
    rw [shannon_step ha w v hw (fun _ _ => rfl),
      shannon_step ha _ (joinMass U v) (join_nonneg _ hw) (join_step ha w), mul_add]
    refine add_le_add hind (hgain.trans (le_of_eq ?_))
    refine sum_congr rfl fun S hS => ?_
    rw [join_absent ha w S hS]

end Nagel.Chain
end

section
namespace Nagel.Final
open Finset Real

private theorem gap {m n : ℝ} (hm : 6 ≤ m) (hn : 0 < n) (hnm : n ≤ m) :
    log n < 16 / 15 * (log m - 2 * (1 - n / m) * log 2) := by
  have mp : 0 < m := by linarith
  have hpow := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 19)
    (by norm_num : (2 : ℝ) ^ 19 ≤ 3 ^ 12)
  rw [log_pow, log_pow] at hpow
  norm_num only [Nat.cast_ofNat] at hpow
  have h6 := log_le_log (by norm_num : (0 : ℝ) < 6) hm
  rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)] at h6
  have ht := log_le_sub_one_of_pos (mul_pos (div_pos hn mp)
    (by norm_num : (0 : ℝ) < 3 / 2))
  rw [log_mul (div_pos hn mp).ne' (by norm_num), log_div hn.ne' mp.ne',
    log_div (by norm_num) (by norm_num)] at ht
  have hs : 0 ≤ 45 / 2 - 32 * log 2 := by linarith [log_two_lt_d9]
  have hr : 0 ≤ 1 - n / m := sub_nonneg.mpr ((div_le_one mp).mpr hnm)
  linarith only [hpow, h6, ht, mul_nonneg hr hs, log_two_gt_d9]

private theorem upperTerm {n y : ℝ} (hn : 0 < n) (hy : 0 ≤ y) :
    negMulLog y ≤ y * log n + (1 / n - y) := by
  rcases hy.eq_or_lt with h | h
  · rw [← h, negMulLog_zero, zero_mul, zero_add, sub_zero]
    exact (one_div_pos.mpr hn).le
  have ht := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos (one_div_pos.mpr hn) h)) h.le
  rw [log_div (one_div_pos.mpr hn).ne' h.ne', log_div one_ne_zero hn.ne',
    log_one, mul_sub y (_ / y) 1, mul_div_cancel₀ _ h.ne'] at ht
  unfold negMulLog
  linarith only [ht]

private theorem upper {G : Finset (Finset ℕ)} {q : Finset ℕ → ℝ}
    (hn : 0 < (G.card : ℝ)) (hq : ∀ S, 0 ≤ q S) (ht : ∑ S ∈ G, q S = 1) :
    ∑ S ∈ G, negMulLog (q S) ≤ log G.card := by
  calc
    _ ≤ ∑ S ∈ G, (q S * log G.card + (1 / (G.card : ℝ) - q S)) :=
      sum_le_sum fun S _ => upperTerm hn (hq S)
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ht, sum_const, nsmul_eq_mul,
        mul_one_div, div_self hn.ne', sub_self, add_zero, one_mul]

private theorem fiberTerm {m : ℝ} (hm : 0 < m) {a : ℕ} (ha : a = 1 ∨ a = 2) :
    negMulLog (a / m) = (a * log m - ((a : ℝ) - 1) * (2 * log 2)) * m⁻¹ := by
  rcases ha with rfl | rfl
  · rw [Nat.cast_one, negMulLog, log_div one_ne_zero hm.ne', log_one, div_eq_mul_inv]
    ring
  · rw [Nat.cast_ofNat, negMulLog, log_div (by norm_num) hm.ne', div_eq_mul_inv]
    ring

private theorem projectedEntropy {G : Finset (Finset ℕ)} {a : Finset ℕ → ℕ} {m : ℝ}
    (hm : 0 < m) (ha : ∀ S ∈ G, a S = 1 ∨ a S = 2) (ht : ∑ S ∈ G, (a S : ℝ) = m) :
    ∑ S ∈ G, negMulLog (a S / m) = log m - 2 * (1 - G.card / m) * log 2 := by
  calc
    _ = ∑ S ∈ G, ((a S * log m - ((a S : ℝ) - 1) * (2 * log 2)) * m⁻¹) :=
      sum_congr rfl fun S hS => fiberTerm hm (ha S hS)
    _ = _ := by
      rw [← sum_mul, sum_sub_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, ht,
        sum_const, nsmul_eq_mul, mul_one, div_eq_mul_inv, sub_mul, mul_assoc m,
        mul_comm (log m) m⁻¹, ← mul_assoc, mul_inv_cancel₀ hm.ne',
        mul_right_comm (m - _) _ m⁻¹, sub_mul, mul_inv_cancel₀ hm.ne']
      ring

private theorem joinTotal {U : Finset ℕ} {w : Finset ℕ → ℝ}
    (ht : ∑ S ∈ U.powerset, w S = 1) : ∑ S ∈ U.powerset, joinMass U w S = 1 := by
  unfold joinMass
  rw [sum_comm]
  calc
    _ = ∑ A ∈ U.powerset, ∑ B ∈ U.powerset, w A * w B := by
      refine sum_congr rfl fun A hA => ?_
      rw [sum_comm]
      refine sum_congr rfl fun B hB => ?_
      exact sum_ite_eq_of_mem U.powerset (A ∪ B) (fun _ => w A * w B)
        (mem_powerset.mpr (union_subset (mem_powerset.mp hA) (mem_powerset.mp hB)))
    _ = 1 := by simp only [← mul_sum, ht, mul_one]

private theorem joinUpper {U : Finset ℕ} {G : Finset (Finset ℕ)} {w : Finset ℕ → ℝ}
    (hg : G ⊆ U.powerset) (hn : 0 < (G.card : ℝ))
    (hu : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G)
    (hw : ∀ S, 0 ≤ w S) (ht : ∑ S ∈ U.powerset, w S = 1)
    (hz : ∀ S, S ∉ G → w S = 0) :
    shannon U (joinMass U w) ≤ log G.card := by
  have hq : ∀ S, 0 ≤ joinMass U w S := by
    intro S
    refine sum_nonneg fun A _ => sum_nonneg fun B _ => ?_
    split
    · exact mul_nonneg (hw A) (hw B)
    · exact le_rfl
  have hzero : ∀ S, S ∉ G → joinMass U w S = 0 := by
    intro S hS
    refine sum_eq_zero fun A _ => sum_eq_zero fun B _ => ?_
    split
    next he =>
      by_cases hA : A ∈ G
      · have hB : B ∉ G := fun hb => hS (he ▸ hu A hA B hb)
        rw [hz B hB, mul_zero]
      · rw [hz A hA, zero_mul]
    · rfl
  have ht' : ∑ S ∈ G, joinMass U w S = 1 :=
    (sum_subset hg (fun S _ hS => hzero S hS)).trans (joinTotal ht)
  unfold shannon
  refine le_trans (le_of_eq (sum_subset hg ?_).symm) (upper hn hq ht')
  intro S _ hS
  rw [hzero S hS, negMulLog_zero]

private theorem ruleOut (h : ChainLaw) {U : Finset ℕ} {G : Finset (Finset ℕ)}
    {a : Finset ℕ → ℕ} {m : ℝ}
    (hm : 6 ≤ m) (hn : 0 < (G.card : ℝ)) (hnm : (G.card : ℝ) ≤ m)
    (hg : G ⊆ U.powerset) (hu : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G)
    (ha : ∀ S ∈ G, a S = 1 ∨ a S = 2) (hz : ∀ S, S ∉ G → a S = 0)
    (ht : ∑ S ∈ G, (a S : ℝ) = m)
    (hx : ∀ x ∈ U, 3 * (∑ S ∈ U.powerset.filter (fun T => x ∈ T), (a S : ℝ)) ≤ m) :
    False := by
  have mp : 0 < m := by linarith
  let w := fun S => (a S : ℝ) / m
  have hw : ∀ S, 0 ≤ w S := fun S => div_nonneg (Nat.cast_nonneg _) mp.le
  have hwz : ∀ S, S ∉ G → w S = 0 := by
    intro S hS
    unfold w
    rw [hz S hS, Nat.cast_zero, zero_div]
  have hwt : ∑ S ∈ U.powerset, w S = 1 := by
    rw [← sum_subset hg (fun S _ hS => hwz S hS)]
    simp only [w, div_eq_mul_inv, ← sum_mul, ht, mul_inv_cancel₀ mp.ne']
  have hsmall : ∀ x ∈ U, ∑ S ∈ U.powerset.filter (fun T => x ∈ T), w S ≤ 1 / 3 := by
    intro x hxu
    simp only [w, div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ mp]
    linarith only [hx x hxu]
  have hl := (h U w hw hwt hsmall).trans (joinUpper hg hn hu hw hwt hwz)
  have he : shannon U w = log m - 2 * (1 - G.card / m) * log 2 := by
    unfold shannon
    refine (sum_subset hg ?_).symm.trans (projectedEntropy mp ha ht)
    intro S _ hS
    rw [hwz S hS, negMulLog_zero]
  rw [he] at hl
  exact (gap hm hn hnm).not_ge hl


private theorem six {F : Finset (Finset ℕ)} {p : ℕ}
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (he : 2 ≤ (F.biUnion id).card) (hp : p ∈ F.biUnion id)
    (hl : ∀ x ∈ (F.biUnion id).erase p, 3 * (F.filter (fun A => x ∈ A)).card < F.card) :
    6 ≤ F.card := by
  by_contra hm
  have hpos : 0 < ((F.biUnion id).erase p).card := by
    rw [card_erase_of_mem hp]
    omega
  obtain ⟨x, hx⟩ := card_pos.mp hpos
  obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp (mem_erase.mp hx).2
  change x ∈ A at hxA
  have hf : 0 < (F.filter (fun C => x ∈ C)).card :=
    card_pos.mpr ⟨A, mem_filter.mpr ⟨hA, hxA⟩⟩
  have hab : ∀ B ∈ F, ∀ y ∈ B, y ≠ p → ∀ C ∈ F, B ∪ C = B := by
    intro B hB y hy hne C hC
    have hyE : y ∈ (F.biUnion id).erase p :=
      mem_erase.mpr ⟨hne, mem_biUnion.mpr ⟨B, hB, hy⟩⟩
    have h1 : (F.filter (fun D => y ∈ D)).card ≤ 1 := by
      have := hl y hyE
      omega
    exact card_le_one.mp h1 _ (mem_filter.mpr ⟨hu B hB C hC, mem_union_left _ hy⟩)
      _ (mem_filter.mpr ⟨hB, hy⟩)
  have hs : F ⊆ insert A ({p} : Finset ℕ).powerset := by
    intro B hB
    by_cases hb : B ⊆ {p}
    · exact mem_insert_of_mem (mem_powerset.mpr hb)
    obtain ⟨y, hy, hne⟩ := not_subset.mp hb
    have hBA := hab B hB y hy (fun e => hne (mem_singleton.mpr e)) A hA
    rw [union_comm] at hBA
    exact mem_insert.mpr (Or.inl (hBA.symm.trans (hab A hA x hxA (mem_erase.mp hx).1 B hB)))
  have hb := (card_le_card hs).trans (card_insert_le _ _)
  rw [card_powerset, card_singleton, pow_one] at hb
  have := hl x hx
  omega

private theorem fibers {F : Finset (Finset ℕ)} {p : ℕ} {T : Finset ℕ}
    (ht : T ∈ F.image (fun A => A.erase p)) :
    (F.filter (fun A => A.erase p = T)).card = 1 ∨
    (F.filter (fun A => A.erase p = T)).card = 2 := by
  obtain ⟨A, hA, he⟩ := mem_image.mp ht
  have hp : 0 < (F.filter (fun B => B.erase p = T)).card :=
    card_pos.mpr ⟨A, mem_filter.mpr ⟨hA, he⟩⟩
  have hs : F.filter (fun B => B.erase p = T) ⊆ {T, insert p T} := by
    intro B hB
    have hBT := (mem_filter.mp hB).2
    by_cases hb : p ∈ B
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr
        ((insert_erase hb).symm.trans (congrArg (insert p) hBT))))
    · exact mem_insert.mpr (Or.inl ((erase_eq_of_notMem hb).symm.trans hBT))
  have hb := (card_le_card hs).trans (card_insert_le _ _)
  rw [card_singleton] at hb
  omega


private theorem sparseImpossible (h : ChainLaw) {F : Finset (Finset ℕ)} {p : ℕ}
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (he : 2 ≤ (F.biUnion id).card) (hp : p ∈ F.biUnion id)
    (hl : ∀ x ∈ (F.biUnion id).erase p, 3 * (F.filter (fun A => x ∈ A)).card < F.card) :
    False := by
  let U := (F.biUnion id).erase p
  let g := fun A : Finset ℕ => A.erase p
  let G := F.image g
  let a := fun T => (F.filter (fun A => g A = T)).card
  have hm := six hu he hp hl
  have hn : 0 < G.card := card_pos.mpr ((card_pos.mp (show 0 < F.card by omega)).image g)
  have hsub : ∀ A ∈ F, g A ∈ U.powerset := by
    intro A hA
    exact mem_powerset.mpr (erase_subset_erase p (fun _ hx => mem_biUnion.mpr ⟨A, hA, hx⟩))
  refine ruleOut h (U := U) (G := G) (a := a) (m := F.card)
    (by exact_mod_cast hm) (by exact_mod_cast hn)
    (by exact_mod_cast (show G.card ≤ F.card from card_image_le)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hT
    exact hsub A hA
  · intro S hS T hT
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hT
    refine mem_image.mpr ⟨A ∪ B, hu A hA B hB, ?_⟩
    ext x
    simp only [g, mem_erase, mem_union, and_or_left]
  · exact fun _ hT => fibers hT
  · intro T hT
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr
      (fun A hA heq => hT (mem_image.mpr ⟨A, hA, heq⟩)))
  · rw [← Nat.cast_sum]
    exact congrArg (fun k : ℕ => (k : ℝ)) (card_eq_sum_card_image g F).symm
  · intro x hx
    have hf : (F.filter (fun A => g A ∈ U.powerset.filter (fun T => x ∈ T))) =
        F.filter (fun A => x ∈ A) := by
      refine filter_congr fun A hA => ?_
      rw [mem_filter, and_iff_right (hsub A hA), mem_erase, and_iff_right (mem_erase.mp hx).1]
    unfold a
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, hf]
    exact_mod_cast (hl x hx).le

theorem secondLaw (h : ChainLaw) : SecondLaw := by
  intro F hu he
  let f := fun x : ℕ => (F.filter (fun A => x ∈ A)).card
  have hne : (F.biUnion id).Nonempty := card_pos.mp (by omega)
  obtain ⟨p, hp, hmax⟩ := exists_max_image _ f hne
  by_cases hex : ∃ x ∈ (F.biUnion id).erase p, F.card ≤ 3 * f x
  · obtain ⟨x, hx, hf⟩ := hex
    obtain ⟨hxp, hxE⟩ := mem_erase.mp hx
    refine ⟨{x, p}, ?_, card_pair_eq_two_iff.mpr hxp, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact hxE
      · exact (mem_singleton.mp hy).symm ▸ hp
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact hf
      · rw [mem_singleton.mp hy]
        exact hf.trans (Nat.mul_le_mul_left _ (hmax x hxE))
  · exact False.elim (sparseImpossible h hu he hp
      (fun x hx => lt_of_not_ge (fun hh => hex ⟨x, hx, hh⟩)))

end Nagel.Final
end

/-- The second frequency case of Nagel's conjecture. -/
theorem OMA.solution : OMA.R_arxiv_2412_03863_R4.H1 :=
  Nagel.Final.secondLaw (Nagel.Chain.chainLaw Nagel.Bin.binLaw)
