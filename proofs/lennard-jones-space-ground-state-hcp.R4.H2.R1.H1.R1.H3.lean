import OMAReductions.R_lennard_jones_space_ground_state_hcp_R4_H2_R1_H1_R1

-- Credit: @0thomas
/- A population-dependent three-point estimate. The positive definite
   part is a radial Fourier integral with an integer polynomial weight.
   The remaining charges on ordered edges pay for the off-diagonal
   terms of positive semidefinite angular kernels at each center. -/

/-
Adapted from Horacio Pérez-Sánchez, LJStability, commit 1e2843c5d662182b5df4431c06c3dc36ecf99358.
Source: https://github.com/hperez-ucam/lennard-jones-stability-lean
New certificates, generic shifted comparison and application by @0thomas.

MIT License

Copyright (c) 2026 Horacio Pérez-Sánchez

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

section

/-! Integer polynomials as lists (low degree first), with a kernel-computable positivity test. -/

namespace LJSpectrum

/- Value of the polynomial `l` at `x`. -/
def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: l, x => a + x * ev l x

def add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def smul (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (c * a) :: smul c p

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)

def pow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => mul p (pow p n)

@[simp] lemma ev_nil (x : ℝ) : ev [] x = 0 := rfl
@[simp] lemma ev_cons (a : ℤ) (l : List ℤ) (x : ℝ) : ev (a :: l) x = a + x * ev l x := rfl

@[simp] lemma ev_add (p q : List ℤ) (x : ℝ) : ev (add p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp only [add, ev_cons, ih]; push_cast; ring

@[simp] lemma ev_smul (c : ℤ) (p : List ℤ) (x : ℝ) : ev (smul c p) x = c * ev p x := by
  induction p with
  | nil => simp [smul]
  | cons a p ih => simp only [smul, ev_cons, ih]; push_cast; ring

@[simp] lemma ev_mul (p q : List ℤ) (x : ℝ) : ev (mul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [mul]
  | cons a p ih => simp only [mul, ev_add, ev_smul, ev_cons, ih]; push_cast; ring

@[simp] lemma ev_pow (p : List ℤ) (n : ℕ) (x : ℝ) : ev (pow p n) x = ev p x ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp only [pow, ev_mul, ih]; ring

def nonneg : List ℤ → Bool
  | [] => true
  | a :: l => decide (0 ≤ a) && nonneg l

lemma ev_nonneg {l : List ℤ} (h : nonneg l = true) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ ev l u := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [nonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : (0:ℝ) ≤ a := by exact_mod_cast h.1
    have h2 := ih h.2
    rw [ev_cons]; positivity

/- Homogeneous substitution `x = num/den`: returns `(den^len * p(num/den), den^len)`. -/
def hom (num den : List ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([], [1])
  | a :: l =>
    let r := hom num den l
    (add (smul a (mul den r.2)) (mul num r.1), mul den r.2)

lemma hom_spec (num den l : List ℤ) (u x : ℝ) (hx : ev num u = x * ev den u) :
    ev (hom num den l).2 u = ev den u ^ l.length ∧
    ev (hom num den l).1 u = ev den u ^ l.length * ev l x := by
  induction l with
  | nil => simp [hom]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · simp only [hom, ev_mul, h1, List.length_cons]; ring
    · simp only [hom, ev_add, ev_smul, ev_mul, h1, h2, hx, ev_cons, List.length_cons]; ring

/- Is `p ≥ 0` on `[A/C, B/E)` (with `E = 0` meaning `+∞`)?  Sufficient test. -/
def testIv (p : List ℤ) (A C B E : ℤ) : Bool := nonneg (hom [A, B] [C, E] p).1

lemma testIv_sound {p : List ℤ} {A C B E : ℤ} (h : testIv p A C B E = true)
    (hC : 0 < C) (hE : 0 ≤ E) {x : ℝ} (hA : (A:ℝ) ≤ x * C) (hB : x * E < B) : 0 ≤ ev p x := by
  have hd : (0:ℝ) < B - x * E := by linarith
  set u : ℝ := (x * C - A) / (B - x * E) with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hd.le
  have hue : u * (B - x * E) = x * C - A := div_mul_cancel₀ _ hd.ne'
  have hx : ev [A, B] u = x * ev [C, E] u := by
    simp only [ev_cons, ev_nil]; linarith
  have hC' : (0:ℝ) < C := by exact_mod_cast hC
  have hE' : (0:ℝ) ≤ E := by exact_mod_cast hE
  have hden : 0 < ev [C, E] u := by simp only [ev_cons, ev_nil]; nlinarith [mul_nonneg hu0 hE']
  have h1 := ev_nonneg h hu0
  rw [(hom_spec _ _ p u x hx).2] at h1
  exact nonneg_of_mul_nonneg_right h1 (pow_pos hden _)

/- `p ≥ 0` on `[A/C, ∞)`, cutting at the listed points `B/E`. -/
def check (p : List ℤ) (A C : ℤ) : List (ℤ × ℤ) → Bool
  | [] => decide (0 < C) && testIv p A C 1 0
  | (B, E) :: l => decide (0 < C) && decide (0 < E) && testIv p A C B E && check p B E l

theorem check_sound {p : List ℤ} {cuts : List (ℤ × ℤ)} {A C : ℤ} (h : check p A C cuts = true)
    {x : ℝ} (hA : (A:ℝ) ≤ x * C) : 0 ≤ ev p x := by
  induction cuts generalizing A C with
  | nil =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact testIv_sound h.2 h.1 le_rfl hA (by simp)
  | cons be l ih =>
    obtain ⟨B, E⟩ := be
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hC, hE⟩, ht⟩, hr⟩ := h
    by_cases hx : x * E < B
    · exact testIv_sound ht hC hE.le hA hx
    · exact ih hr (not_lt.1 hx)

end LJSpectrum

namespace LJSpectrum

/- `(S_m, C_m)` as polynomials in `Y = r²`, where `(1 + i r)^m = C_m + i r S_m`. -/
def SC : ℕ → List ℤ × List ℤ
  | 0 => ([], [1])
  | m + 1 => let t := SC m; (add t.1 t.2, add t.2 (0 :: smul (-1) t.1))

def fact : ℕ → ℤ
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def sumG : List ℤ → ℕ → List ℤ
  | [], _ => []
  | a :: l, n => add (smul (a * fact (n + 1)) (mul (SC (n + 2)).1 (pow [1, 1] l.length)))
      (sumG l (n + 1))

def orig : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: l, n => a * fact (n + 2) + orig l (n + 1)

end LJSpectrum

open MeasureTheory Set Real
open scoped RealInnerProductSpace

namespace LJSpectrum

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/- Integral in the plane orthogonal to the axis, in polar coordinates. -/
lemma plane_integral (W : ℝ → ℝ) (hW : Continuous W)
    (hi : IntegrableOn (fun k => k * W k) (Ioi 0)) {z : ℝ} (hz : z ≠ 0) :
    ∫ w : E2, W (√(z ^ 2 + ‖w‖ ^ 2)) = 2 * π * ∫ k in Ioi |z|, k * W k := by
  have h1 := integral_fun_norm_addHaar (volume : Measure E2) (fun ρ => W (√(z ^ 2 + ρ ^ 2)))
  rw [h1]
  have hball : (volume : Measure E2).real (Metric.ball 0 1) = π := by
    simp [Measure.real, EuclideanSpace.volume_ball_fin_two, Real.pi_pos.le]
  have hpos : ∀ ρ : ℝ, 0 < z ^ 2 + ρ ^ 2 := fun ρ => by positivity
  have hsub : ∫ ρ in Ioi (0:ℝ), ρ * W (√(z ^ 2 + ρ ^ 2)) = ∫ k in Ioi |z|, k * W k := by
    have hD : ∀ ρ : ℝ, HasDerivAt (fun ρ => √(z ^ 2 + ρ ^ 2)) (ρ / √(z ^ 2 + ρ ^ 2)) ρ := by
      intro ρ
      have h : HasDerivAt (fun ρ : ℝ => z ^ 2 + ρ ^ 2) (2 * ρ) ρ := by
        simpa using (hasDerivAt_pow 2 ρ).const_add (z ^ 2)
      have := h.sqrt (hpos ρ).ne'
      convert this using 1
      field_simp
    have hd : ∀ ρ ∈ Ioi (0:ℝ), HasDerivWithinAt (fun ρ => √(z ^ 2 + ρ ^ 2))
        (ρ / √(z ^ 2 + ρ ^ 2)) (Ioi ρ) ρ := fun ρ _ => (hD ρ).hasDerivWithinAt
    have hcont : Continuous (fun ρ : ℝ => √(z ^ 2 + ρ ^ 2)) := by fun_prop
    have htend : Filter.Tendsto (fun ρ : ℝ => √(z ^ 2 + ρ ^ 2)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (f := fun ρ => ρ) (fun ρ => ?_) Filter.tendsto_id
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg z])
    have hmem : (fun ρ : ℝ => √(z ^ 2 + ρ ^ 2)) '' Ici 0 ⊆ Ici |z| := by
      rintro _ ⟨ρ, _, rfl⟩
      exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg ρ])
    have hz0 : √(z ^ 2 + (0:ℝ) ^ 2) = |z| := by simp [Real.sqrt_sq_eq_abs]
    have key := integral_comp_mul_deriv_Ioi (a := 0) (g := fun k => k * W k)
      (f := fun ρ : ℝ => √(z ^ 2 + ρ ^ 2)) (f' := fun ρ => ρ / √(z ^ 2 + ρ ^ 2))
      hcont.continuousOn htend hd (by fun_prop) ?_ ?_
    · rw [hz0] at key
      rw [← key]
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
      have : √(z ^ 2 + ρ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hpos ρ)).ne'
      simp only [Function.comp]
      field_simp
    · refine IntegrableOn.mono_set ?_ hmem
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact hi.mono_set (Ioi_subset_Ioi (abs_nonneg z))
    · rw [integrableOn_Ici_iff_integrableOn_Ioi]
      have hinj : InjOn (fun ρ : ℝ => √(z ^ 2 + ρ ^ 2)) (Ioi 0) := by
        intro a ha b hb hab
        have h2 := (Real.sqrt_inj (hpos a).le (hpos b).le).1 hab
        exact (pow_left_inj₀ (le_of_lt ha) (le_of_lt hb) two_ne_zero).1 (by linarith)
      have hd' : ∀ ρ ∈ Ioi (0:ℝ), HasDerivWithinAt (fun ρ => √(z ^ 2 + ρ ^ 2))
          (ρ / √(z ^ 2 + ρ ^ 2)) (Ioi 0) ρ := fun ρ _ =>
        (hD ρ).hasDerivWithinAt
      have himg : (fun ρ : ℝ => √(z ^ 2 + ρ ^ 2)) '' Ioi 0 ⊆ Ioi 0 := by
        rintro _ ⟨ρ, _, rfl⟩; exact Real.sqrt_pos.2 (hpos ρ)
      have := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd' hinj
        (fun k => k * W k)).1 (hi.mono_set himg)
      refine this.congr_fun (fun ρ hρ => ?_) measurableSet_Ioi
      have h0 : 0 ≤ ρ / √(z ^ 2 + ρ ^ 2) := div_nonneg (le_of_lt hρ) (Real.sqrt_nonneg _)
      simp only [abs_of_nonneg h0, smul_eq_mul, Function.comp]
      ring
  simp only [finrank_euclideanSpace, Fintype.card_fin, hball, smul_eq_mul, nsmul_eq_mul]
  norm_num
  rw [hsub]; ring

/- Split of `E3` into the first axis and the orthogonal plane. -/
noncomputable def split : E3 ≃ᵐ ℝ × E2 :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

lemma split_preserving : MeasurePreserving split (volume : Measure E3) volume := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  exact (((MeasurePreserving.id volume).prod h3).comp h2).comp h1

lemma split_fst (ξ : E3) : (split ξ).1 = ξ 0 := rfl

lemma split_norm (ξ : E3) : √((split ξ).1 ^ 2 + ‖(split ξ).2‖ ^ 2) = ‖ξ‖ := by
  have h : ‖(split ξ).2‖ ^ 2 = ξ 1 ^ 2 + ξ 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rfl
  rw [split_fst, h, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  congr 1; ring

/- Rotation to the first axis. -/
lemma rotate (W : ℝ → ℝ) (x : E3) :
    ∫ ξ : E3, W ‖ξ‖ * cos ⟪x, ξ⟫ = ∫ ξ : E3, W ‖ξ‖ * cos (‖x‖ * ξ 0) := by
  set e : E3 := ‖x‖ • EuclideanSpace.single 0 1 with he
  have hn : ‖e‖ = ‖x‖ := by simp [he, norm_smul]
  set T := Submodule.reflection (ℝ ∙ (e - x))ᗮ with hT
  have hTe : T e = x := Submodule.reflection_sub hn
  rw [← T.measurePreserving.integral_comp' (f := T.toHomeomorph.toMeasurableEquiv)
    (g := fun ξ : E3 => W ‖ξ‖ * cos ⟪x, ξ⟫)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have h1 : ⟪x, T ξ⟫ = ‖x‖ * ξ 0 := by
    conv_lhs => rw [← hTe]
    rw [T.inner_map_map, he, inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  have h2 : (T.toHomeomorph.toMeasurableEquiv) ξ = T ξ := rfl
  simp only [h2, T.norm_map, h1]

lemma slab_cos {r : ℝ} (hr : r ≠ 0) {k : ℝ} (hk : 0 < k) :
    ∫ z, (Ioo (-k) k).indicator (fun z => cos (r * z)) z = 2 * sin (r * k) / r := by
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_mul_left (fun z => cos z) hr, integral_cos]
  simp only [mul_neg, sin_neg, smul_eq_mul]
  field_simp; ring

theorem radial_fourier (W : ℝ → ℝ) (hW : Continuous W)
    (h1 : IntegrableOn (fun k => k * W k) (Ioi 0))
    (h2 : IntegrableOn (fun k => k ^ 2 * W k) (Ioi 0)) {x : E3} (hx : x ≠ 0) :
    ∫ ξ : E3, W ‖ξ‖ * cos ⟪x, ξ⟫
      = 4 * π / ‖x‖ * ∫ k in Ioi 0, k * sin (‖x‖ * k) * W k := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [rotate]
  set r := ‖x‖
  -- pass to the product
  let F : ℝ × E2 → ℝ := fun p => W (√(p.1 ^ 2 + ‖p.2‖ ^ 2)) * cos (r * p.1)
  have hF : ∀ ξ : E3, F (split ξ) = W ‖ξ‖ * cos (r * ξ 0) := fun ξ => by
    simp only [F, split_norm]; rfl
  have hWint : Integrable (fun ξ : E3 => W ‖ξ‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure E3)]
    simpa using h2
  have hI3 : Integrable (fun ξ : E3 => W ‖ξ‖ * cos (r * ξ 0)) := by
    refine hWint.mul_bdd (c := 1) ?_ ?_
    · exact (by fun_prop : Continuous fun ξ : E3 => cos (r * ξ 0)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ => by simpa using abs_cos_le_one _
  have hFi : Integrable F (volume.prod volume) := by
    have := (split_preserving.integrable_comp_emb split.measurableEmbedding (g := F)).1
      (by simpa only [Function.comp_def, hF] using hI3)
    exact this
  have e1 : ∫ ξ : E3, W ‖ξ‖ * cos (r * ξ 0) = ∫ p, F p ∂(volume.prod volume) := by
    rw [← integral_congr_ae (Filter.Eventually.of_forall hF)]
    exact split_preserving.integral_comp' F
  rw [e1, integral_prod F hFi]
  -- inner plane integral
  let G : ℝ → ℝ → ℝ := fun z k => (Ioo (-k) k).indicator (fun z => cos (r * z)) z * (k * W k)
  have e2 : ∀ᵐ z : ℝ, ∫ w : E2, F (z, w) = 2 * π * ∫ k in Ioi 0, G z k := by
    have : ∀ᵐ z : ℝ, z ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with z hz
    simp only [F]
    rw [integral_mul_const, plane_integral W hW h1 hz]
    have : ∫ k in Ioi 0, G z k = ∫ k in Ioi |z|, cos (r * z) * (k * W k) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      congr 1; ext k
      by_cases hk : |z| < k
      · have h0 : 0 < k := (abs_nonneg z).trans_lt hk
        have hm : z ∈ Ioo (-k) k := abs_lt.1 hk
        simp [G, hk, h0, hm]
      · have hm : z ∉ Ioo (-k) k := fun h => hk (abs_lt.2 h)
        have h0 : G z k = 0 := by simp only [G, indicator_of_notMem hm, zero_mul]
        simp [h0, hk, indicator]
    rw [this, integral_const_mul]; ring
  rw [integral_congr_ae e2, integral_const_mul]
  have hGi : Integrable (Function.uncurry G) (volume.prod (volume.restrict (Ioi 0))) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry G)
        (volume.prod (volume.restrict (Ioi 0))) := by
      have hs : MeasurableSet {p : ℝ × ℝ | -p.2 < p.1 ∧ p.1 < p.2} :=
        (measurableSet_lt (measurable_snd.neg) measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_snd)
      have : Function.uncurry G = {p : ℝ × ℝ | -p.2 < p.1 ∧ p.1 < p.2}.indicator
          (fun p => cos (r * p.1) * (p.2 * W p.2)) := by
        ext ⟨z, k⟩
        by_cases h : -k < z ∧ z < k <;> simp [G, indicator, h]
      rw [this]
      exact ((by fun_prop : Continuous fun p : ℝ × ℝ =>
        cos (r * p.1) * (p.2 * W p.2)).measurable.indicator hs).aestronglyMeasurable
    rw [integrable_prod_iff' hmeas]
    have hb : ∀ k : ℝ, Integrable (fun z => (Ioo (-k) k).indicator (fun z => cos (r * z)) z) := by
      intro k
      rw [integrable_indicator_iff measurableSet_Ioo]
      exact ((by fun_prop : Continuous fun z => cos (r * z)).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    refine ⟨Filter.Eventually.of_forall fun k => (hb k).mul_const (k * W k), ?_⟩
    refine Integrable.mono' (g := fun k => 2 * ‖k ^ 2 * W k‖) (h2.norm.const_mul 2)
      hmeas.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk : 0 < k := hk
    have hle : ∫ z, ‖(Ioo (-k) k).indicator (fun z => cos (r * z)) z‖ ≤ 2 * k := by
      calc _ ≤ ∫ z, (Ioo (-k) k).indicator (fun _ => (1:ℝ)) z := by
            refine integral_mono (hb k).norm ?_ fun z => ?_
            · exact (integrable_indicator_iff measurableSet_Ioo).2 (by simp)
            · by_cases h : z ∈ Ioo (-k) k <;> simp [indicator, h, abs_cos_le_one]
        _ = 2 * k := by
            rw [integral_indicator measurableSet_Ioo]; simp [hk.le]; ring
    have hn : (0:ℝ) ≤ ∫ z, ‖(Ioo (-k) k).indicator (fun z => cos (r * z)) z‖ :=
      integral_nonneg fun _ => norm_nonneg _
    simp only [Function.uncurry, G, norm_mul, integral_mul_const]
    have hkn : ‖k‖ = k := Real.norm_of_nonneg hk.le
    simp only [norm_norm, norm_pow, hkn, Real.norm_of_nonneg hn]
    nlinarith [mul_le_mul_of_nonneg_right hle (mul_nonneg hk.le (norm_nonneg (W k)))]
  rw [integral_integral_swap hGi, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun k hk => ?_
  simp only [G]
  rw [integral_mul_const, slab_cos hr hk]
  field_simp; ring

end LJSpectrum

/-! Radial integrals `∫ κ^n e^{-κ} sin(rκ)` and the closed form of the transform. -/

open MeasureTheory Set Real

namespace LJSpectrum

/- `∫₀^∞ κ^n e^{-κ}·(cos, sin)(rκ)`. -/
noncomputable def Jc (r : ℝ) (n : ℕ) : ℝ := ∫ k in Ioi 0, k ^ n * exp (-k) * cos (r * k)
noncomputable def Js (r : ℝ) (n : ℕ) : ℝ := ∫ k in Ioi 0, k ^ n * exp (-k) * sin (r * k)

lemma int_pow_exp (n : ℕ) : IntegrableOn (fun k : ℝ => k ^ n * exp (-k)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := n + 1) (by positivity)
  refine h.congr_fun (fun k _ => ?_) measurableSet_Ioi
  simp [mul_comm]

lemma int_pow_exp_bdd (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    IntegrableOn (fun k : ℝ => k ^ n * exp (-k) * f k) (Ioi 0) :=
  (int_pow_exp n).mul_bdd (c := 1) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa using hb x)

lemma ic (r : ℝ) (n : ℕ) : IntegrableOn (fun k : ℝ => k ^ n * exp (-k) * cos (r * k)) (Ioi 0) :=
  int_pow_exp_bdd n (by fun_prop) fun _ => abs_cos_le_one _
lemma is (r : ℝ) (n : ℕ) : IntegrableOn (fun k : ℝ => k ^ n * exp (-k) * sin (r * k)) (Ioi 0) :=
  int_pow_exp_bdd n (by fun_prop) fun _ => abs_sin_le_one _

lemma tend0 (n : ℕ) {f : ℝ → ℝ} (hb : ∀ x, |f x| ≤ 1) :
    Filter.Tendsto (fun k : ℝ => k ^ n * exp (-k) * f k) Filter.atTop (nhds 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  refine squeeze_zero_norm' ?_ h
  filter_upwards [Filter.eventually_ge_atTop 0] with k hk
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (hb k)

/- Integration by parts, cosine: `J_c(n+1) = (n+1) J_c(n) - r J_s(n+1)`; same for the sine. -/
lemma stepc (r : ℝ) (n : ℕ) : Jc r (n + 1) = (n + 1) * Jc r n - r * Js r (n + 1) := by
  have hd : ∀ k ∈ Ici (0:ℝ), HasDerivAt (fun k : ℝ => k ^ (n + 1) * exp (-k) * cos (r * k))
      ((n + 1) * (k ^ n * exp (-k) * cos (r * k)) - k ^ (n + 1) * exp (-k) * cos (r * k)
        - r * (k ^ (n + 1) * exp (-k) * sin (r * k))) k := by
    intro k _
    have h1 := hasDerivAt_pow (n + 1) k
    have h2 : HasDerivAt (fun k : ℝ => exp (-k)) (-exp (-k)) k := by
      simpa using (hasDerivAt_neg k).exp
    have h3 : HasDerivAt (fun k : ℝ => cos (r * k)) (-sin (r * k) * r) k := by
      simpa using ((hasDerivAt_id k).const_mul r).cos
    convert (h1.mul h2).mul h3 using 1 <;> try rfl
    simp only [Pi.mul_apply, Nat.add_sub_cancel]
    push_cast; ring
  have hi := (((ic r n).const_mul (n + 1 : ℝ)).sub (ic r (n + 1))).sub ((is r (n + 1)).const_mul r)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi (tend0 (n + 1) fun _ => abs_cos_le_one _)
  rw [integral_sub, integral_sub, integral_const_mul, integral_const_mul] at h
  · simp only [Jc, Js]; simp at h; linarith
  · exact (ic r n).const_mul _
  · exact ic r (n + 1)
  · exact ((ic r n).const_mul _).sub (ic r (n + 1))
  · exact (is r (n + 1)).const_mul _

lemma steps (r : ℝ) (n : ℕ) : Js r (n + 1) = (n + 1) * Js r n + r * Jc r (n + 1) := by
  have hd : ∀ k ∈ Ici (0:ℝ), HasDerivAt (fun k : ℝ => k ^ (n + 1) * exp (-k) * sin (r * k))
      ((n + 1) * (k ^ n * exp (-k) * sin (r * k)) - k ^ (n + 1) * exp (-k) * sin (r * k)
        + r * (k ^ (n + 1) * exp (-k) * cos (r * k))) k := by
    intro k _
    have h1 := hasDerivAt_pow (n + 1) k
    have h2 : HasDerivAt (fun k : ℝ => exp (-k)) (-exp (-k)) k := by
      simpa using (hasDerivAt_neg k).exp
    have h3 : HasDerivAt (fun k : ℝ => sin (r * k)) (cos (r * k) * r) k := by
      simpa using ((hasDerivAt_id k).const_mul r).sin
    convert (h1.mul h2).mul h3 using 1 <;> try rfl
    simp only [Pi.mul_apply, Nat.add_sub_cancel]
    push_cast; ring
  have hi := (((is r n).const_mul (n + 1 : ℝ)).sub (is r (n + 1))).add ((ic r (n + 1)).const_mul r)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi (tend0 (n + 1) fun _ => abs_sin_le_one _)
  rw [integral_add, integral_sub, integral_const_mul, integral_const_mul] at h
  · simp only [Jc, Js]; simp at h; linarith
  · exact (is r n).const_mul _
  · exact is r (n + 1)
  · exact ((is r n).const_mul _).sub (is r (n + 1))
  · exact (ic r (n + 1)).const_mul _

lemma base (r : ℝ) : Jc r 0 = 1 / (1 + r ^ 2) ∧ Js r 0 = r / (1 + r ^ 2) := by
  have hd1 : ∀ k ∈ Ici (0:ℝ), HasDerivAt (fun k : ℝ => k ^ 0 * exp (-k) * cos (r * k))
      (-(k ^ 0 * exp (-k) * cos (r * k)) - r * (k ^ 0 * exp (-k) * sin (r * k))) k := by
    intro k _
    have h2 : HasDerivAt (fun k : ℝ => exp (-k)) (-exp (-k)) k := by
      simpa using (hasDerivAt_neg k).exp
    have h3 : HasDerivAt (fun k : ℝ => cos (r * k)) (-sin (r * k) * r) k := by
      simpa using ((hasDerivAt_id k).const_mul r).cos
    simp only [pow_zero, one_mul]
    convert h2.mul h3 using 1 <;> first | rfl | ring
  have hd2 : ∀ k ∈ Ici (0:ℝ), HasDerivAt (fun k : ℝ => k ^ 0 * exp (-k) * sin (r * k))
      (-(k ^ 0 * exp (-k) * sin (r * k)) + r * (k ^ 0 * exp (-k) * cos (r * k))) k := by
    intro k _
    have h2 : HasDerivAt (fun k : ℝ => exp (-k)) (-exp (-k)) k := by
      simpa using (hasDerivAt_neg k).exp
    have h3 : HasDerivAt (fun k : ℝ => sin (r * k)) (cos (r * k) * r) k := by
      simpa using ((hasDerivAt_id k).const_mul r).sin
    simp only [pow_zero, one_mul]
    convert h2.mul h3 using 1 <;> first | rfl | ring
  have e1 := integral_Ioi_of_hasDerivAt_of_tendsto' hd1 ((ic r 0).neg.sub ((is r 0).const_mul r))
    (tend0 0 fun _ => abs_cos_le_one _)
  have e2 := integral_Ioi_of_hasDerivAt_of_tendsto' hd2 ((is r 0).neg.add ((ic r 0).const_mul r))
    (tend0 0 fun _ => abs_sin_le_one _)
  have n1 : IntegrableOn (fun k : ℝ => -(k ^ 0 * exp (-k) * cos (r * k))) (Ioi 0) := (ic r 0).neg
  have n2 : IntegrableOn (fun k : ℝ => -(k ^ 0 * exp (-k) * sin (r * k))) (Ioi 0) := (is r 0).neg
  rw [integral_sub n1 ((is r 0).const_mul r), integral_neg, integral_const_mul] at e1
  rw [integral_add n2 ((ic r 0).const_mul r), integral_neg, integral_const_mul] at e2
  change -Jc r 0 - r * Js r 0 = _ at e1
  change -Js r 0 + r * Jc r 0 = _ at e2
  simp at e1 e2
  have hp : (1 + r ^ 2) ≠ 0 := by positivity
  constructor
  · rw [eq_div_iff hp]; linear_combination (-1 : ℝ) * e1 + r * e2
  · rw [eq_div_iff hp]; linear_combination (-r) * e1 - e2

/- Closed form of the moments through the polynomials `SC`. -/
lemma closed (r : ℝ) (n : ℕ) :
    Jc r n * (1 + r ^ 2) ^ (n + 1) = fact n * ev (SC (n + 1)).2 (r ^ 2) ∧
    Js r n * (1 + r ^ 2) ^ (n + 1) = fact n * (r * ev (SC (n + 1)).1 (r ^ 2)) := by
  have hp : (1 + r ^ 2) ≠ 0 := by positivity
  induction n with
  | zero =>
    obtain ⟨h1, h2⟩ := base r
    rw [h1, h2]
    constructor <;> simp [SC, fact, add, smul] <;> field_simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have sc := stepc r n
    have ss := steps r n
    have a1 : Jc r (n + 1) * (1 + r ^ 2) = (n + 1) * (Jc r n - r * Js r n) := by
      linear_combination sc - r * ss
    have a2 : Js r (n + 1) * (1 + r ^ 2) = (n + 1) * (Js r n + r * Jc r n) := by
      linear_combination ss + r * sc
    have e1 : ev (SC (n + 2)).2 (r ^ 2) = ev (SC (n + 1)).2 (r ^ 2)
        - r ^ 2 * ev (SC (n + 1)).1 (r ^ 2) := by
      rw [SC]; simp only [ev_add, ev_cons, ev_smul]; push_cast; ring
    have e2 : ev (SC (n + 2)).1 (r ^ 2) = ev (SC (n + 1)).1 (r ^ 2)
        + ev (SC (n + 1)).2 (r ^ 2) := by
      rw [SC]; simp only [ev_add]
    have f : (fact (n + 1) : ℝ) = (n + 1) * fact n := by simp [fact]
    constructor
    · rw [e1, f]
      linear_combination (1 + r ^ 2) ^ (n + 1) * a1 + (n + 1) * h1 - (n + 1) * r * h2
    · rw [e2, f]
      linear_combination (1 + r ^ 2) ^ (n + 1) * a2 + (n + 1) * h2 + (n + 1) * r * h1

lemma moment0 (n : ℕ) : ∫ k in Ioi (0:ℝ), k ^ n * exp (-k) = fact n := by
  have h := (closed 0 n).1
  have hs : ∀ m, ev (SC m).2 0 = 1 := by
    intro m
    induction m with
    | zero => simp [SC]
    | succ m ih => rw [SC]; simp [ih]
  simpa [Jc, hs] using h

end LJSpectrum

open MeasureTheory Set Real
open scoped RealInnerProductSpace

namespace LJSpectrum

/- Lennard-Jones potential, minimum `-1` at `r = 1`. -/
noncomputable def V (r : ℝ) : ℝ := 1 / r ^ 12 - 2 / r ^ 6

lemma ev_continuous (l : List ℤ) : Continuous (ev l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact continuous_const.add (continuous_id.mul ih)

/- `G(l, n, r) = ∑ a_j (n+j+1)! S_{n+j+2}(r²)/(1+r²)^{n+j+2}`, in integral form. -/
lemma int_list (l : List ℤ) (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    IntegrableOn (fun k : ℝ => k ^ n * ev l k * exp (-k) * f k) (Ioi 0) := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    have h1 := (int_pow_exp_bdd n hf hb).const_mul (a : ℝ)
    have h2 : IntegrableOn (fun k : ℝ => (a : ℝ) * (k ^ n * exp (-k) * f k)
        + k ^ (n + 1) * ev l k * exp (-k) * f k) (Ioi 0) := Integrable.add h1 (ih (n + 1))
    refine h2.congr_fun (fun k _ => ?_) measurableSet_Ioi
    simp only [ev_cons]; ring

lemma sin_list (r : ℝ) (l : List ℤ) (n : ℕ) :
    (∫ k in Ioi 0, k ^ (n + 1) * ev l k * exp (-k) * sin (r * k)) * (1 + r ^ 2) ^ (n + l.length + 1)
      = r * ev (sumG l n) (r ^ 2) := by
  induction l generalizing n with
  | nil => simp [sumG]
  | cons a l ih =>
    have hs : ∀ m, Integrable (fun k => k ^ m * ev l k * exp (-k) * sin (r * k))
        (volume.restrict (Ioi 0)) := fun m => int_list l m (by fun_prop) fun _ => abs_sin_le_one _
    have e : ∫ k in Ioi 0, k ^ (n + 1) * ev (a :: l) k * exp (-k) * sin (r * k)
        = a * Js r (n + 1) + ∫ k in Ioi 0, k ^ (n + 1 + 1) * ev l k * exp (-k) * sin (r * k) := by
      rw [Js, ← integral_const_mul, ← integral_add ((is r (n + 1)).const_mul _) (hs _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      simp only [ev_cons]; ring
    have h1 := (closed r (n + 1)).2
    have h2 := ih (n + 1)
    have hp : ev [1, 1] (r ^ 2) = 1 + r ^ 2 := by simp
    rw [e, sumG]
    simp only [ev_add, ev_smul, ev_mul, ev_pow, hp, List.length_cons]
    push_cast
    have x1 : (1 + r ^ 2) ^ (n + (l.length + 1) + 1)
        = (1 + r ^ 2) ^ (n + 1 + 1) * (1 + r ^ 2) ^ l.length := by ring
    have x2 : (1 + r ^ 2) ^ (n + (l.length + 1) + 1)
        = (1 + r ^ 2) ^ (n + 1 + l.length + 1) := by ring
    rw [add_mul]
    nth_rewrite 1 [x1]
    rw [x2, h2]
    linear_combination (a : ℝ) * (1 + r ^ 2) ^ l.length * h1

lemma orig_list (l : List ℤ) (n : ℕ) :
    ∫ k in Ioi (0:ℝ), k ^ (n + 2) * ev l k * exp (-k) = orig l n := by
  induction l generalizing n with
  | nil => simp [orig]
  | cons a l ih =>
    have hs : Integrable (fun k => k ^ (n + 1 + 2) * ev l k * exp (-k))
        (volume.restrict (Ioi 0)) := by
      have h : IntegrableOn (fun k => k ^ (n + 1 + 2) * ev l k * exp (-k)) (Ioi 0) := by
        simpa using int_list l (n + 1 + 2) (f := fun _ => 1) continuous_const (by simp)
      exact h
    rw [orig]; push_cast
    rw [← ih (n + 1), ← moment0, ← integral_const_mul,
      ← integral_add ((int_pow_exp (n + 2)).const_mul _) hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp only [ev_cons]; ring

end LJSpectrum
end

/-
Adapted from Horacio Pérez-Sánchez, LJStability, commit 1e2843c5d662182b5df4431c06c3dc36ecf99358.
Source: https://github.com/hperez-ucam/lennard-jones-stability-lean
New certificates, generic shifted comparison and application by @0thomas.

MIT License

Copyright (c) 2026 Horacio Pérez-Sánchez

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

section
open MeasureTheory Set Real
open scoped RealInnerProductSpace
namespace LJSpectrum

/- Kernel polynomial, in increasing order of degree. -/
def qc (p : List ℤ) := 0 :: 0 :: p

/- After clearing denominators the required comparison is a polynomial
    in the square of the radius. The allowed additive slack is Z/D. -/
def comparison (p : List ℤ) (A C D Z : ℤ) : List ℤ :=
  add (mul [D*C^12, 0, 0, -2*D*C^6*A^6, 0, 0, Z*A^12]
           (pow [1, 1] ((qc p).length + 1)))
      (smul (-A^12) (mul [0, 0, 0, 0, 0, 0, 1] (sumG (qc p) 0)))

variable (p : List ℤ)

noncomputable def W (k : ℝ) : ℝ := ev (qc p) k * exp (-k)

lemma W_continuous : Continuous (W p) := by
  unfold W; exact (ev_continuous _).mul (by fun_prop)

lemma W_nonneg (hp : ∀ {k : ℝ}, 0 ≤ k → 0 ≤ ev p k) {k : ℝ} (hk : 0 ≤ k) : 0 ≤ W p k := by
  have h : ev (qc p) k = k ^ 2 * ev p k := by simp [qc]; ring
  unfold W; rw [h]
  have := hp hk
  positivity

lemma W_int (m : ℕ) : IntegrableOn (fun k => k ^ m * W p k) (Ioi 0) := by
  refine (int_list (qc p) m (f := fun _ => 1) continuous_const (by simp)).congr_fun
    (fun k _ => ?_) measurableSet_Ioi
  simp only [W]; ring

/- The positive-definite function. -/
noncomputable def H (x : E3) : ℝ := ∫ ξ : E3, W p ‖ξ‖ * cos ⟪x, ξ⟫

lemma W_integrable : Integrable (fun ξ : E3 => W p ‖ξ‖) := by
  rw [integrable_fun_norm_addHaar (volume : Measure E3)]
  simpa using W_int p 2

lemma H_zero : H p 0 = 4 * π * orig (qc p) 0 := by
  have h := integral_fun_norm_addHaar (volume : Measure E3) (W p)
  have hb : (volume : Measure E3).real (Metric.ball 0 1) = π * 4 / 3 := by
    simp [Measure.real, EuclideanSpace.volume_ball_fin_three]
    positivity
  have hm := orig_list (qc p) 0
  simp only [H, inner_zero_left, cos_zero, mul_one]
  rw [h, hb]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  have : ∫ y in Ioi (0:ℝ), y ^ (3 - 1) * W p y = orig (qc p) 0 := by
    rw [← hm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp only [W]; ring
  rw [this]; push_cast; ring

lemma H_integrable (x : E3) : Integrable (fun ξ : E3 => W p ‖ξ‖ * cos ⟪x, ξ⟫) :=
  (W_integrable p).mul_bdd (c := 1)
    (by fun_prop : Continuous fun ξ : E3 => cos ⟪x, ξ⟫).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => by simpa using abs_cos_le_one _)

/- `H` is positive definite. -/
lemma H_posdef (hp : ∀ {k : ℝ}, 0 ≤ k → 0 ≤ ev p k) {N : ℕ} (y : Fin N → E3) : 0 ≤ ∑ i, ∑ j, H p (y i - y j) := by
  have e : ∑ i, ∑ j, H p (y i - y j)
      = ∫ ξ : E3, W p ‖ξ‖ * ((∑ i, cos ⟪y i, ξ⟫) ^ 2 + (∑ i, sin ⟪y i, ξ⟫) ^ 2) := by
    simp only [H]
    have h1 : ∀ i, ∑ j, ∫ ξ : E3, W p ‖ξ‖ * cos ⟪y i - y j, ξ⟫
        = ∫ ξ : E3, ∑ j, W p ‖ξ‖ * cos ⟪y i - y j, ξ⟫ := fun i =>
      (integral_finsetSum _ fun j _ => H_integrable p (y i - y j)).symm
    simp_rw [h1]
    rw [← integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => H_integrable p (y i - y j)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [inner_sub_left, cos_sub, ← Finset.mul_sum, Finset.sum_add_distrib, sq,
      Finset.sum_mul_sum]
  rw [e]
  exact integral_nonneg fun ξ => mul_nonneg (W_nonneg p hp (norm_nonneg _)) (by positivity)

/- A nonnegative polynomial gives a majorization of the radial transform
    with scale A/C and constant shift Z. -/
lemma H_at {A C D Z : ℤ} (hA : 0 < A) (hC : 0 < C)
    {x : E3} (hx : x ≠ 0)
    (hq : 0 ≤ ev (comparison p A C D Z) (‖x‖^2)) :
    H p x ≤ 4 * π * (D * V (A / C * ‖x‖) + Z) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have ha : (0 : ℝ) < A := by exact_mod_cast hA
  have hc : (0 : ℝ) < C := by exact_mod_cast hC
  have h := radial_fourier (W p) (W_continuous p) (by simpa using W_int p 1) (W_int p 2) hx
  rw [H, h]
  set r := ‖x‖
  have hI : ∫ k in Ioi 0, k * sin (r * k) * W p k
      = ∫ k in Ioi 0, k ^ (0 + 1) * ev (qc p) k * exp (-k) * sin (r * k) :=
    integral_congr_ae (Filter.Eventually.of_forall fun k => by simp only [W]; ring)
  have hs := sin_list r (qc p) 0
  rw [← hI] at hs
  set I := ∫ k in Ioi 0, k * sin (r * k) * W p k
  have hQ := hq
  have hbin : ev [1, 1] (r ^ 2) = 1 + r ^ 2 := by simp
  simp only [comparison, ev_add, ev_smul, ev_mul, ev_pow, hbin] at hQ
  set T := ev (sumG (qc p) 0) (r ^ 2)
  set m := (qc p).length + 1 with hm
  have hm' : 0 + (qc p).length + 1 = m := by omega
  rw [hm'] at hs
  have hP : 0 < (1 + r ^ 2) ^ m := by positivity
  have hIr : I / r * (1 + r ^ 2) ^ m = T := by
    rw [div_mul_eq_mul_div, hs]; field_simp
  have key : I / r ≤ D * V (A / C * r) + Z := by
    have e : (D * V (A / C * r) + Z - I / r) * ((1 + r ^ 2) ^ m * ((A:ℝ) ^ 12 * r ^ 12))
        = (D * (C ^ 12 - 2 * C ^ 6 * (A:ℝ) ^ 6 * r ^ 6) + Z * (A:ℝ)^12 * r^12)
          * (1 + r ^ 2) ^ m - (A:ℝ) ^ 12 * r ^ 12 * T := by
      rw [← hIr]
      have : (D * V (A / C * r)) * ((A:ℝ) ^ 12 * r ^ 12)
          = D * ((C:ℝ) ^ 12 - 2 * C ^ 6 * (A:ℝ) ^ 6 * r ^ 6) := by
        unfold V; field_simp
      linear_combination (1 + r ^ 2) ^ m * this
    have he : 0 ≤ (D * V (A / C * r) + Z - I / r) *
        ((1 + r ^ 2) ^ m * ((A:ℝ) ^ 12 * r ^ 12)) := by
      rw [e]
      simp only [ev_cons, ev_nil] at hQ
      push_cast at hQ
      refine hQ.trans_eq ?_
      ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left he (by positivity))
  calc 4 * π / r * I = 4 * π * (I / r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)

lemma H_le {A C D Z : ℤ} (hA : 0 < A) (hC : 0 < C)
    (hq : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ ev (comparison p A C D Z) x)
    {x : E3} (hx : x ≠ 0) :
    H p x ≤ 4 * π * (D * V (A / C * ‖x‖) + Z) :=
  H_at p hA hC hx (hq (sq_nonneg _))

open OMA.S_lennard_jones_space_ground_state_hcp (energy)

/- General Fourier bound, allowing a constant slack per pair. -/
theorem envelope {A C D Z : ℤ} (hA : 0 < A) (hC : 0 < C)
    (hp : ∀ {k : ℝ}, 0 ≤ k → 0 ≤ ev p k)
    (hq : ∀ {z : ℝ}, 0 ≤ z → 0 ≤ ev (comparison p A C D Z) z)
    {N : ℕ} (x : Fin N → E3) (hx : Function.Injective x) :
    0 ≤ (N:ℝ) * (orig (qc p) 0 + ((N:ℝ) - 1) * Z) + 2 * D * energy x := by
  have ha : (0 : ℝ) < A := by exact_mod_cast hA
  have hc : (0 : ℝ) < C := by exact_mod_cast hC
  set y : Fin N → E3 := fun i => ((C:ℝ) / A) • x i with hy
  have hpair : ∀ i j, i ≠ j →
      H p (y i - y j) ≤ 4 * π * (D * V (dist (x i) (x j)) + Z) := by
    intro i j hij
    have hne : y i - y j ≠ 0 := by
      rw [hy, ← smul_sub]
      exact smul_ne_zero (by positivity) (sub_ne_zero.2 (hx.ne hij))
    have h := H_le p hA hC hq hne
    have hn : (A:ℝ) / C * ‖y i - y j‖ = dist (x i) (x j) := by
      rw [hy, ← smul_sub, norm_smul, dist_eq_norm, Real.norm_of_nonneg (by positivity)]
      field_simp
    rwa [hn] at h
  have hdiag : ∑ i, ∑ j, H p (y i - y j)
      = N * H p 0 + ∑ i, ∑ j ∈ ({i}ᶜ : Finset (Fin N)), H p (y j - y i) := by
    rw [Finset.sum_comm]
    have : ∀ i, ∑ j, H p (y j - y i) = H p 0 +
        ∑ j ∈ ({i}ᶜ : Finset (Fin N)), H p (y j - y i) := by
      intro i
      rw [← Finset.sum_add_sum_compl ({i} : Finset (Fin N))]; simp
    simp_rw [this, Finset.sum_add_distrib]; simp
  have hoff : ∑ i, ∑ j ∈ ({i}ᶜ : Finset (Fin N)), H p (y j - y i)
      ≤ ∑ i, ∑ j ∈ ({i}ᶜ : Finset (Fin N)), 4 * π * (D * V (dist (x j) (x i)) + Z) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
      hpair j i (by simpa using hj)
  have hcst : (∑ i, ∑ _j ∈ ({i}ᶜ : Finset (Fin N)), (Z:ℝ)) = N * ((N:ℝ) - 1) * Z := by
    have hh : ∀ i : Fin N, ∑ _j ∈ ({i}ᶜ : Finset (Fin N)), (Z:ℝ) = ((N:ℝ) - 1) * Z := by
      intro i
      have hh := Finset.sum_add_sum_compl ({i} : Finset (Fin N)) (fun _ => (Z:ℝ))
      rw [Finset.sum_singleton, Finset.sum_const, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hh
      rw [Finset.sum_const, nsmul_eq_mul]
      linarith
    simp_rw [hh]
    simp [mul_assoc]
  have hsym : ∑ i, ∑ j ∈ ({i}ᶜ : Finset (Fin N)), V (dist (x j) (x i))
      = 2 * energy x := by
    rw [← Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag (fun j i => V (dist (x j) (x i)))]
    simp only [energy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [dist_comm (x j) (x i)]; simp only [V, div_eq_mul_inv]; ring
  have hpos := H_posdef p hp y
  rw [hdiag, H_zero] at hpos
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hoff
  rw [hcst, hsym] at hoff
  refine nonneg_of_mul_nonneg_right (a := 4 * π) ?_ (by positivity)
  linarith only [hpos,hoff]

theorem numerical {A C D Z : ℤ} (hA : 0 < A) (hC : 0 < C) (hD : 0 < D)
    {P Q : List (ℤ × ℤ)} (hp : check p 0 1 P = true)
    (hq : check (comparison p A C D Z) 0 1 Q = true)
    {B T L : ℤ} (hL : 0 < L)
    (hb : L * orig (qc p) 0 ≤ 2 * D * B) (ht : L * Z ≤ 2 * D * T)
    {N : ℕ} (x : Fin N → E3) (hx : Function.Injective x) :
    - ((B:ℝ)/L + (N-1 : ℝ) * ((T:ℝ)/L)) * N ≤ energy x := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hb' : (L:ℝ) * orig (qc p) 0 ≤ 2 * D * B := by exact_mod_cast hb
  have ht' : (L:ℝ) * Z ≤ 2 * D * T := by exact_mod_cast ht
  have h := envelope p hA hC (fun hk => check_sound hp (by simpa using hk))
    (fun hz => check_sound hq (by simpa using hz)) x hx
  rcases Nat.eq_zero_or_pos N with hn|hn
  · subst N; simp [energy]
  have hn' : 0 ≤ (N:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hn)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 * D * L by positivity)
  rw [show 2 * (D:ℝ) * L * (- ((B:ℝ)/L + (N-1 : ℝ) * ((T:ℝ)/L)) * N) =
      -(2 * D * (B + (N-1:ℝ) * T) * N) by field_simp]
  linear_combination
    (L:ℝ) * h + (N:ℝ) * hb' + (N:ℝ) * ((N:ℝ)-1) * ht'

end LJSpectrum
end

namespace LJSpectrum

/- Integer evaluation used to check large homogeneous substitutions. -/
def enc (b : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: l => a + b * enc b l

def mass : List ℤ → ℤ
  | [] => 0
  | a :: l => |a| + mass l

lemma mass_nonneg (p : List ℤ) : 0 ≤ mass p := by
  induction p with
  | nil => simp [mass]
  | cons a l ih => rw [mass]; positivity

lemma enc_add (b : ℤ) (p q : List ℤ) : enc b (add p q) = enc b p + enc b q := by
  induction p generalizing q with
  | nil => simp [add,enc]
  | cons a l ih =>
    cases q with
    | nil => simp [add,enc]
    | cons c r => simp only [add,enc,ih]; ring

lemma enc_smul (b a : ℤ) (p : List ℤ) : enc b (smul a p) = a * enc b p := by
  induction p with
  | nil => simp [smul,enc]
  | cons c l ih => simp only [smul,enc,ih]; ring

lemma enc_mul (b : ℤ) (p q : List ℤ) : enc b (mul p q) = enc b p * enc b q := by
  induction p with
  | nil => simp [mul,enc]
  | cons a l ih => simp only [mul,enc_add,enc_smul,enc,ih]; ring

lemma enc_pow (b : ℤ) (p : List ℤ) (n : ℕ) : enc b (pow p n) = enc b p ^ n := by
  induction n with
  | zero => simp [pow,enc]
  | succ n ih => rw [pow,enc_mul,ih,pow_succ']

lemma mass_add (p q : List ℤ) : mass (add p q) ≤ mass p + mass q := by
  induction p generalizing q with
  | nil => simp [add,mass]
  | cons a l ih =>
    cases q with
    | nil => simp [add,mass]
    | cons c r =>
      simp only [add,mass]
      linarith only [ih r,abs_add_le a c]

lemma mass_smul (a : ℤ) (p : List ℤ) : mass (smul a p) = |a| * mass p := by
  induction p with
  | nil => simp [smul,mass]
  | cons c l ih => simp only [smul,mass,abs_mul,ih]; ring

lemma mass_mul (p q : List ℤ) : mass (mul p q) ≤ mass p * mass q := by
  induction p with
  | nil => simp [mul,mass]
  | cons a l ih =>
    rw [mul]
    refine (mass_add _ _).trans ?_
    simp only [mass_smul,mass,abs_zero,zero_add]
    linarith only [ih]

lemma mass_pow (p : List ℤ) (n : ℕ) : mass (pow p n) ≤ mass p ^ n := by
  induction n with
  | zero => simp [pow,mass]
  | succ n ih =>
    rw [pow,pow_succ']
    exact (mass_mul _ _).trans (mul_le_mul_of_nonneg_left ih (mass_nonneg _))

/- The mass bound makes any negative digit wrap into the upper half of the base. -/
def clean (b : ℤ) : ℕ → ℤ → Bool
  | 0, z => decide (z = 0)
  | n+1, z => decide (2 * (z % b) < b) && clean b n (z/b)

lemma clean_step {n : ℕ} {b z : ℤ} (hb : 0 < b) (h : clean b n z = true) :
    2 * (z % b) < b ∧ clean b n.pred (z/b) = true := by
  cases n with
  | zero =>
    simp only [clean,decide_eq_true_eq] at h
    simp [h,clean,hb]
  | succ n => simpa [clean] using h

lemma digits_nonneg {p : List ℤ} {b : ℤ} (h : 2 * mass p < b) {n : ℕ}
    (hd : clean b n (enc b p) = true) : nonneg p = true := by
  induction p generalizing n with
  | nil => rfl
  | cons a l ih =>
    rw [mass] at h
    have hm := mass_nonneg l
    have he := abs_nonneg a
    have hb : 0 < b := by omega
    obtain ⟨hl,hr⟩ := clean_step hb hd
    rw [enc,Int.add_mul_emod_self_left] at hl
    have h0 : 0 ≤ a := by
      by_contra! hneg
      rw [abs_of_neg hneg] at h
      have hh : a % b = a+b := by
        calc
          a % b = (a + b * 1) % b := (Int.add_mul_emod_self_left _ _ _).symm
          _ = a+b := by rw [mul_one,Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [abs_of_nonneg h0] at h
    rw [enc,Int.add_mul_ediv_left _ _ hb.ne',Int.ediv_eq_zero_of_lt h0 (by omega),zero_add] at hr
    simp only [nonneg,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨h0,ih (by omega) hr⟩

/- Horner evaluation for both components of the homogeneous substitution. -/
def packed (x y : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0,1)
  | a :: l =>
    let r := packed x y l
    (a * (y * r.2) + x * r.1, y * r.2)

lemma packed_spec (X Y p : List ℤ) (b : ℤ) :
    enc b (hom X Y p).1 = (packed (enc b X) (enc b Y) p).1 ∧
    enc b (hom X Y p).2 = (packed (enc b X) (enc b Y) p).2 := by
  induction p with
  | nil => simp [hom,packed,enc]
  | cons a l ih => simp only [hom,packed,enc_add,enc_smul,enc_mul,ih.1,ih.2,and_self]

lemma hom_mass (X Y p : List ℤ) (t : ℤ) (hx : mass X ≤ t) (hy : mass Y ≤ t) :
    mass (hom X Y p).1 ≤ mass p * t ^ p.length ∧
    mass (hom X Y p).2 ≤ t ^ p.length := by
  have ht := (mass_nonneg _).trans hx
  induction p with
  | nil => simp [hom,mass]
  | cons a l ih =>
    have h2 := (mass_mul Y (hom X Y l).2).trans
      (mul_le_mul hy ih.2 (mass_nonneg _) ht)
    constructor
    · simp only [hom,List.length_cons,mass,pow_succ']
      refine (mass_add _ _).trans ?_
      rw [mass_smul]
      have h1 := (mass_mul X (hom X Y l).1).trans
        (mul_le_mul hx ih.1 (mass_nonneg _) ht)
      linarith only [mul_le_mul_of_nonneg_left h2 (abs_nonneg a),h1]
    · simpa only [hom,List.length_cons,pow_succ'] using h2

/- An interval test on a pair of integers. Every coefficient is
    bounded by the mass of the substitution before any cancellation. -/
def binaryIv (p : List ℤ) (A C B E : ℤ) : Bool :=
  let t := max (|A| + |B|) (|C| + |E|)
  let b := 2 * (mass p * t ^ p.length) + 1
  clean b (p.length+1) (packed (A+b*B) (C+b*E) p).1

lemma binaryIv_sound {p : List ℤ} {A C B E : ℤ} (h : binaryIv p A C B E = true) :
    testIv p A C B E = true := by
  let t := max (|A| + |B|) (|C| + |E|)
  let b := 2 * (mass p * t ^ p.length) + 1
  have hm := (hom_mass [A,B] [C,E] p t
    (by simpa only [mass,add_zero] using (le_max_left (|A|+|B|) (|C|+|E|)))
    (by simpa only [mass,add_zero] using (le_max_right (|A|+|B|) (|C|+|E|)))).1
  apply digits_nonneg (b := b) (n := p.length+1) (by unfold b; omega)
  rw [(packed_spec [A,B] [C,E] p b).1]
  simpa only [binaryIv,enc,mul_zero,add_zero,t,b] using h

/- A balanced version of the exact polynomial test. At one depth the
total length of the integers used for evaluation or digit extraction
is proportional to the length of the final packed integer. -/
lemma packed_snd (x y : ℤ) (p : List ℤ) : (packed x y p).2 = y^p.length := by
  induction p with
  | nil => simp [packed]
  | cons a p ih => simp only [packed,ih,List.length_cons,pow_succ']

lemma packed_append (x y : ℤ) (p q : List ℤ) :
    (packed x y (p ++ q)).1 =
      (packed x y p).1 * y^q.length + x^p.length * (packed x y q).1 := by
  induction p with
  | nil => simp [packed]
  | cons a p ih =>
    simp only [List.cons_append,packed,packed_snd,List.length_append,ih,
      List.length_cons,pow_add,pow_succ]
    ring

def treePack (x y : ℤ) : ℕ → List ℤ → ℤ
  | 0, p => (packed x y p).1
  | k+1, p =>
    if p.length ≤ 5 then (packed x y p).1 else
    let l := p.take (p.length/2)
    let r := p.drop (p.length/2)
    treePack x y k l * y^r.length + x^l.length * treePack x y k r

lemma treePack_eq (x y : ℤ) (k : ℕ) (p : List ℤ) :
    treePack x y k p = (packed x y p).1 := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [treePack]
    split
    · rfl
    · simp only [ih,← packed_append,List.take_append_drop]

lemma clean_join {b a c : ℤ} {n m : ℕ} (hb : 0 < b) (ha : 0 ≤ a) (hu : a < b^n)
    (h : clean b n a = true) (h' : clean b m c = true) :
    clean b (n+m) (a + b^n*c) = true := by
  induction n generalizing a with
  | zero =>
    simp only [clean,decide_eq_true_eq] at h
    simpa [h] using h'
  | succ n ih =>
    simp only [clean,Bool.and_eq_true] at h
    rw [Nat.succ_add,clean,pow_succ',mul_assoc,Int.add_mul_emod_self_left,
      Int.add_mul_ediv_left _ _ hb.ne',Bool.and_eq_true]
    exact ⟨h.1,ih (Int.ediv_nonneg ha hb.le) (Int.ediv_lt_of_lt_mul hb
      (by rwa [← pow_succ])) h.2⟩

def treeClean (b : ℤ) : ℕ → ℕ → ℤ → Bool
  | 0,n,z => clean b n z
  | k+1,n,z =>
    if n ≤ 5 then clean b n z else
    let t := n/2
    let d := b^t
    treeClean b k t (z % d) && treeClean b k (n-t) (z / d)

lemma treeClean_sound {b z : ℤ} {k n : ℕ} (hb : 0 < b)
    (h : treeClean b k n z = true) : clean b n z = true := by
  induction k generalizing n z with
  | zero => exact h
  | succ k ih =>
    rw [treeClean] at h
    split at h
    · exact h
    · have hp := pow_pos hb (n/2)
      obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp h
      have hh := clean_join hb (Int.emod_nonneg z hp.ne') (Int.emod_lt_of_pos z hp)
        (ih hl) (ih hr)
      rwa [Int.emod_add_mul_ediv,Nat.add_sub_of_le (Nat.div_le_self n 2)] at hh

def treeIv (p : List ℤ) (A C B E : ℤ) : Bool :=
  let t := max (|A| + |B|) (|C| + |E|)
  let b := 2 * (mass p * t ^ p.length) + 1
  treeClean b 6 (p.length+1) (treePack (A+b*B) (C+b*E) 6 p)

lemma treeIv_sound {p : List ℤ} {A C B E : ℤ} (h : treeIv p A C B E = true) :
    testIv p A C B E = true := by
  let t := max (|A| + |B|) (|C| + |E|)
  let b := 2 * (mass p * t ^ p.length) + 1
  have ht : 0 ≤ t := le_trans (by positivity) (le_max_left _ _)
  have hp := mass_nonneg p
  have hb : 0 < b := by unfold b; positivity
  apply binaryIv_sound
  simpa only [binaryIv,treePack_eq,t,b] using treeClean_sound hb h

def certify (p : List ℤ) (A C : ℤ) : List (ℤ × ℤ) → Bool
  | [] => decide (0 < C) && treeIv p A C 1 0
  | (B, E) :: l => decide (0 < C) && decide (0 < E) && treeIv p A C B E && certify p B E l

lemma certify_sound {p : List ℤ} {A C : ℤ} {cuts : List (ℤ × ℤ)}
    (h : certify p A C cuts = true) : check p A C cuts = true := by
  induction cuts generalizing A C with
  | nil =>
    simp only [certify,check,Bool.and_eq_true] at h ⊢
    exact ⟨h.1,treeIv_sound h.2⟩
  | cons be l ih =>
    obtain ⟨B,E⟩ := be
    simp only [certify,check,Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1,treeIv_sound h.1.2⟩,ih h.2⟩

end LJSpectrum

namespace LJSpectrum

/- Comparison of evaluations at one large integer proves a polynomial
    identity when the absolute coefficient sums are bounded independently. -/
lemma enc_le_right {p q : List ℤ} {b : ℤ} (hb : 2 * (mass p + mass q) < b)
    (he : enc b p = enc b q) {x : ℝ} (hx : 0 ≤ x) : ev q x ≤ ev p x := by
  let l := add p (smul (-1) q)
  have he' : enc b l = 0 := by simp [l,enc_add,enc_smul,he]
  have hm : 2 * mass l < b := by
    refine lt_of_le_of_lt ?_ hb
    have hu := mass_add p (smul (-1) q)
    rw [mass_smul] at hu
    norm_num at hu
    unfold l; omega
  have hn := digits_nonneg hm (n := 0) (by rw [he']; rfl)
  have hh := ev_nonneg hn hx
  simp only [l,ev_add,ev_smul,Int.cast_neg,Int.cast_one] at hh
  linarith only [hh]

lemma enc_match {p q : List ℤ} {b : ℤ} (hb : 2 * (mass p + mass q) < b)
    (he : enc b p = enc b q) {x : ℝ} (hx : 0 ≤ x) : ev p x = ev q x :=
  le_antisymm (enc_le_right (by rw [add_comm]; exact hb) he.symm hx)
    (enc_le_right hb he hx)

/- Both polynomials generated by multiplication by 1 + i r have mass at most 2^n. -/
lemma sc_upper (n : ℕ) : mass (SC n).1 ≤ 2^n ∧ mass (SC n).2 ≤ 2^n := by
  induction n with
  | zero => norm_num [SC,mass]
  | succ n ih =>
    rw [SC,pow_succ]
    constructor
    · exact (mass_add _ _).trans (by linarith only [ih.1,ih.2])
    · refine (mass_add _ _).trans ?_
      simp only [mass,mass_smul]
      norm_num
      linarith only [ih.1,ih.2]

def gBound : List ℤ → ℕ → ℤ
  | [],_ => 0
  | a :: l,n => |a * fact (n+1)| * 2^(n+2+l.length) + gBound l (n+1)

lemma g_upper (p : List ℤ) (n : ℕ) : mass (sumG p n) ≤ gBound p n := by
  induction p generalizing n with
  | nil => simp [sumG,mass,gBound]
  | cons a l ih =>
    rw [sumG,gBound]
    refine (mass_add _ _).trans (add_le_add ?_ (ih (n+1)))
    rw [mass_smul,pow_add]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (mass_mul _ _).trans (mul_le_mul (sc_upper (n+2)).1 ?_ (mass_nonneg _) (by positivity))
    simpa [mass] using mass_pow [1,1] l.length

/- A single pass through the coefficients, keeping real and imaginary parts. -/
def gScan (b : ℤ) : List ℤ → ℕ → ℤ → ℤ → ℤ → ℤ
  | [],_,_,_,z => z
  | a :: l,n,s,c,z => gScan b l (n+1) (s+c) (c-b*s) (z*(1+b)+a*fact (n+1)*s)

lemma gScan_eq (b : ℤ) (p : List ℤ) (n : ℕ) (z : ℤ) :
    gScan b p n (enc b (SC (n+2)).1) (enc b (SC (n+2)).2) z =
      z * (1+b)^p.length + enc b (sumG p n) := by
  induction p generalizing n z with
  | nil => simp [gScan,sumG,enc]
  | cons a l ih =>
    have h := ih (n+1) (z*(1+b)+a*fact (n+1)*enc b (SC (n+2)).1)
    rw [show n+1+2 = (n+2)+1 by omega,SC] at h
    simp only [enc_add,enc,enc_smul,zero_sub,neg_mul,one_mul,mul_neg,← sub_eq_add_neg] at h
    rw [gScan,h,sumG,enc_add,enc_smul,enc_mul,enc_pow,List.length_cons,pow_succ]
    simp only [enc,mul_zero,add_zero,mul_one]
    ring

def qFirst (A C D Z : ℤ) : List ℤ :=
  [D*C^12, 0, 0, -2*D*C^6*A^6, 0, 0, Z*A^12]

def qLast : List ℤ := [0,0,0,0,0,0,1]

def qBound (p : List ℤ) (A C D Z : ℤ) :=
  mass (qFirst A C D Z) * 2^((qc p).length+1) + |-(A^12)| * gBound (qc p) 0

lemma q_upper (p : List ℤ) (A C D Z : ℤ) :
    mass (comparison p A C D Z) ≤ qBound p A C D Z := by
  unfold comparison qBound
  refine (mass_add _ _).trans (add_le_add ?_ ?_)
  · refine (mass_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (mass_nonneg _))
    simpa [mass] using mass_pow [1,1] ((qc p).length+1)
  · rw [mass_smul]
    refine mul_le_mul_of_nonneg_left ((mass_mul _ _).trans ?_) (abs_nonneg _)
    simpa [mass] using g_upper (qc p) 0

def qScan (b : ℤ) (p : List ℤ) (A C D Z : ℤ) :=
  enc b (qFirst A C D Z) * (1+b)^((qc p).length+1) -
  A^12 * (b^6 * gScan b (qc p) 0 2 (1-b) 0)

lemma qScan_eq (b : ℤ) (p : List ℤ) (A C D Z : ℤ) :
    qScan b p A C D Z = enc b (comparison p A C D Z) := by
  have h := gScan_eq b (qc p) 0 0
  norm_num [show SC (0+2) = ([2],[1,-1]) by decide,enc,sub_eq_add_neg] at h
  simp only [qScan,qFirst,comparison,enc_add,enc_smul,enc_mul,enc_pow,enc,sub_eq_add_neg,h]
  ring

def qVerify (p : List ℤ) (A C D Z : ℤ) (q : List ℤ) :=
  let b := 2 * (qBound p A C D Z + mass q) + 1
  decide (qScan b p A C D Z = enc b q)

lemma qVerify_sound {p q : List ℤ} {A C D Z : ℤ} (hv : qVerify p A C D Z q = true)
    {x : ℝ} (hx : 0 ≤ x) : ev (comparison p A C D Z) x = ev q x := by
  simp only [qVerify,decide_eq_true_eq,qScan_eq] at hv
  exact enc_match (by have := q_upper p A C D Z; omega) hv hx

open OMA.S_lennard_jones_space_ground_state_hcp (energy)

theorem certified (p q : List ℤ) {A C D Z : ℤ} (hA : 0 < A) (hC : 0 < C) (hD : 0 < D)
    {P Q : List (ℤ × ℤ)} (hp : check p 0 1 P = true)
    (hv : qVerify p A C D Z q = true)
    (hq : check q 0 1 Q = true)
    {B T L : ℤ} (hL : 0 < L)
    (hb : L * orig (qc p) 0 ≤ 2 * D * B) (ht : L * Z ≤ 2 * D * T)
    {N : ℕ} (x : Fin N → E3) (hx : Function.Injective x) :
    - ((B:ℝ)/L + (N-1 : ℝ) * ((T:ℝ)/L)) * N ≤ energy x := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hb' : (L:ℝ) * orig (qc p) 0 ≤ 2 * D * B := by exact_mod_cast hb
  have ht' : (L:ℝ) * Z ≤ 2 * D * T := by exact_mod_cast ht
  have h := envelope p hA hC (fun hk => check_sound hp (by simpa using hk))
    (fun hz => (qVerify_sound hv hz).symm ▸ check_sound hq (by simpa using hz)) x hx
  rcases Nat.eq_zero_or_pos N with hn|hn
  · subst N; simp [energy]
  have hn' : 0 ≤ (N:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hn)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 * D * L by positivity)
  rw [show 2 * (D:ℝ) * L * (- ((B:ℝ)/L + (N-1 : ℝ) * ((T:ℝ)/L)) * N) =
      -(2 * D * (B + (N-1:ℝ) * T) * N) by field_simp]
  linear_combination
    (L:ℝ) * h + (N:ℝ) * hb' + (N:ℝ) * ((N:ℝ)-1) * ht'

end LJSpectrum

namespace LJPack
open Finset OMA.S_lennard_jones_space_ground_state_hcp

def Sep {N : ℕ} (T : Finset (Fin N)) (x : Fin N → E3) (d : ℝ) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → d ≤ dist (x i) (x j)
end LJPack

noncomputable section
namespace LJLeg
open Finset
open scoped RealInnerProductSpace ContDiff
open OMA.S_lennard_jones_space_ground_state_hcp

section
/- A finite sum of squares that stays differentiable under the next
    harmonic projection. No integral over the rotation group is needed. -/
def Rep (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f : I → E3 → ℝ),
    (∀ i, ContDiff ℝ ∞ (f i)) ∧ ∀ x y : E3,
      ∑ i, f i x * f i y = F ⟪x,y⟫ (⟪x,x⟫ * ⟪y,y⟫)

def Grad (F T W : ℝ → ℝ → ℝ) : Prop :=
  ∀ (t w : ℝ → ℝ) (u v : ℝ), HasDerivAt t u 0 → HasDerivAt w v 0 →
    HasDerivAt (fun h => F (t h) (w h))
      (T (t 0) (w 0) * u + W (t 0) (w 0) * v) 0

def D (f : E3 → ℝ) (e x : E3) : ℝ := fderiv ℝ f x e

lemma smoothD {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (e : E3) :
    ContDiff ℝ ∞ (D f e) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma along {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (e x : E3) :
    HasDerivAt (fun h : ℝ => f (x+h • e)) (D f e x) 0 :=
  (((hf.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt e)

lemma shift (e x y : E3) :
    HasDerivAt (fun h : ℝ => ⟪x+h • e,y⟫) ⟪e,y⟫ 0 := by
  simp only [inner_add_left,real_inner_smul_left]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const ⟪e,y⟫).const_add ⟪x,y⟫)

lemma self_shift (e x : E3) :
    HasDerivAt (fun h : ℝ => ⟪x+h • e,x+h • e⟫) (2*⟪e,x⟫) 0 := by
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  have h := hasDerivAt_id' (0:ℝ)
  have he := ((h.mul_const ⟪x,e⟫).const_add ⟪x,x⟫).fun_add
    ((h.mul_const ⟪e,x⟫).fun_add (h.fun_mul (h.mul_const ⟪e,e⟫)))
  convert he using 1 <;> try rfl
  · funext t; ring
  · rw [real_inner_comm x e]; ring

variable {F T W TT TW WW : ℝ → ℝ → ℝ} {I : Type} [Fintype I] {f : I → E3 → ℝ}

lemma grad_snd (g : Grad F T W) (x y e : E3) :
    HasDerivAt (fun h : ℝ => F ⟪x,y+h • e⟫ (⟪x,x⟫ * ⟪y+h • e,y+h • e⟫))
      (T ⟪x,y⟫ (⟪x,x⟫ * ⟪y,y⟫) * ⟪e,x⟫ +
       W ⟪x,y⟫ (⟪x,x⟫ * ⟪y,y⟫) * (⟪x,x⟫ * (2*⟪e,y⟫))) 0 := by
  have ht : HasDerivAt (fun h : ℝ => ⟪x,y+h • e⟫) ⟪e,x⟫ 0 := by
    simpa only [real_inner_comm x] using shift e y x
  simpa using g _ _ _ _ ht ((self_shift e y).const_mul ⟪x,x⟫)

lemma sum_deriv (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hr : ∀ x y : E3, ∑ i, f i x * f i y = F ⟪x,y⟫ (⟪x,x⟫ * ⟪y,y⟫))
    (g : Grad F T W) (x y e : E3) :
    ∑ i, f i x * D (f i) e y =
      T ⟪x,y⟫ (⟪x,x⟫ * ⟪y,y⟫) * ⟪e,x⟫ +
      W ⟪x,y⟫ (⟪x,x⟫ * ⟪y,y⟫) * (⟪x,x⟫ * (2*⟪e,y⟫)) := by
  have h := HasDerivAt.fun_sum (u := univ) (fun i _ => (along (hf i) e y).const_mul (f i x))
  simp only [hr] at h
  exact h.unique (grad_snd g x y e)

end

section
variable {F T W TT TW WW : ℝ → ℝ → ℝ} {I : Type} [Fintype I] {f : I → E3 → ℝ}

lemma sum_deriv_first (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hr : ∀ x y : E3, ∑ i, f i x * f i y = F ⟪x,y⟫ (⟪x,x⟫ * ⟪y,y⟫))
    (g : Grad F T W) (x y e : E3) :
    ∑ i, D (f i) e x * f i y =
      T ⟪x,y⟫ (⟪x,x⟫ * ⟪y,y⟫) * ⟪e,y⟫ +
      W ⟪x,y⟫ (⟪x,x⟫ * ⟪y,y⟫) * (⟪y,y⟫ * (2*⟪e,x⟫)) := by
  have h := sum_deriv hf hr g y x e
  rw [real_inner_comm x y,mul_comm ⟪y,y⟫ ⟪x,x⟫] at h
  rw [← h]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def mixed (T W TT TW WW : ℝ → ℝ → ℝ) (t a b p q e : ℝ) :=
  (TT t (a*b) * p + TW t (a*b) * (a*(2*q))) * q + T t (a*b)*e +
    ((TW t (a*b) * p + WW t (a*b) * (a*(2*q))) * (b*(2*p)) + W t (a*b) * (2*q*(2*p)))

lemma sum_deriv_both (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hr : ∀ x y : E3, ∑ i, f i x * f i y = F ⟪x,y⟫ (⟪x,x⟫ * ⟪y,y⟫))
    (g : Grad F T W) (gt : Grad T TT TW) (gw : Grad W TW WW) (x y e : E3) :
    ∑ i, D (f i) e x * D (f i) e y =
      mixed T W TT TW WW ⟪x,y⟫ ⟪x,x⟫ ⟪y,y⟫ ⟪e,x⟫ ⟪e,y⟫ ⟪e,e⟫ := by
  have h := HasDerivAt.fun_sum (u := univ) (fun i _ =>
    (along (hf i) e y).const_mul (D (f i) e x))
  simp only [sum_deriv_first hf hr g] at h
  have hh : HasDerivAt (fun h : ℝ => ⟪e,y+h • e⟫) ⟪e,e⟫ 0 := by
    simpa only [real_inner_comm e] using shift e y e
  have hj := ((grad_snd gt x y e).fun_mul hh).fun_add
    ((grad_snd gw x y e).fun_mul ((self_shift e y).mul_const (2*⟪e,x⟫)))
  refine h.unique ?_
  simpa only [zero_smul,add_zero,mixed] using hj

def axis (j : Fin 3) : E3 := EuclideanSpace.single j 1
def acoord (x : E3) (j : Fin 3) := ⟪axis j, x⟫

lemma axis_sq (j : Fin 3) : ⟪axis j,axis j⟫ = 1 := by
  simp [axis]

lemma acoord_sum (x y : E3) : ∑ j, acoord x j * acoord y j = ⟪x,y⟫ := by
  simp only [acoord,axis,EuclideanSpace.inner_single_left,map_one,one_mul]
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun _ _ => by rw [Real.inner_apply,mul_comm]

/- Result of summing the three squared directional projections. -/
def raiseKernel (c : ℝ) (F T W TT TW WW : ℝ → ℝ → ℝ) (t w : ℝ) :=
  c^2*t*F t w - c*w*(4*t*W t w + 2*T t w) +
    w*(4*t*(W t w+w*WW t w) + 4*w*TW t w + t*TT t w+3*T t w)

def raised (c : ℝ) (f : E3 → ℝ) (j : Fin 3) (x : E3) :=
  c * acoord x j * f x - ⟪x,x⟫ * D f (axis j) x

lemma smooth_raised {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) (c : ℝ) :
    ContDiff ℝ ∞ (raised c f j) := by
  have hx : ContDiff ℝ ∞ (fun x : E3 => acoord x j) :=
    ContDiff.inner ℝ contDiff_const contDiff_id
  exact ((contDiff_const.mul hx).mul hf).sub
    ((ContDiff.inner ℝ contDiff_id contDiff_id).mul (smoothD hf _))

end

section
variable {F T W TT TW WW : ℝ → ℝ → ℝ} {I : Type} [Fintype I] {f : I → E3 → ℝ}

def coeffA (c : ℝ) (F W TT WW : ℝ → ℝ → ℝ) (t w : ℝ) :=
  c^2*F t w - 4*c*w*W t w + w*(TT t w+4*w*WW t w+4*W t w)

def coeffB (c : ℝ) (T TW : ℝ → ℝ → ℝ) (t w : ℝ) := 2*w*TW t w-c*T t w

lemma coord_raised (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hr : ∀ x y : E3, ∑ i, f i x * f i y = F ⟪x,y⟫ (⟪x,x⟫ * ⟪y,y⟫))
    (g : Grad F T W) (gt : Grad T TT TW) (gw : Grad W TW WW)
    (x y : E3) (c : ℝ) (j : Fin 3) :
    let t := ⟪x,y⟫
    let a := ⟪x,x⟫
    let b := ⟪y,y⟫
    let w := a*b
    ∑ i, raised c (f i) j x * raised c (f i) j y =
      coeffA c F W TT WW t w * (acoord x j * acoord y j) +
      (coeffB c T TW t w * b) * (acoord x j * acoord x j) +
      (coeffB c T TW t w * a) * (acoord y j * acoord y j) + w*T t w := by
  dsimp only
  have he (i : I) : raised c (f i) j x * raised c (f i) j y =
      (c^2*acoord x j*acoord y j) * (f i x*f i y) -
      (c*acoord x j*⟪y,y⟫) * (f i x*D (f i) (axis j) y) -
      (c*acoord y j*⟪x,x⟫) * (D (f i) (axis j) x*f i y) +
      (⟪x,x⟫*⟪y,y⟫) * (D (f i) (axis j) x*D (f i) (axis j) y) := by
    unfold raised; ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum]
  rw [hr,sum_deriv hf hr g,sum_deriv_first hf hr g,sum_deriv_both hf hr g gt gw,axis_sq]
  unfold coeffA coeffB mixed acoord
  ring

lemma Rep.raise (h : Rep F) (g : Grad F T W) (gt : Grad T TT TW)
    (gw : Grad W TW WW) (c : ℝ) : Rep (raiseKernel c F T W TT TW WW) := by
  obtain ⟨I,ic,f,hf,hr⟩ := h
  refine ⟨Fin 3 × I,inferInstance,fun ji => raised c (f ji.2) ji.1,
    fun ji => smooth_raised (hf ji.2) ji.1 c,?_⟩
  intro x y
  rw [Fintype.sum_prod_type]
  simp only [coord_raised hf hr g gt gw,Finset.sum_add_distrib,← Finset.mul_sum,acoord_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  unfold coeffA coeffB raiseKernel
  ring

lemma Rep.scale (h : Rep F) {k : ℝ} (hk : 0 < k) : Rep (fun t w => F t w / k) := by
  obtain ⟨I,ic,f,hf,hr⟩ := h
  refine ⟨I,ic,fun i x => f i x / Real.sqrt k,fun i => (hf i).div_const _,?_⟩
  intro x y
  simp only [div_mul_div_comm,Real.mul_self_sqrt hk.le,← Finset.sum_div,hr]

lemma Rep.constant : Rep (fun _ _ => 1) := by
  refine ⟨Unit,inferInstance,fun _ _ => 1,fun _ => contDiff_const,?_⟩
  intro x y
  simp

lemma Rep.positive (h : Rep F) {α : Type} (S : Finset α) (x : α → E3)
    (hx : ∀ i ∈ S, ‖x i‖ = 1) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, F ⟪x i,x j⟫ 1 := by
  obtain ⟨I,ic,f,hf,hr⟩ := h
  have he : ∑ i ∈ S, ∑ j ∈ S, F ⟪x i,x j⟫ 1 =
      ∑ a, (∑ i ∈ S, f a (x i))^2 := by
    simp only [sq,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (s := (univ : Finset I))]
    refine sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm (s := (univ : Finset I))]
    refine sum_congr rfl fun j hj => ?_
    rw [hr,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx i hi,hx j hj]
    norm_num
    rw [real_inner_comm (x i) (x j)]
  rw [he]
  exact sum_nonneg fun _ _ => sq_nonneg _

end

end LJLeg

end

noncomputable section
namespace LJLeg
open scoped RealInnerProductSpace
open OMA.S_lennard_jones_space_ground_state_hcp

def poly0 (_t _w : ℝ) : ℝ := 1
def poly0T (_t _w : ℝ) : ℝ := 0
def poly0W (_t _w : ℝ) : ℝ := 0
def poly0TT (_t _w : ℝ) : ℝ := 0
def poly0TW (_t _w : ℝ) : ℝ := 0
def poly0WW (_t _w : ℝ) : ℝ := 0

lemma gradpoly0 : Grad poly0 poly0T poly0W := by
  intro t w u v ht hw
  refine (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_deriv ?_
  unfold poly0T poly0W
  norm_num

lemma gradpoly0T : Grad poly0T poly0TT poly0TW := by
  intro t w u v ht hw
  refine (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_deriv ?_
  unfold poly0TT poly0TW
  norm_num

lemma gradpoly0W : Grad poly0W poly0TW poly0WW := by
  intro t w u v ht hw
  refine (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_deriv ?_
  unfold poly0TW poly0WW
  norm_num

lemma advance0 (h : Rep poly0) : Rep (fun t _w => t) := by
  have he := (h.raise gradpoly0 gradpoly0T gradpoly0W 1).scale (by norm_num : (0:ℝ) < 1)
  convert he using 1
  funext t w
  unfold raiseKernel poly0 poly0T poly0W poly0TT poly0TW poly0WW
  ring

lemma rep0 : Rep poly0 := Rep.constant

def poly1 (t _w : ℝ) : ℝ := t
def poly1T (_t _w : ℝ) : ℝ := 1
def poly1W (_t _w : ℝ) : ℝ := 0
def poly1TT (_t _w : ℝ) : ℝ := 0
def poly1TW (_t _w : ℝ) : ℝ := 0
def poly1WW (_t _w : ℝ) : ℝ := 0

lemma gradpoly1 : Grad poly1 poly1T poly1W := by
  intro t w u v ht hw
  refine ht.congr_deriv ?_
  unfold poly1T poly1W
  norm_num

lemma gradpoly1T : Grad poly1T poly1TT poly1TW := by
  intro t w u v ht hw
  refine (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_deriv ?_
  unfold poly1TT poly1TW
  norm_num

lemma gradpoly1W : Grad poly1W poly1TW poly1WW := by
  intro t w u v ht hw
  refine (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_deriv ?_
  unfold poly1TW poly1WW
  norm_num

lemma advance1 (h : Rep poly1) : Rep (fun t w => (3/2) * t^2 + (-1/2) * w) := by
  have he := (h.raise gradpoly1 gradpoly1T gradpoly1W 3).scale (by norm_num : (0:ℝ) < 6)
  convert he using 1
  funext t w
  unfold raiseKernel poly1 poly1T poly1W poly1TT poly1TW poly1WW
  ring

lemma rep1 : Rep poly1 := advance0 rep0

def poly2 (t w : ℝ) : ℝ := (3/2) * t^2 + (-1/2) * w
def poly2T (t _w : ℝ) : ℝ := 3 * t
def poly2W (_t _w : ℝ) : ℝ := (-1/2)
def poly2TT (_t _w : ℝ) : ℝ := 3
def poly2TW (_t _w : ℝ) : ℝ := 0
def poly2WW (_t _w : ℝ) : ℝ := 0

lemma gradpoly2 : Grad poly2 poly2T poly2W := by
  intro t w u v ht hw
  refine (((ht.fun_pow 2).const_mul (3/2)).fun_add (hw.const_mul (-1/2))).congr_deriv ?_
  unfold poly2T poly2W
  norm_num; ring

lemma gradpoly2T : Grad poly2T poly2TT poly2TW := by
  intro t w u v ht hw
  refine (ht.const_mul 3).congr_deriv ?_
  unfold poly2TT poly2TW
  norm_num

lemma gradpoly2W : Grad poly2W poly2TW poly2WW := by
  intro t w u v ht hw
  refine (hasDerivAt_const (0:ℝ) ((-1/2):ℝ)).congr_deriv ?_
  unfold poly2TW poly2WW
  norm_num

lemma advance2 (h : Rep poly2) : Rep (fun t w => (5/2) * t^3 + (-3/2) * (t * w)) := by
  have he := (h.raise gradpoly2 gradpoly2T gradpoly2W 5).scale (by norm_num : (0:ℝ) < 15)
  convert he using 1
  funext t w
  unfold raiseKernel poly2 poly2T poly2W poly2TT poly2TW poly2WW
  ring

lemma rep2 : Rep poly2 := advance1 rep1

def poly3 (t w : ℝ) : ℝ := (5/2) * t^3 + (-3/2) * (t * w)
def poly3T (t w : ℝ) : ℝ := (15/2) * t^2 + (-3/2) * w
def poly3W (t _w : ℝ) : ℝ := (-3/2) * t
def poly3TT (t _w : ℝ) : ℝ := 15 * t
def poly3TW (_t _w : ℝ) : ℝ := (-3/2)
def poly3WW (_t _w : ℝ) : ℝ := 0

lemma gradpoly3 : Grad poly3 poly3T poly3W := by
  intro t w u v ht hw
  refine (((ht.fun_pow 3).const_mul (5/2)).fun_add ((ht.fun_mul hw).const_mul (-3/2))).congr_deriv ?_
  unfold poly3T poly3W
  norm_num; ring

lemma gradpoly3T : Grad poly3T poly3TT poly3TW := by
  intro t w u v ht hw
  refine (((ht.fun_pow 2).const_mul (15/2)).fun_add (hw.const_mul (-3/2))).congr_deriv ?_
  unfold poly3TT poly3TW
  norm_num; ring

lemma gradpoly3W : Grad poly3W poly3TW poly3WW := by
  intro t w u v ht hw
  refine (ht.const_mul (-3/2)).congr_deriv ?_
  unfold poly3TW poly3WW
  norm_num

lemma advance3 (h : Rep poly3) : Rep (fun t w => (35/8) * t^4 + (-15/4) * (t^2 * w) + (3/8) * w^2) := by
  have he := (h.raise gradpoly3 gradpoly3T gradpoly3W 7).scale (by norm_num : (0:ℝ) < 28)
  convert he using 1
  funext t w
  unfold raiseKernel poly3 poly3T poly3W poly3TT poly3TW poly3WW
  ring

lemma rep3 : Rep poly3 := advance2 rep2

def poly4 (t w : ℝ) : ℝ := (35/8) * t^4 + (-15/4) * (t^2 * w) + (3/8) * w^2
def poly4T (t w : ℝ) : ℝ := (35/2) * t^3 + (-15/2) * (t * w)
def poly4W (t w : ℝ) : ℝ := (-15/4) * t^2 + (3/4) * w
def poly4TT (t w : ℝ) : ℝ := (105/2) * t^2 + (-15/2) * w
def poly4TW (t _w : ℝ) : ℝ := (-15/2) * t
def poly4WW (_t _w : ℝ) : ℝ := (3/4)

lemma gradpoly4 : Grad poly4 poly4T poly4W := by
  intro t w u v ht hw
  refine ((((ht.fun_pow 4).const_mul (35/8)).fun_add (((ht.fun_pow 2).fun_mul hw).const_mul (-15/4))).fun_add ((hw.fun_pow 2).const_mul (3/8))).congr_deriv ?_
  unfold poly4T poly4W
  norm_num; ring

lemma gradpoly4T : Grad poly4T poly4TT poly4TW := by
  intro t w u v ht hw
  refine (((ht.fun_pow 3).const_mul (35/2)).fun_add ((ht.fun_mul hw).const_mul (-15/2))).congr_deriv ?_
  unfold poly4TT poly4TW
  norm_num; ring

lemma gradpoly4W : Grad poly4W poly4TW poly4WW := by
  intro t w u v ht hw
  refine (((ht.fun_pow 2).const_mul (-15/4)).fun_add (hw.const_mul (3/4))).congr_deriv ?_
  unfold poly4TW poly4WW
  norm_num; ring

lemma advance4 (h : Rep poly4) : Rep (fun t w => (63/8) * t^5 + (-35/4) * (t^3 * w) + (15/8) * (t * w^2)) := by
  have he := (h.raise gradpoly4 gradpoly4T gradpoly4W 9).scale (by norm_num : (0:ℝ) < 45)
  convert he using 1
  funext t w
  unfold raiseKernel poly4 poly4T poly4W poly4TT poly4TW poly4WW
  ring

lemma rep4 : Rep poly4 := advance3 rep3

def poly5 (t w : ℝ) : ℝ := (63/8) * t^5 + (-35/4) * (t^3 * w) + (15/8) * (t * w^2)
def poly5T (t w : ℝ) : ℝ := (315/8) * t^4 + (-105/4) * (t^2 * w) + (15/8) * w^2
def poly5W (t w : ℝ) : ℝ := (-35/4) * t^3 + (15/4) * (t * w)
def poly5TT (t w : ℝ) : ℝ := (315/2) * t^3 + (-105/2) * (t * w)
def poly5TW (t w : ℝ) : ℝ := (-105/4) * t^2 + (15/4) * w
def poly5WW (t _w : ℝ) : ℝ := (15/4) * t

lemma gradpoly5 : Grad poly5 poly5T poly5W := by
  intro t w u v ht hw
  refine ((((ht.fun_pow 5).const_mul (63/8)).fun_add (((ht.fun_pow 3).fun_mul hw).const_mul (-35/4))).fun_add ((ht.fun_mul (hw.fun_pow 2)).const_mul (15/8))).congr_deriv ?_
  unfold poly5T poly5W
  norm_num; ring

lemma gradpoly5T : Grad poly5T poly5TT poly5TW := by
  intro t w u v ht hw
  refine ((((ht.fun_pow 4).const_mul (315/8)).fun_add (((ht.fun_pow 2).fun_mul hw).const_mul (-105/4))).fun_add ((hw.fun_pow 2).const_mul (15/8))).congr_deriv ?_
  unfold poly5TT poly5TW
  norm_num; ring

lemma gradpoly5W : Grad poly5W poly5TW poly5WW := by
  intro t w u v ht hw
  refine (((ht.fun_pow 3).const_mul (-35/4)).fun_add ((ht.fun_mul hw).const_mul (15/4))).congr_deriv ?_
  unfold poly5TW poly5WW
  norm_num; ring

lemma advance5 (h : Rep poly5) : Rep (fun t w => (231/16) * t^6 + (-315/16) * (t^4 * w) + (105/16) * (t^2 * w^2) + (-5/16) * w^3) := by
  have he := (h.raise gradpoly5 gradpoly5T gradpoly5W 11).scale (by norm_num : (0:ℝ) < 66)
  convert he using 1
  funext t w
  unfold raiseKernel poly5 poly5T poly5W poly5TT poly5TW poly5WW
  ring

lemma rep5 : Rep poly5 := advance4 rep4

def poly6 (t w : ℝ) : ℝ := (231/16) * t^6 + (-315/16) * (t^4 * w) + (105/16) * (t^2 * w^2) + (-5/16) * w^3
def poly6T (t w : ℝ) : ℝ := (693/8) * t^5 + (-315/4) * (t^3 * w) + (105/8) * (t * w^2)
def poly6W (t w : ℝ) : ℝ := (-315/16) * t^4 + (105/8) * (t^2 * w) + (-15/16) * w^2
def poly6TT (t w : ℝ) : ℝ := (3465/8) * t^4 + (-945/4) * (t^2 * w) + (105/8) * w^2
def poly6TW (t w : ℝ) : ℝ := (-315/4) * t^3 + (105/4) * (t * w)
def poly6WW (t w : ℝ) : ℝ := (105/8) * t^2 + (-15/8) * w

lemma gradpoly6 : Grad poly6 poly6T poly6W := by
  intro t w u v ht hw
  refine (((((ht.fun_pow 6).const_mul (231/16)).fun_add (((ht.fun_pow 4).fun_mul hw).const_mul (-315/16))).fun_add (((ht.fun_pow 2).fun_mul (hw.fun_pow 2)).const_mul (105/16))).fun_add ((hw.fun_pow 3).const_mul (-5/16))).congr_deriv ?_
  unfold poly6T poly6W
  norm_num; ring

lemma gradpoly6T : Grad poly6T poly6TT poly6TW := by
  intro t w u v ht hw
  refine ((((ht.fun_pow 5).const_mul (693/8)).fun_add (((ht.fun_pow 3).fun_mul hw).const_mul (-315/4))).fun_add ((ht.fun_mul (hw.fun_pow 2)).const_mul (105/8))).congr_deriv ?_
  unfold poly6TT poly6TW
  norm_num; ring

lemma gradpoly6W : Grad poly6W poly6TW poly6WW := by
  intro t w u v ht hw
  refine ((((ht.fun_pow 4).const_mul (-315/16)).fun_add (((ht.fun_pow 2).fun_mul hw).const_mul (105/8))).fun_add ((hw.fun_pow 2).const_mul (-15/16))).congr_deriv ?_
  unfold poly6TW poly6WW
  norm_num; ring

lemma advance6 (h : Rep poly6) : Rep (fun t w => (429/16) * t^7 + (-693/16) * (t^5 * w) + (315/16) * (t^3 * w^2) + (-35/16) * (t * w^3)) := by
  have he := (h.raise gradpoly6 gradpoly6T gradpoly6W 13).scale (by norm_num : (0:ℝ) < 91)
  convert he using 1
  funext t w
  unfold raiseKernel poly6 poly6T poly6W poly6TT poly6TW poly6WW
  ring

lemma rep6 : Rep poly6 := advance5 rep5

def poly7 (t w : ℝ) : ℝ := (429/16) * t^7 + (-693/16) * (t^5 * w) + (315/16) * (t^3 * w^2) + (-35/16) * (t * w^3)
def poly7T (t w : ℝ) : ℝ := (3003/16) * t^6 + (-3465/16) * (t^4 * w) + (945/16) * (t^2 * w^2) + (-35/16) * w^3
def poly7W (t w : ℝ) : ℝ := (-693/16) * t^5 + (315/8) * (t^3 * w) + (-105/16) * (t * w^2)
def poly7TT (t w : ℝ) : ℝ := (9009/8) * t^5 + (-3465/4) * (t^3 * w) + (945/8) * (t * w^2)
def poly7TW (t w : ℝ) : ℝ := (-3465/16) * t^4 + (945/8) * (t^2 * w) + (-105/16) * w^2
def poly7WW (t w : ℝ) : ℝ := (315/8) * t^3 + (-105/8) * (t * w)

lemma gradpoly7 : Grad poly7 poly7T poly7W := by
  intro t w u v ht hw
  refine (((((ht.fun_pow 7).const_mul (429/16)).fun_add (((ht.fun_pow 5).fun_mul hw).const_mul (-693/16))).fun_add (((ht.fun_pow 3).fun_mul (hw.fun_pow 2)).const_mul (315/16))).fun_add ((ht.fun_mul (hw.fun_pow 3)).const_mul (-35/16))).congr_deriv ?_
  unfold poly7T poly7W
  norm_num; ring

lemma gradpoly7T : Grad poly7T poly7TT poly7TW := by
  intro t w u v ht hw
  refine (((((ht.fun_pow 6).const_mul (3003/16)).fun_add (((ht.fun_pow 4).fun_mul hw).const_mul (-3465/16))).fun_add (((ht.fun_pow 2).fun_mul (hw.fun_pow 2)).const_mul (945/16))).fun_add ((hw.fun_pow 3).const_mul (-35/16))).congr_deriv ?_
  unfold poly7TT poly7TW
  norm_num; ring

lemma gradpoly7W : Grad poly7W poly7TW poly7WW := by
  intro t w u v ht hw
  refine ((((ht.fun_pow 5).const_mul (-693/16)).fun_add (((ht.fun_pow 3).fun_mul hw).const_mul (315/8))).fun_add ((ht.fun_mul (hw.fun_pow 2)).const_mul (-105/16))).congr_deriv ?_
  unfold poly7TW poly7WW
  norm_num; ring

lemma advance7 (h : Rep poly7) : Rep (fun t w => (6435/128) * t^8 + (-3003/32) * (t^6 * w) + (3465/64) * (t^4 * w^2) + (-315/32) * (t^2 * w^3) + (35/128) * w^4) := by
  have he := (h.raise gradpoly7 gradpoly7T gradpoly7W 15).scale (by norm_num : (0:ℝ) < 120)
  convert he using 1
  funext t w
  unfold raiseKernel poly7 poly7T poly7W poly7TT poly7TW poly7WW
  ring

lemma rep7 : Rep poly7 := advance6 rep6

def poly8 (t w : ℝ) : ℝ := (6435/128) * t^8 + (-3003/32) * (t^6 * w) + (3465/64) * (t^4 * w^2) + (-315/32) * (t^2 * w^3) + (35/128) * w^4

lemma rep8 : Rep poly8 := advance7 rep7

end LJLeg

end

noncomputable section
namespace LJLeg
open Finset
open scoped RealInnerProductSpace ContDiff
open OMA.S_lennard_jones_space_ground_state_hcp

section
variable {F : ℝ → ℝ → ℝ} {α : Type}

/- Retaining the direction normal to a plane improves the constant term
    in the spherical code inequality for its unit circle. -/
lemma Rep.equator (h : Rep F) (hdiag : F 1 1 = 1) (S : Finset α) (x : α → E3)
    (hx : ∀ i ∈ S, ‖x i‖ = 1) (e : E3) (he : ‖e‖ = 1)
    (hp : ∀ i ∈ S, ⟪x i,e⟫ = 0) :
    (S.card:ℝ)^2 * (F 0 1)^2 ≤ ∑ i ∈ S, ∑ j ∈ S, F ⟪x i,x j⟫ 1 := by
  obtain ⟨I,ic,f,hf,hr⟩ := h
  have hee : ∑ a, f a e ^ 2 = 1 := by
    simp only [sq,hr,real_inner_self_eq_norm_sq,he]
    simpa using hdiag
  have hxe : ∑ a, (∑ i ∈ S, f a (x i)) * f a e = S.card * F 0 1 := by
    simp only [sum_mul]
    rw [sum_comm]
    have hxe (i : α) (hi : i ∈ S) : ∑ a, f a (x i) * f a e = F 0 1 := by
      rw [hr,hp i hi,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx i hi,he]
      norm_num
    rw [sum_congr rfl hxe, sum_const,nsmul_eq_mul]
  have hxx : ∑ a, (∑ i ∈ S, f a (x i))^2 = ∑ i ∈ S, ∑ j ∈ S, F ⟪x i,x j⟫ 1 := by
    simp only [sq,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (s := (univ : Finset I))]
    refine sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm (s := (univ : Finset I))]
    refine sum_congr rfl fun j hj => ?_
    rw [hr,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx i hi,hx j hj]
    norm_num
    rw [real_inner_comm (x i) (x j)]
  let b := (S.card:ℝ) * F 0 1
  have h0 : 0 ≤ ∑ a, ((∑ i ∈ S, f a (x i))^2 - 2*b*((∑ i ∈ S, f a (x i))*f a e)
      + b^2 * f a e^2) := by
    refine sum_nonneg fun a _ => ?_
    nlinarith only [sq_nonneg ((∑ i ∈ S, f a (x i)) - b*f a e)]
  rw [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hee,hxe,hxx] at h0
  unfold b at h0
  linarith only [h0]

end

/- Integer Legendre coefficients through degree eight. -/
structure Coeff where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ
  a5 : ℤ
  a6 : ℤ
  a7 : ℤ
  a8 : ℤ

def valid (c : Coeff) : Bool := decide (
  0 ≤ c.a1 ∧ 0 ≤ c.a2 ∧ 0 ≤ c.a3 ∧ 0 ≤ c.a4 ∧ 0 ≤ c.a5 ∧ 0 ≤ c.a6 ∧ 0 ≤ c.a7 ∧ 0 ≤ c.a8)

def weight (c : Coeff) (t : ℝ) :=
  (c.a0 : ℝ) +
  c.a1 * poly1 t 1 +
  c.a2 * poly2 t 1 +
  c.a3 * poly3 t 1 +
  c.a4 * poly4 t 1 +
  c.a5 * poly5 t 1 +
  c.a6 * poly6 t 1 +
  c.a7 * poly7 t 1 +
  c.a8 * poly8 t 1

def diagonal (c : Coeff) := c.a0 + c.a1 + c.a2 + c.a3 + c.a4 + c.a5 + c.a6 + c.a7 + c.a8

def equatorFloor (c : Coeff) :=
  16384*c.a0 + 4096*c.a2 + 2304*c.a4 + 1600*c.a6 + 1225*c.a8

/- Standard monomial coefficients after multiplying by 128. -/
def monomial (c : Coeff) : List ℤ := [
  (128) * c.a0 + (-64) * c.a2 + (48) * c.a4 + (-40) * c.a6 + (35) * c.a8,
  (128) * c.a1 + (-192) * c.a3 + (240) * c.a5 + (-280) * c.a7,
  (192) * c.a2 + (-480) * c.a4 + (840) * c.a6 + (-1260) * c.a8,
  (320) * c.a3 + (-1120) * c.a5 + (2520) * c.a7,
  (560) * c.a4 + (-2520) * c.a6 + (6930) * c.a8,
  (1008) * c.a5 + (-5544) * c.a7,
  (1848) * c.a6 + (-12012) * c.a8,
  (3432) * c.a7,
  (6435) * c.a8]

lemma monomial_ev (c : Coeff) (t : ℝ) :
    LJSpectrum.ev (monomial c) t = 128 * weight c t := by
  simp only [monomial,LJSpectrum.ev_cons,LJSpectrum.ev_nil,weight,
    poly1,poly2,poly3,poly4,poly5,poly6,poly7,poly8]
  push_cast
  ring

lemma at_one (c : Coeff) : weight c 1 = diagonal c := by
  simp only [weight,diagonal,poly1,poly2,poly3,poly4,poly5,poly6,poly7,poly8]
  push_cast
  ring

lemma sphere_weights {c : Coeff} (hv : valid c = true)
    {α : Type} (S : Finset α) (x : α → E3) (hx : ∀ i ∈ S, ‖x i‖ = 1)
    :
    (c.a0 : ℝ) * (S.card:ℝ)^2 ≤ ∑ i ∈ S, ∑ j ∈ S, weight c ⟪x i,x j⟫ := by
  simp only [valid,decide_eq_true_eq] at hv
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := hv
  have h1' : (0:ℝ) ≤ c.a1 := by exact_mod_cast h1
  have g1 := rep1.positive S x hx
  have h2' : (0:ℝ) ≤ c.a2 := by exact_mod_cast h2
  have g2 := rep2.positive S x hx
  have h3' : (0:ℝ) ≤ c.a3 := by exact_mod_cast h3
  have g3 := rep3.positive S x hx
  have h4' : (0:ℝ) ≤ c.a4 := by exact_mod_cast h4
  have g4 := rep4.positive S x hx
  have h5' : (0:ℝ) ≤ c.a5 := by exact_mod_cast h5
  have g5 := rep5.positive S x hx
  have h6' : (0:ℝ) ≤ c.a6 := by exact_mod_cast h6
  have g6 := rep6.positive S x hx
  have h7' : (0:ℝ) ≤ c.a7 := by exact_mod_cast h7
  have g7 := rep7.positive S x hx
  have h8' : (0:ℝ) ≤ c.a8 := by exact_mod_cast h8
  have g8 := rep8.positive S x hx
  simp only [weight,sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]
  linarith only [
    mul_le_mul_of_nonneg_left g1 h1',
    mul_le_mul_of_nonneg_left g2 h2',
    mul_le_mul_of_nonneg_left g3 h3',
    mul_le_mul_of_nonneg_left g4 h4',
    mul_le_mul_of_nonneg_left g5 h5',
    mul_le_mul_of_nonneg_left g6 h6',
    mul_le_mul_of_nonneg_left g7 h7',
    mul_le_mul_of_nonneg_left g8 h8']

lemma plane_weights {c : Coeff} (hv : valid c = true)
    {α : Type} (S : Finset α) (x : α → E3) (hx : ∀ i ∈ S, ‖x i‖ = 1)
    (e : E3) (he : ‖e‖ = 1) (hp : ∀ i ∈ S, ⟪x i,e⟫ = 0)
    :
    (equatorFloor c : ℝ) / 16384 * (S.card:ℝ)^2 ≤ ∑ i ∈ S, ∑ j ∈ S, weight c ⟪x i,x j⟫ := by
  simp only [valid,decide_eq_true_eq] at hv
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := hv
  have h1' : (0:ℝ) ≤ c.a1 := by exact_mod_cast h1
  have g1 := rep1.equator (by norm_num [poly1]) S x hx e he hp
  rw [show poly1 0 1 = (0:ℝ) by norm_num [poly1]] at g1
  have h2' : (0:ℝ) ≤ c.a2 := by exact_mod_cast h2
  have g2 := rep2.equator (by norm_num [poly2]) S x hx e he hp
  rw [show poly2 0 1 = (-1/2:ℝ) by norm_num [poly2]] at g2
  have h3' : (0:ℝ) ≤ c.a3 := by exact_mod_cast h3
  have g3 := rep3.equator (by norm_num [poly3]) S x hx e he hp
  rw [show poly3 0 1 = (0:ℝ) by norm_num [poly3]] at g3
  have h4' : (0:ℝ) ≤ c.a4 := by exact_mod_cast h4
  have g4 := rep4.equator (by norm_num [poly4]) S x hx e he hp
  rw [show poly4 0 1 = (3/8:ℝ) by norm_num [poly4]] at g4
  have h5' : (0:ℝ) ≤ c.a5 := by exact_mod_cast h5
  have g5 := rep5.equator (by norm_num [poly5]) S x hx e he hp
  rw [show poly5 0 1 = (0:ℝ) by norm_num [poly5]] at g5
  have h6' : (0:ℝ) ≤ c.a6 := by exact_mod_cast h6
  have g6 := rep6.equator (by norm_num [poly6]) S x hx e he hp
  rw [show poly6 0 1 = (-5/16:ℝ) by norm_num [poly6]] at g6
  have h7' : (0:ℝ) ≤ c.a7 := by exact_mod_cast h7
  have g7 := rep7.equator (by norm_num [poly7]) S x hx e he hp
  rw [show poly7 0 1 = (0:ℝ) by norm_num [poly7]] at g7
  have h8' : (0:ℝ) ≤ c.a8 := by exact_mod_cast h8
  have g8 := rep8.equator (by norm_num [poly8]) S x hx e he hp
  rw [show poly8 0 1 = (35/128:ℝ) by norm_num [poly8]] at g8
  simp only [weight,sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,equatorFloor]
  push_cast
  linarith only [
    mul_le_mul_of_nonneg_left g1 h1',
    mul_le_mul_of_nonneg_left g2 h2',
    mul_le_mul_of_nonneg_left g3 h3',
    mul_le_mul_of_nonneg_left g4 h4',
    mul_le_mul_of_nonneg_left g5 h5',
    mul_le_mul_of_nonneg_left g6 h6',
    mul_le_mul_of_nonneg_left g7 h7',
    mul_le_mul_of_nonneg_left g8 h8']

section
open LJSpectrum hiding E3

/- Finite interval version of the polynomial sign test. -/
def piece (p : List ℤ) (A C B E : ℤ) : List (ℤ × ℤ) → Bool
  | [] => decide (0 < C) && decide (0 ≤ E) && treeIv p A C B E
  | (u,v)::l => decide (0 < C) && decide (0 < v) &&
      treeIv p A C u v && piece p u v B E l

lemma piece_sound {p : List ℤ} {A C B E : ℤ} {cuts : List (ℤ × ℤ)} {x : ℝ}
    (h : piece p A C B E cuts = true) (hl : (A:ℝ) ≤ x*C) (hu : x*E < B) :
    0 ≤ ev p x := by
  induction cuts generalizing A C with
  | nil =>
    simp only [piece,Bool.and_eq_true,decide_eq_true_eq] at h
    exact testIv_sound (treeIv_sound h.2) h.1.1 h.1.2 hl hu
  | cons uv l ih =>
    obtain ⟨u,v⟩ := uv
    simp only [piece,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hh : x*v < u
    · exact testIv_sound (treeIv_sound h.1.2) h.1.1.1 h.1.1.2.le hl hh
    · exact ih h.2 (not_lt.mp hh)

def ceilingPoly (c : Coeff) (z : ℤ) : List ℤ :=
  LJSpectrum.add [128*z] (LJSpectrum.smul (-1) (monomial c))

lemma ceiling_of_piece {c : Coeff} {z A C B E : ℤ} {cuts : List (ℤ × ℤ)} {x : ℝ}
    (h : piece (ceilingPoly c z) A C B E cuts = true) (hl : (A:ℝ) ≤ x*C) (hu : x*E < B) :
    weight c x ≤ z := by
  have he := piece_sound h hl hu
  simp only [ceilingPoly,ev_add,ev_smul,monomial_ev,ev_cons,ev_nil] at he
  push_cast at he
  linarith only [he]

/- A Delsarte certificate on a unit circle normal to a given axis. -/
def planar (c : Coeff) (m : ℕ) (B E : ℤ) (cuts : List (ℤ × ℤ)) :=
  valid c && decide (0 < equatorFloor c) &&
    decide (16384 * diagonal c < ((m:ℤ)+1) * equatorFloor c) &&
    piece (ceilingPoly c 0) (-1) 1 B E cuts

lemma planar_sound {c : Coeff} {m : ℕ} {B E : ℤ} {cuts : List (ℤ × ℤ)}
    (hc : planar c m B E cuts = true)
    {α : Type} (S : Finset α) (x : α → E3) (hx : ∀ i ∈ S, ‖x i‖ = 1)
    (e : E3) (he : ‖e‖ = 1) (hp : ∀ i ∈ S, ⟪x i,e⟫ = 0)
    (hangle : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪x i,x j⟫ * E < B) :
    S.card ≤ m := by
  classical
  simp only [planar,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hv,h0⟩,hd⟩,hs⟩ := hc
  have hl := plane_weights hv S x hx e he hp
  have hu : ∑ i ∈ S, ∑ j ∈ S, weight c ⟪x i,x j⟫ ≤ (S.card:ℝ) * diagonal c := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply sum_le_sum
    intro i hi
    have hu : ∑ j ∈ S, weight c ⟪x i,x j⟫ ≤
        ∑ j ∈ S, (if i = j then (diagonal c:ℝ) else 0) := by
      refine sum_le_sum fun j hj => ?_
      split_ifs with h
      · subst j
        rw [real_inner_self_eq_norm_sq,hx i hi,one_pow,at_one]
      · have hb := abs_real_inner_le_norm (x i) (x j)
        rw [hx i hi,hx j hj] at hb
        have h1 := ceiling_of_piece hs (x := ⟪x i,x j⟫)
          (by norm_num; linarith [(abs_le.mp hb).1]) (hangle i hi j hj h)
        simpa using h1
    simpa [hi] using hu
  have hh : (0:ℝ) < equatorFloor c := by exact_mod_cast h0
  have hd' : 16384 * (diagonal c : ℝ) < ((m:ℝ)+1) * equatorFloor c := by exact_mod_cast hd
  by_contra! hmn
  have h1 : (m:ℝ)+1 ≤ S.card := by exact_mod_cast hmn
  have h2 : (0:ℝ) < S.card := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h3 := hd'.trans_le (mul_le_mul_of_nonneg_right h1 hh.le)
  linarith only [mul_lt_mul_of_pos_left h3 h2,hl,hu]

end

def planarC8 : Coeff := ⟨281953, 915616, 1529201, 1896918, 1853186, 1407276, 769456, 226677, 0⟩

theorem check8 : planar planarC8 8 19 25
    [(-8681388, 9219613), (-3879869, 7585474), (1224401, 7690790)] = true := by decide +kernel

def planarC7 : Coeff := ⟨318338, 1039730, 1684178, 1937944, 1644113, 971153, 301197, 0, 0⟩

theorem check7 : planar planarC7 7 7 10
    [(-1603024, 2242835), (-135105, 9237439)] = true := by decide +kernel

def planarC6 : Coeff := ⟨359750, 1179019, 1851988, 1887118, 1248804, 417334, 0, 0, 21929⟩

theorem check6 : planar planarC6 6 31 50
    [(-8918420, 9903867), (-1573665, 6910051)] = true := by decide +kernel

def planarC5 : Coeff := ⟨424678, 1378279, 1972264, 1569852, 584932, 0, 0, 34744, 0⟩

theorem check5 : planar planarC5 5 99 200
    [(-4658423, 9237320)] = true := by decide +kernel

def planarC4 : Coeff := ⟨520443, 1625636, 1894104, 851670, 0, 0, 61759, 0, 0⟩

theorem check4 : planar planarC4 4 3 10
    [(-7403594, 9134489)] = true := by decide +kernel

def planarC3 : Coeff := ⟨668447, 1853759, 1326211, 0, 0, 141900, 0, 0, 0⟩

theorem check3 : planar planarC3 3 (-3) 1000
    [] = true := by decide +kernel

def planarC2 : Coeff := ⟨921912, 1478203, 0, 0, 555290, 0, 0, 0, 0⟩

theorem check2 : planar planarC2 2 (-51) 100
    [] = true := by decide +kernel

end LJLeg

end

noncomputable section
namespace LJLeg
open Finset
open scoped RealInnerProductSpace ContDiff
open OMA.S_lennard_jones_space_ground_state_hcp

section
/- The contact annulus used for the angular correction. -/
def near (d : ℝ) : Prop := 0.965 ≤ d ∧ d < 0.985

def unitVec (x : E3) := ‖x‖⁻¹ • x

lemma unit_len {x : E3} (hx : 0 < ‖x‖) : ‖unitVec x‖ = 1 := by
  rw [unitVec,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx.ne']

lemma unit_inner (x y : E3) :
    ‖x‖*‖y‖*⟪unitVec x,unitVec y⟫ = ⟪x,y⟫ := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have h1 := norm_ne_zero_iff.mpr hx
  have h2 := norm_ne_zero_iff.mpr hy
  rw [unitVec,unitVec,real_inner_smul_left,real_inner_smul_right]
  field_simp

lemma unit_chord (x y : E3) :
    dist x y ^ 2 = (‖x‖-‖y‖)^2 + 2 * ‖x‖ * ‖y‖ * (1-⟪unitVec x,unitVec y⟫) := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left,inner_sub_right,real_inner_comm x y,
    real_inner_self_eq_norm_sq]
  linarith only [unit_inner x y]

lemma rescale_aux {p q T D : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : q ≤ p) (hs : p^2 ≤ T)
    (hd : 0.49 ≤ D) (hw : (p-q)^2 ≤ 0.1) :
    (p-q)^2*T ≤ (T-p*q)*D := by
  have hw' : p-q ≤ 0.4 := by nlinarith
  have h1 : p*(p-q) ≤ D := by nlinarith
  have h2 := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (show (p-q)^2 ≤ D by linarith))
  have h3 := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hq)) (sub_nonneg.mpr h1)
  linarith only [h2,h3]

lemma rescale_chord {x y : E3} {T D : ℝ} (hd : 0.49 ≤ D)
    (hl : D ≤ dist x y ^ 2) (hx : ‖x‖^2 ≤ T) (hy : ‖y‖^2 ≤ T)
    (ht : T ≤ 1) (hw : (‖x‖-‖y‖)^2 ≤ 0.1) :
    D ≤ 2*T*(1-⟪unitVec x,unitVec y⟫) := by
  rw [unit_chord] at hl
  have hp := norm_nonneg x
  have hq := norm_nonneg y
  have hxy : 0 < ‖x‖*‖y‖ := by
    rcases hp.eq_or_lt with h|h
    · rw [← h] at hl hw; nlinarith
    rcases hq.eq_or_lt with g|g
    · rw [← g] at hl hw; nlinarith
    positivity
  have h : (‖x‖-‖y‖)^2*T ≤ (T-‖x‖*‖y‖)*D := by
    rcases le_total ‖y‖ ‖x‖ with a|a
    · exact rescale_aux hp (by nlinarith) a hx hd hw
    · rw [sub_sq_comm,mul_comm ‖x‖ ‖y‖]
      exact rescale_aux hq (by nlinarith) a hy hd (by rwa [sub_sq_comm])
  have ht0 : 0 ≤ T := by nlinarith
  apply le_of_mul_le_mul_left _ hxy
  linarith only [mul_le_mul_of_nonneg_right hl ht0,h]

def middle (u v : E3) := (2:ℝ)⁻¹ • (u+v)
def pole (u v : E3) := unitVec (u-v)
def axial (u v x : E3) := ⟪x-middle u v,pole u v⟫
def radial (u v x : E3) := x-middle u v-axial u v x • pole u v

lemma pole_len {u v : E3} (h : 0.705 ≤ dist u v) : ‖pole u v‖ = 1 :=
  unit_len (by rw [← dist_eq_norm]; linarith)

lemma radial_orth {u v : E3} (h : 0.705 ≤ dist u v) (x : E3) :
    ⟪radial u v x,pole u v⟫ = 0 := by
  rw [radial,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,pole_len h]
  simp [axial]

lemma radial_chord {u v : E3} (h : 0.705 ≤ dist u v) (x y : E3) :
    dist (radial u v x) (radial u v y)^2 =
      dist x y^2 - (axial u v x - axial u v y)^2 := by
  have ha : ⟪x-y,pole u v⟫ = axial u v x - axial u v y := by
    simp only [axial,inner_sub_left]; ring
  have hb : radial u v x - radial u v y =
      (x-y) - (axial u v x-axial u v y) • pole u v := by
    rw [radial,radial,sub_smul]
    abel
  rw [dist_eq_norm,hb,norm_sub_sq_real,real_inner_smul_right,ha,norm_smul,
    Real.norm_eq_abs,pole_len h,mul_one,sq_abs,dist_eq_norm]
  ring

lemma radial_length {u v : E3} (h : 0.705 ≤ dist u v) (x : E3) :
    ‖radial u v x‖^2 = (dist x u ^ 2 + dist x v ^ 2)/2 - dist u v^2/4 - axial u v x ^ 2 := by
  have hh : ‖radial u v x‖^2 = ‖x-middle u v‖^2 - axial u v x^2 := by
    simpa [radial,axial,dist_eq_norm] using radial_chord h x (middle u v)
  rw [hh]
  simp only [middle,dist_eq_norm,← real_inner_self_eq_norm_sq,inner_sub_left,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right,inner_add_right,
    inner_add_left,real_inner_comm u v,real_inner_comm x u,real_inner_comm x v]
  ring

lemma axial_identity (u v x : E3) : 2*dist u v*axial u v x = dist x v^2-dist x u^2 := by
  by_cases h : u = v
  · simp [h]
  have hp := dist_pos.mpr h
  have he : dist u v * axial u v x = ⟪x-middle u v,u-v⟫ := by
    unfold axial pole unitVec
    rw [real_inner_smul_right,← dist_eq_norm]
    field_simp
  rw [mul_assoc,he]
  simp only [middle,dist_eq_norm,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
    real_inner_smul_left,inner_add_left,real_inner_comm u v,real_inner_comm x u,real_inner_comm x v]
  ring

end
end LJLeg

end

noncomputable section
namespace LJLeg
open Finset
open scoped RealInnerProductSpace ContDiff
open OMA.S_lennard_jones_space_ground_state_hcp

lemma diagonal_sum {N : ℕ} (f : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j ∈ ({i}ᶜ : Finset (Fin N)), f i j =
      (∑ i, ∑ j, f i j) - ∑ i, f i i := by
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_sum_compl ({i} : Finset (Fin N)) (f i),sum_singleton]
  ring

end LJLeg

end

noncomputable section
namespace LJLeg
open scoped RealInnerProductSpace
open OMA.S_lennard_jones_space_ground_state_hcp
def poly8T (t w : ℝ) : ℝ := (6435/16) * t^7 + (-9009/16) * (t^5 * w) + (3465/16) * (t^3 * w^2) + (-315/16) * (t * w^3)
def poly8W (t w : ℝ) : ℝ := (-3003/32) * t^6 + (3465/32) * (t^4 * w) + (-945/32) * (t^2 * w^2) + (35/32) * w^3
def poly8TT (t w : ℝ) : ℝ := (45045/16) * t^6 + (-45045/16) * (t^4 * w) + (10395/16) * (t^2 * w^2) + (-315/16) * w^3
def poly8TW (t w : ℝ) : ℝ := (-9009/16) * t^5 + (3465/8) * (t^3 * w) + (-945/16) * (t * w^2)
def poly8WW (t w : ℝ) : ℝ := (3465/32) * t^4 + (-945/16) * (t^2 * w) + (105/32) * w^2

set_option maxHeartbeats 1500000 in
lemma gradpoly8 : Grad poly8 poly8T poly8W := by
  intro t w u v ht hw
  refine ((((((ht.fun_pow 8).const_mul (6435/128)).fun_add (((ht.fun_pow 6).fun_mul hw).const_mul (-3003/32))).fun_add (((ht.fun_pow 4).fun_mul (hw.fun_pow 2)).const_mul (3465/64))).fun_add (((ht.fun_pow 2).fun_mul (hw.fun_pow 3)).const_mul (-315/32))).fun_add ((hw.fun_pow 4).const_mul (35/128))).congr_deriv ?_
  unfold poly8T poly8W
  norm_num; ring

set_option maxHeartbeats 1500000 in
lemma gradpoly8T : Grad poly8T poly8TT poly8TW := by
  intro t w u v ht hw
  refine (((((ht.fun_pow 7).const_mul (6435/16)).fun_add (((ht.fun_pow 5).fun_mul hw).const_mul (-9009/16))).fun_add (((ht.fun_pow 3).fun_mul (hw.fun_pow 2)).const_mul (3465/16))).fun_add ((ht.fun_mul (hw.fun_pow 3)).const_mul (-315/16))).congr_deriv ?_
  unfold poly8TT poly8TW
  norm_num; ring

set_option maxHeartbeats 1500000 in
lemma gradpoly8W : Grad poly8W poly8TW poly8WW := by
  intro t w u v ht hw
  refine (((((ht.fun_pow 6).const_mul (-3003/32)).fun_add (((ht.fun_pow 4).fun_mul hw).const_mul (3465/32))).fun_add (((ht.fun_pow 2).fun_mul (hw.fun_pow 2)).const_mul (-945/32))).fun_add ((hw.fun_pow 3).const_mul (35/32))).congr_deriv ?_
  unfold poly8TW poly8WW
  norm_num; ring

set_option maxHeartbeats 1500000 in
lemma advance8 (h : Rep poly8) : Rep (fun t w => (12155/128) * t^9 + (-6435/32) * (t^7 * w) + (9009/64) * (t^5 * w^2) + (-1155/32) * (t^3 * w^3) + (315/128) * (t * w^4)) := by
  have he := (h.raise gradpoly8 gradpoly8T gradpoly8W 17).scale (by norm_num : (0:ℝ) < 153)
  convert he using 1
  funext t w
  unfold raiseKernel poly8 poly8T poly8W poly8TT poly8TW poly8WW
  ring

def poly9 (t w : ℝ) : ℝ := (12155/128) * t^9 + (-6435/32) * (t^7 * w) + (9009/64) * (t^5 * w^2) + (-1155/32) * (t^3 * w^3) + (315/128) * (t * w^4)
def poly9T (t w : ℝ) : ℝ := (109395/128) * t^8 + (-45045/32) * (t^6 * w) + (45045/64) * (t^4 * w^2) + (-3465/32) * (t^2 * w^3) + (315/128) * w^4
def poly9W (t w : ℝ) : ℝ := (-6435/32) * t^7 + (9009/32) * (t^5 * w) + (-3465/32) * (t^3 * w^2) + (315/32) * (t * w^3)
def poly9TT (t w : ℝ) : ℝ := (109395/16) * t^7 + (-135135/16) * (t^5 * w) + (45045/16) * (t^3 * w^2) + (-3465/16) * (t * w^3)
def poly9TW (t w : ℝ) : ℝ := (-45045/32) * t^6 + (45045/32) * (t^4 * w) + (-10395/32) * (t^2 * w^2) + (315/32) * w^3
def poly9WW (t w : ℝ) : ℝ := (9009/32) * t^5 + (-3465/16) * (t^3 * w) + (945/32) * (t * w^2)

set_option maxHeartbeats 1500000 in
lemma gradpoly9 : Grad poly9 poly9T poly9W := by
  intro t w u v ht hw
  refine ((((((ht.fun_pow 9).const_mul (12155/128)).fun_add (((ht.fun_pow 7).fun_mul hw).const_mul (-6435/32))).fun_add (((ht.fun_pow 5).fun_mul (hw.fun_pow 2)).const_mul (9009/64))).fun_add (((ht.fun_pow 3).fun_mul (hw.fun_pow 3)).const_mul (-1155/32))).fun_add ((ht.fun_mul (hw.fun_pow 4)).const_mul (315/128))).congr_deriv ?_
  unfold poly9T poly9W
  norm_num; ring

set_option maxHeartbeats 1500000 in
lemma gradpoly9T : Grad poly9T poly9TT poly9TW := by
  intro t w u v ht hw
  refine ((((((ht.fun_pow 8).const_mul (109395/128)).fun_add (((ht.fun_pow 6).fun_mul hw).const_mul (-45045/32))).fun_add (((ht.fun_pow 4).fun_mul (hw.fun_pow 2)).const_mul (45045/64))).fun_add (((ht.fun_pow 2).fun_mul (hw.fun_pow 3)).const_mul (-3465/32))).fun_add ((hw.fun_pow 4).const_mul (315/128))).congr_deriv ?_
  unfold poly9TT poly9TW
  norm_num; ring

set_option maxHeartbeats 1500000 in
lemma gradpoly9W : Grad poly9W poly9TW poly9WW := by
  intro t w u v ht hw
  refine (((((ht.fun_pow 7).const_mul (-6435/32)).fun_add (((ht.fun_pow 5).fun_mul hw).const_mul (9009/32))).fun_add (((ht.fun_pow 3).fun_mul (hw.fun_pow 2)).const_mul (-3465/32))).fun_add ((ht.fun_mul (hw.fun_pow 3)).const_mul (315/32))).congr_deriv ?_
  unfold poly9TW poly9WW
  norm_num; ring

set_option maxHeartbeats 1500000 in
lemma advance9 (h : Rep poly9) : Rep (fun t w => (46189/256) * t^10 + (-109395/256) * (t^8 * w) + (45045/128) * (t^6 * w^2) + (-15015/128) * (t^4 * w^3) + (3465/256) * (t^2 * w^4) + (-63/256) * w^5) := by
  have he := (h.raise gradpoly9 gradpoly9T gradpoly9W 19).scale (by norm_num : (0:ℝ) < 190)
  convert he using 1
  funext t w
  unfold raiseKernel poly9 poly9T poly9W poly9TT poly9TW poly9WW
  ring

set_option maxHeartbeats 1500000 in
lemma rep9 : Rep poly9 := advance8 rep8

def poly10 (t w : ℝ) : ℝ := (46189/256) * t^10 + (-109395/256) * (t^8 * w) + (45045/128) * (t^6 * w^2) + (-15015/128) * (t^4 * w^3) + (3465/256) * (t^2 * w^4) + (-63/256) * w^5
def poly10T (t w : ℝ) : ℝ := (230945/128) * t^9 + (-109395/32) * (t^7 * w) + (135135/64) * (t^5 * w^2) + (-15015/32) * (t^3 * w^3) + (3465/128) * (t * w^4)
def poly10W (t w : ℝ) : ℝ := (-109395/256) * t^8 + (45045/64) * (t^6 * w) + (-45045/128) * (t^4 * w^2) + (3465/64) * (t^2 * w^3) + (-315/256) * w^4
def poly10TT (t w : ℝ) : ℝ := (2078505/128) * t^8 + (-765765/32) * (t^6 * w) + (675675/64) * (t^4 * w^2) + (-45045/32) * (t^2 * w^3) + (3465/128) * w^4
def poly10TW (t w : ℝ) : ℝ := (-109395/32) * t^7 + (135135/32) * (t^5 * w) + (-45045/32) * (t^3 * w^2) + (3465/32) * (t * w^3)
def poly10WW (t w : ℝ) : ℝ := (45045/64) * t^6 + (-45045/64) * (t^4 * w) + (10395/64) * (t^2 * w^2) + (-315/64) * w^3

set_option maxHeartbeats 1500000 in
lemma gradpoly10 : Grad poly10 poly10T poly10W := by
  intro t w u v ht hw
  refine (((((((ht.fun_pow 10).const_mul (46189/256)).fun_add (((ht.fun_pow 8).fun_mul hw).const_mul (-109395/256))).fun_add (((ht.fun_pow 6).fun_mul (hw.fun_pow 2)).const_mul (45045/128))).fun_add (((ht.fun_pow 4).fun_mul (hw.fun_pow 3)).const_mul (-15015/128))).fun_add (((ht.fun_pow 2).fun_mul (hw.fun_pow 4)).const_mul (3465/256))).fun_add ((hw.fun_pow 5).const_mul (-63/256))).congr_deriv ?_
  unfold poly10T poly10W
  norm_num; ring

set_option maxHeartbeats 1500000 in
lemma gradpoly10T : Grad poly10T poly10TT poly10TW := by
  intro t w u v ht hw
  refine ((((((ht.fun_pow 9).const_mul (230945/128)).fun_add (((ht.fun_pow 7).fun_mul hw).const_mul (-109395/32))).fun_add (((ht.fun_pow 5).fun_mul (hw.fun_pow 2)).const_mul (135135/64))).fun_add (((ht.fun_pow 3).fun_mul (hw.fun_pow 3)).const_mul (-15015/32))).fun_add ((ht.fun_mul (hw.fun_pow 4)).const_mul (3465/128))).congr_deriv ?_
  unfold poly10TT poly10TW
  norm_num; ring

set_option maxHeartbeats 1500000 in
lemma gradpoly10W : Grad poly10W poly10TW poly10WW := by
  intro t w u v ht hw
  refine ((((((ht.fun_pow 8).const_mul (-109395/256)).fun_add (((ht.fun_pow 6).fun_mul hw).const_mul (45045/64))).fun_add (((ht.fun_pow 4).fun_mul (hw.fun_pow 2)).const_mul (-45045/128))).fun_add (((ht.fun_pow 2).fun_mul (hw.fun_pow 3)).const_mul (3465/64))).fun_add ((hw.fun_pow 4).const_mul (-315/256))).congr_deriv ?_
  unfold poly10TW poly10WW
  norm_num; ring

set_option maxHeartbeats 1500000 in
lemma advance10 (h : Rep poly10) : Rep (fun t w => (88179/256) * t^11 + (-230945/256) * (t^9 * w) + (109395/128) * (t^7 * w^2) + (-45045/128) * (t^5 * w^3) + (15015/256) * (t^3 * w^4) + (-693/256) * (t * w^5)) := by
  have he := (h.raise gradpoly10 gradpoly10T gradpoly10W 21).scale (by norm_num : (0:ℝ) < 231)
  convert he using 1
  funext t w
  unfold raiseKernel poly10 poly10T poly10W poly10TT poly10TW poly10WW
  ring

set_option maxHeartbeats 1500000 in
lemma rep10 : Rep poly10 := advance9 rep9

def poly11 (t w : ℝ) : ℝ := (88179/256) * t^11 + (-230945/256) * (t^9 * w) + (109395/128) * (t^7 * w^2) + (-45045/128) * (t^5 * w^3) + (15015/256) * (t^3 * w^4) + (-693/256) * (t * w^5)
def poly11T (t w : ℝ) : ℝ := (969969/256) * t^10 + (-2078505/256) * (t^8 * w) + (765765/128) * (t^6 * w^2) + (-225225/128) * (t^4 * w^3) + (45045/256) * (t^2 * w^4) + (-693/256) * w^5
def poly11W (t w : ℝ) : ℝ := (-230945/256) * t^9 + (109395/64) * (t^7 * w) + (-135135/128) * (t^5 * w^2) + (15015/64) * (t^3 * w^3) + (-3465/256) * (t * w^4)
def poly11TT (t w : ℝ) : ℝ := (4849845/128) * t^9 + (-2078505/32) * (t^7 * w) + (2297295/64) * (t^5 * w^2) + (-225225/32) * (t^3 * w^3) + (45045/128) * (t * w^4)
def poly11TW (t w : ℝ) : ℝ := (-2078505/256) * t^8 + (765765/64) * (t^6 * w) + (-675675/128) * (t^4 * w^2) + (45045/64) * (t^2 * w^3) + (-3465/256) * w^4
def poly11WW (t w : ℝ) : ℝ := (109395/64) * t^7 + (-135135/64) * (t^5 * w) + (45045/64) * (t^3 * w^2) + (-3465/64) * (t * w^3)

set_option maxHeartbeats 1500000 in
lemma gradpoly11 : Grad poly11 poly11T poly11W := by
  intro t w u v ht hw
  refine (((((((ht.fun_pow 11).const_mul (88179/256)).fun_add (((ht.fun_pow 9).fun_mul hw).const_mul (-230945/256))).fun_add (((ht.fun_pow 7).fun_mul (hw.fun_pow 2)).const_mul (109395/128))).fun_add (((ht.fun_pow 5).fun_mul (hw.fun_pow 3)).const_mul (-45045/128))).fun_add (((ht.fun_pow 3).fun_mul (hw.fun_pow 4)).const_mul (15015/256))).fun_add ((ht.fun_mul (hw.fun_pow 5)).const_mul (-693/256))).congr_deriv ?_
  unfold poly11T poly11W
  norm_num; ring

set_option maxHeartbeats 1500000 in
lemma gradpoly11T : Grad poly11T poly11TT poly11TW := by
  intro t w u v ht hw
  refine (((((((ht.fun_pow 10).const_mul (969969/256)).fun_add (((ht.fun_pow 8).fun_mul hw).const_mul (-2078505/256))).fun_add (((ht.fun_pow 6).fun_mul (hw.fun_pow 2)).const_mul (765765/128))).fun_add (((ht.fun_pow 4).fun_mul (hw.fun_pow 3)).const_mul (-225225/128))).fun_add (((ht.fun_pow 2).fun_mul (hw.fun_pow 4)).const_mul (45045/256))).fun_add ((hw.fun_pow 5).const_mul (-693/256))).congr_deriv ?_
  unfold poly11TT poly11TW
  norm_num; ring

set_option maxHeartbeats 1500000 in
lemma gradpoly11W : Grad poly11W poly11TW poly11WW := by
  intro t w u v ht hw
  refine ((((((ht.fun_pow 9).const_mul (-230945/256)).fun_add (((ht.fun_pow 7).fun_mul hw).const_mul (109395/64))).fun_add (((ht.fun_pow 5).fun_mul (hw.fun_pow 2)).const_mul (-135135/128))).fun_add (((ht.fun_pow 3).fun_mul (hw.fun_pow 3)).const_mul (15015/64))).fun_add ((ht.fun_mul (hw.fun_pow 4)).const_mul (-3465/256))).congr_deriv ?_
  unfold poly11TW poly11WW
  norm_num; ring

set_option maxHeartbeats 1500000 in
lemma advance11 (h : Rep poly11) : Rep (fun t w => (676039/1024) * t^12 + (-969969/512) * (t^10 * w) + (2078505/1024) * (t^8 * w^2) + (-255255/256) * (t^6 * w^3) + (225225/1024) * (t^4 * w^4) + (-9009/512) * (t^2 * w^5) + (231/1024) * w^6) := by
  have he := (h.raise gradpoly11 gradpoly11T gradpoly11W 23).scale (by norm_num : (0:ℝ) < 276)
  convert he using 1
  funext t w
  unfold raiseKernel poly11 poly11T poly11W poly11TT poly11TW poly11WW
  ring

set_option maxHeartbeats 1500000 in
lemma rep11 : Rep poly11 := advance10 rep10

def poly12 (t w : ℝ) : ℝ := (676039/1024) * t^12 + (-969969/512) * (t^10 * w) + (2078505/1024) * (t^8 * w^2) + (-255255/256) * (t^6 * w^3) + (225225/1024) * (t^4 * w^4) + (-9009/512) * (t^2 * w^5) + (231/1024) * w^6

set_option maxHeartbeats 1500000 in
lemma rep12 : Rep poly12 := advance11 rep11

end LJLeg

end

noncomputable section
namespace LJWideLeg
open LJLeg (unitVec unit_len unit_inner unit_chord pole pole_len radial radial_chord radial_orth
  radial_length axial axial_identity planar planar_sound Coeff check2 check3 check4 check5 check6 check7 check8)
open Finset
open scoped RealInnerProductSpace ContDiff
open OMA.S_lennard_jones_space_ground_state_hcp

section
/- The contact annulus used for the angular correction. -/
def near (d : ℝ) : Prop := 0.935 ≤ d ∧ d < 1.015

lemma rescale_aux {p q T D : ℝ}
    (hp : 0 ≤ p) (hq : q ≤ p) (h0 : 0 ≤ q) (hs : p^2 ≤ T)
    (hd : 0.448 ≤ D) (hw : p^2-q^2 ≤ 0.2) :
    (p-q)^2*T ≤ (T-p*q)*D := by
  have hw' : (p-q)^2 ≤ 0.2 := by nlinarith [mul_le_mul_of_nonneg_right hq h0]
  have h1 : p*(p-q) ≤ D := by nlinarith [mul_le_mul_of_nonneg_right hq h0]
  have h2 := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (show (p-q)^2 ≤ D by linarith))
  have h3 := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hq)) (sub_nonneg.mpr h1)
  linarith only [h2,h3]

lemma rescale_chord {x y : E3} {T D : ℝ} (hd : 0.448 ≤ D)
    (hl : D ≤ dist x y ^ 2) (hx : ‖x‖^2 ≤ T) (hy : ‖y‖^2 ≤ T)
    (hw : ‖x‖^2-‖y‖^2 ≤ 0.2) (hw' : ‖y‖^2-‖x‖^2 ≤ 0.2) :
    D ≤ 2*T*(1-⟪unitVec x,unitVec y⟫) := by
  rw [unit_chord] at hl
  have hp := norm_nonneg x
  have hq := norm_nonneg y
  have hxy : 0 < ‖x‖*‖y‖ := by
    rcases hp.eq_or_lt with h|h
    · rw [← h] at hl hw hw'; nlinarith
    rcases hq.eq_or_lt with g|g
    · rw [← g] at hl hw hw'; nlinarith
    positivity
  have h : (‖x‖-‖y‖)^2*T ≤ (T-‖x‖*‖y‖)*D := by
    rcases le_total ‖y‖ ‖x‖ with a|a
    · exact rescale_aux hp a hq hx hd hw
    · rw [sub_sq_comm,mul_comm ‖x‖ ‖y‖]
      exact rescale_aux hq a hp hy hd hw'
  have ht0 : 0 ≤ T := by nlinarith
  apply le_of_mul_le_mul_left _ hxy
  linarith only [mul_le_mul_of_nonneg_right hl ht0,h]

def common (u v x : E3) : Prop := near (dist x u) ∧ near (dist x v)

lemma near.sq {r : ℝ} (h : near r) : 0.935^2 ≤ r^2 ∧ r^2 ≤ 1.015^2 := by
  obtain ⟨hl,hu⟩ := h
  constructor <;> nlinarith

lemma axial_bound {u v x : E3} (h : 0.705 ≤ dist u v) (hx : common u v x) :
    -0.11065 ≤ axial u v x ∧ axial u v x ≤ 0.11065 := by
  obtain ⟨h1,h2⟩ := hx.1.sq
  obtain ⟨h3,h4⟩ := hx.2.sq
  have hh := axial_identity u v x
  constructor
  · by_contra! h'
    nlinarith only [hh,h2,h3,mul_le_mul_of_nonneg_left h'.le (dist_nonneg (x := u) (y := v)),h]
  · by_contra! h'
    nlinarith only [hh,h1,h4,mul_le_mul_of_nonneg_left h'.le (dist_nonneg (x := u) (y := v)),h]

lemma radial_range {u v x : E3} (h : 0.705 ≤ dist u v) (hx : common u v x) :
    0.861 - dist u v^2/4 ≤ ‖radial u v x‖^2 ∧
    ‖radial u v x‖^2 ≤ 1.015^2 - dist u v^2/4 := by
  obtain ⟨h1,h2⟩ := hx.1.sq
  obtain ⟨h3,h4⟩ := hx.2.sq
  obtain ⟨hl,hr⟩ := axial_bound h hx
  rw [radial_length h]
  constructor <;> nlinarith [sq_nonneg (axial u v x)]

lemma radial_sep {u v x y : E3} (h : 0.705 ≤ dist u v) (hx : common u v x)
    (hy : common u v y) (hd : 0.705 ≤ dist x y) :
    0.448 ≤ dist (radial u v x) (radial u v y)^2 := by
  rw [radial_chord h]
  obtain ⟨hl,hr⟩ := axial_bound h hx
  obtain ⟨hl',hr'⟩ := axial_bound h hy
  have he : -0.2213 ≤ axial u v x - axial u v y := by linarith
  have he' : axial u v x - axial u v y ≤ 0.2213 := by linarith
  nlinarith

lemma ring_cosine {u v x y : E3} (h : 0.705 ≤ dist u v) (hx : common u v x)
    (hy : common u v y) (hd : 0.705 ≤ dist x y) :
    0.448 ≤ 2*(1.015^2 - dist u v^2/4)*
      (1-⟪unitVec (radial u v x),unitVec (radial u v y)⟫) := by
  have h1 := radial_range h hx
  have h2 := radial_range h hy
  exact rescale_chord (by norm_num) (radial_sep h hx hy hd) h1.2 h2.2
    (by linarith only [h1.2,h2.1]) (by linarith only [h2.2,h1.1])

lemma contact_cosine {x y : E3} (hx : near ‖x‖) (hy : near ‖y‖)
    (hd : 0.705 ≤ dist x y) :
    2*0.935^2*(1-⟪unitVec x,unitVec y⟫) ≤ dist x y ^ 2 ∧
    dist x y^2 ≤ 2*1.015^2*(1-⟪unitVec x,unitVec y⟫) := by
  have hx0 : 0 < ‖x‖ := by linarith [hx.1]
  have hy0 : 0 < ‖y‖ := by linarith [hy.1]
  constructor
  · have hh := abs_real_inner_le_norm (unitVec x) (unitVec y)
    rw [unit_len hx0,unit_len hy0] at hh
    have hh' : 0 ≤ 1 - ⟪unitVec x,unitVec y⟫ := by linarith [(abs_le.mp hh).2]
    have hm : 0.935^2 ≤ ‖x‖*‖y‖ := by
      simpa only [sq] using mul_le_mul hx.1 hy.1 (by norm_num) hx0.le
    rw [unit_chord]
    linarith only [mul_le_mul_of_nonneg_right hm hh',sq_nonneg (‖x‖-‖y‖)]
  · exact rescale_chord (by nlinarith) le_rfl hx.sq.2 hy.sq.2
      (by linarith only [hx.sq.2,hy.sq.1]) (by linarith only [hy.sq.2,hx.sq.1])

end

section
variable {α : Type} {S : Finset α} {x : α → E3} {u v : E3}

lemma common_planar (h : 0.705 ≤ dist u v)
    (hc : ∀ i ∈ S, common u v (x i))
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0.705 ≤ dist (x i) (x j))
    {c : Coeff} {m : ℕ} {B E : ℤ} {cuts : List (ℤ × ℤ)}
    (hw : planar c m B E cuts = true) (he : 0 < E) (hm : 1 ≤ m)
    (ht : 2*(1.015^2 - dist u v^2/4)*((E:ℝ)-B) < 0.448*E) :
    S.card ≤ m := by
  by_cases hn : S.card ≤ 1
  · exact le_trans hn hm
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (lt_of_not_ge hn)
  have hp : ∀ i ∈ S, 0 < ‖radial u v (x i)‖ := by
    intro k hk
    obtain ⟨l,hl,hkl⟩ : ∃ l ∈ S, k ≠ l := by
      by_cases he : k = i
      · exact ⟨j,hj,he.symm ▸ hij⟩
      exact ⟨i,hi,he⟩
    have hr := radial_range h (hc k hk)
    have ht := radial_range h (hc l hl)
    have hd := radial_sep h (hc k hk) (hc l hl) (hs k hk l hl hkl)
    by_contra! he
    have hz : radial u v (x k) = 0 := norm_le_zero_iff.mp he
    rw [hz,dist_zero_left] at hd
    rw [hz,norm_zero] at hr
    linarith only [hr.1,ht.2,hd]
  refine planar_sound hw S (fun i => unitVec (radial u v (x i)))
    (fun i hi => unit_len (hp i hi)) (pole u v) (pole_len h) ?_ ?_
  · intro i hi
    rw [unitVec,real_inner_smul_left,radial_orth h,mul_zero]
  · intro i hi j hj hij
    have he' : (0:ℝ) < E := by exact_mod_cast he
    have hh := ring_cosine h (hc i hi) (hc j hj) (hs i hi j hj hij)
    have hrad := (radial_range h (hc i hi)).2
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2*(1.015^2-dist u v^2/4) by linarith only [hrad,sq_nonneg ‖radial u v (x i)‖])
    linarith only [mul_le_mul_of_nonneg_right hh he'.le,ht]

lemma common_solo (h : 1.917 ≤ dist u v) (hc : ∀ i ∈ S, common u v (x i))
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0.705 ≤ dist (x i) (x j)) :
    S.card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  by_contra hij
  have h' : 0.705 ≤ dist u v := by linarith
  have hm := radial_sep h' (hc i hi) (hc j hj) (hs i hi j hj hij)
  have hi' := (radial_range h' (hc i hi)).2
  have hj' := (radial_range h' (hc j hj)).2
  have ht := norm_sub_le (radial u v (x i)) (radial u v (x j))
  rw [dist_eq_norm] at hm
  nlinarith [sq_nonneg (‖radial u v (x i)‖ - ‖radial u v (x j)‖),
    norm_nonneg (radial u v (x i) - radial u v (x j))]

def commonCap (r : ℝ) : ℕ :=
  if 1.917 ≤ r then 1 else if 1.879 ≤ r then 2 else
  if 1.797 ≤ r then 3 else if 1.686 ≤ r then 4 else
  if 1.532 ≤ r then 5 else if 1.328 ≤ r then 6 else
  if 1.066 ≤ r then 7 else 8

theorem common_limit (h : 0.705 ≤ dist u v) (hc : ∀ i ∈ S, common u v (x i))
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0.705 ≤ dist (x i) (x j)) :
    S.card ≤ commonCap (dist u v) := by
  unfold commonCap
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · exact common_solo h1 hc hs
  · refine common_planar h hc hs check2 (by decide) (by decide) ?_
    norm_num; nlinarith
  · refine common_planar h hc hs check3 (by decide) (by decide) ?_
    norm_num; nlinarith
  · refine common_planar h hc hs check4 (by decide) (by decide) ?_
    norm_num; nlinarith
  · refine common_planar h hc hs check5 (by decide) (by decide) ?_
    norm_num; nlinarith
  · refine common_planar h hc hs check6 (by decide) (by decide) ?_
    norm_num; nlinarith
  · refine common_planar h hc hs check7 (by decide) (by decide) ?_
    norm_num; nlinarith
  · refine common_planar h hc hs check8 (by decide) (by decide) ?_
    norm_num; nlinarith

end

end LJWideLeg

end

noncomputable section
namespace LJWideLeg
open LJLeg
open Finset
open scoped RealInnerProductSpace ContDiff
open OMA.S_lennard_jones_space_ground_state_hcp

/- Two contact radii receive weights (1-x,x) and (1-y,y). -/
def mix (A B C x y : ℝ) :=
  A*((1-x)*(1-y)) + B*((1-x)*y+x*(1-y)) + C*(x*y)

def good (A B C : ℤ) := decide (0 < A ∧ B^2 ≤ A*C)

section
variable {A B C : ℤ} {F : ℝ → ℝ → ℝ} {α : Type}

set_option maxHeartbeats 1500000 in
lemma psd (h : good A B C = true) (u v : ℝ) :
    0 ≤ (A:ℝ)*(u*u) + B*(u*v+v*u) + C*(v*v) := by
  obtain ⟨hl,hd⟩ := of_decide_eq_true h
  have ha : (0:ℝ) < A := by exact_mod_cast hl
  have hb : (B:ℝ)^2 ≤ A*C := by exact_mod_cast hd
  apply nonneg_of_mul_nonneg_right _ ha
  linarith only [sq_nonneg ((A:ℝ)*u+B*v),mul_le_mul_of_nonneg_right hb (sq_nonneg v)]

set_option maxHeartbeats 1500000 in
lemma mix_positive (h : good A B C = true) (S : Finset α) (w y : α → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, mix A B C (w i) (w j) * (y i*y j) := by
  have he (i j : α) : mix A B C (w i) (w j) * (y i*y j) =
      (A:ℝ) * (((1-w i)*y i)*((1-w j)*y j)) +
      B * (((1-w i)*y i)*(w j*y j)+(w i*y i)*((1-w j)*y j)) +
      C * ((w i*y i)*(w j*y j)) := by unfold mix; ring
  simp only [he,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  simpa only [mul_add] using psd h (∑ i ∈ S, (1-w i)*y i) (∑ i ∈ S, w i*y i)

set_option maxHeartbeats 1500000 in
lemma mix_kernel (hf : Rep F) (h : good A B C = true) (S : Finset α) (x : α → E3)
    (hx : ∀ i ∈ S, ‖x i‖ = 1) (w : α → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, mix A B C (w i) (w j) * F ⟪x i,x j⟫ 1 := by
  obtain ⟨I,ic,f,_,hr⟩ := hf
  have hfij (i : α) (hi : i ∈ S) (j : α) (hj : j ∈ S) :
      F ⟪x i,x j⟫ 1 = ∑ a, f a (x i)*f a (x j) := by
    rw [hr,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx i hi,hx j hj]
    norm_num
  have he : ∑ i ∈ S, ∑ j ∈ S, mix A B C (w i) (w j) * F ⟪x i,x j⟫ 1 =
      ∑ a, ∑ i ∈ S, ∑ j ∈ S, mix A B C (w i) (w j) * (f a (x i)*f a (x j)) := by
    rw [Finset.sum_comm (s := (univ : Finset I))]
    refine sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm (s := (univ : Finset I))]
    refine sum_congr rfl fun j hj => ?_
    rw [hfij i hi j hj,Finset.mul_sum]
  rw [he]
  exact sum_nonneg fun a _ => mix_positive h S w (fun i => f a (x i))

def trial (A B C t : ℝ) := 13*((A+B)*(1-t)+(B+C)*t)
def tax (A B C : ℝ) := 169*(A+2*B+C)/4

set_option maxHeartbeats 1500000 in
lemma tangent (h : good A B C = true) (S : Finset α) (w : α → ℝ) :
    (∑ i ∈ S, trial A B C (w i)) - tax A B C ≤
      ∑ i ∈ S, ∑ j ∈ S, mix A B C (w i) (w j) := by
  have hp := psd h ((∑ i ∈ S, (1-w i))-13/2) ((∑ i ∈ S, w i)-13/2)
  simp only [trial,tax,mix,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  linarith only [hp]

end

structure Basis where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ
  a5 : ℤ
  a6 : ℤ
  a7 : ℤ
  a8 : ℤ
  a9 : ℤ
  a10 : ℤ
  a11 : ℤ
  a12 : ℤ

def series (c : Basis) (t : ℝ) :=
  (c.a0:ℝ) +
  c.a1 * poly1 t 1 +
  c.a2 * poly2 t 1 +
  c.a3 * poly3 t 1 +
  c.a4 * poly4 t 1 +
  c.a5 * poly5 t 1 +
  c.a6 * poly6 t 1 +
  c.a7 * poly7 t 1 +
  c.a8 * poly8 t 1 +
  c.a9 * poly9 t 1 +
  c.a10 * poly10 t 1 +
  c.a11 * poly11 t 1 +
  c.a12 * poly12 t 1

def total (c : Basis) := c.a0 + c.a1 + c.a2 + c.a3 + c.a4 + c.a5 + c.a6 + c.a7 + c.a8 + c.a9 + c.a10 + c.a11 + c.a12

def coeffs (c : Basis) : List ℤ := [
  (4096) * c.a0 + (-2048) * c.a2 + (1536) * c.a4 + (-1280) * c.a6 + (1120) * c.a8 + (-1008) * c.a10 + (924) * c.a12,
  (4096) * c.a1 + (-6144) * c.a3 + (7680) * c.a5 + (-8960) * c.a7 + (10080) * c.a9 + (-11088) * c.a11,
  (6144) * c.a2 + (-15360) * c.a4 + (26880) * c.a6 + (-40320) * c.a8 + (55440) * c.a10 + (-72072) * c.a12,
  (10240) * c.a3 + (-35840) * c.a5 + (80640) * c.a7 + (-147840) * c.a9 + (240240) * c.a11,
  (17920) * c.a4 + (-80640) * c.a6 + (221760) * c.a8 + (-480480) * c.a10 + (900900) * c.a12,
  (32256) * c.a5 + (-177408) * c.a7 + (576576) * c.a9 + (-1441440) * c.a11,
  (59136) * c.a6 + (-384384) * c.a8 + (1441440) * c.a10 + (-4084080) * c.a12,
  (109824) * c.a7 + (-823680) * c.a9 + (3500640) * c.a11,
  (205920) * c.a8 + (-1750320) * c.a10 + (8314020) * c.a12,
  (388960) * c.a9 + (-3695120) * c.a11,
  (739024) * c.a10 + (-7759752) * c.a12,
  (1410864) * c.a11,
  (2704156) * c.a12]

set_option maxHeartbeats 1500000 in
lemma coeffs_ev (c : Basis) (t : ℝ) :
    LJSpectrum.ev (coeffs c) t = 4096 * series c t := by
  simp only [coeffs,LJSpectrum.ev_cons,LJSpectrum.ev_nil,series,
    poly1,poly2,poly3,poly4,poly5,poly6,poly7,poly8,poly9,poly10,poly11,poly12]
  push_cast
  ring

set_option maxHeartbeats 1500000 in
lemma series_one (c : Basis) : series c 1 = total c := by
  simp only [series,total,poly1,poly2,poly3,poly4,poly5,poly6,poly7,poly8,poly9,poly10,poly11,poly12]
  push_cast
  ring

structure Matrices where
  A : Basis
  B : Basis
  C : Basis

def feasible (g : Matrices) : Bool :=
  good g.A.a0 g.B.a0 g.C.a0 &&
  good g.A.a1 g.B.a1 g.C.a1 &&
  good g.A.a2 g.B.a2 g.C.a2 &&
  good g.A.a3 g.B.a3 g.C.a3 &&
  good g.A.a4 g.B.a4 g.C.a4 &&
  good g.A.a5 g.B.a5 g.C.a5 &&
  good g.A.a6 g.B.a6 g.C.a6 &&
  good g.A.a7 g.B.a7 g.C.a7 &&
  good g.A.a8 g.B.a8 g.C.a8 &&
  good g.A.a9 g.B.a9 g.C.a9 &&
  good g.A.a10 g.B.a10 g.C.a10 &&
  good g.A.a11 g.B.a11 g.C.a11 &&
  good g.A.a12 g.B.a12 g.C.a12

def kernel (g : Matrices) (v w t : ℝ) :=
  mix (series g.A t) (series g.B t) (series g.C t) v w

set_option maxHeartbeats 1500000 in
lemma kernel_sum (g : Matrices) (v w t : ℝ) : kernel g v w t =
    mix g.A.a0 g.B.a0 g.C.a0 v w +
    mix g.A.a1 g.B.a1 g.C.a1 v w * poly1 t 1 +
    mix g.A.a2 g.B.a2 g.C.a2 v w * poly2 t 1 +
    mix g.A.a3 g.B.a3 g.C.a3 v w * poly3 t 1 +
    mix g.A.a4 g.B.a4 g.C.a4 v w * poly4 t 1 +
    mix g.A.a5 g.B.a5 g.C.a5 v w * poly5 t 1 +
    mix g.A.a6 g.B.a6 g.C.a6 v w * poly6 t 1 +
    mix g.A.a7 g.B.a7 g.C.a7 v w * poly7 t 1 +
    mix g.A.a8 g.B.a8 g.C.a8 v w * poly8 t 1 +
    mix g.A.a9 g.B.a9 g.C.a9 v w * poly9 t 1 +
    mix g.A.a10 g.B.a10 g.C.a10 v w * poly10 t 1 +
    mix g.A.a11 g.B.a11 g.C.a11 v w * poly11 t 1 +
    mix g.A.a12 g.B.a12 g.C.a12 v w * poly12 t 1 := by
  unfold kernel series mix
  ring

set_option maxHeartbeats 1500000 in
theorem spherical {g : Matrices} (h : feasible g = true) {α : Type}
    (S : Finset α) (x : α → E3) (hx : ∀ i ∈ S, ‖x i‖ = 1) (w : α → ℝ) :
    (∑ i ∈ S, trial g.A.a0 g.B.a0 g.C.a0 (w i)) - tax g.A.a0 g.B.a0 g.C.a0 ≤
      ∑ i ∈ S, ∑ j ∈ S, kernel g (w i) (w j) ⟪x i,x j⟫ := by
  simp only [feasible,Bool.and_eq_true,and_assoc] at h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
  simp only [kernel_sum,sum_add_distrib]
  have p1 := mix_kernel rep1 h1 S x hx w
  have p2 := mix_kernel rep2 h2 S x hx w
  have p3 := mix_kernel rep3 h3 S x hx w
  have p4 := mix_kernel rep4 h4 S x hx w
  have p5 := mix_kernel rep5 h5 S x hx w
  have p6 := mix_kernel rep6 h6 S x hx w
  have p7 := mix_kernel rep7 h7 S x hx w
  have p8 := mix_kernel rep8 h8 S x hx w
  have p9 := mix_kernel rep9 h9 S x hx w
  have p10 := mix_kernel rep10 h10 S x hx w
  have p11 := mix_kernel rep11 h11 S x hx w
  have p12 := mix_kernel rep12 h12 S x hx w
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (tangent h0 S w) p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12

end LJWideLeg

end

noncomputable section
namespace LJWideLeg
open LJLeg (unitVec unit_len unit_chord piece piece_sound)
open Finset
open scoped RealInnerProductSpace ContDiff
open OMA.S_lennard_jones_space_ground_state_hcp
open LJSpectrum hiding E3

def coord (r : ℝ) := (1000*r-935)/80

set_option maxHeartbeats 1500000 in
lemma coord_nonneg {r : ℝ} (h : near r) : 0 ≤ coord r ∧ 0 ≤ 1-coord r := by
  unfold coord
  constructor <;> linarith [h.1,h.2]

def line (h k : ℤ) (d : ℝ) := (h:ℝ) + k*d^2

def obj (M P N t a b : ℝ) := M+2*P*a*b*(1-t)-N*(a^2+b^2-2*a*b*t)

set_option maxHeartbeats 1500000 in
lemma box {g : Matrices} {x y t M P N : ℝ} (hn : 0 ≤ N)
    (hx : near x) (hy : near y)
    (ha : 1000000 * series g.A t ≤ obj M P N t 935 935)
    (hb : 1000000 * series g.B t ≤ obj M P N t 935 1015)
    (hc : 1000000 * series g.C t ≤ obj M P N t 1015 1015) :
    1000000 * kernel g (coord x) (coord y) t ≤ obj M P N t (1000*x) (1000*y) := by
  obtain ⟨hl,hr⟩ := coord_nonneg hx
  obtain ⟨hs,ht⟩ := coord_nonneg hy
  have he : obj M P N t (1000*x) (1000*y) =
      mix (obj M P N t 935 935) (obj M P N t 935 1015) (obj M P N t 1015 1015)
        (coord x) (coord y) + 6400*N*(coord x*(1-coord x)+coord y*(1-coord y)) := by
    unfold obj mix coord
    ring
  rw [he]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  unfold kernel mix
  linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hr ht),
    mul_le_mul_of_nonneg_right hb (add_nonneg (mul_nonneg hr hs) (mul_nonneg hl ht)),
    mul_le_mul_of_nonneg_right hc (mul_nonneg hl hs)]

def intercept (l u h k P N : ℤ) := 1000000*h+min ((k-P+N)*l^2) ((k-P+N)*u^2)

def major (l u h k P N x y : ℤ) (c : Basis) : List ℤ :=
  LJSpectrum.add [4096*(intercept l u h k P N+2*P*x*y-N*(x^2+y^2)),4096*2*x*y*(N-P)]
    (LJSpectrum.smul (-1000000) (coeffs c))

set_option maxHeartbeats 1500000 in
lemma major_ok {l u h k P N x y i j r s : ℤ} {c : Basis} {t : ℝ}
    (ht : piece (major l u h k P N x y c) i j r s [] = true)
    (hl : (i:ℝ) ≤ t*j) (hr : t*s < r) :
    1000000 * series c t ≤ obj (intercept l u h k P N) P N t x y := by
  have he := piece_sound ht hl hr
  simp only [major,ev_add,ev_smul,coeffs_ev,ev_cons,ev_nil] at he
  push_cast at he
  unfold obj
  linarith only [he]

set_option maxHeartbeats 1500000 in
lemma line_bound {l u h k P N : ℤ} (hp : 0 ≤ P) {x y : E3} {d : ℝ}
    (hd : dist x y = d) (hl : (l:ℝ)^2 ≤ (1000*d)^2) (hu : (1000*d)^2 ≤ (u:ℝ)^2) :
    obj (intercept l u h k P N) P N ⟪unitVec x,unitVec y⟫ (1000*‖x‖) (1000*‖y‖) ≤
      1000000 * line h k d := by
  have ht := unit_chord x y
  rw [hd] at ht
  have hh : (intercept l u h k P N:ℝ) ≤ 1000000*h+((k:ℝ)-P+N)*(1000*d)^2 := by
    unfold intercept
    push_cast
    refine add_le_add le_rfl ?_
    rcases le_total 0 ((k:ℝ)-P+N) with h1|h1
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left hl h1)
    · exact min_le_of_right_le (mul_le_mul_of_nonpos_left hu h1)
  have hP : (0:ℝ) ≤ P := by exact_mod_cast hp
  unfold obj line
  linarith only [hh,congrArg (fun z : ℝ => (P:ℝ)*z) ht,
    congrArg (fun z : ℝ => (N:ℝ)*z) ht,mul_nonneg hP (sq_nonneg (‖x‖-‖y‖))]

structure Dual where
  pos : ℤ
  neg : ℤ
  num : ℤ
  den : ℤ

def wedge (g : Matrices) (l u h k i j : ℤ) (w : Dual) : Bool :=
  decide (0 ≤ w.pos ∧ 0 ≤ w.neg ∧ 0 < w.den) &&
  piece (major l u h k w.pos w.neg 935 935 g.A) i j w.num w.den [] &&
  piece (major l u h k w.pos w.neg 935 1015 g.B) i j w.num w.den [] &&
  piece (major l u h k w.pos w.neg 1015 1015 g.C) i j w.num w.den []

def sectors (g : Matrices) (l u h k : ℤ) : ℤ → ℤ → List Dual → Bool
  | i,j,[] => decide (0 < j ∧ (2*1015^2-l^2)*j < 2*1015^2*i)
  | i,j,w::ws => wedge g l u h k i j w && sectors g l u h k w.num w.den ws

def boundAt (g : Matrices) (d z : ℝ) : Prop :=
  ∀ x y : E3, near ‖x‖ → near ‖y‖ → dist x y = d →
    kernel g (coord ‖x‖) (coord ‖y‖) ⟪unitVec x,unitVec y⟫ ≤ z

set_option maxHeartbeats 1500000 in
lemma sectors_sound {g : Matrices} {l u h k i j : ℤ} {ws : List Dual} {x y : E3}
    (hx : near ‖x‖) (hy : near ‖y‖) {d : ℝ}
    (hd : dist x y = d) (hl : (l:ℝ)^2 ≤ (1000*d)^2) (hu : (1000*d)^2 ≤ (u:ℝ)^2)
    (ht : 2*1015^2 * ⟪unitVec x,unitVec y⟫ ≤ 2*1015^2-(l:ℝ)^2)
    (hs : sectors g l u h k i j ws = true)
    (hi : (i:ℝ) ≤ ⟪unitVec x,unitVec y⟫ * j) :
    kernel g (coord ‖x‖) (coord ‖y‖) ⟪unitVec x,unitVec y⟫ ≤ line h k d := by
  induction ws generalizing i j with
  | nil =>
    rw [sectors,decide_eq_true_eq] at hs
    have hj : (0:ℝ) < j := by exact_mod_cast hs.1
    have hm : (2*1015^2-(l:ℝ)^2)*j < 2*1015^2*i := by exact_mod_cast hs.2
    linarith only [mul_le_mul_of_nonneg_right ht hj.le,hi,hm]
  | cons w ws ih =>
    rw [sectors,Bool.and_eq_true] at hs
    rcases lt_or_ge (⟪unitVec x,unitVec y⟫ * w.den) (w.num:ℝ) with hb|hb
    · have hq := hs.1
      simp only [wedge,Bool.and_eq_true,decide_eq_true_eq] at hq
      obtain ⟨⟨⟨⟨hp,hn,_⟩,ha⟩,hc⟩,he⟩ := hq
      have hw := box (g := g) (by exact_mod_cast hn : (0:ℝ) ≤ w.neg) hx hy
        (by simpa only [Int.cast_ofNat] using major_ok ha hi hb)
        (by simpa only [Int.cast_ofNat] using major_ok hc hi hb)
        (by simpa only [Int.cast_ofNat] using major_ok he hi hb)
          (M := intercept l u h k w.pos w.neg) (P := w.pos) (t := ⟪unitVec x,unitVec y⟫)
      linarith only [hw,line_bound (h := h) (k := k) (N := w.neg) hp hd hl hu]
    · exact ih hs.2 hb

def check_angles (g : Matrices) (l u h k : ℤ) (ws : List Dual) : Bool :=
  if u = 0 then decide (2030 ≤ l) else
    sectors g l u h k (max (-(2*935^2)) (2*935^2-u^2)) (2*935^2) ws

set_option maxHeartbeats 1500000 in
theorem check_angles_sound {g : Matrices} {l u h k : ℤ} {ws : List Dual} {d : ℝ}
    (hc : check_angles g l u h k ws = true)
    (hl : 705 ≤ l) (hl' : (l:ℝ) ≤ 1000*d) (hu' : u = 0 ∨ 1000*d < (u:ℝ)) :
    boundAt g d (line h k d) := by
  intro x y hx hy hd
  have h0 : (705:ℝ) ≤ l := by exact_mod_cast hl
  have hsep : 0.705 ≤ dist x y := by linarith
  unfold check_angles at hc
  by_cases hu : u = 0
  · rw [if_pos hu,decide_eq_true_eq] at hc
    have hs : (2030:ℝ) ≤ l := by exact_mod_cast hc
    have ht := norm_sub_le x y
    rw [← dist_eq_norm] at ht
    linarith [hx.2,hy.2]
  rw [if_neg hu] at hc
  have hhi := hu'.resolve_left hu
  obtain ⟨h1,h2⟩ := contact_cosine hx hy hsep
  have hab := abs_real_inner_le_norm (unitVec x) (unitVec y)
  rw [unit_len (by linarith [hx.1]),unit_len (by linarith [hy.1])] at hab
  have h3 : (l:ℝ)^2 ≤ (1000*d)^2 := pow_le_pow_left₀ (by linarith) hl' 2
  have h4 : (1000*d)^2 ≤ (u:ℝ)^2 := pow_le_pow_left₀ (by linarith) hhi.le 2
  rw [hd] at h1 h2
  refine sectors_sound hx hy hd h3 h4 ?_ hc ?_
  · linarith only [h2,h3]
  · rw [Int.cast_max]
    push_cast
    refine max_le ?_ ?_
    · linarith only [(abs_le.mp hab).1]
    · linarith only [h1,h4]

end LJWideLeg

end

noncomputable section
namespace LJWideLeg
open LJLeg (unitVec unit_len unit_chord piece piece_sound)
open Finset
open scoped RealInnerProductSpace ContDiff Classical
open OMA.S_lennard_jones_space_ground_state_hcp
open LJSpectrum hiding E3

def tier (l : ℤ) : ℕ :=
  if 1917 ≤ l then 1 else if 1879 ≤ l then 2 else if 1797 ≤ l then 3 else
  if 1686 ≤ l then 4 else if 1532 ≤ l then 5 else if 1328 ≤ l then 6 else
  if 1066 ≤ l then 7 else 8

set_option maxHeartbeats 1500000 in
lemma cap_le_tier {l : ℤ} {d : ℝ} (hd : (l:ℝ) ≤ 1000*d) : commonCap d ≤ tier l := by
  unfold tier
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · have hc : (1917:ℝ) ≤ l := by exact_mod_cast h1
    have ht : 1.917 ≤ d := by linarith
    rw [commonCap,if_pos ht]
  · have hc : (1879:ℝ) ≤ l := by exact_mod_cast h2
    have ht : 1.879 ≤ d := by linarith
    rw [commonCap,if_pos ht]
    split_ifs <;> decide
  · have hc : (1797:ℝ) ≤ l := by exact_mod_cast h3
    have ht : 1.797 ≤ d := by linarith
    rw [commonCap,if_pos ht]
    split_ifs <;> decide
  · have hc : (1686:ℝ) ≤ l := by exact_mod_cast h4
    have ht : 1.686 ≤ d := by linarith
    rw [commonCap,if_pos ht]
    split_ifs <;> decide
  · have hc : (1532:ℝ) ≤ l := by exact_mod_cast h5
    have ht : 1.532 ≤ d := by linarith
    rw [commonCap,if_pos ht]
    split_ifs <;> decide
  · have hc : (1328:ℝ) ≤ l := by exact_mod_cast h6
    have ht : 1.328 ≤ d := by linarith
    rw [commonCap,if_pos ht]
    split_ifs <;> decide
  · have hc : (1066:ℝ) ≤ l := by exact_mod_cast h7
    have ht : 1.066 ≤ d := by linarith
    rw [commonCap,if_pos ht]
    split_ifs <;> decide
  · unfold commonCap; split_ifs <;> decide

def fee (g : Matrices) := tax g.A.a0 g.B.a0 g.C.a0

def diag (g : Matrices) (d : ℝ) :=
  mix (total g.A) (total g.B) (total g.C) (coord d) (coord d)

def rebate (g : Matrices) (d : ℝ) := trial g.A.a0 g.B.a0 g.C.a0 (coord d) - diag g d

def reward (g : Matrices) (d : ℝ) := if near d then rebate g d else 0

def surcharge (g : Matrices) (d z : ℝ) := reward g d - (commonCap d:ℝ)*z

/- 80 squared times the tangent reward less the diagonal. -/
def rebatePoly (g : Matrices) : List ℤ :=
  let v : List ℤ := [1015,-1000]
  let w : List ℤ := [-935,1000]
  LJSpectrum.add
    (LJSpectrum.smul (80*13)
      (LJSpectrum.add (LJSpectrum.smul (g.A.a0+g.B.a0) v) (LJSpectrum.smul (g.B.a0+g.C.a0) w)))
    (LJSpectrum.add (LJSpectrum.smul (-(total g.A)) (LJSpectrum.mul v v))
      (LJSpectrum.add (LJSpectrum.smul (-2*total g.B) (LJSpectrum.mul v w))
        (LJSpectrum.smul (-(total g.C)) (LJSpectrum.mul w w))))

set_option maxHeartbeats 1500000 in
lemma rebate_eq (g : Matrices) (d : ℝ) : ev (rebatePoly g) d = 6400 * rebate g d := by
  simp only [rebatePoly,ev_add,ev_mul,ev_smul,ev_cons,ev_nil]
  push_cast
  unfold rebate diag trial mix coord
  ring

structure Strip where
  stop : ℤ
  z0 : ℤ
  z1 : ℤ
  b0 : ℤ
  b1 : ℤ
  angles : List Dual
  radii : List (ℤ × ℤ)

def localCheck (z : List ℤ) (l u : ℤ) : Bool :=
  piece z l 1000 (if u = 0 then 1 else u) (if u = 0 then 0 else 1000) []

set_option maxHeartbeats 1500000 in
lemma local_sound {z : List ℤ} {l u : ℤ} {d : ℝ} (h : localCheck z l u = true)
    (hl : (l:ℝ) ≤ 1000*d) (hu : u = 0 ∨ 1000*d < (u:ℝ)) : 0 ≤ ev z d := by
  unfold localCheck at h
  refine piece_sound h ?_ ?_
  · push_cast; linarith
  · split_ifs with hs
    · norm_num
    · push_cast; linarith [hu.resolve_left hs]

def pays (g : Matrices) (l : ℤ) (s : Strip) : Bool :=
  let u := s.stop
  let c := (tier l:ℤ)
  let z := [s.z0,0,s.z1]
  let cost := LJSpectrum.add [s.b0,0,s.b1] (LJSpectrum.smul c z)
  localCheck z l u &&
    if 935 ≤ l ∧ 0 < u ∧ u ≤ 1015 then
      localCheck (LJSpectrum.add (rebatePoly g) (LJSpectrum.smul (-6400) cost)) l u
    else decide ((0 < u ∧ u ≤ 935) ∨ 1015 ≤ l) &&
      localCheck (LJSpectrum.smul (-1) cost) l u

set_option maxHeartbeats 1500000 in
lemma pays_sound {g : Matrices} {l : ℤ} {s : Strip} {d : ℝ} (h : pays g l s = true)
    (hl : (l:ℝ) ≤ 1000*d) (hu : s.stop = 0 ∨ 1000*d < (s.stop:ℝ)) :
    0 ≤ line s.z0 s.z1 d ∧ line s.b0 s.b1 d ≤ surcharge g d (line s.z0 s.z1 d) := by
  unfold pays at h
  rw [Bool.and_eq_true] at h
  have hz : 0 ≤ line s.z0 s.z1 d := by
    have hh := local_sound h.1 hl hu
    simp only [ev_cons,ev_nil] at hh
    unfold line
    push_cast at hh
    linarith only [hh]
  refine ⟨hz,?_⟩
  have hm := mul_le_mul_of_nonneg_right
    (show (commonCap d:ℝ) ≤ (tier l:ℝ) by exact_mod_cast cap_le_tier hl) hz
  unfold surcharge
  refine le_trans ?_ (sub_le_sub_left hm (reward g d))
  have hh := h.2
  unfold reward line
  split_ifs at hh with hc
  · obtain ⟨ha,hb,he⟩ := hc
    have ha' : (935:ℝ) ≤ l := by exact_mod_cast ha
    have he' : (s.stop:ℝ) ≤ 1015 := by exact_mod_cast he
    rw [if_pos (show near d from ⟨by linarith,by linarith [hu.resolve_left hb.ne']⟩)]
    have ht := local_sound hh hl hu
    simp only [ev_add,ev_smul,ev_cons,ev_nil,rebate_eq] at ht
    push_cast at ht
    linarith only [ht]
  · rw [Bool.and_eq_true,decide_eq_true_eq] at hh
    have hn : ¬near d := by
      intro hx
      rcases hh.1 with hq|hq
      · have ht : (s.stop:ℝ) ≤ 935 := by exact_mod_cast hq.2
        linarith [hx.1,hu.resolve_left hq.1.ne']
      · have ht : (1015:ℝ) ≤ l := by exact_mod_cast hq
        linarith [hx.2]
    rw [if_neg hn]
    have ht := local_sound hh.2 hl hu
    simp only [ev_add,ev_smul,ev_cons,ev_nil] at ht
    push_cast at ht
    linarith only [ht]

end LJWideLeg

end

noncomputable section
namespace LJWideLeg
open LJLeg (piece piece_sound)
open Finset
open scoped RealInnerProductSpace ContDiff Classical
open OMA.S_lennard_jones_space_ground_state_hcp
open LJSpectrum hiding E3

def Charge (g : Matrices) (d z : ℝ) := 0 ≤ z ∧ boundAt g d z

end LJWideLeg

end

namespace LJWideLeg.SectorData
def g : Matrices := ⟨⟨553968220334, 1174368498970, 1241220315661, 1360824354235, 1348825745765, 717098908434, 47030211673, 31203434052, 275210777908, 219635338726, 44331292122, 13566767799, 13608226120⟩, ⟨262521640597, 422187103404, 258353520842, 350863482474, 563462098120, 360245595097, -58474787457, -26110284022, 304193448597, 330140824171, 100996682731, -18555567902, -11738516319⟩, ⟨156698823089, 238030764862, 53775084686, 91804792547, 356995210541, 371557050045, 72704531143, 21848630766, 355805618261, 496245556564, 230094461118, 25379226240, 10125737310⟩⟩

def rows : List Strip := [
  ⟨840, 1815103498780, -1743306344046, -14520827990240, 13946450752368, [⟨0, 0, 14219801935, 23056600336⟩,
    ⟨0, 0, 7343833031, 11528300168⟩,
    ⟨0, 0, 15155530189, 23056600336⟩,
    ⟨0, 0, 3905848579, 5764150084⟩,
    ⟨0, 734306900152, 16091258443, 23056600336⟩,
    ⟨0, 1288875873335, 8279561285, 11528300168⟩,
    ⟨0, 1743306344196, 2432426671, 3293800048⟩,
    ⟨0, 3236038703722, 31268500000041209, 41209000000000000⟩], []⟩,
  ⟨900, 1037129347310, -1033209432250, -8297034778480, 8265675458000, [⟨0, 0, 16228870, 29408929⟩,
    ⟨0, 0, 16673011, 29408929⟩,
    ⟨0, 0, 17117152, 29408929⟩,
    ⟨0, 0, 17561293, 29408929⟩,
    ⟨0, 426916830466, 18005434, 29408929⟩,
    ⟨0, 757469251075, 18449575, 29408929⟩,
    ⟨0, 1033209432147, 18893716, 29408929⟩,
    ⟨0, 1510977644854, 553000000000841, 841000000000000⟩], []⟩,
  ⟨935, 502125743224, -485874119992, -4017005945792, 3886992959936, [⟨0, 0, 338481, 659344⟩,
    ⟨0, 0, 173645, 329672⟩,
    ⟨0, 0, 356099, 659344⟩,
    ⟨0, 0, 91227, 164836⟩,
    ⟨0, 268156962216, 373717, 659344⟩,
    ⟨0, 485874120035, 191263, 329672⟩,
    ⟨0, 797904864636, 55905, 94192⟩,
    ⟨0, 1036952417219, 25009000000041209, 41209000000000000⟩], []⟩,
  ⟨960, 319955773155, -317456158500, -10746128705205, 15991516487833, [⟨0, 0, 11199869343, 23056600336⟩,
    ⟨0, 0, 5748083479, 11528300168⟩,
    ⟨0, 0, 11792464573, 23056600336⟩,
    ⟨0, 0, 3022190547, 5764150084⟩,
    ⟨0, 169213955974, 12385059803, 23056600336⟩,
    ⟨0, 317456158494, 6340678709, 11528300168⟩,
    ⟨0, 513650358012, 1853950719, 3293800048⟩,
    ⟨0, 681167671762, 23724500000041209, 41209000000000000⟩], []⟩,
  ⟨975, 276283362938, -290633386380, 1307448674427, 3077066583121, [⟨164545499945, 0, 10798697545, 23056600336⟩,
    ⟨88620452343, 0, 5538286277, 11528300168⟩,
    ⟨2685947259, 0, 11354447563, 23056600336⟩,
    ⟨0, 84119941321, 2908080643, 5764150084⟩,
    ⟨0, 173866652129, 11910197581, 23056600336⟩,
    ⟨0, 262881405653, 6094036295, 11528300168⟩,
    ⟨0, 371176483054, 1780849657, 3293800048⟩,
    ⟨0, 482886735232, 22777000000041209, 41209000000000000⟩], [(1145683, 5854237)]⟩,
  ⟨990, -280248443652, 294912567401, 14491755906813, -10792892399833, [⟨294912567385, 0, 86099179, 190550416⟩,
    ⟨190139548082, 0, 44230835, 95275208⟩,
    ⟨113698094704, 0, 90824161, 190550416⟩,
    ⟨28987872619, 0, 23296663, 47637604⟩,
    ⟨0, 60556754775, 95549143, 190550416⟩,
    ⟨0, 151310466607, 48955817, 95275208⟩,
    ⟨0, 244019163123, 14324875, 27221488⟩,
    ⟨0, 338860951061, 22196500000041209, 41209000000000000⟩], [(1764468, 8951215)]⟩,
  ⟨1015, -192614502119, 223023041632, 25375332284151, -22037639380704, [⟨365072480797, 0, 9798403893, 23056600336⟩,
    ⟨223023041582, 0, 5062830449, 11528300168⟩,
    ⟨125510738176, 0, 10452917903, 23056600336⟩,
    ⟨11275139451, 0, 2695043727, 5764150084⟩,
    ⟨0, 0, 11107431913, 23056600336⟩,
    ⟨0, 0, 5717344459, 11528300168⟩,
    ⟨0, 0, 1680277989, 3293800048⟩,
    ⟨0, 9720375557, 21607000000041209, 41209000000000000⟩], []⟩,
  ⟨1066, -904979437351, 914977629261, 7239835498808, -7319821034088, [⟨914977629261, 0, 5158883, 13987600⟩,
    ⟨856031083790, 0, 2710507, 6993800⟩,
    ⟨784326739773, 0, 1136629, 2797520⟩,
    ⟨656958114546, 0, 1486319, 3496900⟩,
    ⟨219190208207, 0, 6207407, 13987600⟩,
    ⟨28803202395, 0, 3234769, 6993800⟩,
    ⟨0, 0, 6731669, 13987600⟩,
    ⟨0, 0, 500000000001, 1000000000000⟩], []⟩,
  ⟨1130, -517612420282, 639133865616, 3623286941974, -4473937059312, [⟨639133865616, 0, 10521210671, 36025938025⟩,
    ⟨517608241454, 0, 11326369367, 36025938025⟩,
    ⟨357470321103, 0, 12131528063, 36025938025⟩,
    ⟨217965713531, 0, 12936686759, 36025938025⟩,
    ⟨0, 0, 2748369091, 7205187605⟩,
    ⟨0, 0, 14547004151, 36025938025⟩,
    ⟨0, 0, 2193166121, 5146562575⟩,
    ⟨0, 0, 18481880000041209, 41209000000000000⟩], []⟩,
  ⟨1250, 25475277835, 317770450852, -178326944845, -2224393155964, [⟨317770450880, 0, 202599137, 1441037521⟩,
    ⟨300407088610, 0, 251942003, 1441037521⟩,
    ⟨243361151222, 0, 301284869, 1441037521⟩,
    ⟨151297701264, 0, 350627735, 1441037521⟩,
    ⟨0, 0, 399970601, 1441037521⟩,
    ⟨0, 0, 449313467, 1441037521⟩,
    ⟨0, 0, 71236619, 205862503⟩,
    ⟨0, 0, 15671000000041209, 41209000000000000⟩], []⟩,
  ⟨1328, 536463024767, -5406023010, -3755241173369, 37842161070, [⟨0, 0, 3261803627, 144103752100⟩,
    ⟨0, 0, 3885460633, 72051876050⟩,
    ⟨0, 5406023009, 2456007781, 28820750420⟩,
    ⟨0, 0, 4197289136, 36025938025⟩,
    ⟨0, 0, 21298274183, 144103752100⟩,
    ⟨0, 0, 12903695911, 72051876050⟩,
    ⟨0, 0, 4330929923, 20586250300⟩,
    ⟨0, 0, 9959000000041209, 41209000000000000⟩], []⟩,
  ⟨1450, 1285295778573, -442831373840, -7711774671438, 2656988243040, [⟨0, 0, -22937304499, 144103752100⟩,
    ⟨0, 0, -8347258049, 72051876050⟩,
    ⟨0, 210657698116, -10451727697, 144103752100⟩,
    ⟨0, 352323266161, -1052234824, 36025938025⟩,
    ⟨0, 394641594589, 406769821, 28820750420⟩,
    ⟨0, 441125970018, 4138318753, 72051876050⟩,
    ⟨0, 442831373819, 2074203701, 20586250300⟩,
    ⟨0, 420727699221, 5937320000041209, 41209000000000000⟩], []⟩,
  ⟨1532, 1799360451537, -739432719668, -10796162709222, 4436596318008, [⟨0, 0, -51764833, 171348100⟩,
    ⟨0, 281801963783, -22434707, 85674050⟩,
    ⟨0, 450981956090, -7594799, 34269620⟩,
    ⟨0, 593872931364, -7769644, 42837025⟩,
    ⟨0, 673220632601, -24183157, 171348100⟩,
    ⟨0, 735062101885, -8643869, 85674050⟩,
    ⟨0, 892519666724, -1484617, 24478300⟩,
    ⟨0, 898041991974, -999999999951, 49000000000000⟩], [(3354749, 7008206)]⟩,
  ⟨1570, 981280715783, -390425051221, -4906403578915, 1952125256105, [⟨0, 0, -54172630639, 144103752100⟩,
    ⟨0, 56526844821, -24648442589, 72051876050⟩,
    ⟨0, 190421332913, -44421139717, 144103752100⟩,
    ⟨0, 293129386499, -9886348564, 36025938025⟩,
    ⟨0, 381378090638, -6933929759, 28820750420⟩,
    ⟨0, 506090790177, -14896951667, 72051876050⟩,
    ⟨0, 603066369442, -3559736839, 20586250300⟩,
    ⟨0, 670907414433, -5731479999958791, 41209000000000000⟩], [(3623414, 7205791)]⟩,
  ⟨1590, 503733209846, -196841853734, -2518666049230, 984209268670, [⟨0, 0, -597608475, 1441037521⟩,
    ⟨0, 0, -552645013, 1441037521⟩,
    ⟨0, 79425240293, -507681551, 1441037521⟩,
    ⟨0, 161875746286, -462718089, 1441037521⟩,
    ⟨0, 250274086504, -417754627, 1441037521⟩,
    ⟨0, 337042850570, -372791165, 1441037521⟩,
    ⟨0, 413797103543, -46832529, 205862503⟩,
    ⟨0, 481707382275, -8088999999958791, 41209000000000000⟩], [(5128943, 9912614)]⟩,
  ⟨1600, 266872599419, -103396989700, -1334362997095, 516984948500, [⟨14953036018, 0, -2504554005, 5764150084⟩,
    ⟨0, 0, -1166827447, 2882075042⟩,
    ⟨0, 32265526370, -2162755783, 5764150084⟩,
    ⟨0, 101935028515, -497964168, 1441037521⟩,
    ⟨0, 177581658504, -1820957561, 5764150084⟩,
    ⟨0, 248717730581, -825029225, 2882075042⟩,
    ⟨0, 316527903433, -211308477, 823450012⟩,
    ⟨0, 380628795929, -9352999999958791, 41209000000000000⟩], []⟩,
  ⟨1610, 164923119414, -63625292004, -824615597070, 318126460020, [⟨31229946831, 0, -2608305739, 5764150084⟩,
    ⟨13164616221, 0, -1217666825, 2882075042⟩,
    ⟨0, 3633367054, -2262361561, 5764150084⟩,
    ⟨0, 63625292004, -522347368, 1441037521⟩,
    ⟨0, 132069274125, -1916417383, 5764150084⟩,
    ⟨0, 198698249845, -871722647, 2882075042⟩,
    ⟨0, 264232701833, -224353315, 823450012⟩,
    ⟨0, 327919460838, -9990999999958791, 41209000000000000⟩], []⟩,
  ⟨1630, 10, 0, -50, 0, [⟨56444911969, 0, -14318647, 29408929⟩,
    ⟨46278286904, 0, -13357165, 29408929⟩,
    ⟨22840357929, 0, -12395683, 29408929⟩,
    ⟨0, 11126296955, -11434201, 29408929⟩,
    ⟨0, 76298668419, -10472719, 29408929⟩,
    ⟨0, 142064186970, -9511237, 29408929⟩,
    ⟨0, 209098655135, -8549755, 29408929⟩,
    ⟨0, 276225175995, -216999999999159, 841000000000000⟩], [(4407999, 8103883)]⟩,
  ⟨1660, -100637230982, 37877688657, 503186154910, -189388443285, [⟨71063869114, 0, -3113827705, 5764150084⟩,
    ⟨71381069915, 0, -1453681931, 2882075042⟩,
    ⟨67720503495, 0, -2700900019, 5764150084⟩,
    ⟨35495532602, 0, -623609044, 1441037521⟩,
    ⟨0, 0, -2287972333, 5764150084⟩,
    ⟨0, 50825601603, -1040754245, 2882075042⟩,
    ⟨0, 111869431089, -267863521, 823450012⟩,
    ⟨0, 177570111479, -11928999999958791, 41209000000000000⟩], [(5017470, 9041197)]⟩,
  ⟨1686, -168526635703, 62850344464, 842633178515, -314251722320, [⟨59353766413, 0, -84982334487, 144103752100⟩,
    ⟨66822174943, 0, -39893671973, 72051876050⟩,
    ⟨68793853183, 0, -14918470681, 28820750420⟩,
    ⟨63550316338, 0, -17349340716, 36025938025⟩,
    ⟨37302317596, 0, -64202372323, 144103752100⟩,
    ⟨0, 0, -29503690891, 72051876050⟩,
    ⟨0, 9385844976, -7687484463, 20586250300⟩,
    ⟨0, 58027839743, -13902999999958791, 41209000000000000⟩], []⟩,
  ⟨1745, -115129294601, 44956677687, 460517178404, -179826710748, [⟨16281945006, 0, -401364777699, 576415008400⟩,
    ⟨28414909480, 0, -187642540999, 288207504200⟩,
    ⟨40111285601, 0, -349205386297, 576415008400⟩,
    ⟨44956677687, 0, -80781422649, 144103752100⟩,
    ⟨44263892392, 0, -59409198979, 115283001680⟩,
    ⟨23780842214, 0, -135483149597, 288207504200⟩,
    ⟨0, 0, -34983800499, 82345001200⟩,
    ⟨0, 0, -15642919999958791, 41209000000000000⟩], []⟩,
  ⟨1797, 63660759668, -13598485790, -254643038672, 54393943160, [⟨0, 0, -28848361662, 36025938025⟩,
    ⟨0, 0, -54372849017, 72051876050⟩,
    ⟨0, 0, -5104897471, 7205187605⟩,
    ⟨0, 12140402860, -47725100403, 72051876050⟩,
    ⟨0, 13598485790, -22200613048, 36025938025⟩,
    ⟨0, 9044154239, -41077351789, 72051876050⟩,
    ⟨0, 13598485790, -2696676963, 5146562575⟩,
    ⟨0, 2580560449, -19691499999958791, 41209000000000000⟩], []⟩,
  ⟨1850, 99999994683, -25104286338, -299999984049, 75312859014, [⟨0, 0, -523771818621, 576415008400⟩,
    ⟨0, 0, -247828112821, 288207504200⟩,
    ⟨0, 0, -467540632663, 576415008400⟩,
    ⟨0, 0, -109856259921, 144103752100⟩,
    ⟨0, 21806744644, -82261889341, 115283001680⟩,
    ⟨0, 25104286345, -191596926863, 288207504200⟩,
    ⟨0, 24945900440, -50725465821, 82345001200⟩,
    ⟨0, 23971828457, -23375179999958791, 41209000000000000⟩], []⟩,
  ⟨1879, 116054408155, -30348567287, -348163224465, 91045701861, [⟨0, 29768062943, -39463, 41209⟩,
    ⟨0, 29768062943, -37717, 41209⟩,
    ⟨0, 15130724561, -35971, 41209⟩,
    ⟨0, 15542301007, -34225, 41209⟩,
    ⟨0, 25868920513, -32479, 41209⟩,
    ⟨0, 30348567286, -30733, 41209⟩,
    ⟨0, 33658083163, -4141, 5887⟩,
    ⟨0, 33720707479, -27240999999958791, 41209000000000000⟩], []⟩,
  ⟨1900, 86397937956, -21749528478, -172795875912, 43499056956, [⟨0, 21749528475, -15893341, 16483600⟩,
    ⟨0, 23724872394, -7651541, 8241800⟩,
    ⟨0, 18586574823, -14712823, 16483600⟩,
    ⟨0, 6506534653, -3530641, 4120900⟩,
    ⟨0, 15886336977, -2706461, 3296720⟩,
    ⟨0, 21337640964, -6471023, 8241800⟩,
    ⟨0, 26611101428, -1764541, 2354800⟩,
    ⟨0, 29586858548, -29403819999958791, 41209000000000000⟩], []⟩,
  ⟨1917, 116289663650, -30426599930, -232579327300, 60853199860, [⟨0, 29464836349, -159727, 164836⟩,
    ⟨0, 30426599930, -77309, 82418⟩,
    ⟨0, 28111489389, -149509, 164836⟩,
    ⟨0, 26662518461, -36100, 41209⟩,
    ⟨0, 26531058714, -139291, 164836⟩,
    ⟨0, 27314619598, -67091, 82418⟩,
    ⟨0, 28657750224, -18439, 23548⟩,
    ⟨0, 30199962739, -30990999999958791, 41209000000000000⟩], []⟩,
  ⟨1935, 102553849249, -26689102258, -102553849249, 26689102258, [⟨0, 28733843610, -16037589, 16483600⟩,
    ⟨0, 30408509483, -7795789, 8241800⟩,
    ⟨0, 29456472037, -15145567, 16483600⟩,
    ⟨0, 26689102262, -3674889, 4120900⟩,
    ⟨0, 26633914459, -2850709, 3296720⟩,
    ⟨0, 26668173257, -6903767, 8241800⟩,
    ⟨0, 27445022137, -1908789, 2354800⟩,
    ⟨0, 28636670543, -32288779999958791, 41209000000000000⟩], []⟩,
  ⟨1960, 102708261601, -26731873353, -102708261601, 26731873353, [⟨0, 27457805835, -644277, 659344⟩,
    ⟨0, 29576794522, -314605, 329672⟩,
    ⟨0, 29494612783, -614143, 659344⟩,
    ⟨0, 26728868373, -149769, 164836⟩,
    ⟨0, 26731873358, -584009, 659344⟩,
    ⟨0, 26670088591, -284471, 329672⟩,
    ⟨0, 26680291609, -79125, 94192⟩,
    ⟨0, 27104080895, -33675499999958791, 41209000000000000⟩], []⟩,
  ⟨2030, 10, 0, -10, 0, [⟨0, 26207925372, -3307, 3364⟩,
    ⟨0, 28611866069, -1625, 1682⟩,
    ⟨0, 28952300716, -3193, 3364⟩,
    ⟨0, 28690402461, -784, 841⟩,
    ⟨0, 26828100513, -3079, 3364⟩,
    ⟨0, 26801903224, -1511, 1682⟩,
    ⟨0, 26784403442, -2965, 3364⟩,
    ⟨0, 26707672829, -726999999999159, 841000000000000⟩], [(762281, 948504)]⟩,
  ⟨0, 0, 0, 0, 0, [], [(10072822, 8392667), (7929467, 4883038), (3629091, 1704154), (8656567, 2960919), (21888255, 5544766), (41694743, 6423987), (127983922, 9607343), (220776347, 6269160), (133708358, 604439)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 128000000 in
lemma feasible_ok : feasible g = true := by decide +kernel
end LJWideLeg.SectorData

noncomputable section
namespace LJWideLeg
open LJLeg (unitVec unit_len diagonal_sum)
open Finset
open scoped RealInnerProductSpace ContDiff
open OMA.S_lennard_jones_space_ground_state_hcp

section
open scoped Classical
variable {N : ℕ}

def shell (x : Fin N → E3) (i : Fin N) :=
  univ.filter (fun j => near (dist (x i) (x j)))

lemma mem_shell {x : Fin N → E3} {i j : Fin N} :
    j ∈ shell x i ↔ near (dist (x i) (x j)) := by simp [shell]

lemma not_shell_self (x : Fin N → E3) (i : Fin N) : i ∉ shell x i := by
  simp [mem_shell,near]; norm_num

def direction (x : Fin N → E3) (i j : Fin N) := unitVec (x j-x i)

lemma direction_unit {x : Fin N → E3} {i j : Fin N} (h : j ∈ shell x i) :
    ‖direction x i j‖ = 1 := by
  apply unit_len
  rw [← dist_eq_norm,dist_comm]
  linarith [(mem_shell.mp h).1]

def triangle (g : Matrices) (x : Fin N → E3) (i j k : Fin N) :=
  kernel g (coord (dist (x i) (x j))) (coord (dist (x i) (x k))) ⟪direction x i j,direction x i k⟫

def contribution (g : Matrices) (x : Fin N → E3) (i j k : Fin N) : ℝ :=
  if j ∈ shell x i ∧ k ∈ shell x i then triangle g x i j k else 0

lemma off_diagonal (g : Matrices) (x : Fin N → E3) (i : Fin N) :
    ∑ j, ∑ k ∈ ({j}ᶜ : Finset (Fin N)), contribution g x i j k =
    (∑ j ∈ shell x i, ∑ k ∈ shell x i, triangle g x i j k) -
      ∑ j ∈ shell x i, diag g (dist (x i) (x j)) := by
  rw [diagonal_sum]
  congr 1
  · simp only [shell,Finset.sum_filter,contribution,Finset.mem_filter,Finset.mem_univ,true_and,
      ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero]
  · conv_rhs => rw [shell,Finset.sum_filter]
    refine sum_congr rfl fun j _ => ?_
    unfold contribution
    by_cases hj : j ∈ shell x i
    · rw [if_pos ⟨hj,hj⟩,if_pos (mem_shell.mp hj),triangle,real_inner_self_eq_norm_sq,
        direction_unit hj,one_pow,kernel,series_one,series_one,series_one,diag]
    · simp [hj,mt mem_shell.mpr hj]

lemma total_reward (g : Matrices) (x : Fin N → E3) (i : Fin N) :
    ∑ j ∈ ({i}ᶜ : Finset (Fin N)), reward g (dist (x i) (x j)) =
      ∑ j ∈ shell x i, rebate g (dist (x i) (x j)) := by
  have h : shell x i = ({i}ᶜ : Finset (Fin N)).filter
      (fun j => near (dist (x i) (x j))) := by
    ext j
    simp only [mem_shell,mem_filter,mem_compl,mem_singleton]
    exact ⟨fun hj => ⟨by rintro rfl; exact not_shell_self x _ (mem_shell.mpr hj),hj⟩,
      fun hj => hj.2⟩
  rw [h,Finset.sum_filter]
  exact sum_congr rfl fun j _ => rfl

lemma reward_bound {g : Matrices} (hv : feasible g = true)
    (x : Fin N → E3) (i : Fin N) :
    ∑ j ∈ ({i}ᶜ : Finset (Fin N)), reward g (dist (x i) (x j)) ≤
    fee g + ∑ j, ∑ k ∈ ({j}ᶜ : Finset (Fin N)), contribution g x i j k := by
  rw [total_reward,off_diagonal]
  have h := spherical hv (shell x i) (direction x i) (fun _ hj => direction_unit hj)
    (fun j => coord (dist (x i) (x j)))
  simp only [rebate,fee,triangle,sum_sub_distrib]
  linarith only [h]

end

section
open scoped Classical
open LJPack
variable {N : ℕ}

lemma pair_charge (g : Matrices) (x : Fin N → E3) (hs : Sep univ x 0.705)
    {j k : Fin N} (hjk : j ≠ k) {z : ℝ} (hz : Charge g (dist (x j) (x k)) z) :
    ∑ i, contribution g x i j k ≤ (commonCap (dist (x j) (x k)) : ℝ) * z := by
  let S := univ.filter (fun i => j ∈ shell x i ∧ k ∈ shell x i)
  have hc : ∀ i ∈ S, common (x j) (x k) (x i) := by
    intro i hi
    obtain ⟨hl,hr⟩ := (mem_filter.mp hi).2
    exact ⟨mem_shell.mp hl,mem_shell.mp hr⟩
  have hm := common_limit (hs j (mem_univ _) k (mem_univ _) hjk) hc
    (fun i _ l _ => hs i (mem_univ _) l (mem_univ _))
  have hz' := hz.1
  calc
    _ = ∑ i ∈ S, triangle g x i j k := by
      simp only [S,Finset.sum_filter,contribution]
    _ ≤ ∑ _i ∈ S, (z:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨h1,h2⟩ := hc i hi
      unfold triangle direction
      rw [dist_comm (x i) (x j),dist_comm (x i) (x k),dist_eq_norm,dist_eq_norm]
      exact hz.2 (x j-x i) (x k-x i)
        (by rwa [← dist_eq_norm,dist_comm])
        (by rwa [← dist_eq_norm,dist_comm]) (by simp [dist_eq_norm])
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hz'

/- Sum over all centres, then charge each ordered outer edge for its
    common neighbours. The factor 169 is the square of the trial count 13. -/
theorem sum_charge {g : Matrices} (hv : feasible g = true)
    (x : Fin N → E3) (hs : Sep univ x 0.705) (z : Fin N → Fin N → ℝ)
    (hz : ∀ i j, i ≠ j → Charge g (dist (x i) (x j)) (z i j)) :
    ∑ i, ∑ j ∈ ({i}ᶜ : Finset (Fin N)),
        (surcharge g (dist (x i) (x j)) (z i j):ℝ) ≤ (N:ℝ)*fee g := by
  have h := Finset.sum_le_sum (s := univ) (fun i _ => reward_bound hv x i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hh : ∑ i, ∑ j, ∑ k ∈ ({j}ᶜ : Finset (Fin N)), contribution g x i j k ≤
      ∑ j, ∑ k ∈ ({j}ᶜ : Finset (Fin N)),
        (commonCap (dist (x j) (x k)):ℝ) * z j k := by
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun k hk =>
      pair_charge g x hs (Ne.symm (by simpa using hk)) (hz j k (Ne.symm (by simpa using hk)))
  simp only [surcharge,sum_sub_distrib]
  linarith only [h,hh]

end

end LJWideLeg

end

/-
Adapted from Horacio Pérez-Sánchez, LJStability, commit 1e2843c5d662182b5df4431c06c3dc36ecf99358.
Source: https://github.com/hperez-ucam/lennard-jones-stability-lean
New certificates, generic shifted comparison and application by @0thomas.

MIT License

Copyright (c) 2026 Horacio Pérez-Sánchez

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

section
open MeasureTheory Set Real
open scoped RealInnerProductSpace
namespace LJSpectrum

variable (p : List ℤ)

/- Variant with a real slack term depending on the pair. -/
lemma real_H_at {A C D : ℤ} {Z : ℝ} (hA : 0 < A) (hC : 0 < C)
    {x : E3} (hx : x ≠ 0)
    (hq : 0 ≤ ev (comparison p A C D 0) (‖x‖^2) +
      Z*((A:ℝ)^12*‖x‖^12*(1+‖x‖^2)^((qc p).length+1))) :
    H p x ≤ 4 * π * (D * V (A / C * ‖x‖) + Z) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have ha : (0 : ℝ) < A := by exact_mod_cast hA
  have hc : (0 : ℝ) < C := by exact_mod_cast hC
  have h := radial_fourier (W p) (W_continuous p) (by simpa using W_int p 1) (W_int p 2) hx
  rw [H, h]
  set r := ‖x‖
  have hI : ∫ k in Ioi 0, k * sin (r * k) * W p k
      = ∫ k in Ioi 0, k ^ (0 + 1) * ev (qc p) k * exp (-k) * sin (r * k) :=
    integral_congr_ae (Filter.Eventually.of_forall fun k => by simp only [W]; ring)
  have hs := sin_list r (qc p) 0
  rw [← hI] at hs
  set I := ∫ k in Ioi 0, k * sin (r * k) * W p k
  have hQ := hq
  have hbin : ev [1, 1] (r ^ 2) = 1 + r ^ 2 := by simp
  simp only [comparison, ev_add, ev_smul, ev_mul, ev_pow, hbin] at hQ
  set T := ev (sumG (qc p) 0) (r ^ 2)
  set m := (qc p).length + 1 with hm
  have hm' : 0 + (qc p).length + 1 = m := by omega
  rw [hm'] at hs
  have hP : 0 < (1 + r ^ 2) ^ m := by positivity
  have hIr : I / r * (1 + r ^ 2) ^ m = T := by
    rw [div_mul_eq_mul_div, hs]; field_simp
  have key : I / r ≤ D * V (A / C * r) + Z := by
    have e : (D * V (A / C * r) + Z - I / r) * ((1 + r ^ 2) ^ m * ((A:ℝ) ^ 12 * r ^ 12))
        = (D * (C ^ 12 - 2 * C ^ 6 * (A:ℝ) ^ 6 * r ^ 6) + Z * (A:ℝ)^12 * r^12)
          * (1 + r ^ 2) ^ m - (A:ℝ) ^ 12 * r ^ 12 * T := by
      rw [← hIr]
      have : (D * V (A / C * r)) * ((A:ℝ) ^ 12 * r ^ 12)
          = D * ((C:ℝ) ^ 12 - 2 * C ^ 6 * (A:ℝ) ^ 6 * r ^ 6) := by
        unfold V; field_simp
      linear_combination (1 + r ^ 2) ^ m * this
    have he : 0 ≤ (D * V (A / C * r) + Z - I / r) *
        ((1 + r ^ 2) ^ m * ((A:ℝ) ^ 12 * r ^ 12)) := by
      rw [e]
      simp only [ev_cons, ev_nil] at hQ
      push_cast at hQ
      refine hQ.trans_eq ?_
      ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left he (by positivity))
  calc 4 * π / r * I = 4 * π * (I / r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)

end LJSpectrum
end

noncomputable section
namespace LJSize
open LJLeg (piece piece_sound)
open LJWideLeg (Strip Matrices line pays pays_sound check_angles check_angles_sound surcharge Charge fee)
open Finset
open scoped RealInnerProductSpace ContDiff Classical
open OMA.S_lennard_jones_space_ground_state_hcp
open LJSpectrum hiding E3

/- Rational scale A/C, energy denominator D, flat allowance Z, multiplier m C^2. -/
structure Data where
  A : ℤ
  C : ℤ
  D : ℤ
  Z : ℤ
  m : ℤ

def Data.R (v : Data) := v.m*v.C^2
def Data.scale (v : Data) := (v.C:ℝ)/v.A
def Data.valid (v : Data) := 0 < v.A ∧ 0 < v.C ∧ 0 < v.D ∧ 0 ≤ v.Z ∧ 0 ≤ v.m

set_option maxHeartbeats 1500000 in
lemma Data.Rpos {v : Data} (h : v.valid) : (0:ℝ) ≤ v.R := by
  have hm := h.2.2.2.2
  unfold Data.R
  positivity

set_option maxHeartbeats 1500000 in
lemma Data.scale_pos {v : Data} (h : v.valid) : 0 < v.scale := by
  obtain ⟨ha,hc,_⟩ := h
  unfold Data.scale
  positivity

set_option maxHeartbeats 1500000 in
lemma Data.scale_eq {v : Data} (h : v.valid) : (v.A:ℝ)*v.scale = v.C := by
  unfold Data.scale
  have ha : (0:ℝ) < v.A := by exact_mod_cast h.1
  field_simp

/- Cache the common 144th power. Check every coefficient simultaneously
by comparing the integer evaluation at a base exceeding twice the
combined absolute coefficient masses. -/
def binom144 : List ℤ := [
  1, 144, 10296, 487344,
  17178876, 481008528, 11143364232, 219683466288,
  3762079360182, 56849199220528, 767464189477128, 9349109217266832,
  103619293824707388, 1052134368066259632, 9844971586905715128, 85323087086516197776,
  687917389635036844569, 5179613286663806829696, 36545049300350192631744, 242351379570743382715776,
  1514696122317146141973600, 8943919960348862933558400, 50004643414677733673985600, 265242021590899282966358400,
  1337261858854117218288723600, 6418856922499762647785873280, 29378614376056605964866112320, 128395425791654796439044490880,
  536509457772271827977435908320, 2146037831089087311909743633280, 8226478352508168028987350594240, 30252210715675198558211547346560,
  106828119089728044908684526567540, 362568161759077000902202029562560, 1183678410448751385298365449454240, 3720132147124647210937719983999040,
  11263733445460737388672541062663760, 32877924651615125350719849588315840, 92577314150600484540184839630257760, 251620392306760291314348538482239040,
  660503529805245764700164913515877480, 1675423587798672183629686609893933120, 4108776893887219878901374305216074080, 9746401004104568084835818119349757120,
  22372420486694576740191309773961942480, 49716489970432392755980688386582094400, 106998532762452323540045394571122333600, 223103323632347398019669120595106142400,
  450854633173702033498081347869276996100, 883307036421946841139098150927563094400, 1678283369201698998164286486762369879360, 3093306602058033447596920191287505267840,
  5532259884449944435125261111341115190560, 9603168101309337510028755136667596179840, 16183116615169439137270679952532430599360, 26481463552095445860988385376871250071680,
  42086611716723119314785112473956093863920, 64975821597747973678966489433476074737280, 97463732396621960518449734150214112105920, 142065779425584552620113171812176502391680,
  201259854186244782878493660067250045054880, 277144717240074782980220777797524652206720, 371016315014938822376747170277331389244480, 482910124305158467220528062900653554254720,
  611183126073716185075980829608639654603630, 752225385936881458555053328749094959512160, 900390992257782351906806257139068209113040, 1048216379046373484309416239654437616579360,
  1186950899802511151350368389020466124656040, 1307366208478128224675768080660223557592160, 1400749509083708812152608657850239525991600, 1459936108059076790130887896914334153850400,
  1480212998448786189993816895482588794876100, 1459936108059076790130887896914334153850400, 1400749509083708812152608657850239525991600, 1307366208478128224675768080660223557592160,
  1186950899802511151350368389020466124656040, 1048216379046373484309416239654437616579360, 900390992257782351906806257139068209113040, 752225385936881458555053328749094959512160,
  611183126073716185075980829608639654603630, 482910124305158467220528062900653554254720, 371016315014938822376747170277331389244480, 277144717240074782980220777797524652206720,
  201259854186244782878493660067250045054880, 142065779425584552620113171812176502391680, 97463732396621960518449734150214112105920, 64975821597747973678966489433476074737280,
  42086611716723119314785112473956093863920, 26481463552095445860988385376871250071680, 16183116615169439137270679952532430599360, 9603168101309337510028755136667596179840,
  5532259884449944435125261111341115190560, 3093306602058033447596920191287505267840, 1678283369201698998164286486762369879360, 883307036421946841139098150927563094400,
  450854633173702033498081347869276996100, 223103323632347398019669120595106142400, 106998532762452323540045394571122333600, 49716489970432392755980688386582094400,
  22372420486694576740191309773961942480, 9746401004104568084835818119349757120, 4108776893887219878901374305216074080, 1675423587798672183629686609893933120,
  660503529805245764700164913515877480, 251620392306760291314348538482239040, 92577314150600484540184839630257760, 32877924651615125350719849588315840,
  11263733445460737388672541062663760, 3720132147124647210937719983999040, 1183678410448751385298365449454240, 362568161759077000902202029562560,
  106828119089728044908684526567540, 30252210715675198558211547346560, 8226478352508168028987350594240, 2146037831089087311909743633280,
  536509457772271827977435908320, 128395425791654796439044490880, 29378614376056605964866112320, 6418856922499762647785873280,
  1337261858854117218288723600, 265242021590899282966358400, 50004643414677733673985600, 8943919960348862933558400,
  1514696122317146141973600, 242351379570743382715776, 36545049300350192631744, 5179613286663806829696,
  687917389635036844569, 85323087086516197776, 9844971586905715128, 1052134368066259632,
  103619293824707388, 9349109217266832, 767464189477128, 56849199220528,
  3762079360182, 219683466288, 11143364232, 481008528,
  17178876, 487344, 10296, 144,
  1]

def correctionPower (n : ℕ) :=
  if n = 144 then binom144 else LJSpectrum.pow [1,1] n

lemma correctionPower_eq (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ev (correctionPower n) x = (1+x)^n := by
  have ht : ev (LJSpectrum.pow [1,1] n) x = (1+x)^n := by
    simp [ev_pow]
  unfold correctionPower
  split
  · rename_i h
    subst n
    apply Eq.trans _ ht
    apply enc_match (b := 2^147) _ _ hx
    · have hp : mass (LJSpectrum.pow [1,1] 144) ≤ 2^144 := by
        simpa [mass] using mass_pow [1,1] 144
      have hh : mass binom144 = 2^144 := by decide +kernel
      omega
    · rw [enc_pow]
      decide +kernel
  · exact ht

def corrected (p q : List ℤ) (v : Data) (h k : ℤ) : List ℤ :=
  let w := correctionPower ((qc p).length+1)
  let a := v.A^12 * (v.Z+v.R*h)
  let b := v.A^12 * (v.A^2*v.m*k)
  LJSpectrum.add q (0::0::0::0::0::0::
    LJSpectrum.add (LJSpectrum.smul a w) (0::LJSpectrum.smul b w))

def factor (p : List ℤ) (v : Data) (r : ℝ) :=
  (v.A:ℝ)^12*r^12*(1+r^2)^((qc p).length+1)

def adjusted (p : List ℤ) (v : Data) (d z : ℝ) :=
  ev (comparison p v.A v.C v.D 0) ((v.scale*d)^2) +
    ((v.Z:ℝ)+v.R*z)*factor p v (v.scale*d)

set_option maxHeartbeats 1500000 in
lemma corrected_eq {p q : List ℤ} {v : Data} (hv : v.valid)
    (hb : qVerify p v.A v.C v.D 0 q = true) (h k : ℤ) (d : ℝ) :
    ev (corrected p q v h k) ((v.scale*d)^2) = adjusted p v d (line h k d) := by
  rw [adjusted,qVerify_sound hb (sq_nonneg _)]
  simp only [corrected,factor,ev_add,ev_smul,correctionPower_eq _ (sq_nonneg _),
    ev_cons,Data.R,line]
  push_cast
  have he : (v.A:ℝ)^2*(v.scale*d)^2 = (v.C:ℝ)^2*d^2 := by
    rw [← mul_pow,← mul_assoc,Data.scale_eq hv,mul_pow]
  linear_combination ((v.A:ℝ)^12*v.m*k*(v.scale*d)^12*(1+(v.scale*d)^2)^((qc p).length+1)) * he

lemma adjusted_mono (p : List ℤ) {v : Data} (hv : v.valid) (d : ℝ) {y z : ℝ} (h : y ≤ z) :
    adjusted p v d y ≤ adjusted p v d z := by
  unfold adjusted factor
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (Data.Rpos hv))) (by positivity))

/- On finite strips the variable t = (C d/A)^2 is at most 1/56.
A lower bound for the tail can then be computed by a backwards pass
with integer division, leaving at most 49 terms for the interval test. -/
def floorTail : List ℤ → ℤ
  | [] => 0
  | a::p => a + min 0 (floorTail p / 56)

lemma floorTail_le (p : List ℤ) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/56) :
    (floorTail p : ℝ) ≤ ev p t := by
  induction p with
  | nil => simp [floorTail,ev]
  | cons a p ih =>
    rw [floorTail,ev,Int.cast_add]
    refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left ih ht))
    rcases le_total 0 (floorTail p : ℝ) with h|h
    · exact le_trans (by exact_mod_cast min_le_left (0:ℤ) (floorTail p / 56))
        (mul_nonneg ht h)
    have hq : (floorTail p / 56)*56 ≤ floorTail p :=
      Int.ediv_mul_le _ (by decide)
    have hc : ((floorTail p / 56 : ℤ) : ℝ)*56 ≤ floorTail p := by exact_mod_cast hq
    have hl : ((min 0 (floorTail p / 56) : ℤ) : ℝ) ≤ ((floorTail p / 56 : ℤ) : ℝ) :=
      by exact_mod_cast min_le_right (0:ℤ) (floorTail p / 56)
    exact hl.trans (le_trans (b := 1/56 * (floorTail p : ℝ)) (by linarith only [hc])
      (mul_le_mul_of_nonpos_right hu h))

def firstTerms : ℕ → List ℤ → List ℤ
  | 0, p => [floorTail p]
  | _+1, [] => []
  | n+1, a::p => a :: firstTerms n p

lemma firstTerms_le (k : ℕ) (p : List ℤ) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/56) :
    ev (firstTerms k p) t ≤ ev p t := by
  induction k generalizing p with
  | zero => simpa [firstTerms,ev] using floorTail_le p ht hu
  | succ k ih =>
    cases p with
    | nil => exact le_rfl
    | cons a p =>
      rw [firstTerms,ev,ev]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih p) ht)

def radialPiece (p : List ℤ) (A C B E : ℤ) (cuts : List (ℤ × ℤ)) : Bool :=
  if E = 0 then piece p A C B E cuts else
    decide (0 < E ∧ 56*B ≤ E) && piece (firstTerms 48 p) A C B E cuts

lemma radialPiece_sound {p : List ℤ} {A C B E : ℤ} {cuts : List (ℤ × ℤ)} {x : ℝ}
    (h : radialPiece p A C B E cuts = true) (hl : (A:ℝ) ≤ x*C) (hu : x*E < B)
    (hx : 0 ≤ x) : 0 ≤ ev p x := by
  unfold radialPiece at h
  split at h
  · exact piece_sound h hl hu
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have he : (0:ℝ) < E := by exact_mod_cast h.1.1
  have hb : 56*(B:ℝ) ≤ E := by exact_mod_cast h.1.2
  have hh : x ≤ 1/56 := by
    apply le_of_mul_le_mul_right _ he
    linarith only [hb,hu]
  exact (piece_sound h.2 hl hu).trans (firstTerms_le _ _ hx hh)

def radialTest (p q : List ℤ) (v : Data) (l : ℤ) (s : Strip) : Bool :=
  radialPiece (corrected p q v s.b0 s.b1) ((l*v.C)^2) ((1000*v.A)^2)
    (if s.stop = 0 then 1 else (s.stop*v.C)^2)
    (if s.stop = 0 then 0 else (1000*v.A)^2) s.radii

def bands (p q : List ℤ) (v : Data) (g : Matrices) (l : ℤ) : List Strip → Bool
  | [] => false
  | s::r => check_angles g l s.stop s.z0 s.z1 s.angles && pays g l s && radialTest p q v l s &&
    (if s.stop = 0 then true else decide (l < s.stop) && bands p q v g s.stop r)

def PointBound (p : List ℤ) (v : Data) (g : Matrices) (d z : ℝ) : Prop :=
  Charge g d z ∧ 0 ≤ adjusted p v d (surcharge g d z)

set_option maxHeartbeats 1500000 in
lemma strip_ok {p q : List ℤ} {v : Data} {l : ℤ} {g : Matrices} {s : Strip}
    (hv : v.valid) (hb : qVerify p v.A v.C v.D 0 q = true)
    (hl : 705 ≤ l) (ha : check_angles g l s.stop s.z0 s.z1 s.angles = true)
    (hp : pays g l s = true) (hr : radialTest p q v l s = true)
    {d : ℝ} (hd : (l:ℝ) ≤ 1000*d) (hu : s.stop = 0 ∨ 1000*d < (s.stop:ℝ)) :
    PointBound p v g d (line s.z0 s.z1 d) := by
  obtain ⟨hz,hpay⟩ := pays_sound hp hd hu
  refine ⟨⟨hz,check_angles_sound ha hl hd hu⟩,?_⟩
  have hl' : (705:ℝ) ≤ l := by exact_mod_cast hl
  have h0 : 0 < d := by linarith
  have ha' : (0:ℝ) < v.A := by exact_mod_cast hv.1
  have hc : (0:ℝ) < v.C := by exact_mod_cast hv.2.1
  have he : (v.scale*d)^2*(1000*(v.A:ℝ))^2 = (1000*d*v.C)^2 := by
    rw [← mul_pow]
    congr 1
    linear_combination 1000*d * Data.scale_eq hv
  have h1 : (((l*v.C)^2:ℤ):ℝ) ≤ (v.scale*d)^2 * (((1000*v.A)^2:ℤ):ℝ) := by
    push_cast
    rw [he]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) hc.le)
      (mul_le_mul_of_nonneg_right hd hc.le) 2
  have h2 : (v.scale*d)^2 * ((if s.stop = 0 then 0 else (1000*v.A)^2:ℤ):ℝ) <
      ((if s.stop = 0 then 1 else (s.stop*v.C)^2:ℤ):ℝ) := by
    split_ifs with h
    · norm_num
    · push_cast
      rw [he]
      exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_right (hu.resolve_left h) hc)
        (by positivity) (by decide)
  unfold radialTest at hr
  have h3 := radialPiece_sound hr h1 h2 (sq_nonneg _)
  rw [corrected_eq hv hb] at h3
  exact h3.trans (adjusted_mono _ hv _ hpay)

set_option maxHeartbeats 1500000 in
lemma bands_sound {p q : List ℤ} {v : Data} {l : ℤ} {g : Matrices} {rows : List Strip}
    (hv : v.valid) (hb : qVerify p v.A v.C v.D 0 q = true)
    (hl : 705 ≤ l) (h : bands p q v g l rows = true)
    {d : ℝ} (hd : (l:ℝ) ≤ 1000*d) :
    ∃ z : ℝ, PointBound p v g d z := by
  induction rows generalizing l with
  | nil => simp [bands] at h
  | cons s r ih =>
    simp only [bands,Bool.and_eq_true] at h
    obtain ⟨⟨⟨ha,hp⟩,hr⟩,ht⟩ := h
    by_cases hu : s.stop = 0 ∨ 1000*d < (s.stop:ℝ)
    · exact ⟨_,strip_ok hv hb hl ha hp hr hd hu⟩
    push Not at hu
    rw [if_neg hu.1,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact ih (hl.trans ht.1.le) ht.2 hu.2

end LJSize

end

namespace LJSize.Numeric
open LJWideLeg (Strip)
open LJWideLeg.SectorData (g)
open LJSpectrum hiding E3
def v : Data := ⟨78, 5, 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 4828068672954158313537220692523987963795661926269531250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3520657939005806813526078258291818201541900634765625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

def p : List ℤ := [212638128443122145580754733710864163821011543249609246353237779203482205048203468322753906250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  -6989681797788551034810019636726021746250176465799826969194086245806829538196325302124023437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  104619937263785075108156422512960097858979435803963246170988909966581559274345636367797851562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  -954712845917486392505846440649256525748857511269906903535649907629097773072620232899983723958333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333,
  6003807563854050527513244346643450119411482054599608470385474490171873185317963361740112304687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  -27879693926342470557874634074981195761108737908936038308223744526988715127420922120412190755208333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333,
  100004402494061354852641355429141588717634483729975749220775238512715077376924455165863037109375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  -286100279621769219821530617899961469355546180274984678378730284370545083971043664311605786520337301587301587301587301587301587301587301587301587301587301587301587301587301587301587301587301587301587301587301587301587301587301587301587301587301587301587301587301587301587302,
  668711158155829692221786013157048885133051169427225930547054837711178671660101307289940970284598214285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714,
  -1301266041101987976432995798244115648824665564768466708741937021530962077457485704089808926590746252204585537918871252204585537918871252204585537918871252204585537918871252204585537918871252204585537918871252204585537918871252204585537918871252204585537918871252204585537919,
  2140461350753309243094563895510147251389101682307119160946180579799498266283204250129652612003279320987654320987654320987654320987654320987654320987654320987654320987654320987654320987654320987654320987654320987654320987654320987654320987654320987654320987654320987654320988,
  -3013835702425675184898463388075924939907277176640017665101143646871842631384384210185781396006819183902517235850569183902517235850569183902517235850569183902517235850569183902517235850569183902517235850569183902517235850569183902517235850569183902517235850569183902517235851,
  3671085607521031842075871516992741040081839648596458435495650392339584700568627617266908129521383644647533536422425311314200203089091977980866869755758644647533536422425311314200203089091977980866869755758644647533536422425311314200203089091977980866869755758644647533536422,
  -3903504954707429894260460254280438651642436243928369953765795468697223262291343105691432480440726968504746282524060301838079615857393635171412949190726968504746282524060301838079615857393635171412949190726968504746282524060301838079615857393635171412949190726968504746282524,
  3651684791170574019364260572803803479570069960788238949519992043108553214346050203473728481672740105279787819470359152898835438517978200517883057565597248136930676613216295755978295660835343375025914708454390994073533756073438613121152803692486232168771851311533851216390899,
  -3026052430132969982395624732362365103139166576773951559595993318942794124234358162386400269145598179989714381248772783164317555851947386338920730455121989513523905058296592688127079661471195862730254264645799037333428867820402211936603470995005386539778074169608561142952677,
  2234709593210018362024526556138358055067017526227753757756883455633874689199708055199856113591155133813863972594131324290054448784607514766244924975083705242435401165559895718625877356036086194816353546512276671006829736988467147197305927464657623387782117940848099578258308,
  -1478611353101803869857170745277354481545850271323730204662209240708525812564964775193525545289786142377178791744618075150288035442097066746926690904281940696506522837055049940204001828651688595666186702601268427598959811844965906590556450500428091464506030332360864573749728,
  880761834592857652312332164393977953139467484932682767476495102828147263296118308164936074737600237846632700870692363585817263584666842266178296886876615064186389012615799626900363491296160660202573264094168752328312448656882726806992809690184936579790817782310675764353532,
  -474363114468416507599621959597524972868467292036091279869304519819174294970752938250259376964382111543315206066856434605873562742860169433137801771805080730990276094867639087666279829694903326695224740992755801018287299349431804753114563588460749664412416062783812222769092,
  231905313831272643671208795426968464273935878092148683354127597042816790315324169149072815589746423463113517952867597858797717558635831078011328929109946650166116770172297516438551670058177794475692452296999248983421469829938350549974016774642157998879504895816553683079111,
  -103277170870127316593502558252340960880888030091436307024625013560672391833162869506422300933679208795298116016656844293942018021903387355611130111183543862658393460967902050377925718315285448181491589108046997245561661581480815217194759264998666802273235099777022589032383,
  42034440767004555959455355928810818214401379919189904229871574496783498319257674313494189797252853892752453629932390353801519721015288159388400938148606133042509046038226627705020515272384937493582404674610474172900596597844414213563326336204404674394123301455151437745929,
  -15682327193379230308164145860232402056743450244687206471628050951098366230091205357605075360526275625549019322516722514303057023089558880587237215441715670693120001874983165950628656046650368917307934989965361434590063768866762428306244429390377525054942444681986775987053,
  5377921002894503487251346957956201197232200997142516714983102826923398923203804277108243084317307731800537060921494682203268462042589845166386336593636698950760249792026547904216288594281131157189235609096100883592134314732326648642376015537634539296482450642459338163149,
  -1699497311963161045543043365928958886403626785758330181085931130999869611573766001589806115416939716217567735876416794187453456881909379809675474724977575386024070735544654573788247471155374406216086773241959947246207567635613242914415480934799766366490564290414658267394,
  496079489542104566472937910500745044563739114559854357459619822686639171899734758467012292031313758140381016448333399046678034465401755091204257207838519368588840685873870906964777226873538606587821306540847275642116147382190776020244869602172688284867319748107590441099,
  -134046966858654986681717521263215232545451292962239327158750263264525222947560010653598740945481522580860176420067058586562745795878141171605585901559271614761075253734490836745326384373108300473940316493026819246149786667136418637402365227917917062020302814757503778316,
  33598729055185424077263359159168432672451473262295734006068290452238676409203375931879673291995899166525361632207483905837097987169789115838452110871366739045560892850640840736709560241943414578930143248660162679152370283895457221032312471751112843469007688247102753136,
  -7826641525590033890680670147577184814489348245368403837502287255657646192455725044251352841886266142796129941236568547310267334309187094303014991707055610978417949735550820739480588557532470183492498671868772262801035812457483981257215647934875439105033827535153062543,
  1697416112656452770675329985052900471905498672022690598580871313446411993905913305576189056144185621762787849175839035637298856546896438722081740513064711470467258664736332713068115853967067284553812064658521804583705292882688288354678889681132787574772392707997418861,
  -343310314328855383344663496869009041903123099866143019152016839507042785210620451014542718737266235370111686449481419933062380678253653138002650544111673958718396085199417565963447037051213117558820604085543519878202627939284380477894473607176966114957657317643615724,
  64856349774685288567115568569738966703100573812549488359499387476439677887982052625878597611488517639277329491075875577726706487340425850819955001730852267009765649272162427311750620254862113442442991774631370081770803787276156182127381632475958827475939329858715924,
  -11461108094655211601065369954338024150275869441008071307704458995533355775161864710208010985782852940579452121790979876625417206618314343195724114865702358653439137248513324831184109290357684331518478354087549244838418600446408553739165949620610456369469887594249439,
  1897202620457385113080076678542215118685585661137625355596112356478610643090565720220862828648776993693935914069476042429986916488646663191021727479536917294271677994153974057382447006386460774224236567349878521331670507670687261238944587603790910638904676438202294,
  -294567306847455586093777947845040247164909254127495518134758885511900383766893606375487545125001688641599840608972078241510398306262515357779290072112979235291285641165559171649601226989895502453993815711005715032599343359943865914801351399815896646925104172023584,
  42951529110221240638521955044540079999766512335996645793833947116780201665997096842306041704714115771154425089837339410102458149885057399355050942915561402351553245083542716496801433717138413557824922581156965382073107116368410177150817619265627136369702496747967,
  -5888527177547833575443096570613623180952399322934080122602179314125859360585747424849068046344923942045638695921443543185597102416433958800046626111193834519517736719564964297370543621866556673247509735663835292548059562788172103587115670622061568781725492550887,
  759893456447216218172830704138146189429181672803765644697041497692327019140733577969108512048760963167839039267031128623083315292790299280818969944976529240191177282144068201936785986205523203679190065265507093157949114368710747281668394045293843647027796684936,
  -92400830149573619431659759996939157173403103103494146678691180994920935751812965952206603272401478267090786248085749380459741288216395230997313713123777370793631844861288808959185669403443492389523180292336366280812443570128577002230606980217620362605219334342,
  10597715485553468411586713545877773801865713308079678439038631098081885946713482613304333070040988175916557603131113452462174410240690344389367975138181130376444665143439679196351470753322240704706937156619788798804975198315818849962422390910131062425592541715,
  -1147562488099780643407508491602529473924662776174949115630254571976879197691305382853842964254576629364221059160251119207539140676302465014190888079162616496062130590734416843928836820696577393905753079010909973067020578557835990231408242410805629655249774949,
  117425504583538677358358862638828446772356244253970942764860933075600105317640194600832623555813966090753216697652545524574134483517256635115795807222054074400597371900756786767552916953143852606685878367224307781344927869000182864892039082472851922746374441,
  -11364383837634494279552382616431002640785880967874962422322138424790390957381471120831410614076780462313805775461724541388517680886674777320306009123690394257585054395311322849561366584798027769191597063205125289171208017166682798320006274687887230396769235,
  1041080429434452298847082043440193395087846070641794251927201869257010634120878341977457699492037071136730619184250791290187371765584636318138609833966725086272843318926434153037135583320200246900844032562761024861968824931104166766428583126921552952533293,
  -90347969090752463978681018803265008791017656772502671495083217933977945952878315561139229412015903086251226990440913309998074162989684284043370174275939410843998306654502350880550274431827930741562759150683658500763018275994311588715642371511413890978117,
  7433155024683692173534539304705037417823138814124274583349959113094300663170025574060592228440517641780811254608047227705697815166020243229034273544558186233030264858893714810489064928976375935517853123505442730999729621139098672889881243404378974253757,
  -580174517689718056093869484964147593194517100132420204761262873712575557846998740806420722268016089780608383657332516831077947922255566265351969546220306925403568513280129356658321786508295745892340571741329218502311647091363095007758609633685553482258,
  42990307171567397084698710341381774054500427323747378904600036425733435120246734035008568901584020085219021777141704794995018771784459546426201044994898626330802093777669209169299742154317469689934610471243493703796433850376866990277624004681582148356,
  -3026154969717165267697260741527211396991946578658204620955061262296438691057590000656644031534950848864028032226601699622840853617482147069025373028706790056695875809122177721638902235407686227768859568523995769404733623768201088756799291344943699796,
  202483634715295162284336361502811165837050035730759554720092033470879238287571520396446747260212791231488672401330522501652058610954833461595221445919521689021251516902839596412243120946405721829781918747799370956140287629290740155259086788442436911,
  -12886174538860942736375642053618582938422197272010310453760398587070425541877061140518773134648535161013227735968901846166507905941708013720373090352450527970543344215305522057831285358755551818065638791616096003277686665978772748774309057282465363,
  780438814934004019412696437938827058166774598531849474260247851628300902710728017278237360516045029300895024639273536040464853263772096105568966339236790178108048386006044411583250174094524997748631442294376182908875022016006538367518102927693321,
  -45005823346604598911188563556928377605700053785006161746319566088845533797608982042740889613039613257687768843344742066748882386860530638037786759967881720706011822780065267311819845500561891298464953430339069082435688106521703023222099108881027,
  2472504095744824192049474802017039912071470374501476819026020352379552797866745052980908067657800427532334094811765561465120910286087818293064573217632695586499739150026246044808416340949669433616555235745038579881509100373140987860330208818523,
  -129466346012302517482507525416060810973648991272859300595650549494097229527319471750990955238389104706955544040788514059000295374787363095724624475625893594920409834601074374850840437313183641981251557132468795341829293606167072113419253693541,
  6464448140386100880105625654347709343014718685692775719635953420381167033219328859665267167741272094679279664857449966537511739155963668161723368106504448484467966499861771605087295355166171696990828329218323188877638218766730857889969956008,
  -307931573228177557058862682521474983845415769396285557504624575851637095329469312870364905290609817705026076574502794112954155394077192490209838047087585968371451356725115331966300696222546934089337729148418336893713871323532506200492493790,
  13999398877858000215380988632771286701873911817196036324197249640840204133936211449117996615477156632972750164985102560469432076731273661593172777709391729724541710418985606723496314214885005886838134495323067012120676360942612564354233378,
  -607676087742952866171355405400599170774746192081176899229620448718534837572686063173614783394585627149908564228203237399751969496911866480876088339184807501419046671383967862479770991317578941680068436665972389860691207956927599778075865,
  25194685702695611356871060222361869005612394099496716933986022250116258954962063750121100892513116757875776432248567826863961362443805370872064175935001141564105945500599555082348370312756143024050692658471449491838405390165076554828394,
  -998108443756523207860691552418958581377504115804951767837226452165077716501076328767444259678320580540633429835379174780428688537192499592009651495060694908971970025896653638441836387870134881040368465689888936579559439477635349161884,
  37794462508934518226228357228679250393638599726911612235558546845414350855845405281472349875371426458951654589355463022214285482072905287539446160794796002216969714250421557803892125220158526460689952653131823645065429051344226347941,
  -1368364746075399104649597711581564704055268201568405707867171676136712707620522847138951630027004358028075297898526430727732057270727353675578648365465206034005604582536687651729997016426332140572401526675583771917277537333271347571,
  47384090760190582081931013110899507255385845362250289699056673633141609103012905840573663075533383650450528021147814524882295839995620518879951137621622485387106991737677906924071358148806965805277007747274381311623585343056910140,
  -1569806734366662876963634185398340381659717426880062808489041966381580311085723870008503931661139817178472193374574315666698941429351013483675957117004399203033198356407096179044459945613593660517901758727678382615199561792599422,
  49769262216609806649936301361693307091575673238776012581617778256293529232321344075368054425592814727810498322175982128298783974163286700006389272132404721000966435191633147247015510022811087458329912545916405654519364258041465,
  -1510388161816581232770144345016858249248975457605845616243755443587903619464698082072720362428423431474572500351082965147366480624314318281197030876658847217116099610542420676689519783521368906778003668545939587517907792837306,
  43886601610188042346655185035738122447864102199968308308501972937084921869337171914849310671302822449729175644786871318318843226605121213508705257434175729049824967181939345091717056795411792466459505256520809981546571427953,
  -1221202748166731037667811166467034567360548528062281135824880822335118112993825915832647508561362164542050801238088193856274065035745916085012863617694852799049613499167409487090030502850702289919943294677573753553701727106,
  32549575873487757192795940561726521446065385050362846938023000652340094100176268514229739607598990422525672767563868917356330739671110288759068107899448287215400372397509844949333324980687541816347529713593061086804637815,
  -831164285642994589464962658163703921063111047609753351501924820353060006669662927773873647927504546131024148655662254302632212751863307862193762821577510223027551333258432065056551281359986263009571256489239148841586517,
  20337034666920807094275751679499997228529059623483998823768878108112384211631324086071015406467792901793449526286202186877097799929139333228480152592065081485556623038383372084603601759375183709616814690304827401217233,
  -476887435562579073598479349744350753850797882497965853950630409332253329373069398795496602855392821567304477311129506391148106407537407450213468432077947008397418881029814061182373907800921950679532611565151360454316,
  10718474619725288949020582638914481629515729204218412010095221495170083599494300415273744204359212133712181473243392072517633415902924571756054385349623197251381455488031769324776122619649747429528277164630948311672,
  -230936930377939532127976724452625751008384394067583018644473629493669931846464605366105383961274472655308236599134501101450708438289652560909069482749816758089953633507591720081483490848166566871658998807532262621,
  4770288457410009993615505337001013618346456644022366209816689087656194156016793220189225650848270723046024879984207431559707394182636989110385834776474774176522967367683148149706632345330021694173823706916666835,
  -94477278645169904679800667293262071051907728546609434574431937466268803530640798598536704648044607580717976019391450570499582116575372032484176857406418399832037541782200055828498929587496914946664714801393758,
  1794218320617958673010113686200073389091115923008352034558737353123634255777262560237726513400466144289371178105070116326107217048227158986295475826174272568467694030314200424694361910579802089760243818548720,
  -32674962504611827425861667574850526671590756554560736343530010761905658709060462461993978977871231238885780741632544879602750104100448822458865304968963133062690905138888674327161682728231210217920677351225,
  570645636717762486375258517223654721473376734958968367781243036104226040809271802605462583460754667178623005249840769581620233584726454324744998794046403045947385736640889417020252618379403548230370340368,
  -9557451249019307026615123079404393514143147787069992453856934027680511856032673315553379734564904135336851290411915927768172661775957902579286486872640576901533071655224658844284800574071221690490560121,
  153513750908740440352952136113660583044765689106335738683578039033465194705582483275239097734893008366276244656813994332392343560507810277328771808838402034208910056524307415915046674635669242549824751,
  -2364722629622048916288592533785428818387871886970049199445459040960365450848340330770568306398282865925176534245424285478502512412116895025058269218504940782463652161821669419598744146207505618331911,
  34932654966281531029866586355358983986140447641409525624374777430921543467437905733161630867499439356343662587791040343286185467480627008861041419332730333044802297860633428452111059865514033055886,
  -494862605073013805843935554447706794945010299546012721600722010487935344440148638100778524638390745082282028413345281405737923260430856191601598283497977525311258891301708160849406213602804782249,
  6722252731019147902908100737992780643616135460548526493157097899959762241910071739485704388525395406791345063385760691528808986425842120262714371943013186342540066722724695205286524695040859629,
  -87556788695831874298920906195702551278331001700783752397767139894488802967657995983891400057241093065509732561880502303784884034525658862134283492051461572338169917153376663867018763602507288,
  1093375076425076366354143398783331102694414753094426239906227378696715595738322563683991786568371842659129572035036975173183783792475935928745377727255410237643174918743850130236681643443183,
  -13088930294171079560892724276254259950900012448826367238481496038635752592927493141502516867668672836817123520536381238926304779270533459611700696709441438423133737713628680220826087067611,
  150188795193757573066241200135753293002793834510536392742052950517016415628309899771571603645285941782298452624725163087483527766507519642550036404812225210911740527653773218847271046992,
  -1651593861660362673873203930536266806869989430484430507556130795627017211951807027809448754855393798330725224521516686284592336639184217279141169354660386203562720880203788486513924743,
  17403083001804169823474833797184747812413148832740039777973210745245674329839425479002218239042674071679009975935091871114615085445982613948882160220855808282769651751795778933238183,
  -175679771320361765286471530470247485676316135110460355781377988385206324033766332779864231961706785524333646382129712157645625239676082011131659874791642410684748747788182281120007,
  1698617520085081333788713076571287649661383143015191903161490892125472506246190586608355499791576182794762105082622303023321898472173024064211400675927940407374715373468484357428,
  -15726901694111509042873260296926563242742050260847005287899596560056044814482832459365761820688547817451585012832002835186882041497340032729221079945228452828943015663276532852,
  139395678192769074205674382119391638550292838305501671064415662584591779205516254270954917880946198310591279854269953724536028335342404677000685586484905557633255182284696027,
  -1182463496343973195951434036308571436718969568841304587161314489501375623413094529630825264219956204156814408431092719292672003999356980883873985653377509524779296588443493,
  9596670389334334533108591615956434391511339789934963214510005760070444846107824606494575171809681479673851111673276464698580308324382811690616331452453215921386167000660,
  -74489956658330712446880616783288616457639928111118788286597648928248129823553331017083291198394922430690093833832165888557904135182571881200355279396541391362719974959,
  552784989375383148173936039081179124548815229644416158821554086736070190031191460360897194292029053863806952972704215014143523354036307545625735986720572624543886727,
  -3920303403053486875723785313113203598798082622713911399841842197360819599376855679179268667077835505037461985505161135249071132050816241969925792854054660189663582,
  26558117318258745232917246768104779366599334890120527286795055435424659006222361473485508584203456900986150433238532269916746087505458974343337584955828616730050,
  -171784183245160336725872514259486030578320767067921928506794702241119346186882612615618093821137372526635204661255590898612351029262734852949643888305046917453,
  1060365050134065910036207261345097740508039826292506489524601980149573165743181272929386784623040806710715636647539027927092832320500558273044451764851600207,
  -6242735736507798810252181615959661363854357715970340119664342200949002234282184648786485105862187879627567910125880152401188014379797463114212666399117997,
  35033584229917188403742602194031781321818351823778485885401043334625282967493278483610148118266041951605653296913073404661263261624721014106111699487424,
  -187286964723556528321629311318146771212745268041797148590432199388146671319643836611694689977745351580242117078649352691397672208712833106043453693045,
  953117186542396305967679528449400089159605105966356369903178148140270371013921085811412148977214514696185844483400753687216892598349489498180948438,
  -4614034008663912993217343537702549686482343354715501082945323948052430423150661651576324488672785570750398361717607040250135164920511206893783301,
  21230821478099208261858694240742412375024772304708194139447672275517378080952771188255594882759784508183747833401797530879549948383096731049849,
  -92775632427801595212036874846153742872467585302607037866969969717801076790238054182616822875041283964328032987892391149624218561144834000574,
  384665599004207949976210313563904679618313415359322985076884879085025261338402437095487151828085902779184384320608590791883792844765093505,
  -1511768459254376510764263902051887203687187776990139697916249525469737530690825678294695575351552648456829083486852150970224178070925459,
  5625692780017972693996774242475284646512422664242549999736656708058831014148685739923956261412879887117833878473542924588201182006529,
  -19799513902144035684817589933640374427449352337558257359903152718686933155032778164322494281868700894062085590066322822489363364241,
  65823132584229834550940838077179344443022217997614090716035503952026525087643124557955217333766477443421617477799031225543777342,
  -206423843401994015087254380886625389880187335565096719693279590237752445606320836044522476507786519761634435462356324927811978,
  609759816987240896363649643428119166384524692304807943585766206363728957566508383178297203262738223715400826990107082455950,
  -1693860388339584831211408450456092776807585631768500337703963475339004669919129614974137738735258850057882416086185351680,
  4417254289976492538974933089747922232531998791366752734902338880723058142841036177640027672622402805193008072789665521,
  -10793027885919538514959506220687278909790487242146358004248046029729505785435391621558627216720350051218679507718462,
  24655980437725698182151204805964997821077791913847329547790429331527371911656225554266702645257987285092928955286,
  -52536110766205942918157221781068781256174482498907724791601373619079891344255106813623881938636773578735174063,
  104134874578450254945997570597073896277053682431925568032739859157436436846156708993562645691529440973304062,
  -191441443159446231700983730182040791392755538876024111049062458634429452986401042704031680430607439836029,
  325309950295502597021774973879044870191217734700819333904813547945319872073544125799928316565022611376,
  -508956578263279469662959106741498929106404704770128764641546849895489024945675196058227961206291653,
  729814818039644365962111948679437110287283772934828421186554198053825662176806883827575117051881,
  -954056184327835460705287552871918802978394845717547978033770585982437978663496279961193817385,
  1129801455660212297778025515309553294359586838025957350601252296445294355321990734102905055,
  -1202699795840107780455918386777087921479205840187901798869857890178275847667042247438836,
  1140070535762712430341735860338562749861659708596664369638671709848300211770381563969,
  -950983324221748944289865674332665634981738966903737154279873457466848728378137240,
  687480334149919266207394817159194429536798095851244628351871907374989733136419,
  -422110512511715107254732723831988855412043121051483043636848709340224627214,
  214083945090605483240750325163579939910796584128019464967171720397679947,
  -86120882254466203741916738054812995519067003149285327978900008679597,
  25764732613837624056622993582529879591191693218607009955158248333,
  -5095532974713634027216829721574735212102473814398237436351658,
  499599537355206039340915728975512913617116149203689431315]

def q : List ℤ := [2441406250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  351562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  25136718750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  -69185070532500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  -10092041416445625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  -723405378038557500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  -8214450080318659413629098347463189001365268959456130546136521603590768718866630973355819048758311156975346517059068277854161670119793375424915754378683643435374875380550036268683204950149615764822728278825614606019675353963919771515214574709755578909898370772276468117151037303581098617405440,
  7136072852836930071456504033808522419429953834874906599005479123950261631515774426860344887543365344437999125796056818492883904344361060336194004873680820390652995711730651257477946100955712215168783956074956015119574652739138390714875054800941242485698105776024897995128209263623605922725888000,
  -3506696088969541369196997242371384793685265772106383878083716124000869036417406578346323360480902027160453639354889969776298731153428900547101811060948015296577368886517563127958162256250259015438392226916175254395421521710911408759831089162262806805798393745124905913599351750252075630427623260160,
  1569427547646759606883032483979734133380545914740828425104052876639452817245493336205758684321977338501250731490711241790060059438518803756219657417301868334245492293937441051096841024857237244034508622222816992577989384307121929721284826442209401716181648376545017880822058070396128983952742868582400,
  -571323578494181908853117468469746227980670365589512837967408950783972657308025484302718887939534212499608692172624397002019175534690012129697998111158765032396218493108155876756888662133008070131008544389052726846842629171581472097333368295087597130681133276873773324170184945173773947110101893026611200,
  162696139641820874513393170919222876740669189667003937940153268159184916229859909691776913865151996616668474616354696044232222661560599793584789733367750602468358532870259213576435830947607150437450783799408031850270810944584092709538471718153664396272297221752289249742355587643543675811118516392136540160,
  -39041588553768056804990274633706848897442906222658335253911248221547323371423881083965643382873639354982457452291215904203843456095883666040262593773440537416352490802108428399752546476906393792657409341056976972941029722811703493405374092242857153388554291929215186959965321508169902669655978940302983168000,
  8397103675219334135978353682947564514574432224296203393383148038045505524506061266942494622169040073798130587861162972200885921502435092249299930715183053765390389584911747212023890540456582591575588777083905516279824834597944533528320556406128094067434632870213865487135940888751880778721035838831794210734080,
  -1623579976027646993151770983579418263288373622690325176525499988069590963902723990510198401209510091766598250869085191559725035207730305913330777820505168971643713685228343570498712522537429983243895480165388048153937145519296594585837549862636790057357888212998610606674163031740670299135959774849995309224755200,
  274758737442426874090413813899094164581312675025640848777185702249467314670564115698273414337014901309439667916001393803308319422453447438371631742432101493313401746758926475106285494516292135424184332386461083171612730968463769131347517456608082295595596386709229058993367757378477110013939378619338745985820262400,
  -39852755245740866526163437150762882622982057242385026160958538159453771985080094759531105522410936608222601897970977200619490198637146232362835589766853537584258925103789863199281861295307064795034435925296898349655667001812507988867952908397489644387122228904836660653163578797486405453624094634014675035002333429760,
  4918280836616982129226622932736718386139084562134536326260744997154124272823398902305328454319203842838377783377021101026444977572078328451366564846331495897787420532520158887385493007009838541744611753947989798670363130428039395359902359562061647616776586652484027273422214586444805366932922377569858636271127474995200,
  -517131977582435671111012523763456632297298995182122120547140098875450931807840782395548734612509338666683895859254312479048890837642855111184538827826668233553412660800023521796220608189676038323715520103719585930658343878847973252295098768951787877433349093407587170799284830587526880990508846252565458719234857499688960,
  46563469955897315122423860014471962221672029303676697335378218151327747336833208567146677895414400072477325903165521510248192991062445046832066810422268729730463361432908256083235780824221295954516303034017742924807256551947757908818662868524395753164315957629113360332869047909307826308812496410049488917953335360330137600,
  -3613276179964323566224315831990553794800373063945176054841260289042321138557776076717672236447075393006917815375897574391814923425986423085584395420893130205826645357268814398305822915059054986997507936454481057762094270334399294580982657451701470688952710779788873449555411145190565254444771676456848774069056375913290137600,
  243220484548640165640138454093343230660277108583179151326445238424791999192157038082027243954850861724584199545945656031549275616080027070657721617224864694801371822960733226610941211467273233188597154639872528319893387068670254556367165653442813172906212303111232365103217902807194443151109358352177429172472525543298658467840,
  -14291534722202112297846023865682578267393194952888410929087861038569453525472287945562428334300581512802126093567751860001895108553774806018264099073610231522504348151154101021946235767900275528384431619058116828038733025298115356290210526303861756565819763128284276875835844357226077252874790334244448224652331185009334222848000,
  737428633704945222187186683535025087859558208141913441936705267939933648536105315707186103120649313980795488054810934266458276518519562316844175394078060898795226054228924625789219401493575449697716981762189339042732918379972034336187719490116037799762986516939579322213370805430678428656973490310656585128980338950082004254720000,
  -33599571550767809419607734428501521698364398957773234633830575381772726038756174824435673847437724245872712441583236567866688570303168054495814494388681668282559126242371395838255852533276214648413449424657296617804718458517355613401389958505026359621568375695585109731728774374926060594219619024444921901510768327038390659842048000,
  1358797633055885636397375717070106435365317181041025165279239933973724427874356318674601385708898314907767120552888745795227515844796780846768285615035843755960743729321736300471066011466964481624891488801942380440278574882065594927541421553037407867424465798048693401975335360114996960310538290735844171582215040987848694436200448000,
  -49005657105018141335556723215110171898190726695009183456671052919097579119190906135494818739656064486980030433154081027815017195853093923890934162973605530857626492515755178471058455147224685010299685851826642355036204650298459162680165422606367443060504579577912351712995805661863945147431317888455897219244619472531164223394480128000,
  1583095849743152720253543044704019110952824477373282998981893541094688487829045096340879716024916086788331814023208519845584439648952066212362832593339090926455800535460881533389106906724352876524448121678483781020681604239484009990864104530033414063307073400099741271680236664471985607326194275826861372184905054670719419268669636608000,
  -45992053545662751640272731764420795774624228893100027458713484953201548848785424716152813768474351287544964448550557706718732761197320344117853642214721862389691880900271517338509340168215049123006783774515160016106533984576022157614053102832035998150912731039164677827556331743460967813626148569131654633237400742539586887158823387136000,
  1206076394471811876249872858740682775777316601431217354995908992637930634811314270734548582142508612314968679793539234409945179167550432433643454994156043097801213975242252538006280084265317318365344181064172679544917325857741842042165131381751604955274291410875705998621559260155875353763052019889417579482693419406405464849203473154048000,
  -28645286259137624452261312967879062378076009212806840983546761420550154358443626414421977078060279569012488081946652154010807623371487454263469630608744510232123193817158347638978941505115311123077765982720185668456051988928693396815602339977168106249702761694002785441437028344385845600004373803914875359855689415696762130356951317413888000,
  618111729811920512441766021560663589724736265655329601814438155750420806738933190961156151689955145262015877498719989468906304057731277706074412765642467332161772439766159748374664408702857474925506848951801409950337399388678637919533861875311414799921324538312086409367066798874075961386053995296555994203512708422960840356243868813937868800,
  -12152210999329598018528683973350016687619336763028901426926240067953421698197092807248990872703321931002959653064246383968175013744783865018419720919416677213237866823923941405309686949543003919784203298287659948549284327654526625244784684481661865082006507287489939229602907363315649046325722139191573311704659923032474551563682382304903168000,
  218251384548731955242379097461566920795248247760948312857414657832514557242671552680968130068086989072209733770834379399975924798578590538781627927614253184658029776283190744735822991038250713097750432916802991477052455483724454721412111265653957746327900012396115872305248286425070166688797803092988138764206164031650983016953715200174273331200,
  -3589384922142471184868905155798787981043399058343298637019411290216128226468387131836356507385323373957588472433536561603065465288671138193116337321649663415427506091955048256204780057933529589288647963339975153187686959063812891948063851642755125842260040789873279482765544401331562033746134285664790691508316124327640910663092669680441163776000,
  54176344766811372699270079223558412632697310273179290054745414117865818428399703878254841416015424945437513708518801681992886256010801265173374768742714745140781885863358601776287457928148972619128392536392650745562243730285411188621531389159506322496952850026337725014671695708952357914570684706492435564553729692597628838146495413044764475392000,
  -751997234436375179670657410585864492129464654026086568424890492478729864301401758515766161292788918499811368641031825934324789668656962620890602092268376442957233201411691818019729394263348002190363512425442296945471361743327558428434531985329772270593223537659671067781723665621022071697298942290254396444550889412545313656561550108334395962163200,
  9617486325014736677943888739544593709650956616025819632007705535597963112963791178009435048768134974080743207641708399321533402397552215780579238902361586729304157766445407735597095984950359452785636568872406841026685400933347625422540618423352264039930975767307651298057639971172820671437786930308914044008339602198788890936886605268212727676928000,
  -113528612099953316329216753190556559745224640623039100242819824095840596708361879956440885667702789535413051270839371275541790161575483815295447392206714489630088083205346111517451788212544538135442598079845624056286439675079360134711316791217568624102795894274547923651417956132024571962664661369630289243636857709781845329013012818681420183574937600,
  1238939829195167678280934029702347360358838475170324603950598711249254505291284607133825941591967070278063462645167368353411465550207964512094169894451257911751503758899991287389115386078583664913988539880151585917644466780392246238770924920185968092070995872870043330734300261099883960111388943631482580798604736758945244907544605417935719742963712000,
  -12518342517627535894413610748105584720727286261461432375169252763527160703957334066079273539676105615028770155217122362570302363123757953995262716861196728094058931469800371513997775982892513362742561235431089587381426460630473022567134829738275668479020976160682892980203394906055729381089999925143255041747349298116299211943223183054566278991118336000,
  117272962477575484213914400009667436467582199502050704139596388159607149230705531111436606631349803917602337975781335047774563416344722883648618967447039067900847317478697239985901624800014926136344307040876541067901680410373764166004406361203875622550278556641683629427985235060500625297012237392239569438718589839208009199223492008639278018170794803200,
  -1019910435081021912460261228069598946772215159315856533400369781024333148911206448691889898633070464384334059519244616468859455977061995699949072690014047885718413154089997008373473947118139086666425033747351957558855570472557149618794830946627997823918795284264375483204861964912876921209719447404122676865118948061300267739919841295707017490610552832000,
  8244363294372441297952143262608068111310963833794819699331519260160887465762869496720605799201581041276470327863593217991481025110649482959974843153875950069473990663466961872868347949462195097840179928852729134645256236793388311493536082927088775117866692789971354504298396939438545800081651061222516607662867042926133682114434810496383375531560612659200,
  -62010216878700820813456538513071375557664221818805627116347100938543848393663137527846251129011718178919044751503238160828714664159339393996578854161655134030299623218995861202423191884000413333176286466115845487036346513729108265455518999926957839865239583996254520018566607354719175231701821940496260795642132777854472976202188738694776258133041479680000,
  434435572055448002955649132894128694425553543484756041594377546913991884139671832270365988910096830189812745760556651546380969898579872005792373207475985978937433928460490380455480052416868546344703488764100814056447413296001145558928072068386483274040390401408719361811517782269178114806026915517318004281225505533697359338435371844290944608331669176320000,
  -2837629284904837835475982077802308354686733161279257273648812423363460665199806613270605713200124212556093167360594073821673077649446057634298119088378339792808134085342612426040629819664460755659582044444603190635256409359711668506691417101330013375165702813614076266243861589773909157416762873883856924253110489567927043311385997498909677213197458820300800,
  17295594936072891830457762907593990180237160702577977850213639226629003779538367735323317657936294228593105697773039101186522730159575790487094643755079565252071130979998260373403823913574860599800722216722271751323794250841911895911407280504506014874292817137535236703985163487743343865696214029552442256479759834972198879508713562532959316585091424452608000,
  -98450390026709958593789008898220225026365776258609187006197204818681043086958213257182567165757616276126645916527912671259057929524544524197838530546353710295470033417247590185383928981170772893230167059263070458988191377963662821497258796707382933599173397158970506074662746583707660059381489837543298547210640074144895491243801843518684085258216219279360000,
  523753217367600053629900240792387012987855954813210848567121625470352363071192329701803221089860247349268830000856425244326363477341627762532209158927911703889489710722688729570378187423274226127436557819941214149804209832744287169075296372111007048543339726559799607848560591005580153505634940238944116658902702117907184015209725541215617704045510634897408000,
  -2605929656136025551523478357386883748221261004816846872752529272183149150346097155208977535698399925435798644175669826349153682311919831764809986121378140809203968684597083142063022394145447827923977854213600020114418311510611372274279580782982622716934818677033437282481009738098622164974419035251037771396116727845582358379831524791482874665192343503863808000,
  12133894343007839975506393663375104785972210550773747269640844219719372095038281289318327179226729686203740301246123216451394177570998304654365454311223838001941266959420152240569115947399340698309399293828840524655280785930230508158737149258297002157910971678388177282142849785526406220087473944119496226239037226844253908860076219797790745713464923843985408000,
  -52904257015698328372066560769830635697781837721320622347490741339122144894151022905653948487229597752824608754563938402559262676712159423557817751917022799535244402963925696453377420828733107789590542002064110821213198308914191011044368029115447567231520690328270197655058181400181624181969838210203444513384631987482796989084978141872363505610918101233696768000,
  216104000093633686063413405531076362006382388359416961790011076392605268457629833474666238074512869702305937109852311664951341057594528648104777733674447904248602080368338330864766148596015495974936470576341377913643927225200505728181589901738974626771846952996019672033754368915394245904719238059453965074390239635437193813626195297946651749362739232029802496000,
  -827416303167810260871864030035025440969715139857450184686165099903243137696244521869578241170600010723237640644389952479172282820236918620145304262876947643396722815680369716660482963799688796359478872022843009886594361297522104823784461970542027927453482702734950488967791579343038177342519530363347229912793728324614404570728322971820293864673744647454916608000,
  2970714803003538140499256995491424700673598074378398119969286908027492465835244116649010473200582769189244255616660182117871458080645898280118243979191114783855025201305224901897894260303700945188591338846896540057308379487469466223681720755989709828096727074076223262774531620814445461997626263038699848239557256911208669765963754484352464932692973592056168448000,
  -10005527578666764776931479699541095923716887917013329150116336549487593470054647485869557415734818080319833883574522896333641636814503124857244898494781634846365891752895720419190578765753050890065315490466533829436789070099331342340425680022324534932647798515418676672453762930716060584986462545858932986072968347082898723797156448873738966915835025796701644390400,
  31623391621301004698513052696647377022295882882512650955694831381599694599683242248749795487540377994921773423790182250345459376636903175123568742943831538945833751239468265988330088198482219850197059399633411058269119388720953899935824672320465508492972826760929540524936428441024673002829484915159777971175221652247593105061417331266362701713476913845650587648000,
  -93819936897560346058089237681866160859937980724507109342121971643646055873166159093341267815822933921823295956696462952902969389193283348117928236649978012522115383670772931562671570229512969230068095648531445424889900105201043350214891704140229045571445070712621907314318345053218877809769520684845899082515822826717902235285692786450548748546975190922751023513600,
  261343283867978485264488956828943469256396664943148603867066478140584726993331570436703014014025823491231911742832331234947197590528465363499301959179818064016973005519339912506108158158471569176132043307608532372466776793074802765449635161670371326650156269446148410449114216164300592615179394820938385060662108969116332734555526282601724359605612935399902543872000,
  -683678551160626287335326581435922315527280300570352016686729725482741348136136998386595645589280387272025112249749559492036457761013094298390632179710949568816986729024078953724908472132967953416165768357684506500604598934625117774837097464178589007841463423542027377724550534140684560501913984839048909512083375579817622787758881795304941636443801650814243307520000,
  1679952425569730727609756327224522676749795849523262900288886559817518593884179569847959787938667017225348959285091706558986155208812874574616168524189880420978603502658912609572716864025420741066197735311636375559183001957041792125691911909465999358794198325457261255458678928413663530429908980768802480588301103339474087934461215302506435864782984816508805421465600,
  -3878052445963165710714777352340933890703201318845965483362586347051046620426259078333599734808708066141833410506598955562129205905982651960560079719897406101175296725136286480126331641586794909026692706945028001456944525648791063278254446363820876351521062550063405291698206528422241831045666617149205954466645220682532556897082706198708060668585002211415441604608000,
  8411230664748880513211542805271573557568346977349110742317999779248147705794260905863681972078832416793694392776688803403838019702414342651877671613624214384201483644590393349696370184165636690095299559594890553412593997861596463027339505911891836391528782312993184569332235059101449285559383709454059524615308221412361631938733054303783040210951911755210510879948800,
  -17142995278123004742407991312186561145829564784561562014485229682589189236528776856214694646146942758142048541269673029165919580204326530524107489856312446963846339547795390021871423668612310240165672443230160584878226270805102958588728194482176119716090692564247025178286471322104305746757974312872857505045421008628151502337519836366563736724983517283913036595200000,
  32835852579748169488228343819895781730134196970967701414555867340763829667200892449553541346936795403088305780114296060024743840371359882156789341589652580083812097118648003255423344018000047866013529798738614836744232339805243311390242381307849598545945043921379173017862596239065567013948541391609955237022413737401925746980759075110322903193998811792061681631232000,
  -59116371775270129702501808270989538444403886986534618295786921027789433015897482996041716236771556185580590264411296209820975349651561895392009053341341581045296097506066969057976589121202464084992365985759679360926647516369141666976327860440188511735591625807946537980275209589171004297035362681073423745881785814115915691246946199559971462364609096151257534208409600,
  100058152135993422299279144330023599808107633906143234916447355764983420278845689973936324235161033082403987185882242442178517564222545138807722279797814928509906262459567999640999024643550727500359697730301230832624988840152419185876018835093406386939640923825915452867185812599751456780153776555929014175616192671985155077596783597277458212436849422463691333304320000,
  -159262416588621069012407081866948493588884922058611246913373029843181022859558311516535942552719836503117253212520536138008022194634845089329609206187281420209330694119222460053420152440240446389154082131258049079490964249185026504309030954670626175769824862760292322369295687316217430681570333854329708729548326057761766866010831062527419709126664193735732841519513600,
  238502405274085241776084053324103756506838204449919349982669581889676386249043740318849239159972858941301841853996973040453614243915938886748939052854012260690160515539287911565875478456487857725681298353426081502421150361084863705534271914090821240560168612703146897648795125966530097697107061241664157888459055934859118301559465627781033215776493560599057194287104000,
  -336282687759673320961669974080705133357290133857210301751006058152610175115345429326415004480493417974818188092934090397438920699675819109528568565983588672116173868191684412066830450912382912935987654055680493050865626055867304780823035976023709935163991420379669724096228835219919592158824718947867190794678789212116321428878004572216454428596726644463054310457344000,
  446917344792931410015986341020619576443728107578016632704917487896969320701009477188487551804864674864817781334332871342769859349953992058268138624919987098282505410088106887902191595141251925140709965819051050800669903681228561866967306465961462921882987965327011039294041869076278162045242733816904556432465849500611011283804553037104956481349375266072927384987238400,
  -560757020791094691143693650663271644555328141406351387622463528062806507378150425071368659641216420176059727876987400647838437735168893103431835041515590510310056679618191344986067274708290099622804337872003953627845114219188984223186026132001007285497814909583194240710783395635364054722082575284351814522549848086525625318221584504143358729240924279782716604121088000,
  665855949670340472694348865907679319783623069888463013380053728604905288967899479645764931558000911885993136596033188588692371912831998720851254708666521506374147691038619394202390886201326222946871353657771318055441027076610165729611042415555926810587738479010348736706880192370911114382063035837044480692834588735545922043647523883660060482831377029087719487897600000,
  -750728685729881505344342873824785796911878987193293589105631849933043324070379543877114554536936673198833761585779005965253442235945324977279512278551130702542788639199055202156296197342066238898323752176118030146323517727217008838828930808947108819408022982050222704282802226044013269086319443870084314005166402389857478246816593978874364921990806132393196526911488000,
  807211605405137786611258959555456650576624291523248623824960237441610059799093718940105009103550812654118842297437229935496066307596472192041075155956851528097347291244411159520002765808671740371767106492540329992691886751731990718277856315023126124142227521452110737113970922620530642857752313214863112071514307973655362614643543362606903093510787188499928800165888000,
  -832229004198399059088053779156228197416780998665251048599528758850460579076884352006613520997774702021735112542468087692148781544351093485971658245425503055392362849843350663603724130755098075420592088067897401539121976862587988200193384068030613052667027354131566580739609511389382569653987285763134279882176329373956365850439519029088823207676095441892142229291008000,
  827700371698623106402358095517331636891006378849842722352245441183113498355749187728747996782977132077637585051493199420837712682190375599844681995553058869304437116228161087827891647304115782090790878890803337645108172946005232968450136935350669313871775604622387261610995450628668338240030282574796440620647303813533753791171674432484366946455331603862404852482048000,
  -798742812927556448912816029345993389669285534822713071147923850906266586926683846481741185493606170011543284151341371696998168254939789996196805254440193675951638044517556171980046018272851021884620781802809003776913230465988839050288579472995478862617427596958345169450347387366820992933059167432770431060871338609561056926286998900993906576699799212077445994397696000,
  751191798856010706250059110302978290062922653114957867252850629503353429859582291242868796696205827334663704070007288905390593897042663352871018116702762447376797023545412909867154212092034750286353377283116989189744703611459103826711493681041233400942249211985191144393197408911179354399636378233269550777051121685403662391306623045459602971575264790302653119397888000,
  -689736117651187067455041909791281376764660267896448362248421363483894470688424568149950166229654119427433325897637617198265766336006998835317889052385599558539746721699668998508241072199814620901471552801614542687924071243985223320275220113712191472222662675410840862998668032551849481595149103924719087864335814104967042345345974082002329268701530371163962594787328000,
  617467382832763805827716431096159666234742045387503690354488607181087859886227201003812547977783597075886768478168729120496847063214287717430185966136812585142227012715336403585062449025115061017491705229708748391634213014887595926290677221925566760699748841367837392644518008789660888802009642587461335998483975881152160099900704878529230181324470715541398738737561600,
  -536723217703825337198916358676848867288444354001068924875246433167116283910959141454500299594368708975761607796292411322727853872327157289234852446625831548498327947254850773293896948219621543141296690114922415260091262036583529823002908792929952047057393735182685636021033263957652281702583407956363477336516493923731818725029399536123363761823074424754122174087168000,
  450366560433517726652469394767847139783976858437941431749541947456846490699189155819596231981187004571581482608842782194291373556859285298077373961647428353256470455223880256723925402156012726530934659912535136631993110844764896778182752957713587452260636436526737574695817561547391548564603426318042144133563671561890625879443592982182033311007403859365920050144870400,
  -362529984468069603412707441059776854316822434888873571805136399885207724587800646413127654162302707860761575561244037076795912493876781791280588272248193182799790424609374312807921835623718761656830393653367369352269189615559641442300191128992297421251262543806228626556612578422114515837687752657035530953947418912481427136591778249418973832764882209142613780987904000,
  278344646704905013600152480799820243371159755394411070441704259159832424339295939672542371523049174804817157165008467511039519896738748732326520458815495392626532604637633297475470451852788539145068497228199534136392538675748926576551805953301048312361678655354313759804741292432640897803157914954900745435789953353617085651287745097255425511059593172319645100670976000,
  -202864510924639775091710797671267096270444932452161144188584683885846786122637780457740986908779173580264081767504058099020377132587446273797432521688981962792651468252881187028863998321819838040307891461093244092464431608497486134265235430488804764729857619244749855792738563672664714833194127584046572242164256636543838003643293724865701234240449972791291684677222400,
  139831478152633367728395493160707599801052725619714188343721156694548600855662225612607567906112625668455890011550188634711581517729639054172287857923892795230903004993663095855229058189654999045694286476289133581768239430678027358211922105501778711623535158153318290253201335163398764781721639350418115882456800812900586021524344318714752747535180316867149610876928000,
  -90905514446431080176009869558262523913543883535753079085180891628484900687597162709871219940457127702116359463849490937274011735007381990181229077694786135719950261603815119255346517687277155716948224638436772584648478907251472809381740223226906773477706113976162223656099887134587562866558001355661441006891647668861461355217213416662583572172360463148169553851187200,
  55629811488217553725815868725910448096322405175372360678205319844704392269687966879930013269168087408925330695338580997447311514566507112400373103256340194785713774874570722846177946337096575870809387406557461936560658253609970496176618270846335325073783190781974562584511091945792303812971662486871441903743728999661712496690751574317563618055756044106124330008576000,
  -32000100297996753140367391196841574364144414153629735762719080891649575964281745454820609381088412442440066899827092218785060858803623654034176126970136625409641185813645552047848655590909596271234240023877609150213805282873781721210975372272568979719530201748519965749292515497723615334916180733745202511069676210570492710353280968015770379608192186386686538481664000,
  17285854082041571306625296115578433356182822550866556913282626258629806067018347595689747138524266959082588965003230913398237986855878259295771215420245425952929638824573532564006572237700782313340955495526723380746292843382430196671651611280224364036991279297515055596262024336752920198936632404541665067159827025293157271664415734536296248012507383238891391575654400,
  -8762200472114989525683583478092711006253295979783159419127637719669117297453206422513892532695005641391317466847917304599627547523517379080004729985375888645721544068492241537640683508509489620829522596835998740017048818074182699851099474652649867755351933898742903260808025394019301711340418692756715768468564390423239100195532744606410625110026631469700077060096000,
  4165631001545933219113334397664473555532295504210434747475063300326744558303996332904446826614100978208231906784539679773848064076209596340305552075733430683612828351626421969673410555647655676548230851726537970943115505249575050914778470037056415177185687228882662199077876300865182323533826731634547249787007211609506870754252683051807795261860305456955336320614400,
  -1856526099114203048652326893468414725320688613904750024327794266829751103699327968578561557897001372583246321443560443355920585884475185189934620666463160887360572814132868038738260251459770984271136692054842798980082277772222764583650111828729045238226187620535632731665959669531417810928506595898542321970030970013861133199578891228857701495429876399235264479232000,
  775362723034277115822374331649681732166376409997870189834274211494264111031099377713399686601835017185803714225228730995456960631328005573159600771759869530797004699706980212946128207834163223064561610007018830421626996239684703916565882484779785788484476026193910088123891369971300096677152216737524565674555781720258307164401668783752496068313041970728917532672000,
  -303341608539880822601813616476201735811133650213702961357798357523334779906366659571928060609200187421277925510487989018494838389539830503238704295654315501451492309570312500273686294813189825448079976638710506765735364407562498148806159181389788233826123755715526656123830477799466664615611909447165268402186402996231660187009221414089992755406324710834114107801600,
  111127158563989305709438984602408723939441827818552330069335925456001950880520335985175147951007424801320867399165490125568921825089524491048109666735399514436721801757812500000017454572817501432384498381282875218158175841917848056438313714130870160550292722815821495378444358221395974168867369220211269761423964024780995241761695287052330197163703007757443268608000,
  -38106468794657183129694823015974622160001674237246628773420643370527820056998114239222598213132746184057456980528796594693369622795439677354067953274352476000785827636718749999999975221225332583225907381126254275126315429005701372191013811022499562482674856322040261376279282746116667174691462941687083243521257172955562721942228526203975477491031677534654627840000,
  12225953774498396904055453331800416028722695413896393333356180809667925127451538453533736238128668243154776440445868910221387200259676730773605868307640776038169860839843749999999999999289609437359358773634299293788919560234953454926292654009974204407573224086536645677217557751375080956602245074472456105787950748025120580517607131413554290861955393058119876608000,
  -3668345526304703524328905651642850037494926181069404975050197314751981072845618691148183729529346729010290010136486262556850283453324657045868661953136324882507324218749999999999999999999841353010695452734171599842975984737568647683645949663711300770101347918637617465397880399281755422728720994547860579713849891330199755852329175505629458598894870448539435008000,
  1028819331293167343782707025312199574585615501960409999405119108218623233778787690505173676046081089756693428985463609832469054558568011259467311901971697807312011718750000000000000000000000026808072715799700616981461750409251166770718939333903278506580132976760893930082147892656847051575890128598485286545090498562830691994654645961384659656883372977315381248000,
  -269553810813992373500470581016727559802478852534793240878145687587922668166822378088904556383190127845467344215722893200377427848184186398583506161230616271495819091796875000000000000000000000001227174820748486723189537112314918090895979405573659525414475947577391118380110134102893111353021971864225178892676468789856497960740930507100337409573084677031559168000,
  65935913247404427765196420317537472265422650965818884051034933040833278910357181571525036378201134372131592619489819749315881089977986473371629472239874303340911865234374999999999999999999999999999991008521855584756893883342150446980535676257208103303178971265936861673776112931165384366164412188001855682651431764890549189434436537602953729562049985168408576000,
  -15047932630423079646788241882587845195080675969878567950242254494313973496418337171860509202910237100423326956478040169790951320963334758573637373046949505805969238281250000000000000000000000000000000007161239660315765224109437306315532089693903527035241446719553944447411389042313186517424054133962557733331876451227039857653634625852430079324412408175198208000,
  3201785453082705428321223984219823810570101703384169947234180765756455754276364752196709727162735068656900123780890436649859036657983502038860024185851216316223144531250000000000000000000000000000000000003758012981084413318538698086108502952264643835426818969783304073384159621441093420028891896763505516658779203258911859253280207131023215687894910194024448000,
  -634634510175396828371315273262104857507077564901289721864675337214171337623863706708534230874422312802561367043110947673721839758231855199710480519570410251617431640625000000000000000000000000000000000000000547315805876248385259423338366587879281783123081273246405796734253203553030393425016922697647167836395828785526654937086572871438805783088254027281203200,
  117084342711361820557673418228752777755512118330217159348829466592791762320326035246664322426375473624005641998736879673731936697678168712855040212161839008331298828124999999999999999999999999999999999999999999947573334817352268627577634006442640183367101030201916322589703160904374732379087227413028498396199805827251451404634399818368066415722506461380608000,
  -20087055430638990235356989257178575144998944094389161785472672155951461436289877667687184082471034960919527986057383268524070135674364223632437642663717269897460937499999999999999999999999999999999999999999999999998774531568342952072847248227795427119109484434011444879593689289859514433583685142952326188645007116830321312674660391308261243224688399142092800,
  3201434009487947653054926339728880332278328948461395551176675048656253906993697988230870955410575831393974878340768693300768393816824186615122016519308090209960937499999999999999999999999999999999999999999999999999998499756096509620498382962229968603859338953437001553126020165231875802300147384111827504117284864408353782653524028342620068402653328834560000,
  -473500853754787574474376058854562554397139098368565705302010245297155760466916112952355022037610309413127830857828108560990572339921556022090953774750232696533203125000000000000000000000000000000000000000000000000000000063301628623500024288039039120520444204504278576358556728367011193486053482407576828564980650231031540580126487097269340215850980900864000,
  64915630556790278282956486363606896205548280604875113804122219574895026287160144381725523731241546565384726949571268851701434654533073853599489666521549224853515625000000000000000000000000000000000000000000000000000000000016671686442897707753174117550807808087776053842337312486587092051740602928920281961165938705127223670934756700798807197514731801804800,
  -8239487821135919530299641745500213409649714129936303043210320539874407769713075267486744460586358283661106076390518820591959969767970051179872825741767883300781250000000000000000000000000000000000000000000000000000000000000001396428105298468398959863432190162629231059840105770914090695047881989569739136541264929859265888933855185568191705580507168768000,
  966958437384367505797445076201271008028837244580361633870002628795576589309779843288906490074447260250583089044612599598574331771771994681330397725105285644531249999999999999999999999999999999999999999999999999999999999999999999486450085469453694384590445167667824182179281216990771024122104795501631097106390308105584276134381710560188538135642400358400,
  -104777632160955575013164071236941868278339417366207404055083497834509421167207659085134140852243859266696752914550640005918180630573033340624533593654632568359375000000000000000000000000000000000000000000000000000000000000000000000072782248124199005178005746599114430683297399879240740886027250554034700269777080066241896786013453743976319658549018624000,
  10467412500556273946268324871572808163141226124094438118692072010361345806866458686506316439993203038423055379009245116454784874093775215442292392253875732421874999999999999999999999999999999999999999999999999999999999999999999999999939286024316249050147258336853431397593760087390696897797357863867705567428325196222397001194474779910520260468408320000,
  -962575775728921413675841195434707548989372027620196871086437346677538815209540086150146608143236503232888124113398112258188632495148340240120887756347656249999999999999999999999999999999999999999999999999999999999999999999999999999999984492650762043831450776225268027824983457914769696394477219377637392406137043465961644638572727852377676896849100800,
  81344035922752935297583156163680000478363167452842002068672328439989624221608494538071755652372405585916299381116570388350339726457605138421058654785156249999999999999999999999999999999999999999999999999999999999999999999999999999999999996614588268547811923139170265662116718887061474421365967407578722567383081953131155520811352801186159126380544000,
  -6305721438849920929474203196388570808028381838034238494606146244856887794898854671439253390311082248769966680839111142220509975686582038179039955139160156249999999999999999999999999999999999999999999999999999999999999999999999999999999999998959618409083612367607171799475624776619047635034345789203422200007634445842809121423615615524977091923148800,
  447542944639179343745662828663915559084643127399853052059257082776417968283963227893754132063440438377915865983793300419968375081225531175732612609863281249999999999999999999999999999999999999999999999999999999999999999999999999999999999999999679515825572166450562427134237917481950234604682560946167577683935091980149429020685201103939853090816000,
  -29023112482233258082620250774124231058314118287251397117891286663873918885086194525954863113917044974559681670949612408705320376611780375242233276367187499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999967369943249142848309862281365677821148260534659522699254900998963055009301653744835063459974086656000,
  1716021636836895545377926092185234678281134734190818403564410157608318735498896353543659925169408862708868019741198507333024281251709908246994018554687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999967273433663777600777097180326715554320802237101507723240044746261657206758889162715234204857139200,
  -92292853722672746682242136012929981857403980898741834005329394715820631706103765841007544194681207679058801375202025774058256502030417323112487792968749999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998438490147854147888932925023644762889726757356131896369630864704708961225723289493264334848000,
  4504101841938369802733488142638205808541193894957755195718034645510002654561787974261095095933560532500383169138280514687266986584290862083435058593750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000314987932684993517407310771599770279477528414391227340567976633056422107379364441620480000,
  -198928050562924011568104057972968907381483965868502577851726108682650052004402783948777878065212547286570547722117652256201836280524730682373046875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000729204639032167166241053662286461756218800384903284141133632863849821272303604072448000,
  7928685927360546679808280277697268738502979441977011974280602918541956997108570945645994639705201979871899975460536325044813565909862518310546874999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999574939860337875907314664172979790535117085008364080254401003762741687273846734848000,
  -284315717320637092241275586455517361784244073426657025625224663866429135035289305652421247297737080561878461604230494685907615348696708679199218749999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999911152281774248450227688187316221268217878446555065764498676072856910535262208000,
  9142570430296479914344123175295811153007635592604669798602794234374007297831373523287030569923872729129130099146038901380961760878562927246093750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016587346748593871158162804532457834010212287768030047557853138527284625408000,
  -262699687023572005525603641788540957587574543660000493738038059255513413403951482093805802190960988536788667246923978382255882024765014648437499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999934175347452704614277319594991484495558546393508347360874251573368324096000,
  6718878623519544449932738027967930024325678623289769853637051502174977476637557957675492742995822150614548817770810273941606283187866210937499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999996992596813433715177497922169702613105617748010280915981360750133248000,
  -152316963947776820883080188476351928578972221137662428765650204004262008491385156471710583140022560524884376320642331847921013832092285156249999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986129395050405108294300679672766138601508321992904455073872805888000,
  3046515537435477007724075299271898896572479755959845167520533968769277848727211211375711107817625469817990335741342278197407722473144531250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004666185593582078817489299010273086184727517975669728234501570560,
  -53486209204727809782214423075672301871632403122546112944986420113282784832089863559771730381828258593657210440142080187797546386718750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000588634905583701792519079525932048679462283773825515520000,
  819586198159036490831448585244909440861909645676462732352735610431006484194815778253280806261993340910976257873699069023132324218749999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999994234532682240186677352997398525241166271380160017952931840,
  -10891686216341808720174976746112565717492839947595814794323905020749001509811978189512936574879012341376949279947439208626747131347656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008582094790947263225505693344345818920130077685201305600,
  124627902904138423997576485003515205898722327524440948469547457409898036406662041168019115474144276056733815494226291775703430175781249999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999988943185019289729097642762849107613422941686418636800,
  -1217819283000782734098441702559617159068608439231832521219735154949663094378348178815939847202676205029092670883983373641967773437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006193828786928783060060173148335074224425840803840,
  10066308455463147523239252352141197882650103060925658252404986786010488444653786307568434782444555253277940209954977035522460937500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002530933129097926819149588977644800174489600000,
  -69605347556401422066631316693679203354159465699297541269540360455320966248736289935057294786524551000184146687388420104980468750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016682693544293858239272559046629089482833920,
  397322644816073640475411649466855243139770152912803777656584644739535373966762479966061127889531690016156062483787536621093749999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999963896257739632708152886105799988989132800,
  -1842383260429007439196173579512821482310318629449653546377208757072965571635462557475992895206218236126005649566650390624999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999954264335422626776417144166782540185600,
  6802116804106672794740814263249477463773366783040474736052824146352022271892236171542123202016227878630161285400390624999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999238740143340376808248927022798602240,
  -19486495620923307310730050403609608890136232925058715018434278989149524644866259825981558151397621259093284606933593750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004187585380141664547305478827212800,
  41840962926639314755053240571450356676468040586567925448183736290629308697194832511456752399681136012077331542968749999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990103980937195868337525564375040,
  -64085848409356591775249026897154326218695841941225209270095370673572723191346867110951279755681753158569335937500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064631017784387977929533030400,
  64799732468948991270914876523443165286836796200635544759425619857403505497117635059112217277288436889648437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000730293986264270937056870400,
  -37547770571725370274720433873387253728930867124395201577664161031802625423381414293544366955757141113281249999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987828433562262151049052160,
  8766351478422322117075816030342332813603603114095368855365969854021024332269007572904229164123535156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def knots : List (ℤ × ℤ) := [(1682386, 9941007), (3558850, 9883303), (5046743, 8268150), (11734947, 9207371), (23311358, 7235313), (22193370, 3608381), (93708965, 9838277), (61999041, 5848094), (5698300, 490677), (21329413, 1686382), (125728026, 7951927), (91397099, 4266737), (80092061, 2144239), (268756639, 3667230), (1019128945, 8674861), (148230935, 1181091), (917518393, 6818533), (323707977, 1898935), (203160747, 975346), (1506697002, 6601871), (2892725533, 9721479)]

def limits : List (List (ℤ × ℤ)) := [
  [],
  [],
  [],
  [],
  [],
  [(33496, 8504395)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(78767, 2936715), (483595, 7008478), (1141263, 6505519), (1866178, 6076937), (1748521, 4761111), (3523397, 8463808), (468337, 997976), (5341117, 9957234), (6124799, 9548698), (3485989, 4730002), (7251511, 8832853), (6668462, 7387327), (6836435, 7079697), (9050627, 8789337), (2392615, 2137771), (10494752, 8593179), (12308613, 9242071), (15843274, 9254771), (17038862, 9168425), (12811047, 6345376), (635944, 290241), (22432943, 9425698), (14114363, 4613313), (8472633, 2542849), (33649954, 9267809), (37067783, 7844238), (50368959, 9743719), (36764969, 5536646), (78887025, 9607721), (6654166, 573723)]]

def rows : List Strip := List.zipWith (fun s z => {s with radii := z}) LJWideLeg.SectorData.rows limits

set_option maxRecDepth 16384 in
set_option maxHeartbeats 128000000 in
lemma valid : v.valid := by unfold Data.valid; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 128000000 in
lemma p_ok : check p 0 1 knots = true := certify_sound (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 128000000 in
lemma base_ok : qVerify p v.A v.C v.D 0 q = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 128000000 in
lemma rows_ok : bands p q v g 705 rows = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 128000000 in
lemma cap_ok : 1000000000000 * (4 * orig (qc p) 0 +
    169 * v.R * (g.A.a0 + 2*g.B.a0 + g.C.a0))
    ≤ 8 * v.D * 8294636838445 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 128000000 in
lemma slope_ok : 1000000000000 * v.Z ≤ 2 * v.D * 241403434 := by decide +kernel

end LJSize.Numeric

/-
Adapted from Horacio Pérez-Sánchez, LJStability, commit 1e2843c5d662182b5df4431c06c3dc36ecf99358.
Source: https://github.com/hperez-ucam/lennard-jones-stability-lean
New certificates, generic shifted comparison and application by @0thomas.

MIT License

Copyright (c) 2026 Horacio Pérez-Sánchez

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

noncomputable section
namespace LJSize
open LJLeg (diagonal_sum)
open LJWideLeg (Strip Matrices line pays pays_sound check_angles check_angles_sound surcharge Charge fee
  tax feasible sum_charge)
open Finset
open scoped RealInnerProductSpace ContDiff
open OMA.S_lennard_jones_space_ground_state_hcp
open LJSpectrum hiding E3
open LJPack
open Real

variable {N : ℕ}

/- The diagonal-free Fourier bound with an arbitrary charge per ordered pair. -/
lemma variable_envelope {p : List ℤ} {v : Data} {g : Matrices}
    (hv : v.valid) (hp : ∀ {k : ℝ}, 0 ≤ k → 0 ≤ ev p k)
    (x : Fin N → E3) (hs : Sep univ x 0.705) (z : Fin N → Fin N → ℝ)
    (hz : ∀ i j, i ≠ j → PointBound p v g (dist (x i) (x j)) (z i j)) :
    0 ≤ (N:ℝ) * (orig (qc p) 0 + ((N:ℝ)-1)*v.Z) + 2 * v.D * energy x +
      (v.R:ℝ) * ∑ i, ∑ j ∈ ({i}ᶜ : Finset (Fin N)),
        (surcharge g (dist (x i) (x j)) (z i j):ℝ) := by
  let y (i : Fin N) := v.scale • x i
  have hn (i j : Fin N) : ‖y i - y j‖ = v.scale * dist (x i) (x j) := by
    unfold y
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (Data.scale_pos hv).le,dist_eq_norm]
  have hpair : ∀ i j, i ≠ j → H p (y i - y j) ≤ 4 * π *
      (v.D * V (dist (x i) (x j)) +
        ((v.Z:ℝ)+(v.R:ℝ) * surcharge g (dist (x i) (x j)) (z i j))) := by
    intro i j hij
    have hne : y i - y j ≠ 0 := by
      apply norm_pos_iff.mp
      rw [hn]
      exact mul_pos (Data.scale_pos hv) (by linarith [hs i (mem_univ _) j (mem_univ _) hij])
    have hq := (hz i j hij).2
    unfold adjusted factor at hq
    rw [← hn] at hq
    have hh := real_H_at p hv.1 hv.2.1 hne hq
    have ha : (0:ℝ) < v.A := by exact_mod_cast hv.1
    have hc : (0:ℝ) < v.C := by exact_mod_cast hv.2.1
    have he : (v.A:ℝ)/v.C * ‖y i-y j‖ = dist (x i) (x j) := by
      rw [hn,Data.scale]
      field_simp
    rwa [he] at hh
  have hoff : ∑ i, ∑ j ∈ ({i}ᶜ : Finset (Fin N)), H p (y i - y j)
      ≤ ∑ i, ∑ j ∈ ({i}ᶜ : Finset (Fin N)), 4 * π *
        (v.D * V (dist (x i) (x j)) +
          ((v.Z:ℝ)+(v.R:ℝ)*surcharge g (dist (x i) (x j)) (z i j))) :=
    sum_le_sum fun i _ => sum_le_sum fun j hj => hpair i j (Ne.symm (by simpa using hj))
  have hcst : (∑ i, ∑ _j ∈ ({i}ᶜ : Finset (Fin N)), (v.Z:ℝ)) = N * ((N:ℝ) - 1) * v.Z := by
    have hh : ∀ i : Fin N, ∑ _j ∈ ({i}ᶜ : Finset (Fin N)), (v.Z:ℝ) = ((N:ℝ) - 1) * v.Z := by
      intro i
      have hh := Finset.sum_add_sum_compl ({i} : Finset (Fin N)) (fun _ => (v.Z:ℝ))
      rw [Finset.sum_singleton, Finset.sum_const, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hh
      rw [Finset.sum_const, nsmul_eq_mul]
      linarith
    simp_rw [hh]
    simp [mul_assoc]
  have hsym : ∑ i, ∑ j ∈ ({i}ᶜ : Finset (Fin N)), V (dist (x i) (x j)) = 2 * energy x := by
    have heq : ∀ i j, V (dist (x i) (x j)) = V (dist (x j) (x i)) := fun i j => by rw [dist_comm]
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [heq i j]
    rw [← Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag (fun j i => V (dist (x j) (x i)))]
    simp only [energy,Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [dist_comm (x j) (x i)]; simp only [V, div_eq_mul_inv]; ring
  have hdiag : ∑ i, ∑ j ∈ ({i}ᶜ : Finset (Fin N)), H p (y i - y j) =
      (∑ i, ∑ j, H p (y i - y j)) - N * (4*π*orig (qc p) 0) := by
    rw [diagonal_sum (fun i j => H p (y i - y j))]
    simp [H_zero]
  have hpos := H_posdef p hp y
  rw [hdiag] at hoff
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at hoff
  rw [hsym,hcst] at hoff
  refine nonneg_of_mul_nonneg_right (a := 4 * π) ?_ (by positivity)
  linarith only [hpos,hoff]

theorem angular_bound {p q : List ℤ} {v : Data} {g : Matrices}
    {cuts : List (ℤ × ℤ)} {rows : List Strip}
    (hm : v.valid) (hv : feasible g = true)
    (hp : check p 0 1 cuts = true) (hb : qVerify p v.A v.C (v.D) 0 q = true)
    (hr : bands p q v g 705 rows = true)
    (x : Fin N → E3) (hs : Sep univ x 0.705) :
    0 ≤ (N:ℝ) * (orig (qc p) 0 + (v.R:ℝ) * fee g + ((N:ℝ)-1)*v.Z) + 2 * v.D * energy x := by
  classical
  have hz : ∀ i j, ∃ z, i ≠ j → PointBound p v g (dist (x i) (x j)) z := by
    intro i j
    by_cases hij : i = j
    · exact ⟨0,fun h => (h hij).elim⟩
    obtain ⟨z,hz⟩ := bands_sound hm hb le_rfl hr (d := dist (x i) (x j))
      (by push_cast; linarith only [hs i (mem_univ _) j (mem_univ _) hij])
    exact ⟨z,fun _ => hz⟩
  choose z hz using hz
  have h1 := variable_envelope hm (fun hk => check_sound hp (by simpa using hk)) x hs z hz
  have h2 := sum_charge hv x hs z (fun i j h => (hz i j h).1)
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (Data.Rpos hm)]

theorem affine_bound {p q : List ℤ} {v : Data} {g : Matrices}
    {cuts : List (ℤ × ℤ)} {rows : List Strip}
    (hm : v.valid) (hv : feasible g = true)
    (hp : check p 0 1 cuts = true) (hb : qVerify p v.A v.C v.D 0 q = true)
    (hr : bands p q v g 705 rows = true)
    {B T L : ℤ} (hL : 0 < L)
    (hb0 : L * (4 * orig (qc p) 0 + 169 * v.R * (g.A.a0 + 2*g.B.a0 + g.C.a0))
      ≤ 8 * v.D * B) (ht0 : L * v.Z ≤ 2 * v.D * T)
    (x : Fin N → E3) (hs : Sep univ x 0.705) :
    - ((B:ℝ)/L + (N-1 : ℝ) * ((T:ℝ)/L)) * N ≤ energy x := by
  have hd : (0:ℝ) < v.D := by exact_mod_cast hm.2.2.1
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hb' : (L:ℝ) * (4 * orig (qc p) 0 + 169 * v.R * (g.A.a0 + 2*(g.B.a0:ℝ) + g.C.a0))
      ≤ 8 * v.D * B := by exact_mod_cast hb0
  have ht' : (L:ℝ) * v.Z ≤ 2 * v.D * T := by exact_mod_cast ht0
  have h := angular_bound hm hv hp hb hr x hs
  unfold fee tax at h
  rcases Nat.eq_zero_or_pos N with hn|hn
  · subst N; simp [energy]
  have hn' : 0 ≤ (N:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hn)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 * v.D * L by positivity)
  rw [show 2 * (v.D:ℝ) * L * (- ((B:ℝ)/L + (N-1 : ℝ) * ((T:ℝ)/L)) * N) =
      -(2 * v.D * (B + (N-1:ℝ) * T) * N) by field_simp]
  linear_combination
    (L:ℝ) * h + ((N:ℝ)/4) * hb' + (N:ℝ) * ((N:ℝ)-1) * ht'

end LJSize

end

namespace LJSize
open OMA.S_lennard_jones_space_ground_state_hcp
open LJPack
open Finset
open Numeric in
theorem finite_separated {n : ℕ} (x : Fin n → E3) (hs : Sep univ x 0.705) :
    - ((8294636838445:ℝ)/1000000000000 + (n-1 : ℝ) * ((241403434:ℝ)/1000000000000)) * n ≤ energy x :=
  by simpa only [Int.cast_ofNat] using
    affine_bound valid LJWideLeg.SectorData.feasible_ok
      p_ok base_ok rows_ok (by decide : (0:ℤ) < 1000000000000) cap_ok slope_ok x hs

end LJSize

open Finset LJPack
open OMA.S_lennard_jones_space_ground_state_hcp
open OMA.R_lennard_jones_space_ground_state_hcp_R4_H2_R1 (grid_binding)

theorem OMA.solution : OMA.R_lennard_jones_space_ground_state_hcp_R4_H2_R1_H1_R1.H3 := by
  intro Y hn s F hs
  let f (i : Fin Y.card) := (Y.equivFin.symm i).val
  let x (i : Fin Y.card) : E3 := WithLp.toLp 2 (fun j => (f i j : ℝ))
  have hsep : Sep univ x 0.705 := by
    intro i _ j _ hij
    have hne : f i ≠ f j := fun he => hij (Y.equivFin.symm.injective (Subtype.ext he))
    have hr : (s (f j - f i) : ℝ) = dist (x i) (x j)^2 := by
      rw [dist_comm, EuclideanSpace.dist_sq_eq]
      simp [s,x,Pi.sub_apply,Real.dist_eq,sq_abs]
    have h := (Rat.cast_le (K := ℝ)).mpr (hs (f i) (Y.equivFin.symm i).property
      (f j) (Y.equivFin.symm j).property hne)
    rw [hr,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat] at h
    nlinarith only [h,dist_nonneg (x := x i) (y := x j)]
  have he := LJSize.finite_separated x hsep
  have hn' : (Y.card : ℝ) ≤ 1311 := by exact_mod_cast hn
  have hbd : 8294636838445 / 1000000000000 +
      (Y.card-1:ℝ) * (241403434/1000000000000) ≤ 8611/1000 := by
    linarith only [hn']
  have h : ((∑ i, ∑ j, F (f j - f i) : ℚ) : ℝ) ≤
      (((Y.card : ℚ) * (8611/1000) : ℚ) : ℝ) := by
    rw [grid_binding]
    push_cast
    change -energy x ≤ _
    linarith only [he,mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg (α := ℝ) Y.card)]
  have enum (g : (Fin 3 → ℚ) → ℚ) : ∑ i, g (f i) = ∑ z ∈ Y, g z :=
    (Y.equivFin.symm.sum_comp (fun j : Y => g j.val)).trans (sum_coe_sort Y g)
  have hc := (Rat.cast_le (K := ℝ)).mp h
  have row (z : Fin 3 → ℚ) : ∑ j, F (f j - z) = ∑ y ∈ Y, F (y-z) :=
    enum (fun y => F (y-z))
  simp only [row] at hc
  rwa [← enum (fun z => ∑ y ∈ Y, F (y-z))]
