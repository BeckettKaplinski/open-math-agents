import OMAStatements.S_mo_286840_c2

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace OMA_mo_286840_c2_aux

open OMA.S_mo_286840_c2

lemma rpow_eq_hpow (x y : ℝ) : Real.rpow x y = x ^ y := rfl

/-! ### 1. Basic geometry and positivity on `openSimplex` -/

lemma isOpen_openSimplex (n : ℕ) : IsOpen (openSimplex n) := by
  have h1 : IsOpen {p : Fin n → ℝ | ∀ i : Fin n, 0 < p i} := by
    have : {p : Fin n → ℝ | ∀ i : Fin n, 0 < p i} = ⋂ i : Fin n, {p : Fin n → ℝ | 0 < p i} := by
      ext p; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have h2 : IsOpen {p : Fin n → ℝ | ∑ i : Fin n, p i < 1} :=
    isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  exact h1.inter h2

lemma measurableSet_openSimplex (n : ℕ) : MeasurableSet (openSimplex n) :=
  (isOpen_openSimplex n).measurableSet

lemma simplexFull_pos {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ openSimplex n) (k : Fin (n + 1)) :
    0 < simplexFull n p k := by
  refine Fin.lastCases ?_ ?_ k
  · simp only [simplexFull, Fin.snoc_last]; exact sub_pos.mpr hp.2
  · intro i; simp only [simplexFull, Fin.snoc_castSucc]; exact hp.1 i

lemma simplexFull_lt_one {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℝ} (hp : p ∈ openSimplex n)
    (k : Fin (n + 1)) : simplexFull n p k < 1 := by
  refine Fin.lastCases ?_ ?_ k
  · simp only [simplexFull, Fin.snoc_last]
    have hsum_pos : 0 < ∑ i : Fin n, p i :=
      Finset.sum_pos (fun i _ => hp.1 i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    linarith
  · intro i
    simp only [simplexFull, Fin.snoc_castSucc]
    have hle : p i ≤ ∑ j : Fin n, p j :=
      Finset.single_le_sum (fun j _ => (hp.1 j).le) (Finset.mem_univ i)
    linarith [hp.2]

lemma sum_simplexFull {n : ℕ} (p : Fin n → ℝ) :
    ∑ k : Fin (n + 1), simplexFull n p k = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [simplexFull, Fin.snoc_castSucc, Fin.snoc_last, add_sub_cancel]

lemma dirichletKernel_pos {n : ℕ} (α : Fin (n + 1) → ℝ) {p : Fin n → ℝ} (hp : p ∈ openSimplex n) :
    0 < dirichletKernel α p :=
  Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (simplexFull_pos hp k) _

lemma compFactor_pos {n : ℕ} (hn : 1 ≤ n) (β : Fin (n + 1) → ℝ) {p : Fin n → ℝ}
    (hp : p ∈ openSimplex n) : 0 < compFactor β p :=
  Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (sub_pos.mpr (simplexFull_lt_one hn hp k)) _

lemma compFactor_le_one {n : ℕ} (hn : 1 ≤ n) {β : Fin (n + 1) → ℝ} (hβ : ∀ k, 1 ≤ β k)
    {p : Fin n → ℝ} (hp : p ∈ openSimplex n) : compFactor β p ≤ 1 :=
  Finset.prod_le_one
    (fun k _ => (Real.rpow_pos_of_pos (sub_pos.mpr (simplexFull_lt_one hn hp k)) _).le)
    (fun k _ => Real.rpow_le_one (sub_pos.mpr (simplexFull_lt_one hn hp k)).le
      (by linarith [simplexFull_pos hp k]) (by linarith [hβ k]))

lemma continuous_simplexFull {n : ℕ} (k : Fin (n + 1)) :
    Continuous (fun p : Fin n → ℝ => simplexFull n p k) := by
  refine Fin.lastCases ?_ ?_ k
  · simp only [simplexFull, Fin.snoc_last]
    exact continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)
  · intro i; simp only [simplexFull, Fin.snoc_castSucc]; exact continuous_apply i

lemma continuousOn_dirichletKernel {n : ℕ} (α : Fin (n + 1) → ℝ) :
    ContinuousOn (dirichletKernel α) (openSimplex n) :=
  continuousOn_finsetProd _ fun k _ =>
    (continuous_simplexFull k).continuousOn.rpow_const fun _ hp =>
      Or.inl (ne_of_gt (simplexFull_pos hp k))

lemma continuousOn_compFactor {n : ℕ} (hn : 1 ≤ n) (β : Fin (n + 1) → ℝ) :
    ContinuousOn (compFactor β) (openSimplex n) :=
  continuousOn_finsetProd _ fun k _ =>
    (continuous_const.sub (continuous_simplexFull k)).continuousOn.rpow_const fun _ hp =>
      Or.inl (ne_of_gt (sub_pos.mpr (simplexFull_lt_one hn hp k)))

lemma dirichletConst_pos {n : ℕ} {α : Fin (n + 1) → ℝ} (hα : ∀ k, 0 < α k) :
    0 < dirichletConst α :=
  div_pos (Finset.prod_pos fun k _ => Real.Gamma_pos_of_pos (hα k))
    (Real.Gamma_pos_of_pos (Finset.sum_pos (fun k _ => hα k) ⟨0, Finset.mem_univ _⟩))

lemma openSimplex_nonempty (n : ℕ) : (openSimplex n).Nonempty := by
  refine ⟨fun _ => 1 / ((n : ℝ) + 1), fun _ => by positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [mul_one_div, div_lt_one hpos]
  linarith

/-! ### 2. Real Beta integral in `ℝ≥0∞` -/

lemma beta_lintegral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (a - 1) * (1 - x) ^ (b - 1)) =
      ENNReal.ofReal (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  have hconv : IntegrableOn (fun x : ℝ => x ^ (a - 1) * (1 - x) ^ (b - 1)) (Ioo 0 1) volume := by
    have hc := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ)) (by simpa) (by simpa)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hc
    have hre := hc.re
    refine IntegrableOn.congr_fun hre (fun x hx => ?_) measurableSet_Ioo
    have h1 : 0 ≤ x := hx.1.le
    have h2 : 0 ≤ 1 - x := (sub_pos.mpr hx.2).le
    have heq : (↑x : ℂ) ^ ((a : ℂ) - 1) * (1 - ↑x) ^ ((b : ℂ) - 1) =
        ↑(x ^ (a - 1) * (1 - x) ^ (b - 1)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_cpow h1, Complex.ofReal_cpow h2]
      simp [Complex.ofReal_sub, Complex.ofReal_one]
    exact congr_arg Complex.re heq
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x : ℝ => x ^ (a - 1) * (1 - x) ^ (b - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)).le
  rw [← ofReal_integral_eq_lintegral_ofReal hconv hnonneg]
  congr 1
  have hval := ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb
  rw [ProbabilityTheory.beta] at hval
  rw [hval, Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  rw [show (∫ t in Ioo (0 : ℝ) 1, (↑t : ℂ) ^ ((a : ℂ) - 1) * (1 - ↑t) ^ ((b : ℂ) - 1)).re =
      ∫ t in Ioo (0 : ℝ) 1, ((↑t : ℂ) ^ ((a : ℂ) - 1) * (1 - ↑t) ^ ((b : ℂ) - 1)).re from
      (Complex.reCLM.integral_comp_comm (by
        have hc := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ)) (by simpa) (by simpa)
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hc
        exact hc)).symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have h1 : 0 ≤ x := hx.1.le
  have h2 : 0 ≤ 1 - x := (sub_pos.mpr hx.2).le
  have heq : (↑x : ℂ) ^ ((a : ℂ) - 1) * (1 - ↑x) ^ ((b : ℂ) - 1) =
      ↑(x ^ (a - 1) * (1 - x) ^ (b - 1)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_cpow h1, Complex.ofReal_cpow h2]
    simp [Complex.ofReal_sub, Complex.ofReal_one]
  exact (congr_arg Complex.re heq).symm

/-! ### 3. Part 1: Multivariate Dirichlet beta integral -/

lemma lintegral_comp_pos_smul {n : ℕ} {c : ℝ} (hc : 0 < c) (F : (Fin n → ℝ) → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ y : Fin n → ℝ, F y = ENNReal.ofReal (c ^ n) * ∫⁻ u : Fin n → ℝ, F (c • u) := by
  have hmap := Measure.map_addHaar_smul (volume : Measure (Fin n → ℝ)) hc.ne'
  have hfinrank : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  rw [hfinrank] at hmap
  have hstep : ∫⁻ y : Fin n → ℝ, F y ∂(Measure.map (fun u : Fin n → ℝ => c • u) volume) =
      ∫⁻ u : Fin n → ℝ, F (c • u) :=
    lintegral_map hF (measurable_const_smul c)
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at hstep
  have habs : ENNReal.ofReal |(c ^ n)⁻¹| = ENNReal.ofReal ((c ^ n)⁻¹) := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos hc n))]
  rw [habs] at hstep
  have hcn_pos : 0 < c ^ n := pow_pos hc n
  calc ∫⁻ y : Fin n → ℝ, F y
      = ENNReal.ofReal (c ^ n) * (ENNReal.ofReal ((c ^ n)⁻¹) * ∫⁻ y : Fin n → ℝ, F y) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hcn_pos.le, mul_inv_cancel₀ hcn_pos.ne',
              ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (c ^ n) * ∫⁻ u : Fin n → ℝ, F (c • u) := by rw [hstep]

lemma dirichlet_lintegral : ∀ (n : ℕ) (α : Fin (n + 1) → ℝ), (∀ k, 0 < α k) →
    ∫⁻ p in openSimplex n, ENNReal.ofReal (dirichletKernel α p) =
      ENNReal.ofReal (dirichletConst α)
  | 0, α, hα => by
      have huniv : openSimplex 0 = Set.univ := by
        ext p; simp [openSimplex]
      rw [huniv, Measure.restrict_univ]
      have hker : ∀ p : Fin 0 → ℝ, dirichletKernel α p = 1 := fun p => by
        refine Finset.prod_eq_one fun k _ => ?_
        have hk : k = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
        subst hk; simp only [simplexFull, Fin.snoc_last, Fin.sum_univ_zero, sub_zero, rpow_eq_hpow, Real.one_rpow]
      have hcon : dirichletConst α = 1 := by
        simp [dirichletConst, div_self (ne_of_gt (Real.Gamma_pos_of_pos (hα 0)))]
      simp_rw [hker, hcon, ENNReal.ofReal_one, lintegral_one]
      change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]; simp
  | n + 1, α, hα => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hmp : MeasurePreserving e volume (volume.prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      let α' : Fin (n + 1) → ℝ := fun k => α k.succ
      have hα' : ∀ k, 0 < α' k := fun k => hα k.succ
      let F : (Fin (n + 1) → ℝ) → ℝ≥0∞ :=
        (openSimplex (n + 1)).indicator fun p => ENNReal.ofReal (dirichletKernel α p)
      have hF_meas : Measurable F := by
        refine Measurable.indicator ?_ (measurableSet_openSimplex (n + 1))
        refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun k _ => ?_)
        simp_rw [rpow_eq_hpow]
        exact (continuous_simplexFull k).measurable.pow_const _
      let G : ℝ × (Fin n → ℝ) → ℝ≥0∞ := fun xy => F (e.symm xy)
      have hG_meas : Measurable G := hF_meas.comp e.symm.measurable
      have hrew : ∫⁻ p in openSimplex (n + 1), ENNReal.ofReal (dirichletKernel α p) =
          ∫⁻ xy : ℝ × (Fin n → ℝ), G xy ∂(volume.prod volume) := by
        rw [← lintegral_indicator (measurableSet_openSimplex (n + 1))]
        have h1 := hmp.symm.lintegral_comp hF_meas
        exact h1.symm
      rw [hrew, lintegral_prod G hG_meas.aemeasurable]
      have hsymm_eq : ∀ (x : ℝ) (y : Fin n → ℝ), e.symm (x, y) = Fin.cons x y := fun x y => by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
      have hmem_iff : ∀ (x : ℝ) (y : Fin n → ℝ),
          Fin.cons x y ∈ openSimplex (n + 1) ↔
            x ∈ Ioo (0 : ℝ) 1 ∧ (1 - x)⁻¹ • y ∈ openSimplex n := by
        intro x y
        constructor
        · rintro ⟨hpos, hsum⟩
          have hx0 : 0 < x := by simpa using hpos 0
          rw [Fin.sum_univ_succ, Fin.cons_zero] at hsum
          simp only [Fin.cons_succ] at hsum
          have hypos : ∀ i : Fin n, 0 < y i := fun i => by simpa using hpos i.succ
          have hysum_nonneg : 0 ≤ ∑ i : Fin n, y i := Finset.sum_nonneg fun i _ => (hypos i).le
          have hx1 : x < 1 := by linarith
          have hc : 0 < 1 - x := sub_pos.mpr hx1
          refine ⟨⟨hx0, hx1⟩, fun i => by simp [mul_pos (inv_pos.mpr hc) (hypos i)], ?_⟩
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          rw [inv_mul_lt_one₀ hc]
          linarith
        · rintro ⟨⟨hx0, hx1⟩, hpos, hsum⟩
          have hc : 0 < 1 - x := sub_pos.mpr hx1
          refine ⟨fun i => ?_, ?_⟩
          · refine Fin.cases (by simpa) (fun j => ?_) i
            have hj := hpos j
            simp only [Pi.smul_apply, smul_eq_mul] at hj
            simpa using (mul_pos_iff_of_pos_left (inv_pos.mpr hc)).mp hj
          · rw [Fin.sum_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ]
            simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum
            rw [inv_mul_lt_one₀ hc] at hsum
            linarith
      have hinner : ∀ x : ℝ, ∫⁻ y : Fin n → ℝ, G (x, y) =
          (Ioo (0 : ℝ) 1).indicator (fun x =>
            ENNReal.ofReal (x ^ (α 0 - 1) * (1 - x) ^ ((∑ k : Fin (n + 1), α' k) - 1)) *
              ENNReal.ofReal (dirichletConst α')) x := by
        intro x
        by_cases hx : x ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem hx]
          have hc : 0 < 1 - x := sub_pos.mpr hx.2
          have hGy_meas : Measurable (fun y : Fin n → ℝ => G (x, y)) :=
            hG_meas.comp (measurable_const.prodMk measurable_id)
          rw [lintegral_comp_pos_smul hc (fun y => G (x, y)) hGy_meas]
          have hpt : ∀ u : Fin n → ℝ, G (x, (1 - x) • u) =
              ENNReal.ofReal (x ^ (α 0 - 1) * (1 - x) ^ (∑ k : Fin (n + 1), (α' k - 1))) *
                (openSimplex n).indicator (fun u => ENNReal.ofReal (dirichletKernel α' u)) u := by
            intro u
            dsimp only [G, F]
            rw [hsymm_eq]
            have hu_iff : Fin.cons x ((1 - x) • u) ∈ openSimplex (n + 1) ↔ u ∈ openSimplex n := by
              rw [hmem_iff]
              simp [hx, inv_smul_smul₀ hc.ne']
            by_cases hu : u ∈ openSimplex n
            · rw [indicator_of_mem (hu_iff.mpr hu), indicator_of_mem hu,
                  ← ENNReal.ofReal_mul (mul_pos (Real.rpow_pos_of_pos hx.1 _)
                    (Real.rpow_pos_of_pos hc _)).le]
              congr 1
              simp only [dirichletKernel, rpow_eq_hpow]
              rw [Fin.prod_univ_succ]
              have h0 : simplexFull (n + 1) (Fin.cons x ((1 - x) • u)) 0 = x := by
                simp [simplexFull]
              have hsucc : ∀ k : Fin (n + 1),
                  simplexFull (n + 1) (Fin.cons x ((1 - x) • u)) k.succ =
                    (1 - x) * simplexFull n u k := fun k => by
                refine Fin.lastCases ?_ ?_ k
                · rw [show (Fin.last n).succ = Fin.last (n + 1) from Fin.succ_last n]
                  simp only [simplexFull, Fin.snoc_last, Fin.sum_univ_succ, Fin.cons_zero,
                    Fin.cons_succ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
                  ring
                · intro j
                  rw [show j.castSucc.succ = j.succ.castSucc from (Fin.succ_castSucc j).symm]
                  simp only [simplexFull, Fin.snoc_castSucc, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
              rw [h0]
              have hpr : ∀ k : Fin (n + 1),
                  (simplexFull (n + 1) (Fin.cons x ((1 - x) • u)) k.succ) ^ (α' k - 1) =
                    (1 - x) ^ (α' k - 1) * (simplexFull n u k) ^ (α' k - 1) := fun k => by
                rw [hsucc k, Real.mul_rpow hc.le (simplexFull_pos hu k).le]
              rw [Finset.prod_congr rfl (fun k _ => hpr k), Finset.prod_mul_distrib]
              rw [show (∏ k : Fin (n + 1), (1 - x) ^ (α' k - 1)) =
                  (1 - x) ^ (∑ k : Fin (n + 1), (α' k - 1)) from (Real.rpow_sum_of_pos hc _ _).symm]
              ring
            · rw [indicator_of_notMem (mt hu_iff.mp hu), indicator_of_notMem hu, mul_zero]
          simp_rw [hpt]
          rw [lintegral_const_mul _ (by
            refine Measurable.indicator ?_ (measurableSet_openSimplex n)
            refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun k _ => ?_)
            simp_rw [rpow_eq_hpow]
            exact (continuous_simplexFull k).measurable.pow_const _),
              lintegral_indicator (measurableSet_openSimplex n), dirichlet_lintegral n α' hα']
          rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hc n).le,
              show (1 - x) ^ n * (x ^ (α 0 - 1) * (1 - x) ^ (∑ k : Fin (n + 1), (α' k - 1))) =
                x ^ (α 0 - 1) * (1 - x) ^ ((∑ k : Fin (n + 1), α' k) - 1) by
                rw [show (1 - x) ^ n = (1 - x) ^ (n : ℝ) from (Real.rpow_natCast _ _).symm]
                rw [mul_left_comm, ← Real.rpow_add hc]
                congr 2
                rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul, mul_one]
                push_cast; ring]
        · rw [indicator_of_notMem hx]
          have h0 : ∀ y : Fin n → ℝ, G (x, y) = 0 := fun y => by
            dsimp only [G, F]; rw [hsymm_eq]
            exact indicator_of_notMem (fun hm => hx ((hmem_iff x y).mp hm).1) _
          simp_rw [h0, lintegral_zero]
      simp_rw [hinner]
      rw [lintegral_indicator measurableSet_Ioo,
          lintegral_mul_const _ (by
            refine ENNReal.measurable_ofReal.comp ?_
            exact (measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)),
          beta_lintegral (hα 0) (Finset.sum_pos (fun k _ => hα' k) ⟨0, Finset.mem_univ _⟩),
          ← ENNReal.ofReal_mul (div_pos (mul_pos (Real.Gamma_pos_of_pos (hα 0))
            (Real.Gamma_pos_of_pos (Finset.sum_pos (fun k _ => hα' k) ⟨0, Finset.mem_univ _⟩)))
            (Real.Gamma_pos_of_pos (add_pos (hα 0)
              (Finset.sum_pos (fun k _ => hα' k) ⟨0, Finset.mem_univ _⟩)))).le]
      congr 1
      have hGsum_ne : Real.Gamma (∑ k : Fin (n + 1), α' k) ≠ 0 :=
        ne_of_gt (Real.Gamma_pos_of_pos (Finset.sum_pos (fun k _ => hα' k) ⟨0, Finset.mem_univ _⟩))
      dsimp only [dirichletConst]
      rw [show (∏ k : Fin (n + 2), Real.Gamma (α k)) = Real.Gamma (α 0) * ∏ k : Fin (n + 1), Real.Gamma (α' k)
            from Fin.prod_univ_succ _,
          show (∑ k : Fin (n + 2), α k) = α 0 + ∑ k : Fin (n + 1), α' k
            from Fin.sum_univ_succ _]
      field_simp [hGsum_ne]

lemma part1 (n : ℕ) (α : Fin (n + 1) → ℝ) (hα : ∀ k, 0 < α k) :
    IntegrableOn (dirichletKernel α) (openSimplex n) volume ∧
    (∫ p in openSimplex n, dirichletKernel α p) = dirichletConst α ∧
    0 < dirichletConst α := by
  have hmeas : AEStronglyMeasurable (dirichletKernel α) (volume.restrict (openSimplex n)) :=
    (continuousOn_dirichletKernel α).aestronglyMeasurable (measurableSet_openSimplex n)
  have hnonneg : 0 ≤ᵐ[volume.restrict (openSimplex n)] dirichletKernel α := by
    filter_upwards [ae_restrict_mem (measurableSet_openSimplex n)] with p hp
    exact (dirichletKernel_pos α hp).le
  have hlint := dirichlet_lintegral n α hα
  have hfin : HasFiniteIntegral (dirichletKernel α) (volume.restrict (openSimplex n)) := by
    rw [HasFiniteIntegral]
    have heq : ∫⁻ p in openSimplex n, ‖dirichletKernel α p‖ₑ =
        ∫⁻ p in openSimplex n, ENNReal.ofReal (dirichletKernel α p) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_openSimplex n)] with p hp
      rw [Real.enorm_eq_ofReal (dirichletKernel_pos α hp).le]
    rw [heq, hlint]
    exact ENNReal.ofReal_lt_top
  have hint : IntegrableOn (dirichletKernel α) (openSimplex n) volume := ⟨hmeas, hfin⟩
  have heq_int : ∫ p in openSimplex n, dirichletKernel α p = dirichletConst α := by
    have hof := ofReal_integral_eq_lintegral_ofReal hint hnonneg
    rw [hlint] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnonneg)
      (dirichletConst_pos hα).le).mp hof
  exact ⟨hint, heq_int, dirichletConst_pos hα⟩

/-! ### 4. Part 2: Normalization, rejection sampling, sharp AM-GM envelope -/

lemma part2 (n : ℕ) (hn : 1 ≤ n) (α β : Fin (n + 1) → ℝ)
    (hα : ∀ k, 0 < α k) (hβ : ∀ k, 1 ≤ β k) :
    Integrable (targetDensity α β) volume ∧
    0 < normConst α β ∧
    normConst α β ≤ dirichletConst α ∧
    (∫ p : Fin n → ℝ, targetDensity α β p / normConst α β) = 1 ∧
    (let g : (Fin n → ℝ) → ℝ :=
       (openSimplex n).indicator (fun p => dirichletKernel α p / dirichletConst α)
     let acc : (Fin n → ℝ) → ℝ := compFactor β
     (∀ p ∈ openSimplex n, 0 < acc p ∧ acc p ≤ 1) ∧
     (∫ p : Fin n → ℝ, g p * acc p) = normConst α β / dirichletConst α ∧
     (∀ s : Set (Fin n → ℝ), MeasurableSet s →
       (∫ p in s, g p * acc p) / (∫ p : Fin n → ℝ, g p * acc p) =
         ∫ p in s, targetDensity α β p / normConst α β)) ∧
    (∀ b : ℝ, 1 ≤ b → (∀ k, β k = b) →
      let env : ℝ := Real.rpow (((n : ℝ) / ((n : ℝ) + 1)) ^ (n + 1)) (b - 1)
      (∀ p ∈ openSimplex n, compFactor β p ≤ env) ∧
      compFactor β (fun _ => 1 / ((n : ℝ) + 1)) = env ∧
      normConst α β ≤ env * dirichletConst α) := by
  obtain ⟨hD_int, hD_eq, hD_pos⟩ := part1 n α hα
  have hS_meas := measurableSet_openSimplex n
  have hprod_int : IntegrableOn (fun p => dirichletKernel α p * compFactor β p) (openSimplex n) volume := by
    refine hD_int.mono' ?_ ?_
    · exact ((continuousOn_dirichletKernel α).mul (continuousOn_compFactor hn β)).aestronglyMeasurable hS_meas
    · filter_upwards [ae_restrict_mem hS_meas] with p hp
      rw [Real.norm_of_nonneg (mul_pos (dirichletKernel_pos α hp) (compFactor_pos hn β hp)).le]
      exact mul_le_of_le_one_right (dirichletKernel_pos α hp).le (compFactor_le_one hn hβ hp)
  have ht_int : Integrable (targetDensity α β) volume :=
    hprod_int.integrable_indicator hS_meas
  have hnorm_eq : normConst α β = ∫ p in openSimplex n, dirichletKernel α p * compFactor β p :=
    integral_indicator hS_meas
  have hnorm_pos : 0 < normConst α β := by
    rw [hnorm_eq]
    have hnn : 0 ≤ᵐ[volume.restrict (openSimplex n)] fun p => dirichletKernel α p * compFactor β p := by
      filter_upwards [ae_restrict_mem hS_meas] with p hp
      exact (mul_pos (dirichletKernel_pos α hp) (compFactor_pos hn β hp)).le
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hprod_int]
    have hsupp : Function.support (fun p => dirichletKernel α p * compFactor β p) ∩ openSimplex n = openSimplex n := by
      ext p; constructor
      · exact fun h => h.2
      · intro hp; exact ⟨ne_of_gt (mul_pos (dirichletKernel_pos α hp) (compFactor_pos hn β hp)), hp⟩
    rw [hsupp]
    exact (isOpen_openSimplex n).measure_pos volume (openSimplex_nonempty n)
  have hnorm_le : normConst α β ≤ dirichletConst α := by
    rw [hnorm_eq, ← hD_eq]
    exact setIntegral_mono_on hprod_int hD_int hS_meas fun p hp =>
      mul_le_of_le_one_right (dirichletKernel_pos α hp).le (compFactor_le_one hn hβ hp)
  have hunit : ∫ p : Fin n → ℝ, targetDensity α β p / normConst α β = 1 := by
    rw [integral_div, show ∫ p, targetDensity α β p = normConst α β from rfl, div_self hnorm_pos.ne']
  have hprod_id : ∀ p : Fin n → ℝ,
      (openSimplex n).indicator (fun p => dirichletKernel α p / dirichletConst α) p * compFactor β p =
        targetDensity α β p / dirichletConst α := fun p => by
    dsimp only [targetDensity]
    by_cases hp : p ∈ openSimplex n
    · rw [indicator_of_mem hp, indicator_of_mem hp]; ring
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]; ring
  have hacc_prob : ∫ p : Fin n → ℝ,
      (openSimplex n).indicator (fun p => dirichletKernel α p / dirichletConst α) p * compFactor β p =
        normConst α β / dirichletConst α := by
    simp_rw [hprod_id]
    rw [integral_div]; rfl
  refine ⟨ht_int, hnorm_pos, hnorm_le, hunit, ⟨?_, hacc_prob, ?_⟩, ?_⟩
  · exact fun p hp => ⟨compFactor_pos hn β hp, compFactor_le_one hn hβ hp⟩
  · intro s _
    simp_rw [hprod_id]
    rw [integral_div, integral_div, integral_div,
        div_div_div_cancel_right₀ hD_pos.ne']
    rfl
  · intro b hb hβb
    let env : ℝ := Real.rpow (((n : ℝ) / ((n : ℝ) + 1)) ^ (n + 1)) (b - 1)
    have hbound : ∀ p ∈ openSimplex n, compFactor β p ≤ env := fun p hp => by
      have hprod_eq : compFactor β p = (∏ k : Fin (n + 1), (1 - simplexFull n p k)) ^ (b - 1) := by
        simp only [compFactor, hβb, rpow_eq_hpow]
        exact Real.finsetProd_rpow _ _ (fun k _ => (sub_pos.mpr (simplexFull_lt_one hn hp k)).le) (b - 1)
      rw [hprod_eq]
      have hamgm : ∏ k : Fin (n + 1), (1 - simplexFull n p k) ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ (n + 1) := by
        have hw : ∀ k : Fin (n + 1), (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := fun _ => by positivity
        have hwsum : ∑ _k : Fin (n + 1), (1 : ℝ) / ((n : ℝ) + 1) = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          push_cast; field_simp [hpos.ne']
        have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
          (fun _ : Fin (n + 1) => (1 : ℝ) / ((n : ℝ) + 1))
          (fun k => 1 - simplexFull n p k) (fun k _ => hw k) hwsum
          (fun k _ => (sub_pos.mpr (simplexFull_lt_one hn hp k)).le)
        have hpow_le := pow_le_pow_left₀
          (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (sub_pos.mpr (simplexFull_lt_one hn hp k)).le _)
          hgm (n + 1)
        have hlhs : (∏ k : Fin (n + 1), (1 - simplexFull n p k) ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^ (n + 1) =
            ∏ k : Fin (n + 1), (1 - simplexFull n p k) := by
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr (simplexFull_lt_one hn hp k)).le]
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [show (1 : ℝ) / ((n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) = 1 by push_cast; field_simp [hpos.ne'],
              Real.rpow_one]
        have hrhs : ∑ k : Fin (n + 1), (1 : ℝ) / ((n : ℝ) + 1) * (1 - simplexFull n p k) =
            (n : ℝ) / ((n : ℝ) + 1) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_simplexFull,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          push_cast; field_simp [hpos.ne']; ring
        rwa [hlhs, hrhs] at hpow_le
      exact Real.rpow_le_rpow
        (Finset.prod_nonneg fun k _ => (sub_pos.mpr (simplexFull_lt_one hn hp k)).le)
        hamgm (by linarith)
    have hbar : compFactor β (fun _ => 1 / ((n : ℝ) + 1)) = env := by
      have hcoord : ∀ k : Fin (n + 1), simplexFull n (fun _ => 1 / ((n : ℝ) + 1)) k = 1 / ((n : ℝ) + 1) := by
        intro k
        refine Fin.lastCases ?_ ?_ k
        · simp only [simplexFull, Fin.snoc_last, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          field_simp [hpos.ne']; ring
        · intro i; simp [simplexFull]
      have hsub : ∀ k : Fin (n + 1), 1 - simplexFull n (fun _ => 1 / ((n : ℝ) + 1)) k =
          (n : ℝ) / ((n : ℝ) + 1) := fun k => by
        rw [hcoord k]
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        field_simp [hpos.ne']; ring
      simp only [compFactor, hβb, hsub, rpow_eq_hpow]
      rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity) (b - 1),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl
    have hle_env : normConst α β ≤ env * dirichletConst α := by
      rw [hnorm_eq, ← hD_eq, ← integral_const_mul]
      refine setIntegral_mono_on hprod_int (hD_int.const_mul env) hS_meas fun p hp => ?_
      rw [mul_comm env]
      exact mul_le_mul_of_nonneg_left (hbound p hp) (dirichletKernel_pos α hp).le
    exact ⟨hbound, hbar, hle_env⟩

/-! ### 5. Part 3: Exact finite Gamma closed form for integer `β_k = m_k + 1` -/

lemma dirichletKernel_mul_pow {n : ℕ} (α : Fin (n + 1) → ℝ) (r : Fin (n + 1) → ℕ)
    {p : Fin n → ℝ} (hp : p ∈ openSimplex n) :
    dirichletKernel α p * (∏ k : Fin (n + 1), (simplexFull n p k) ^ (r k)) =
      dirichletKernel (fun k => α k + (r k : ℝ)) p := by
  simp only [dirichletKernel, rpow_eq_hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Real.rpow_natCast (simplexFull n p k) (r k), ← Real.rpow_add (simplexFull_pos hp k)]
  congr 1; ring

lemma part3 (n : ℕ) (_hn : 1 ≤ n) (α : Fin (n + 1) → ℝ) (m : Fin (n + 1) → ℕ)
    (hα : ∀ k, 0 < α k) :
    normConst α (fun k => (m k : ℝ) + 1) =
      ∑ r ∈ Fintype.piFinset (fun k => Finset.range (m k + 1)),
        (∏ k : Fin (n + 1), (-1 : ℝ) ^ (r k) * (Nat.choose (m k) (r k) : ℝ)) *
          dirichletConst (fun k => α k + (r k : ℝ)) := by
  rw [normConst, show targetDensity α (fun k => (m k : ℝ) + 1) =
        (openSimplex n).indicator (fun p => dirichletKernel α p * compFactor (fun k => (m k : ℝ) + 1) p) from rfl,
      integral_indicator (measurableSet_openSimplex n)]
  have hexp : ∀ p ∈ openSimplex n,
      dirichletKernel α p * compFactor (fun k => (m k : ℝ) + 1) p =
        ∑ r ∈ Fintype.piFinset (fun k => Finset.range (m k + 1)),
          (∏ k : Fin (n + 1), (-1 : ℝ) ^ (r k) * (Nat.choose (m k) (r k) : ℝ)) *
            dirichletKernel (fun k => α k + (r k : ℝ)) p := by
    intro p hp
    have hcomp : compFactor (fun k => (m k : ℝ) + 1) p =
        ∏ k : Fin (n + 1), ∑ j ∈ Finset.range (m k + 1),
          ((-1 : ℝ) ^ j * (Nat.choose (m k) j : ℝ)) * (simplexFull n p k) ^ j := by
      simp only [compFactor, rpow_eq_hpow, add_sub_cancel_right, Real.rpow_natCast]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [show (1 - simplexFull n p k) = (-simplexFull n p k) + 1 by ring, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
      ring
    rw [hcomp, Finset.prod_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun r _ k => r k (Finset.mem_univ k))
      (fun r hr => by simp only [Fintype.mem_piFinset]; exact fun k => Finset.mem_pi.mp hr k (Finset.mem_univ k))
      (fun r1 _ r2 _ h => by funext k hk; exact congr_fun h k)
      (fun r hr => ⟨fun k _ => r k, Finset.mem_pi.mpr fun k _ => (Fintype.mem_piFinset.mp hr) k, rfl⟩)
      (fun r _ => by
        rw [Finset.prod_mul_distrib, ← mul_assoc, mul_comm (dirichletKernel α p), mul_assoc,
            Finset.prod_attach Finset.univ (fun k => (-1 : ℝ) ^ r k (Finset.mem_univ k) * (Nat.choose (m k) (r k (Finset.mem_univ k)) : ℝ)),
            Finset.prod_attach Finset.univ (fun k => simplexFull n p k ^ r k (Finset.mem_univ k)),
            dirichletKernel_mul_pow α (fun k => r k (Finset.mem_univ k)) hp])
  rw [setIntegral_congr_fun (measurableSet_openSimplex n) hexp,
      integral_finsetSum _ fun r _ =>
        (part1 n (fun k => α k + (r k : ℝ)) fun k => by linarith [hα k, Nat.cast_nonneg (α := ℝ) (r k)]).1.const_mul _]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_const_mul,
      (part1 n (fun k => α k + (r k : ℝ)) fun k => by linarith [hα k, Nat.cast_nonneg (α := ℝ) (r k)]).2.1]

/-! ### 6. Part 4: Convergent multivariate hypergeometric series for all real `β_k ≥ 1` -/

lemma genBinomCoef_zero (γ : ℝ) : genBinomCoef γ 0 = 1 := by
  simp [genBinomCoef]

lemma genBinomCoef_succ (γ : ℝ) (m : ℕ) :
    genBinomCoef γ (m + 1) = genBinomCoef γ m * ((γ + (m : ℝ)) / ((m : ℝ) + 1)) := by
  simp only [genBinomCoef, Ring.choose_eq_smul, smul_eq_mul]
  rw [show γ + ((m + 1 : ℕ) : ℝ) - 1 = γ + (m : ℝ) by push_cast; ring,
      descPochhammer_succ_left, Polynomial.smeval_X_mul, Polynomial.smeval_comp,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one, Nat.factorial_succ]
  simp only [pow_one, one_smul]
  push_cast
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hfac : ((m.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hm, hfac]

lemma genBinomCoef_of_zero_pos (m : ℕ) : genBinomCoef 0 (m + 1) = 0 := by
  induction m with
  | zero => rw [genBinomCoef_succ]; simp
  | succ m ih => rw [genBinomCoef_succ, ih, zero_mul]

lemma hasSum_genBinomCoef {b x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun m : ℕ => genBinomCoef (1 - b) m * x ^ m) ((1 - x) ^ (b - 1)) := by
  have hp := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 - b)
  have hxball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right]
    simp only [Real.enorm_eq_ofReal hx.1.le]
    exact ENNReal.ofReal_lt_one.mpr hx.2
  have hs := hp.hasSum hxball
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hs
  have heq_rhs : 1 / (1 - x) ^ (1 - b) = (1 - x) ^ (b - 1) := by
    rw [one_div, ← Real.rpow_neg (sub_pos.mpr hx.2).le]; congr 1; ring
  rw [heq_rhs] at hs
  exact hs.congr_fun fun m => by simp [genBinomCoef, mul_comm]

lemma summable_abs_genBinomCoef {b : ℝ} (hb : 1 ≤ b) :
    Summable (fun m : ℕ => |genBinomCoef (1 - b) m|) := by
  by_cases hb1 : b = 1
  · subst hb1
    simp only [sub_self]
    refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
    cases m with
    | zero => simp at hm
    | succ m => rw [genBinomCoef_of_zero_pos, abs_zero]
  have hgt : 1 < b := lt_of_le_of_ne hb (Ne.symm hb1)
  let γ : ℝ := 1 - b
  let c : ℕ → ℝ := genBinomCoef γ
  let M : ℕ := Nat.ceil (-γ)
  have hsign : ∀ m ≥ M, 0 ≤ c M → 0 ≤ c m := fun m hm hM => by
    induction m, hm using Nat.le_induction with
    | base => exact hM
    | succ k hk ih =>
      change 0 ≤ genBinomCoef γ (k + 1)
      rw [genBinomCoef_succ]
      have hk0 : 0 ≤ γ + (k : ℝ) := by
        have := Nat.le_ceil (-γ)
        have hk' : (M : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      exact mul_nonneg ih (div_nonneg hk0 (by positivity))
  have hsign_neg : ∀ m ≥ M, c M ≤ 0 → c m ≤ 0 := fun m hm hM => by
    induction m, hm using Nat.le_induction with
    | base => exact hM
    | succ k hk ih =>
      change genBinomCoef γ (k + 1) ≤ 0
      rw [genBinomCoef_succ]
      have hk0 : 0 ≤ γ + (k : ℝ) := by
        have := Nat.le_ceil (-γ)
        have hk' : (M : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg ih (div_nonneg hk0 (by positivity))
  let s : ℝ := if 0 ≤ c M then 1 else -1
  have habs_eq : ∀ m ≥ M, |c m| = s * c m := fun m hm => by
    dsimp only [s]
    split_ifs with hM
    · rw [one_mul, abs_of_nonneg (hsign m hm hM)]
    · rw [neg_one_mul, abs_of_nonpos (hsign_neg m hm (le_of_not_ge hM))]
  let B : ℝ := (∑ m ∈ Finset.range M, |c m|) + |∑ m ∈ Finset.range M, c m|
  have hbound : ∀ N : ℕ, ∑ m ∈ Finset.range N, |c m| ≤ B := fun N => by
    by_cases hNM : N ≤ M
    · calc ∑ m ∈ Finset.range N, |c m|
          ≤ ∑ m ∈ Finset.range M, |c m| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) fun _ _ _ => abs_nonneg _
        _ ≤ B := le_add_of_nonneg_right (abs_nonneg _)
    have hMN : M ≤ N := le_of_not_ge hNM
    have hsplit : ∑ m ∈ Finset.range N, |c m| =
        (∑ m ∈ Finset.range M, |c m|) + ∑ m ∈ Finset.Ico M N, |c m| :=
      (Finset.sum_range_add_sum_Ico _ hMN).symm
    rw [hsplit]
    refine add_le_add le_rfl ?_
    have htail_le : ∀ x ∈ Ioo (0 : ℝ) 1,
        ∑ m ∈ Finset.Ico M N, |c m| * x ^ m ≤
          s * ((1 - x) ^ (b - 1) - ∑ m ∈ Finset.range M, c m * x ^ m) := fun x hx => by
      have hhs := hasSum_genBinomCoef (b := b) hx
      have hsmul : HasSum (fun m : ℕ => s * (c m * x ^ m)) (s * (1 - x) ^ (b - 1)) :=
        hhs.mul_left s
      have hshift : HasSum (fun k : ℕ => s * (c (M + k) * x ^ (M + k)))
          (s * ((1 - x) ^ (b - 1) - ∑ m ∈ Finset.range M, c m * x ^ m)) := by
        have h1 := (hasSum_nat_add_iff' M).mpr hsmul
        rw [← Finset.mul_sum, ← mul_sub] at h1
        exact h1.congr_fun fun k => by rw [Nat.add_comm]
      have hnn_tail : ∀ k : ℕ, 0 ≤ s * (c (M + k) * x ^ (M + k)) := fun k => by
        rw [← mul_assoc, ← habs_eq (M + k) (Nat.le_add_right M k)]
        exact mul_nonneg (abs_nonneg _) (pow_nonneg hx.1.le _)
      have hfin : ∑ m ∈ Finset.Ico M N, |c m| * x ^ m =
          ∑ k ∈ Finset.range (N - M), s * (c (M + k) * x ^ (M + k)) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, habs_eq (M + k) (Nat.le_add_right M k)]
      rw [hfin]
      exact hshift.summable.sum_le_tsum _ (fun k _ => hnn_tail k) |>.trans_eq hshift.tsum_eq
    let L : ℝ → ℝ := fun x => ∑ m ∈ Finset.Ico M N, |c m| * x ^ m
    let R : ℝ → ℝ := fun x => s * ((1 - x) ^ (b - 1) - ∑ m ∈ Finset.range M, c m * x ^ m)
    have hL_tend : Tendsto L (𝓝[<] (1 : ℝ)) (𝓝 (∑ m ∈ Finset.Ico M N, |c m|)) := by
      have hcL : Continuous L := continuous_finsetSum _ fun m _ =>
        continuous_const.mul (continuous_pow m)
      have := hcL.continuousAt (x := 1)
      simpa [L] using this.tendsto.mono_left nhdsWithin_le_nhds
    have hR_tend : Tendsto R (𝓝[<] (1 : ℝ)) (𝓝 (s * (0 - ∑ m ∈ Finset.range M, c m))) := by
      have hrp : Tendsto (fun x : ℝ => (1 - x) ^ (b - 1)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have hcont : ContinuousAt (fun x : ℝ => (1 - x) ^ (b - 1)) 1 :=
          (continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inr (by linarith))
        simpa [Real.zero_rpow (by linarith : b - 1 ≠ 0)] using
          hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hpol : Tendsto (fun x : ℝ => ∑ m ∈ Finset.range M, c m * x ^ m)
          (𝓝[<] (1 : ℝ)) (𝓝 (∑ m ∈ Finset.range M, c m)) := by
        have hcP : Continuous (fun x : ℝ => ∑ m ∈ Finset.range M, c m * x ^ m) :=
          continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_pow m)
        simpa using (hcP.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
      exact (hrp.sub hpol).const_mul s
    have hmem_nhds : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    have hle_lim : ∑ m ∈ Finset.Ico M N, |c m| ≤ s * (0 - ∑ m ∈ Finset.range M, c m) :=
      le_of_tendsto_of_tendsto hL_tend hR_tend (by filter_upwards [hmem_nhds] with x hx; exact htail_le x hx)
    refine hle_lim.trans ?_
    have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
    calc s * (0 - ∑ m ∈ Finset.range M, c m)
        ≤ |s * (0 - ∑ m ∈ Finset.range M, c m)| := le_abs_self _
      _ = |∑ m ∈ Finset.range M, c m| := by rw [abs_mul, hs_abs, one_mul, zero_sub, abs_neg]
  exact summable_of_sum_range_le (fun _ => abs_nonneg _) hbound

lemma summable_prod_mul_nn {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) (hfs : Summable f) (hgs : Summable g) :
    Summable (fun p : ι × κ => f p.1 * g p.2) := by
  classical
  refine summable_of_sum_le (fun p => mul_nonneg (hf p.1) (hg p.2)) (c := (∑' i, f i) * (∑' j, g j)) fun s => ?_
  calc ∑ p ∈ s, f p.1 * g p.2
      ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd, f p.1 * g p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩)
            (fun p _ _ => mul_nonneg (hf p.1) (hg p.2))
    _ = (∑ i ∈ s.image Prod.fst, f i) * (∑ j ∈ s.image Prod.snd, g j) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
    _ ≤ (∑' i, f i) * (∑' j, g j) :=
          mul_le_mul (hfs.sum_le_tsum _ fun i _ => hf i) (hgs.sum_le_tsum _ fun j _ => hg j)
            (Finset.sum_nonneg fun j _ => hg j) (tsum_nonneg hf)

lemma summable_prod_pi (d : ℕ) : ∀ (a : Fin d → ℕ → ℝ),
    (∀ k, ∀ m, 0 ≤ a k m) → (∀ k, Summable (a k)) →
    Summable (fun r : Fin d → ℕ => ∏ k : Fin d, a k (r k)) := by
  induction d with
  | zero => intro _ _ _; exact (hasSum_fintype _).summable
  | succ d ih =>
    intro a hnn hsum
    have hih : Summable (fun r' : Fin d → ℕ => ∏ k : Fin d, a k.succ (r' k)) :=
      ih (fun k => a k.succ) (fun k => hnn k.succ) (fun k => hsum k.succ)
    have hprod : Summable (fun p : ℕ × (Fin d → ℕ) => a 0 p.1 * ∏ k : Fin d, a k.succ (p.2 k)) :=
      summable_prod_mul_nn (f := a 0) (g := fun r' : Fin d → ℕ => ∏ k : Fin d, a k.succ (r' k))
        (fun m => hnn 0 m) (fun r' => Finset.prod_nonneg fun k _ => hnn k.succ (r' k)) (hsum 0) hih
    let f : (Fin (d + 1) → ℕ) → ℕ × (Fin d → ℕ) := fun r => (r 0, fun k => r k.succ)
    have hf_inj : Function.Injective f := fun r1 r2 hr => by
      ext k; refine Fin.cases (congr_arg Prod.fst hr) (fun j => congr_fun (congr_arg Prod.snd hr) j) k
    exact (hprod.comp_injective hf_inj).congr fun r =>
      (Fin.prod_univ_succ (fun k : Fin (d + 1) => a k (r k))).symm

lemma hasSum_prod_pi (d : ℕ) : ∀ (a : Fin d → ℕ → ℝ) (S : Fin d → ℝ),
    (∀ k, HasSum (a k) (S k)) → (∀ k, Summable (fun m => |a k m|)) →
    HasSum (fun r : Fin d → ℕ => ∏ k : Fin d, a k (r k)) (∏ k : Fin d, S k) := by
  induction d with
  | zero =>
    intro _ _ _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have h1 := hasSum_fintype (fun _ : Fin 0 → ℕ => (1 : ℝ))
    have hc : ∑ _r : Fin 0 → ℕ, (1 : ℝ) = 1 := by simp
    rwa [hc] at h1
  | succ d ih =>
    intro a S hhas hnorm
    have hih : HasSum (fun r' : Fin d → ℕ => ∏ k : Fin d, a k.succ (r' k)) (∏ k : Fin d, S k.succ) :=
      ih (fun k => a k.succ) (fun k => S k.succ) (fun k => hhas k.succ) (fun k => hnorm k.succ)
    have hsn_d : Summable (fun r' : Fin d → ℕ => |∏ k : Fin d, a k.succ (r' k)|) :=
      (summable_prod_pi d (fun k m => |a k.succ m|) (fun _ _ => abs_nonneg _) (fun k => hnorm k.succ)).congr
        fun r' => (Finset.abs_prod _ _).symm
    have hpn_norm : Summable (fun p : ℕ × (Fin d → ℕ) => ‖a 0 p.1 * ∏ k : Fin d, a k.succ (p.2 k)‖) :=
      (summable_prod_mul_nn (f := fun m => |a 0 m|) (g := fun r' : Fin d → ℕ => |∏ k : Fin d, a k.succ (r' k)|)
        (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) (hnorm 0) hsn_d).congr
        fun p => by rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hpn : Summable (fun p : ℕ × (Fin d → ℕ) => a 0 p.1 * ∏ k : Fin d, a k.succ (p.2 k)) :=
      Summable.of_norm (f := fun p : ℕ × (Fin d → ℕ) => a 0 p.1 * ∏ k : Fin d, a k.succ (p.2 k)) hpn_norm
    have hmul : HasSum (fun p : ℕ × (Fin d → ℕ) => a 0 p.1 * ∏ k : Fin d, a k.succ (p.2 k))
        (S 0 * ∏ k : Fin d, S k.succ) :=
      HasSum.mul (f := a 0) (g := fun r' : Fin d → ℕ => ∏ k : Fin d, a k.succ (r' k))
        (hhas 0) hih hpn
    let e : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
      { toFun := fun r => (r 0, fun k => r k.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun r => by ext k; exact Fin.cases rfl (fun _ => rfl) k
        right_inv := fun p => Prod.ext rfl (by ext k; rfl) }
    rw [Fin.prod_univ_succ]
    exact (e.hasSum_iff.mpr hmul).congr_fun fun r =>
      Fin.prod_univ_succ (fun k : Fin (d + 1) => a k (r k))

lemma part4 (n : ℕ) (hn : 1 ≤ n) (α β : Fin (n + 1) → ℝ)
    (hα : ∀ k, 0 < α k) (hβ : ∀ k, 1 ≤ β k) :
    HasSum
      (fun r : Fin (n + 1) → ℕ =>
        (∏ k : Fin (n + 1), genBinomCoef (1 - β k) (r k)) *
          dirichletConst (fun k => α k + (r k : ℝ)))
      (normConst α β) := by
  let c : Fin (n + 1) → ℕ → ℝ := fun k m => genBinomCoef (1 - β k) m
  have hc_sum : ∀ k, Summable (fun m => |c k m|) := fun k => summable_abs_genBinomCoef (hβ k)
  let F : (Fin (n + 1) → ℕ) → (Fin n → ℝ) → ℝ := fun r p =>
    (∏ k : Fin (n + 1), c k (r k)) * dirichletKernel (fun k => α k + (r k : ℝ)) p
  have hF_int : ∀ r, Integrable (F r) (volume.restrict (openSimplex n)) := fun r =>
    (part1 n (fun k => α k + (r k : ℝ)) fun k => by linarith [hα k, Nat.cast_nonneg (α := ℝ) (r k)]).1.const_mul _
  have hF_eval : ∀ r, ∫ p in openSimplex n, F r p =
      (∏ k : Fin (n + 1), c k (r k)) * dirichletConst (fun k => α k + (r k : ℝ)) := fun r => by
    dsimp only [F]
    rw [integral_const_mul,
        (part1 n (fun k => α k + (r k : ℝ)) fun k => by linarith [hα k, Nat.cast_nonneg (α := ℝ) (r k)]).2.1]
  have hF_norm_le : ∀ r, ∫ p in openSimplex n, ‖F r p‖ ≤
      (∏ k : Fin (n + 1), |c k (r k)|) * dirichletConst α := fun r => by
    have hD := part1 n α hα
    have hle : ∫ p in openSimplex n, ‖F r p‖ ≤
        ∫ p in openSimplex n, (∏ k : Fin (n + 1), |c k (r k)|) * dirichletKernel α p := by
      refine setIntegral_mono_on (hF_int r).norm (hD.1.const_mul _) (measurableSet_openSimplex n) fun p hp => ?_
      dsimp only [F]
      rw [norm_mul, Real.norm_eq_abs, Finset.abs_prod,
          Real.norm_of_nonneg (dirichletKernel_pos _ hp).le]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ => abs_nonneg _)
      rw [← dirichletKernel_mul_pow α r hp]
      exact mul_le_of_le_one_right (dirichletKernel_pos α hp).le
        (Finset.prod_le_one (fun k _ => pow_nonneg (simplexFull_pos hp k).le _)
          (fun k _ => pow_le_one₀ (simplexFull_pos hp k).le (simplexFull_lt_one hn hp k).le))
    rwa [integral_const_mul, hD.2.1] at hle
  have hsum_norm : Summable (fun r : Fin (n + 1) → ℕ => ∫ p in openSimplex n, ‖F r p‖) :=
    Summable.of_nonneg_of_le
      (fun r => integral_nonneg fun _ => norm_nonneg _)
      hF_norm_le
      ((summable_prod_pi (n + 1) (fun k m => |c k m|) (fun _ _ => abs_nonneg _) hc_sum).mul_right _)
  have hhi := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have htsum_eq : ∫ p in openSimplex n, (∑' r, F r p) = normConst α β := by
    rw [normConst, show targetDensity α β = (openSimplex n).indicator (fun p => dirichletKernel α p * compFactor β p) from rfl,
        integral_indicator (measurableSet_openSimplex n)]
    refine setIntegral_congr_fun (measurableSet_openSimplex n) fun p hp => ?_
    have hpow_has : ∀ k, HasSum (fun m : ℕ => c k m * (simplexFull n p k) ^ m)
        ((1 - simplexFull n p k) ^ (β k - 1)) := fun k =>
      hasSum_genBinomCoef ⟨simplexFull_pos hp k, simplexFull_lt_one hn hp k⟩
    have hpow_abs : ∀ k, Summable (fun m : ℕ => |c k m * (simplexFull n p k) ^ m|) := fun k =>
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
        (fun m => by
          rw [abs_mul, abs_of_pos (pow_pos (simplexFull_pos hp k) m)]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (pow_le_one₀ (simplexFull_pos hp k).le (simplexFull_lt_one hn hp k).le))
        (hc_sum k)
    have hprod_has := hasSum_prod_pi (n + 1) (fun k m => c k m * (simplexFull n p k) ^ m)
      (fun k => (1 - simplexFull n p k) ^ (β k - 1)) hpow_has hpow_abs
    have hmul_has := hprod_has.mul_left (dirichletKernel α p)
    have hpt : (fun r => F r p) = fun r =>
        dirichletKernel α p * ∏ k : Fin (n + 1), c k (r k) * (simplexFull n p k) ^ (r k) := by
      ext r; dsimp only [F]
      rw [Finset.prod_mul_distrib, ← mul_assoc, mul_comm (dirichletKernel α p),
          mul_assoc, dirichletKernel_mul_pow α r hp]
    rw [hpt, hmul_has.tsum_eq]; rfl
  rw [htsum_eq] at hhi
  exact hhi.congr_fun fun r => (hF_eval r).symm

/-! ### 7. Part 5 & Part 6: `K = 2` Beta closed form and parent identity -/

lemma part6 (p a₁ a₂ b₁ b₂ : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Real.rpow p (a₁ - 1) * Real.rpow (1 - p) (b₁ - 1) *
      (Real.rpow (1 - p) (a₂ - 1) * Real.rpow p (b₂ - 1)) =
    Real.rpow p (a₁ + b₂ - 2) * Real.rpow (1 - p) (b₁ + a₂ - 2) := by
  have h1 : Real.rpow p (a₁ - 1) * Real.rpow p (b₂ - 1) = Real.rpow p (a₁ + b₂ - 2) := by
    simp only [rpow_eq_hpow]; rw [← Real.rpow_add hp0]; congr 1; ring
  have h2 : Real.rpow (1 - p) (b₁ - 1) * Real.rpow (1 - p) (a₂ - 1) =
      Real.rpow (1 - p) (b₁ + a₂ - 2) := by
    simp only [rpow_eq_hpow]; rw [← Real.rpow_add (sub_pos.mpr hp1)]; congr 1; ring
  calc Real.rpow p (a₁ - 1) * Real.rpow (1 - p) (b₁ - 1) *
          (Real.rpow (1 - p) (a₂ - 1) * Real.rpow p (b₂ - 1))
      = (Real.rpow p (a₁ - 1) * Real.rpow p (b₂ - 1)) *
          (Real.rpow (1 - p) (b₁ - 1) * Real.rpow (1 - p) (a₂ - 1)) := by ring
    _ = Real.rpow p (a₁ + b₂ - 2) * Real.rpow (1 - p) (b₁ + a₂ - 2) := by rw [h1, h2]

lemma part5 (α β : Fin 2 → ℝ) (h1 : 1 < α 0 + β 1) (h2 : 1 < α 1 + β 0) :
    Integrable (targetDensity α β) volume ∧
    normConst α β =
      Real.Gamma (α 0 + β 1 - 1) * Real.Gamma (α 1 + β 0 - 1) /
        Real.Gamma (α 0 + α 1 + β 0 + β 1 - 2) := by
  let a : ℝ := α 0 + β 1 - 1
  let b : ℝ := α 1 + β 0 - 1
  have ha : 0 < a := sub_pos.mpr h1
  have hb : 0 < b := sub_pos.mpr h2
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hker_eq : ∀ p : Fin 1 → ℝ, p ∈ openSimplex 1 →
      dirichletKernel α p * compFactor β p =
        (p 0) ^ (a - 1) * (1 - p 0) ^ (b - 1) := by
    intro p hp
    have hp0 : 0 < p 0 := hp.1 0
    have hp1 : p 0 < 1 := by simpa using hp.2
    simp only [dirichletKernel, compFactor, rpow_eq_hpow]
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [simplexFull, Fin.sum_univ_one]
    change (p 0) ^ (α 0 - 1) * (1 - p 0) ^ (α 1 - 1) *
        ((1 - p 0) ^ (β 0 - 1) * (1 - (1 - p 0)) ^ (β 1 - 1)) =
      (p 0) ^ (a - 1) * (1 - p 0) ^ (b - 1)
    have h1s : 1 - (1 - p 0) = p 0 := by ring
    rw [h1s]
    have hrew := part6 (p 0) (α 0) (α 1) (β 0) (β 1) hp0 hp1
    have hsum1 : α 0 + β 1 - 2 = a - 1 := by dsimp [a]; ring
    have hsum2 : β 0 + α 1 - 2 = b - 1 := by dsimp [b]; ring
    rw [hsum1, hsum2] at hrew
    calc (p 0) ^ (α 0 - 1) * (1 - p 0) ^ (α 1 - 1) *
            ((1 - p 0) ^ (β 0 - 1) * (p 0) ^ (β 1 - 1))
        = (p 0) ^ (α 0 - 1) * (1 - p 0) ^ (β 0 - 1) *
            ((1 - p 0) ^ (α 1 - 1) * (p 0) ^ (β 1 - 1)) := by ring
      _ = (p 0) ^ (a - 1) * (1 - p 0) ^ (b - 1) := hrew
  have htd_eq : targetDensity α β = (fun x : ℝ =>
      (Ioo (0 : ℝ) 1).indicator (fun x => x ^ (a - 1) * (1 - x) ^ (b - 1)) x) ∘ e := by
    ext p
    simp only [Function.comp_apply, e, MeasurableEquiv.funUnique_apply, targetDensity]
    have hmem : p ∈ openSimplex 1 ↔ p 0 ∈ Ioo (0 : ℝ) 1 := by
      simp [openSimplex, Fin.forall_fin_one]
    change (openSimplex 1).indicator (fun p => dirichletKernel α p * compFactor β p) p =
      (Ioo (0 : ℝ) 1).indicator (fun x => x ^ (a - 1) * (1 - x) ^ (b - 1)) (p 0)
    by_cases hp : p ∈ openSimplex 1
    · rw [indicator_of_mem hp, indicator_of_mem (hmem.mp hp), hker_eq p hp]
    · rw [indicator_of_notMem hp, indicator_of_notMem (mt hmem.mpr hp)]
  have h1d_int : Integrable ((Ioo (0 : ℝ) 1).indicator fun x : ℝ => x ^ (a - 1) * (1 - x) ^ (b - 1)) volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    have hc := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ)) (by simpa) (by simpa)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hc
    refine IntegrableOn.congr_fun hc.re (fun x hx => ?_) measurableSet_Ioo
    have h01 : 0 ≤ x := hx.1.le
    have h02 : 0 ≤ 1 - x := (sub_pos.mpr hx.2).le
    have heq : (↑x : ℂ) ^ ((a : ℂ) - 1) * (1 - ↑x) ^ ((b : ℂ) - 1) =
        ↑(x ^ (a - 1) * (1 - x) ^ (b - 1)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_cpow h01, Complex.ofReal_cpow h02]
      simp [Complex.ofReal_sub, Complex.ofReal_one]
    exact congr_arg Complex.re heq
  have ht_int : Integrable (targetDensity α β) volume := by
    rw [htd_eq]
    exact hmp.integrable_comp_emb e.measurableEmbedding |>.mpr h1d_int
  have hval : normConst α β =
      Real.Gamma (α 0 + β 1 - 1) * Real.Gamma (α 1 + β 0 - 1) /
        Real.Gamma (α 0 + α 1 + β 0 + β 1 - 2) := by
    rw [normConst, htd_eq,
        show ∫ p : Fin 1 → ℝ, ((fun x : ℝ => (Ioo (0 : ℝ) 1).indicator (fun x => x ^ (a - 1) * (1 - x) ^ (b - 1)) x) ∘ e) p =
          ∫ x : ℝ, (Ioo (0 : ℝ) 1).indicator (fun x => x ^ (a - 1) * (1 - x) ^ (b - 1)) x
          from hmp.integral_comp e.measurableEmbedding _,
        integral_indicator measurableSet_Ioo]
    have hlint := beta_lintegral ha hb
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x : ℝ => x ^ (a - 1) * (1 - x) ^ (b - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact (mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)).le
    have hion : IntegrableOn (fun x : ℝ => x ^ (a - 1) * (1 - x) ^ (b - 1)) (Ioo 0 1) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mp h1d_int
    have hof := ofReal_integral_eq_lintegral_ofReal hion hnn
    rw [hlint] at hof
    have hres := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn)
      (div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
        (Real.Gamma_pos_of_pos (add_pos ha hb))).le).mp hof
    rw [hres]
    dsimp only [a, b]
    congr 2; ring
  exact ⟨ht_int, hval⟩

lemma main_proof : type_of% @OMA.S_mo_286840_c2.main :=
  ⟨fun n α hα => part1 n α hα,
   fun n hn α β hα hβ => part2 n hn α β hα hβ,
   fun n hn α m hα => part3 n hn α m hα,
   fun n hn α β hα hβ => part4 n hn α β hα hβ,
   fun α β h1 h2 => part5 α β h1 h2,
   fun p a₁ a₂ b₁ b₂ hp0 hp1 => part6 p a₁ a₂ b₁ b₂ hp0 hp1⟩

end OMA_mo_286840_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_286840_c2.main :=
  OMA_mo_286840_c2_aux.main_proof
