import OMAReductions.R_oeis_a376336_R1_H2_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a376336_R1_H2_R1_H2_R1
open OMA.S_oeis_a376336

section Bridge
open PowerSeries PowerSeries.WithPiTopology
-- Finite product truncation adapted from OMA.TauDivisibilityKron.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a376336.R1.H1.lean#L369-L430 (via LTS Wiki)
private theorem trunc_euler (m : ℕ) (hm : 0 < m) :
    trunc m (∏ i ∈ Finset.range m, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) =
      trunc m (pentagonalSeries ℤ) := by
  let f (i : ℕ) : ℤ⟦X⟧ := 1 - X ^ (i + 1)
  have singleton (i : ℕ) (hi : m ≤ i) : trunc m (f i) = 1 := by
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
    dsimp only [f]
    rw [trunc_sub, trunc_one]
    have hz : trunc (r + 1) ((X : ℤ⟦X⟧) ^ (i + 1)) = 0 := by
      ext k
      simp only [coeff_trunc, coeff_X_pow, Polynomial.coeff_zero]
      split_ifs <;> omega
    rw [hz, sub_zero]
  have stable (j : ℕ) : trunc m (∏ i ∈ Finset.range (m + j), f i) =
      trunc m (∏ i ∈ Finset.range m, f i) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show m + (j + 1) = m + j + 1 by omega, Finset.prod_range_succ,
        ← trunc_trunc_mul_trunc, singleton _ (by omega), ih]
      simp
  change trunc m (∏ i ∈ Finset.range m, f i) = _
  ext i
  rw [coeff_trunc, coeff_trunc]
  split_ifs with hi
  · obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp (coeff_prod_one_sub_X_pow_eventually_eq ℤ i)
    let j := s.sup id + 1
    have hs' : s ≤ Finset.range (m+j) := by
      intro x hx
      exact Finset.mem_range.mpr (by have := Finset.le_sup (f := id) hx; dsimp [j] at *; omega)
    have h := congrArg (fun P : Polynomial ℤ => P.coeff i) (stable j)
    simp only [coeff_trunc, hi, if_true] at h
    exact h.symm.trans (hs _ hs')
  · rfl

/-- Identify the coefficient in the statement before computing it. -/
private theorem finite_tau_eq (m : ℕ) :
    OMA.S_oeis_a376336.tau (m + 1) =
      coeff m (pentagonalSeries ℤ ^ 24) := by
  let P : Polynomial ℤ := ∏ k ∈ Finset.Icc 1 (m + 1), (1 - Polynomial.X ^ k)
  have hP : (P : ℤ⟦X⟧) = ∏ i ∈ Finset.range (m+1),
      (1 - (X : ℤ⟦X⟧) ^ (i+1)) := by
    have hI : Finset.Icc 1 (m + 1) = Finset.Ico 1 ((m + 1) + 1) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    dsimp only [P]
    rw [hI, Finset.prod_Ico_eq_prod_range]
    simp only [Nat.add_sub_cancel, Nat.add_comm 1]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
  have htr := trunc_euler (m + 1) (by omega)
  rw [← hP] at htr
  have heq : trunc (m+1) ((P : ℤ⟦X⟧) ^ 24) =
      trunc (m+1) (pentagonalSeries ℤ ^ 24) := by
    rw [← trunc_trunc_pow (P : ℤ⟦X⟧), htr, trunc_trunc_pow]
  have hc := congrArg (fun Q : Polynomial ℤ => Q.coeff m) heq
  simp only [coeff_trunc, Nat.lt_succ_self, if_true, ← Polynomial.coe_pow, Polynomial.coeff_coe] at hc
  rw [OMA.S_oeis_a376336.tau, Finset.prod_pow]
  change (P ^ 24).coeff m = _
  exact hc

-- Credit: @yhay81
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3aad985d73ebba2b82ada9c4e065969e71396776/proofs/RamanujanTau.lehmer_ramanujan_tau.R1.H1.lean#L23-L172 (via LTS Wiki)
open UpperHalfPlane ModularForm ModularFormClass MatrixGroups Filter Complex Function.Periodic
open PowerSeries PowerSeries.WithPiTopology
open scoped Topology Manifold

private lemma tendstoLocallyUniformlyOn_const_fun {ι : Type*} {l : Filter ι} {s : Set ℂ}
    (f : ℂ → ℂ) : TendstoLocallyUniformlyOn (fun _ : ι => f) f l s :=
  fun _ hu _ _ => ⟨s, self_mem_nhdsWithin, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩

private lemma tendstoLocallyUniformlyOn_pow {ι : Type*} {l : Filter ι} {s : Set ℂ}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} (k : ℕ)
    (hF : TendstoLocallyUniformlyOn F f l s) (hf : ContinuousOn f s) :
    TendstoLocallyUniformlyOn (fun n z => (F n z) ^ k) (fun z => (f z) ^ k) l s := by
  induction k with
  | zero =>
    simpa only [pow_zero] using
      tendstoLocallyUniformlyOn_const_fun (l := l) (s := s) (fun _ => (1 : ℂ))
  | succ k ih =>
    simp_rw [pow_succ]
    exact ih.mul₀ hF (hf.pow k) hf

private lemma tendstoLocallyUniformlyOn_iteratedDeriv {ι : Type*} {l : Filter ι} {U : Set ℂ}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} (m : ℕ)
    (hF : TendstoLocallyUniformlyOn F f l U)
    (hdiff : ∀ᶠ n in l, DifferentiableOn ℂ (F n) U) (hU : IsOpen U) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv m (F n)) (iteratedDeriv m f) l U := by
  have hdiff_iter : ∀ k : ℕ, ∀ᶠ n in l, DifferentiableOn ℂ (iteratedDeriv k (F n)) U := by
    intro k
    induction k with
    | zero => simpa [iteratedDeriv_zero] using hdiff
    | succ k ih =>
      filter_upwards [ih] with n hn
      rw [iteratedDeriv_succ]
      exact (hn.analyticOnNhd hU).deriv.differentiableOn
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hF
  | succ m ih =>
    have hd := ih.deriv (hdiff_iter m) hU
    simpa only [iteratedDeriv_succ, Function.comp_def] using hd

private lemma poly_contDiffAt (p : Polynomial ℂ) (m : ℕ) (z : ℂ) :
    ContDiffAt ℂ m (fun w => p.eval w) z := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have : (fun w => (p + q).eval w) = fun w => p.eval w + q.eval w := by
      ext w; exact Polynomial.eval_add
    rw [this]
    exact ihp.add ihq
  | monomial k a =>
    have : (fun w => (Polynomial.monomial k a).eval w) = fun w => a * w ^ k := by
      ext w; exact Polynomial.eval_monomial
    rw [this]
    exact contDiffAt_const.mul (contDiffAt_id.pow k)

private lemma iteratedDeriv_poly_eval_zero (p : Polynomial ℂ) (m : ℕ) :
    ((m.factorial : ℂ)⁻¹) * iteratedDeriv m (fun w => p.eval w) 0 = p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hev : (fun w => (p + q).eval w) = fun w => p.eval w + q.eval w := by
      ext w; exact Polynomial.eval_add
    rw [hev, iteratedDeriv_fun_add (poly_contDiffAt p m 0) (poly_contDiffAt q m 0),
      mul_add, ihp, ihq, Polynomial.coeff_add]
  | monomial k a =>
    have hev : (fun w => (Polynomial.monomial k a).eval w) = fun w => a * w ^ k := by
      ext w; exact Polynomial.eval_monomial
    rw [hev, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, Polynomial.coeff_monomial]
    by_cases hmk : k = m
    · subst hmk
      simp only [↓reduceIte]
      have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hfac]
    · have hne : m ≠ k := Ne.symm hmk
      simp [hmk, hne]

private lemma discriminant_qExpansion_coeff_eq_tau (m : ℕ) :
    (qExpansion 1 ModularForm.discriminant).coeff m = ((PowerSeries.coeff m (PowerSeries.X * pentagonalSeries ℤ ^ 24) : ℤ) : ℂ) := by
  let G : Finset ℕ → ℂ → ℂ := fun s q => ∏ i ∈ s, (1 - q ^ (i + 1))
  let g : ℂ → ℂ := fun q => ∏' i : ℕ, (1 - q ^ (i + 1))
  let F : Finset ℕ → ℂ → ℂ := fun s q => q * (G s q) ^ 24
  let f : ℂ → ℂ := fun q => q * (g q) ^ 24
  have hG : TendstoLocallyUniformlyOn G g atTop (Metric.ball (0 : ℂ) 1) :=
    ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
  have hg_cont : ContinuousOn g (Metric.ball (0 : ℂ) 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  have hG24 : TendstoLocallyUniformlyOn (fun s q => (G s q) ^ 24) (fun q => (g q) ^ 24)
      atTop (Metric.ball (0 : ℂ) 1) :=
    tendstoLocallyUniformlyOn_pow 24 hG hg_cont
  have hF : TendstoLocallyUniformlyOn F f atTop (Metric.ball (0 : ℂ) 1) :=
    (tendstoLocallyUniformlyOn_const_fun (fun q : ℂ => q)).mul₀ hG24 continuousOn_id
      (hg_cont.pow 24)
  have hF_diff : ∀ᶠ s in atTop, DifferentiableOn ℂ (F s) (Metric.ball (0 : ℂ) 1) :=
    Eventually.of_forall fun s => by
      have hdG : DifferentiableOn ℂ (G s) (Metric.ball (0 : ℂ) 1) := by
        simpa [G, Finset.prod_fn] using
          DifferentiableOn.finsetProd (fun i (_ : i ∈ s) => (by fun_prop :
            DifferentiableOn ℂ (fun q : ℂ => 1 - q ^ (i + 1)) (Metric.ball (0 : ℂ) 1)))
      exact differentiableOn_id.mul (hdG.pow 24)
  have hiter := tendstoLocallyUniformlyOn_iteratedDeriv m hF hF_diff Metric.isOpen_ball
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have htend1 : Tendsto (fun s : Finset ℕ => ((m.factorial : ℂ)⁻¹) * iteratedDeriv m (F s) 0)
      atTop (𝓝 (((m.factorial : ℂ)⁻¹) * iteratedDeriv m f 0)) :=
    (hiter.tendsto_at h0).const_mul _
  have heqOn : Set.EqOn (cuspFunction 1 ModularForm.discriminant) f (Metric.ball (0 : ℂ) 1) := by
    intro q hq
    rw [ModularForm.discriminant_cuspFunction_eqOn hq]
    have hq' : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    dsimp [f, g]
    rw [(ModularForm.multipliable_one_sub_pow hq').tprod_pow 24]
  have hlim_eq : ((m.factorial : ℂ)⁻¹) * iteratedDeriv m f 0 =
      (qExpansion 1 ModularForm.discriminant).coeff m := by
    rw [qExpansion_coeff, heqOn.iteratedDeriv_of_isOpen Metric.isOpen_ball m h0]
  rw [hlim_eq] at htend1
  let P : Finset ℕ → Polynomial ℤ := fun s =>
    Polynomial.X * (∏ i ∈ s, (1 - Polynomial.X ^ (i + 1))) ^ 24
  have hF_eval (s : Finset ℕ) :
      ((m.factorial : ℂ)⁻¹) * iteratedDeriv m (F s) 0 = (((P s).coeff m : ℤ) : ℂ) := by
    have hfe : F s = fun q => ((P s).map (Int.castRingHom ℂ)).eval q := by
      ext q
      simp [F, G, P, Polynomial.map_prod, Polynomial.eval_prod]
    rw [hfe, iteratedDeriv_poly_eval_zero, Polynomial.coeff_map]
    rfl
  have hps_tend : Tendsto (fun s : Finset ℕ => ((P s : Polynomial ℤ) : PowerSeries ℤ))
      atTop (𝓝 (PowerSeries.X * pentagonalSeries ℤ ^ 24)) := by
    have hprod : Tendsto (fun s : Finset ℕ =>
        ∏ i ∈ s, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i + 1)))
        atTop (𝓝 (pentagonalSeries ℤ)) :=
      hasProd_one_sub_X_pow (R := ℤ)
    have hpow : Tendsto (fun s : Finset ℕ =>
        PowerSeries.X * (∏ i ∈ s, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i + 1))) ^ 24)
        atTop (𝓝 (PowerSeries.X * pentagonalSeries ℤ ^ 24)) :=
      tendsto_const_nhds.mul (hprod.pow 24)
    refine hpow.congr fun s => ?_
    have hcast : ((P s : Polynomial ℤ) : PowerSeries ℤ) =
        PowerSeries.X * (∏ i ∈ s, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i + 1))) ^ 24 := by
      dsimp [P]
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_pow, map_prod]
      simp [Polynomial.coeToPowerSeries.ringHom_apply]
    exact hcast.symm
  have hcoeff_tend : Tendsto (fun s : Finset ℕ => (((P s).coeff m : ℤ) : ℂ))
      atTop (𝓝 ((PowerSeries.coeff m (PowerSeries.X * pentagonalSeries ℤ ^ 24) : ℤ) : ℂ)) := by
    have h1 : Tendsto (fun s : Finset ℕ => PowerSeries.coeff m ((P s : Polynomial ℤ) : PowerSeries ℤ))
        atTop (𝓝 (PowerSeries.coeff m (PowerSeries.X * pentagonalSeries ℤ ^ 24))) :=
      ((PowerSeries.WithPiTopology.continuous_coeff (R := ℤ) m).tendsto (PowerSeries.X * pentagonalSeries ℤ ^ 24)).comp hps_tend
    have h2 : Tendsto (fun s : Finset ℕ => (P s).coeff m) atTop (𝓝 (PowerSeries.coeff m (PowerSeries.X * pentagonalSeries ℤ ^ 24))) :=
      h1.congr fun s => Polynomial.coeff_coe (P s) m
    exact ((continuous_of_discreteTopology (f := (Int.cast : ℤ → ℂ))).tendsto _).comp h2
  have htend1' : Tendsto (fun s : Finset ℕ => (((P s).coeff m : ℤ) : ℂ))
      atTop (𝓝 ((qExpansion 1 ModularForm.discriminant).coeff m)) :=
    htend1.congr hF_eval
  exact tendsto_nhds_unique htend1' hcoeff_tend

lemma analytic_tau {m : ℕ} (hm : 0 < m) :
    (qExpansion 1 ModularForm.discriminant).coeff m = (tau m : ℂ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [discriminant_qExpansion_coeff_eq_tau,PowerSeries.coeff_succ_X_mul,finite_tau_eq]

end Bridge

section Hecke
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3aad985d73ebba2b82ada9c4e065969e71396776/proofs/RamanujanTau.ramanujan_petersson.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.lean#L142-L578 (via LTS Wiki)
-- The matrices and auxiliary cusp form are local to this proof.
open Function Complex Filter Asymptotics ModularForm SlashInvariantForm MatrixGroups ArithmeticFunction
open UpperHalfPlane hiding I
open scoped Real Topology ModularForm Manifold ComplexConjugate

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
lemma hecke {p₀ : ℕ} (h₀ : p₀.Prime) {k₀ : ℕ} (hk : 0 < k₀) :
    (if p₀ ∣ k₀ then (p₀:ℤ)^11 * tau (k₀ / p₀) else 0) + tau (p₀*k₀) =
      tau p₀ * tau k₀ := by
  let discCoeff (n : ℕ) : ℂ :=
    (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n

  let gInf (p : ℕ) (hp : (p : ℝ) ≠ 0) : GL (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1] (by simp [hp])

  let gFin (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) : GL (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, (j : ℝ); 0, (p : ℝ)] (by simp [hp])

  have gInf_det (p : ℕ) (hp : (p : ℝ) ≠ 0) : (gInf p hp).det.val = (p : ℝ) := by simp [gInf]
  have gFin_det (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) : (gFin p hp j).det.val = (p : ℝ) := by simp [gFin]
  have gInf_one_zero (p : ℕ) (hp : (p : ℝ) ≠ 0) : (gInf p hp) 1 0 = 0 := by simp [gInf]
  have gFin_one_zero (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) : (gFin p hp j) 1 0 = 0 := by simp [gFin]

  have delta_slash_SL (γ : SL(2, ℤ)) :
      (ModularForm.discriminant ∣[(12 : ℤ)] (γ : GL (Fin 2) ℝ)) = ModularForm.discriminant :=
    CuspForm.discriminant.slash_action_eq' (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩

  let TpDeltaFun (p : ℕ) (hp : (p : ℝ) ≠ 0) : ℍ → ℂ :=
    (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hp) +
      ∑ j ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j)

  have sl_mat_val (γ : SL(2, ℤ)) :
      ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) := rfl

  let Tpow (p : ℕ) : SL(2, ℤ) := ⟨!![1, (p : ℤ); 0, 1], by simp⟩

  have gInf_mul_T (p : ℕ) (hp : (p : ℝ) ≠ 0) :
      gInf p hp * (ModularGroup.T : GL (Fin 2) ℝ) =
        (Tpow p : GL (Fin 2) ℝ) * gInf p hp := by
    apply Units.ext
    simp only [Units.val_mul, sl_mat_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gInf, Tpow, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]

  have gFin_mul_T_succ (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) :
      gFin p hp j * (ModularGroup.T : GL (Fin 2) ℝ) = gFin p hp (j + 1) := by
    apply Units.ext
    simp only [Units.val_mul, sl_mat_val]
    ext i j'
    fin_cases i <;> fin_cases j' <;>
      simp [gFin, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
    ring

  have gFin_mul_T_wrap (p : ℕ) (hp_pos : 0 < p) (hp : (p : ℝ) ≠ 0) :
      gFin p hp (p - 1) * (ModularGroup.T : GL (Fin 2) ℝ) =
        (ModularGroup.T : GL (Fin 2) ℝ) * gFin p hp 0 := by
    have hp1 : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
      rw [Nat.cast_sub hp_pos, Nat.cast_one]; ring
    apply Units.ext
    simp only [Units.val_mul, sl_mat_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gFin, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
    linarith

  have TpDeltaFun_T_invariant (p : ℕ) (hp_pos : 0 < p) (hp : (p : ℝ) ≠ 0) :
      (TpDeltaFun p hp ∣[(12 : ℤ)] ModularGroup.T) = TpDeltaFun p hp := by
    rw [SL_slash]
    dsimp only [TpDeltaFun]
    rw [SlashAction.add_slash, SlashAction.sum_slash]
    congr 1
    · rw [← SlashAction.slash_mul, gInf_mul_T p hp, SlashAction.slash_mul, delta_slash_SL]
    · have hterm : ∀ j ∈ Finset.range p,
          (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j) ∣[(12 : ℤ)]
            (ModularGroup.T : GL (Fin 2) ℝ) =
          ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp ((j + 1) % p) := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [← SlashAction.slash_mul]
        by_cases hlt : j + 1 < p
        · rw [Nat.mod_eq_of_lt hlt, gFin_mul_T_succ p hp j]
        · have hjeq : j = p - 1 := by omega
          have hmod : (j + 1) % p = 0 := by rw [hjeq, Nat.sub_add_cancel hp_pos, Nat.mod_self]
          rw [hmod, hjeq, gFin_mul_T_wrap p hp_pos hp, SlashAction.slash_mul, delta_slash_SL]
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_bij (fun j _ => (j + 1) % p) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp_pos)
      · intro a ha b hb hab
        rw [Finset.mem_range] at ha hb
        by_cases ha' : a + 1 < p <;> by_cases hb' : b + 1 < p
        · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hab; omega
        · have hbe : b + 1 = p := by omega
          rw [Nat.mod_eq_of_lt ha', hbe, Nat.mod_self] at hab; omega
        · have hae : a + 1 = p := by omega
          rw [hae, Nat.mod_self, Nat.mod_eq_of_lt hb'] at hab; omega
        · omega
      · intro y hy
        rw [Finset.mem_range] at hy
        by_cases hy0 : y = 0
        · refine ⟨p - 1, Finset.mem_range.mpr (by omega), ?_⟩
          rw [Nat.sub_add_cancel hp_pos, Nat.mod_self, hy0]
        · refine ⟨y - 1, Finset.mem_range.mpr (by omega), ?_⟩
          rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hy]

  have gInf_mul_S (p : ℕ) (hp : (p : ℝ) ≠ 0) :
      gInf p hp * (ModularGroup.S : GL (Fin 2) ℝ) =
        (ModularGroup.S : GL (Fin 2) ℝ) * gFin p hp 0 := by
    apply Units.ext; simp only [Units.val_mul, sl_mat_val]; ext i j
    fin_cases i <;> fin_cases j <;> simp [gInf, gFin, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]

  have gFin_zero_mul_S (p : ℕ) (hp : (p : ℝ) ≠ 0) :
      gFin p hp 0 * (ModularGroup.S : GL (Fin 2) ℝ) =
        (ModularGroup.S : GL (Fin 2) ℝ) * gInf p hp := by
    apply Units.ext; simp only [Units.val_mul, sl_mat_val]; ext i j
    fin_cases i <;> fin_cases j <;> simp [gInf, gFin, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]

  let invNeg (p j : ℕ) : ℕ := ((-(j : ZMod p))⁻¹).val

  have invNeg_mem_Ico {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
      invNeg p j ∈ Finset.Ico 1 p := by
    have : Fact p.Prime := ⟨hp⟩
    rw [Finset.mem_Ico] at hj ⊢
    have hne : (j : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hinv_ne : (-(j : ZMod p))⁻¹ ≠ 0 := inv_ne_zero (neg_ne_zero.mpr hne)
    have hval_ne : invNeg p j ≠ 0 := by
      intro h0
      apply hinv_ne
      rw [← ZMod.natCast_zmod_val (-(j : ZMod p))⁻¹]
      change ((invNeg p j : ℕ) : ZMod p) = 0
      rw [h0, Nat.cast_zero]
    exact ⟨by omega, ZMod.val_lt _⟩

  have invNeg_invNeg {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
      invNeg p (invNeg p j) = j := by
    have : Fact p.Prime := ⟨hp⟩
    rw [Finset.mem_Ico] at hj
    dsimp [invNeg]
    rw [ZMod.natCast_zmod_val, inv_neg, inv_inv, neg_neg, ZMod.val_natCast, Nat.mod_eq_of_lt hj.2]

  have dvd_mul_invNeg_add_one {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
      p ∣ j * invNeg p j + 1 := by
    have : Fact p.Prime := ⟨hp⟩
    rw [Finset.mem_Ico] at hj
    have hne : (j : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; dsimp [invNeg]
    rw [ZMod.natCast_zmod_val, inv_neg, mul_neg, mul_inv_cancel₀ hne]; ring

  have gFin_mul_S_nonzero {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0)
      {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
      ∃ γ : SL(2, ℤ),
        gFin p hpR j * (ModularGroup.S : GL (Fin 2) ℝ) =
          (γ : GL (Fin 2) ℝ) * gFin p hpR (invNeg p j) := by
    obtain ⟨q, hq⟩ := dvd_mul_invNeg_add_one hp hj
    have hdet : (j : ℤ) * (-(invNeg p j : ℤ)) - (-(q : ℤ)) * (p : ℤ) = 1 := by
      have hqZ : (j : ℤ) * (invNeg p j : ℤ) + 1 = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
      linarith
    let γ : SL(2, ℤ) := ⟨!![(j : ℤ), -(q : ℤ); (p : ℤ), -(invNeg p j : ℤ)], by
      simpa [Matrix.det_fin_two] using hdet⟩
    refine ⟨γ, ?_⟩
    have hqR : (j : ℝ) * (invNeg p j : ℝ) + -(q : ℝ) * (p : ℝ) = -1 := by
      have hqR' : (j : ℝ) * (invNeg p j : ℝ) + 1 = (p : ℝ) * (q : ℝ) := by exact_mod_cast hq
      linarith
    apply Units.ext; simp only [Units.val_mul, sl_mat_val]; ext a b
    fin_cases a <;> fin_cases b <;>
      simp [gFin, γ, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
    · linarith
    · ring

  have range_eq_insert_Ico {p : ℕ} (hp_pos : 0 < p) :
      Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega

  have TpDeltaFun_S_invariant {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) :
      (TpDeltaFun p hpR ∣[(12 : ℤ)] ModularGroup.S) = TpDeltaFun p hpR := by
    have hp_pos : 0 < p := hp.pos
    have hsplit : TpDeltaFun p hpR =
        ((ModularForm.discriminant ∣[(12 : ℤ)] gInf p hpR) +
          (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR 0)) +
        ∑ j ∈ Finset.Ico 1 p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) := by
      dsimp [TpDeltaFun]
      rw [range_eq_insert_Ico hp_pos, Finset.sum_insert (by simp), add_assoc]
    rw [hsplit, SL_slash, SlashAction.add_slash, SlashAction.add_slash, SlashAction.sum_slash]
    congr 1
    · rw [← SlashAction.slash_mul, ← SlashAction.slash_mul,
        gInf_mul_S p hpR, gFin_zero_mul_S p hpR,
        SlashAction.slash_mul, SlashAction.slash_mul, delta_slash_SL, add_comm]
    · have hterm : ∀ j ∈ Finset.Ico 1 p,
          (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) ∣[(12 : ℤ)]
            (ModularGroup.S : GL (Fin 2) ℝ) =
          ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR (invNeg p j) := by
        intro j hj
        obtain ⟨γ, hγ⟩ := gFin_mul_S_nonzero hp hpR hj
        rw [← SlashAction.slash_mul, hγ, SlashAction.slash_mul, delta_slash_SL]
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_bij (fun j _ => invNeg p j) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj; exact invNeg_mem_Ico hp hj
      · intro a ha b hb hab
        have := congrArg (invNeg p) hab
        rwa [invNeg_invNeg hp ha, invNeg_invNeg hp hb] at this
      · intro y hy; exact ⟨invNeg p y, invNeg_mem_Ico hp hy, invNeg_invNeg hp hy⟩

  have TpDeltaFun_holo (p : ℕ) (hp : (p : ℝ) ≠ 0) :
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (TpDeltaFun p hp) := by
    dsimp [TpDeltaFun]
    have h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hp) :=
      CuspForm.discriminant.holo'.slash 12 (gInf p hp)
    have h2 : ∀ s : Finset ℕ,
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
          (∑ j ∈ s, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j)) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        rw [Finset.sum_empty]
        change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun _ : ℍ => (0 : ℂ))
        exact mdifferentiable_const
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (CuspForm.discriminant.holo'.slash 12 (gFin p hp a)).add ih
    exact h1.add (h2 (Finset.range p))

  have TpDeltaFun_isZeroAtImInfty (p : ℕ) (hp : (p : ℝ) ≠ 0) :
      IsZeroAtImInfty (TpDeltaFun p hp) := by
    dsimp [TpDeltaFun]
    have h1 : IsZeroAtImInfty (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hp) :=
      ModularForm.discriminant_isZeroAtImInfty.slash 12 (gInf_one_zero p hp)
    have h2 : ∀ s : Finset ℕ,
        IsZeroAtImInfty (∑ j ∈ s, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j)) := by
      intro s
      induction s using Finset.induction with
      | empty => rw [Finset.sum_empty]; exact tendsto_const_nhds
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have ha0 : IsZeroAtImInfty (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp a) :=
          ModularForm.discriminant_isZeroAtImInfty.slash 12 (gFin_one_zero p hp a)
        simpa [IsZeroAtImInfty, ZeroAtFilter] using ha0.add ih
    simpa [IsZeroAtImInfty, ZeroAtFilter] using h1.add (h2 (Finset.range p))

  let TpDelta {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) : CuspForm 𝒮ℒ 12 := {
    toFun := TpDeltaFun p hpR
    slash_action_eq' A hA := by
      obtain ⟨A, rfl⟩ := hA
      exact slash_action_generators_SL2Z (TpDeltaFun_S_invariant hp hpR)
        (TpDeltaFun_T_invariant p hp.pos hpR) A
    holo' := TpDeltaFun_holo p hpR
    zero_at_cusps' hc := by
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
      intro γ _
      rw [slash_action_generators_SL2Z (TpDeltaFun_S_invariant hp hpR)
        (TpDeltaFun_T_invariant p hp.pos hpR)]
      exact TpDeltaFun_isZeroAtImInfty p hpR }

  have TpDelta_eq_smul {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) :
      ∃ c : ℂ, TpDelta hp hpR = c • CuspForm.discriminant := by
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
      (CuspForm.discriminantEquiv (TpDelta hp hpR))
    refine ⟨c, ?_⟩
    ext z
    have hz : (CuspForm.discriminantEquiv (TpDelta hp hpR)) z = c := congrFun hc z
    rw [CuspForm.discriminantEquiv_apply, div_eq_iff (ModularForm.discriminant_ne_zero z)] at hz
    simpa [mul_comm] using hz

  have gInf_slash_apply {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (τ : ℍ) :
      (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hpR) τ =
        (p : ℂ) ^ 11 * ModularForm.discriminant (gInf p hpR • τ) := by
    have hdet : 0 < (gInf p hpR).det.val := by rw [gInf_det p hpR]; exact Nat.cast_pos.mpr hp_pos
    rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hdet, ContinuousAlgEquiv.refl_apply,
      gInf_det p hpR, abs_of_pos (Nat.cast_pos.mpr hp_pos)]
    have hdenom : UpperHalfPlane.denom (gInf p hpR) τ = 1 := by simp [UpperHalfPlane.denom, gInf]
    rw [hdenom]; norm_num; ring

  have gFin_slash_apply {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (j : ℕ) (τ : ℍ) :
      (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ =
        (p : ℂ)⁻¹ * ModularForm.discriminant (gFin p hpR j • τ) := by
    have hdet : 0 < (gFin p hpR j).det.val := by rw [gFin_det p hpR j]; exact Nat.cast_pos.mpr hp_pos
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
    rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hdet, ContinuousAlgEquiv.refl_apply,
      gFin_det p hpR j, abs_of_pos (Nat.cast_pos.mpr hp_pos)]
    have hdenom : UpperHalfPlane.denom (gFin p hpR j) τ = (p : ℂ) := by simp [UpperHalfPlane.denom, gFin]
    rw [hdenom]
    have h11 : ((p : ℝ) : ℂ) ^ ((12 : ℤ) - 1) = (p : ℂ) ^ (11 : ℕ) := by norm_num
    have h12 : (p : ℂ) ^ (-(12 : ℤ)) = ((p : ℂ) ^ (12 : ℕ))⁻¹ := by norm_num
    rw [h11, h12]; field_simp [hpC]

  have qParam_gInf {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (τ : ℍ) :
      Periodic.qParam 1 (↑(gInf p hpR • τ) : ℂ) = Periodic.qParam 1 τ ^ p := by
    have hdet : 0 < (gInf p hpR).det.val := by rw [gInf_det p hpR]; exact Nat.cast_pos.mpr hp_pos
    have hcoe : (↑(gInf p hpR • τ) : ℂ) = (p : ℂ) * (τ : ℂ) := by
      rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
      simp [UpperHalfPlane.num, UpperHalfPlane.denom, gInf]
    rw [Periodic.qParam, Periodic.qParam, hcoe, ← Complex.exp_nat_mul]
    congr 1; simp; ring

  have qParam_gFin {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (j : ℕ) (τ : ℍ) :
      Periodic.qParam 1 (↑(gFin p hpR j • τ) : ℂ) =
        Complex.exp (2 * π * I / (p : ℂ)) ^ j * Periodic.qParam (p : ℝ) τ := by
    have hdet : 0 < (gFin p hpR j).det.val := by rw [gFin_det p hpR j]; exact Nat.cast_pos.mpr hp_pos
    have hcoe : (↑(gFin p hpR j • τ) : ℂ) = ((τ : ℂ) + (j : ℂ)) / (p : ℂ) := by
      rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
      simp [UpperHalfPlane.num, UpperHalfPlane.denom, gFin]
    rw [Periodic.qParam, Periodic.qParam, hcoe, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; simp only [Complex.ofReal_one, div_one, Complex.ofReal_natCast]; ring

  have qParam_pow_p {p : ℕ} (hp_pos : 0 < p) (τ : ℍ) :
      Periodic.qParam (p : ℝ) τ ^ p = Periodic.qParam 1 τ := by
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
    rw [Periodic.qParam, Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1; simp only [Complex.ofReal_one, div_one, Complex.ofReal_natCast]; field_simp [hpC]

  have root_of_unity_sum {p : ℕ} (hp_pos : 0 < p) (n : ℕ) :
      (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, (Complex.exp (2 * π * I / (p : ℂ)) ^ n) ^ j =
        if p ∣ n then 1 else 0 := by
    set ζ : ℂ := Complex.exp (2 * π * I / (p : ℂ))
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
    have hζp : (ζ ^ n) ^ p = 1 := by
      dsimp [ζ]; rw [← pow_mul, ← Complex.exp_nat_mul]
      have hexp : ((n * p : ℕ) : ℂ) * (2 * ↑π * I / (p : ℂ)) = (n : ℂ) * (2 * ↑π * I) := by
        push_cast; field_simp [hpC]
      rw [hexp, Complex.exp_eq_one_iff]; exact ⟨(n : ℤ), by push_cast; rfl⟩
    by_cases hdvd : p ∣ n
    · rw [if_pos hdvd]
      obtain ⟨k, rfl⟩ := hdvd
      have hζn : ζ ^ (p * k) = 1 := by
        dsimp [ζ]; rw [← Complex.exp_nat_mul]
        have hexp : ((p * k : ℕ) : ℂ) * (2 * ↑π * I / (p : ℂ)) = (k : ℂ) * (2 * ↑π * I) := by
          push_cast; field_simp [hpC]
        rw [hexp, Complex.exp_eq_one_iff]; exact ⟨(k : ℤ), by push_cast; rfl⟩
      simp [hζn, hpC]
    · rw [if_neg hdvd]
      have hne : ζ ^ n ≠ 1 := by
        intro h1; dsimp [ζ] at h1
        rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have h2pi : (2 : ℂ) * ↑π * I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hrat : (n : ℂ) / (p : ℂ) = (k : ℂ) := by
          apply mul_right_cancel₀ h2pi
          calc (n : ℂ) / (p : ℂ) * (2 * ↑π * I) = (n : ℂ) * (2 * ↑π * I / (p : ℂ)) := by ring
            _ = (k : ℂ) * (2 * ↑π * I) := hk
        have hmulC : (n : ℂ) = (k : ℂ) * (p : ℂ) := (div_eq_iff hpC).mp hrat
        have hmulZ : (n : ℤ) = k * (p : ℤ) := by
          have : ((n : ℤ) : ℂ) = ((k * (p : ℤ) : ℤ) : ℂ) := by push_cast; exact hmulC
          exact Int.cast_injective this
        exact hdvd (Int.ofNat_dvd.mp ⟨k, by linarith⟩)
      rw [geom_sum_eq hne, hζp, sub_self, zero_div, mul_zero]

  have TpDelta_hasSum {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) (τ : ℍ) :
      HasSum
        (fun k : ℕ =>
          ((if p ∣ k then (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (k / p)
            else 0) + (qExpansion 1 ModularForm.discriminant).coeff (p * k)) •
            Periodic.qParam 1 τ ^ k)
        (TpDelta hp hpR τ) := by
    set a : ℕ → ℂ := fun n => (qExpansion 1 ModularForm.discriminant).coeff n
    have hΔ : ∀ z : ℍ, HasSum (fun n : ℕ => a n * Periodic.qParam 1 z ^ n)
        (ModularForm.discriminant z) :=
      fun z => ModularForm.hasSum_qExpansion one_pos one_mem_strictPeriods_SL (f := CuspForm.discriminant) z
    have h1 : HasSum
        (fun k : ℕ =>
          (if p ∣ k then (p : ℂ) ^ 11 * a (k / p) else 0) * Periodic.qParam 1 τ ^ k)
        ((ModularForm.discriminant ∣[(12 : ℤ)] gInf p hpR) τ) := by
      have hinf := (hΔ (gInf p hpR • τ)).mul_left ((p : ℂ) ^ 11)
      rw [← gInf_slash_apply hp.pos hpR τ] at hinf
      have hinj : Function.Injective (fun n : ℕ => p * n) := mul_right_injective₀ hp.ne_zero
      rw [← hinj.hasSum_iff]
      · have hcomp : ((fun k : ℕ =>
            (if p ∣ k then (p : ℂ) ^ 11 * a (k / p) else 0) * Periodic.qParam 1 τ ^ k) ∘
            (fun n : ℕ => p * n)) =
            (fun n : ℕ => (p : ℂ) ^ 11 * (a n * Periodic.qParam 1 (↑(gInf p hpR • τ) : ℂ) ^ n)) := by
          funext n
          simp only [Function.comp_apply, if_pos (dvd_mul_right p n), Nat.mul_div_right n hp.pos,
            qParam_gInf hp.pos hpR τ, pow_mul]
          ring
        rw [hcomp]; exact hinf
      · intro x hx
        have hndvd : ¬ p ∣ x := fun ⟨k, hk⟩ => hx ⟨k, hk.symm⟩
        simp [hndvd]
    have h2 : HasSum
        (fun k : ℕ => a (p * k) * Periodic.qParam 1 τ ^ k)
        (∑ j ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ) := by
      have hfin : ∀ j ∈ Finset.range p,
          HasSum
            (fun n : ℕ =>
              ((p : ℂ)⁻¹ * (Complex.exp (2 * π * I / (p : ℂ)) ^ n) ^ j) *
                (a n * Periodic.qParam (p : ℝ) τ ^ n))
            ((ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ) := by
        intro j _
        have hj := (hΔ (gFin p hpR j • τ)).mul_left ((p : ℂ)⁻¹)
        rw [← gFin_slash_apply hp.pos hpR j τ] at hj
        have heq :
            (fun n : ℕ =>
              ((p : ℂ)⁻¹ * (Complex.exp (2 * π * I / (p : ℂ)) ^ n) ^ j) *
                (a n * Periodic.qParam (p : ℝ) τ ^ n)) =
            (fun n : ℕ => (p : ℂ)⁻¹ * (a n * Periodic.qParam 1 (↑(gFin p hpR j • τ) : ℂ) ^ n)) := by
          funext n
          rw [qParam_gFin hp.pos hpR j τ, mul_pow, ← pow_mul, ← pow_mul, mul_comm n j]; ring
        rw [heq]; exact hj
      have hsum := hasSum_sum hfin
      have hsum' : HasSum
          (fun n : ℕ => (if p ∣ n then a n * Periodic.qParam (p : ℝ) τ ^ n else 0))
          (∑ j ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ) := by
        convert hsum using 1
        ext n
        rw [← Finset.sum_mul, ← Finset.mul_sum, root_of_unity_sum hp.pos n]
        split_ifs <;> simp
      have hinj : Function.Injective (fun k : ℕ => p * k) := mul_right_injective₀ hp.ne_zero
      rw [← hinj.hasSum_iff] at hsum'
      · have hcomp : ((fun n : ℕ => if p ∣ n then a n * Periodic.qParam (p : ℝ) τ ^ n else 0) ∘
            (fun k : ℕ => p * k)) =
            (fun k : ℕ => a (p * k) * Periodic.qParam 1 τ ^ k) := by
          funext k
          simp only [Function.comp_apply, if_pos (dvd_mul_right p k), pow_mul, qParam_pow_p hp.pos τ]
        rw [← hcomp]; exact hsum'
      · intro x hx
        have hndvd : ¬ p ∣ x := fun ⟨k, hk⟩ => hx ⟨k, hk.symm⟩
        simp [hndvd]
    have hadd := h1.add h2
    convert hadd using 1
    · funext k; dsimp [a]; simp only [add_mul]
    · change (TpDeltaFun p hpR) τ = _; simp [TpDeltaFun]

  have hecke_coeff_identity {p : ℕ} (hp : p.Prime) (k : ℕ) :
      (if p ∣ k then (p : ℂ) ^ 11 * discCoeff (k / p) else 0) + discCoeff (p * k) =
        discCoeff p * discCoeff k := by
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    obtain ⟨c, hc⟩ := TpDelta_eq_smul hp hpR
    have hcoeff : ∀ n : ℕ,
        (if p ∣ n then (p : ℂ) ^ 11 * discCoeff (n / p) else 0) + discCoeff (p * n) =
        c * discCoeff n := by
      intro n
      have h1 := ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
        (f := TpDelta hp hpR) (TpDelta_hasSum hp hpR) n
      rw [hc, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL] at h1
      simpa [discCoeff, PowerSeries.coeff_smul, smul_eq_mul, CuspForm.coe_discriminant] using h1
    have hc_eq : c = discCoeff p := by
      have h1 := hcoeff 1
      rw [if_neg hp.not_dvd_one, zero_add, mul_one] at h1
      have h1' : discCoeff 1 = 1 := ModularForm.discriminant_qExpansion_coeff_one
      rw [h1', mul_one] at h1
      exact h1.symm
    rw [← hc_eq]
    exact hcoeff k

  have h := hecke_coeff_identity h₀ k₀
  dsimp only [discCoeff] at h
  rw [analytic_tau h₀.pos,analytic_tau hk,analytic_tau (Nat.mul_pos h₀.pos hk)] at h
  split_ifs at * with hd
  · rw [analytic_tau (Nat.div_pos (Nat.le_of_dvd hk hd) h₀.pos)] at h
    exact_mod_cast h
  · exact_mod_cast h

end Hecke

/-- A local coefficient identity for the actual finite product. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
  (if p ∣ k then (p:ℤ)^11 * tau (k/p) else 0) + tau (p*k) = tau p * tau k

/-- Restrict the quadratic search to moduli supported on ordinary primes.
For b ≤ 1000 this is covered by the two earlier finite verifications. -/
def H2 : Prop := ∀ b : ℕ, 0 < b →
  (∀ p : ℕ, p.Prime → p ∣ b → ¬ (p:ℤ) ∣ tau p) →
  ∃ m : ℕ, 1 ≤ m ∧ m ≤ b^2 ∧ (b:ℤ) ∣ tau m

theorem local_identity : H1 := fun _ hp _ hk => hecke hp hk

lemma first : tau 1 = 1 := by
  have h := analytic_tau (show 0 < 1 by decide)
  rw [ModularForm.discriminant_qExpansion_coeff_one] at h
  exact_mod_cast h.symm

lemma rec_step (h : H1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    tau (p^(k+2)) = tau p * tau (p^(k+1)) - (p:ℤ)^11 * tau (p^k) := by
  have H := h p hp (p^(k+1)) (pow_pos hp.pos _)
  have hd : p^(k+1)/p = p^k := by rw [pow_succ,Nat.mul_div_cancel _ hp.pos]
  rw [if_pos (dvd_pow_self p (Nat.succ_ne_zero k)), hd, ← pow_succ'] at H
  linarith

lemma separate (h : H1) {p u : ℕ} (hp : p.Prime) (hu : 0 < u) (hn : ¬ p ∣ u)
    (k : ℕ) : tau (p^k*u) = tau (p^k) * tau u := by
  induction k using Nat.twoStepInduction with
  | zero => simp [first]
  | one => simpa [hn] using h p hp u hu
  | more k ih₀ ih₁ =>
    have H := h p hp (p^(k+1)*u) (Nat.mul_pos (pow_pos hp.pos _) hu)
    have he : p^(k+1)*u = p*(p^k*u) := by rw [pow_succ',mul_assoc]
    have hd : p^(k+1)*u/p = p^k*u := by rw [he,Nat.mul_div_cancel_left _ hp.pos]
    rw [if_pos (he ▸ dvd_mul_right _ _ : p ∣ p^(k+1)*u), hd, ← mul_assoc,
        ← pow_succ', ih₀, ih₁] at H
    rw [rec_step h hp k]
    linear_combination H

lemma local_dvd (h : H1) {p : ℕ} (hp : p.Prime) (hd : (p:ℤ) ∣ tau p) (k : ℕ) :
    (p:ℤ)^k ∣ tau (p^k) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simpa
  | more k ih₀ ih₁ =>
    rw [rec_step h hp k]
    apply dvd_sub
    · rw [pow_succ']
      exact mul_dvd_mul hd ih₁
    · rw [add_comm,pow_add]
      exact mul_dvd_mul (pow_dvd_pow _ (by decide : 2 ≤ 11)) ih₀

/-- A translation by j+1 modulo the j-th coefficient. -/
lemma translate (h : H1) {p : ℕ} (hp : p.Prime) (j s : ℕ) :
    tau (p^(j+1+s)) ≡ tau (p^(j+1)) * tau (p^s) [ZMOD tau (p^j)] := by
  induction s using Nat.twoStepInduction with
  | zero => simp [first]
  | one =>
    rw [show j+1+1 = j+2 by omega,rec_step h hp j,pow_one]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(p:ℤ)^11,?_⟩
    ring
  | more k ih₀ ih₁ =>
    rw [← add_assoc,rec_step h hp (j+1+k),rec_step h hp k]
    rw [add_assoc j.succ k 1]
    have hh := (ih₁.mul_left (tau p)).sub (ih₀.mul_left ((p:ℤ)^11))
    convert hh using 1
    ring

lemma blocks (h : H1) {p : ℕ} (hp : p.Prime) (k i : ℕ) :
    tau (p^k) ∣ tau (p^(k + (k+1)*i)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,show k+((k+1)*i+(k+1)) = (k+(k+1)*i)+1+k by omega]
    have ht := translate h hp (k+(k+1)*i) k
    have hd := dvd_trans ih ht.dvd
    exact (dvd_sub_right (dvd_mul_left _ _)).mp hd

/-- Lift *any* b-witness. The index can already be divisible by p.
Moving to the next suitable multiple of k+1 preserves the old
divisibility and costs at most p^a in the size of the index. -/
theorem lift_witness (h : H1) {p b m : ℕ} (hp : p.Prime)
    (hd : (p:ℤ) ∣ tau p) (hb : ¬ p ∣ b) (hm : 0 < m) (hw : (b:ℤ) ∣ tau m) (a : ℕ) :
    ∃ v : ℕ, 0 < v ∧ v ≤ p^a*m ∧ ((p^a*b:ℕ):ℤ) ∣ tau v := by
  obtain ⟨k,u,hn,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have hu : 0 < u := Nat.pos_of_ne_zero (fun he => by simp [he] at hm)
  let j := k + (k+1)*(a/(k+1))
  have ha : a ≤ j := by
    have := Nat.div_add_mod a (k+1)
    have hh := Nat.mod_lt a (by omega : 0 < k+1)
    unfold j
    omega
  have hj : j ≤ a+k := by
    unfold j
    have := Nat.div_add_mod a (k+1)
    omega
  refine ⟨p^j*u,Nat.mul_pos (pow_pos hp.pos _) hu,?_,?_⟩
  · rw [← mul_assoc,← pow_add]
    exact Nat.mul_le_mul_right u (Nat.pow_le_pow_right hp.pos hj)
  rw [separate h hp hu hn k] at hw
  rw [separate h hp hu hn j]
  have hpj : ((p^a:ℕ):ℤ) ∣ tau (p^j) := by
    push_cast
    exact dvd_trans (pow_dvd_pow _ ha) (local_dvd h hp hd j)
  apply Int.natCast_dvd.mpr
  apply ((hp.coprime_iff_not_dvd.mpr hb).pow_left a).mul_dvd_of_dvd_of_dvd
  · exact Int.natCast_dvd.mp (dvd_mul_of_dvd_left hpj _)
  · exact Int.natCast_dvd.mp (dvd_trans hw (mul_dvd_mul (blocks h hp k (a/(k+1))) dvd_rfl))

/-- Remove every prime dividing its own coefficient. For the surviving
divisor b, the cost of recovering n from any b-witness is at most n/b.
In particular the least-index to modulus ratio cannot increase. -/
theorem core (h : H1) (n : ℕ) (hn : 0 < n) :
    ∃ b d : ℕ, 0 < b ∧ 0 < d ∧ n = d*b ∧
    (∀ p : ℕ, p.Prime → p ∣ b → ¬ (p:ℤ) ∣ tau p) ∧
    ∀ m : ℕ, 0 < m → (b:ℤ) ∣ tau m → ∃ v : ℕ, 0 < v ∧ v ≤ d*m ∧ (n:ℤ) ∣ tau v := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases H : ∀ p : ℕ, p.Prime → p ∣ n → ¬ (p:ℤ) ∣ tau p
    · exact ⟨n,1,hn,by decide,by simp,H,fun m hm hw => ⟨m,hm,by simp,hw⟩⟩
    push Not at H
    obtain ⟨p,hp,hpn,hd⟩ := H
    obtain ⟨a,c,hc,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
    have ha : 0 < a := by
      by_contra! hh
      simp [show a = 0 by omega] at he
      exact hc (he ▸ hpn)
    have hcp : 0 < c := by
      by_contra! h0
      simp [show c = 0 by omega] at he
      omega
    have hc' : c < n := by
      rw [he]
      exact lt_mul_of_one_lt_left hcp (one_lt_pow₀ hp.one_lt ha.ne')
    obtain ⟨b,d,hb,hd',hcb,ho,hf⟩ := ih c hc' hcp
    refine ⟨b,p^a*d,hb,Nat.mul_pos (pow_pos hp.pos _) hd',by rw [he,hcb,mul_assoc],ho,?_⟩
    intro m hm hw
    obtain ⟨u,hu,hle,huw⟩ := hf m hm hw
    obtain ⟨v,hv,hl,hw'⟩ := lift_witness h hp hd hc hu huw a
    refine ⟨v,hv,?_,he.symm ▸ hw'⟩
    rw [mul_assoc]
    exact hl.trans (Nat.mul_le_mul_left _ hle)

theorem transfer (h : H1) (hc : H2) (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n^2 ∧ (n:ℤ) ∣ tau m := by
  obtain ⟨b,d,hb,hd,he,ho,hf⟩ := core h n hn
  obtain ⟨m,hm,hle,hw⟩ := hc b hb ho
  obtain ⟨v,hv,hl,hv'⟩ := hf m hm hw
  refine ⟨v,hv,hl.trans ?_,hv'⟩
  rw [he,mul_pow]
  exact Nat.mul_le_mul (by nlinarith) hle

theorem main : H1 → H2 → OMA.R_oeis_a376336_R1_H2_R1.H2 :=
  fun h hc n hn => transfer h hc n (by omega)

theorem exact_core :
    (∀ n : ℕ, 0 < n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n^2 ∧ (n:ℤ) ∣ tau m) ↔ H2 :=
  ⟨fun h b hb _ => h b hb,transfer local_identity⟩

/-- A finite invertible two-coordinate orbit gives a zero coefficient
at a prime power without any distribution hypothesis on primes. -/
theorem coprime_orbit {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hpn : ¬ p ∣ n) :
    ∃ k < n^2, (n:ℤ) ∣ tau (p^k) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let v : ℕ → ZMod n := fun k => (tau (p^k) : ℤ)
  let w : ℕ → ZMod n := fun i => match i with
    | 0 => 0
    | k+1 => v k
  have hrec (i : ℕ) : w (i+2) = (tau p:ZMod n)*w (i+1) - (p:ZMod n)^11*w i := by
    cases i with
    | zero => simp [w,v,first]
    | succ k =>
      simp only [w,v,rec_step local_identity hp,Int.cast_sub,Int.cast_mul,Int.cast_pow,
        Int.cast_natCast]
  have hunit := ((ZMod.isUnit_iff_coprime p n).mpr (hp.coprime_iff_not_dvd.mpr hpn)).pow 11
  have back (i d : ℕ) (ha : w i = w (d+i)) (hb : w (i+1) = w (d+i+1)) : w d = 0 := by
    induction i with
    | zero => exact ha.symm
    | succ i ih =>
      apply ih _ ha
      apply hunit.mul_left_cancel
      rw [← Nat.add_assoc] at hb
      have hc := hrec i
      have he := hrec (d+i)
      rw [ha] at hc
      rw [← Nat.add_assoc] at hc
      rw [hb] at hc
      exact sub_right_inj.mp (hc.symm.trans he)
  let z : Fin (n^2+1) → ZMod n × ZMod n := fun i => (w i.val,w (i.val+1))
  have hcard : Fintype.card (ZMod n × ZMod n) < Fintype.card (Fin (n^2+1)) := by
    simp [Fintype.card_prod,ZMod.card,sq]
  have hex : ∃ i j, i < j ∧ z i = z j := by
    obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt z hcard
    rcases lt_or_gt_of_ne hij with hlt|hgt
    · exact ⟨i,j,hlt,he⟩
    · exact ⟨j,i,hgt,he.symm⟩
  obtain ⟨i,j,hij,he⟩ := hex
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  have hw := back i.val (j.val-i.val) (by rw [Nat.sub_add_cancel hij.le]; exact ha)
    (by rw [Nat.sub_add_cancel hij.le]; exact hb)
  let k := j.val-i.val-1
  have hk : j.val-i.val = k+1 := by unfold k; omega
  rw [hk] at hw
  exact ⟨k,by omega,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hw⟩

open Polynomial in
lemma tau_two : tau 2 = -24 := by
  let P : ℤ[X] := (1-X)^24 * (1-X^2)^24
  have h : Finset.Icc 1 (2:ℕ) = {1,2} := by
    ext i
    simp
    omega
  have hh := coeff_derivative P 0
  have hv : (derivative P).coeff 0 = -24 := by
    rw [coeff_zero_eq_eval_zero]
    norm_num [P,derivative_mul,derivative_sub,derivative_pow]
  simp only [hv, Nat.cast_zero,zero_add,mul_one] at hh
  simpa [tau,h,P] using hh.symm

/-- For a nonordinary prime, a multiple of every modulus occurs
already along powers of this single prime. For n = p^a b the exponent
can be taken strictly below a + b². -/
theorem prime_power_bound {p b : ℕ} (hp : p.Prime) (hd : (p:ℤ) ∣ tau p)
    (hb : 0 < b) (hpb : ¬ p ∣ b) (a : ℕ) :
    ∃ j < a + b^2, ((p^a*b:ℕ):ℤ) ∣ tau (p^j) := by
  obtain ⟨k,hk,hw⟩ := coprime_orbit hp hb hpb
  let j := k + (k+1)*(a/(k+1))
  have ha : a ≤ j := by
    have := Nat.div_add_mod a (k+1)
    have hh := Nat.mod_lt a (by omega : 0 < k+1)
    unfold j
    omega
  have hj : j < a+b^2 := by
    unfold j
    have := Nat.div_add_mod a (k+1)
    omega
  refine ⟨j,hj,Int.natCast_dvd.mpr ?_⟩
  apply ((hp.coprime_iff_not_dvd.mpr hpb).pow_left a).mul_dvd_of_dvd_of_dvd
  · apply Int.natCast_dvd.mp
    rw [Nat.cast_pow]
    exact dvd_trans (pow_dvd_pow _ ha) (local_dvd local_identity hp hd j)
  · exact Int.natCast_dvd.mp (dvd_trans hw (blocks local_identity hp k (a/(k+1))))

/-- Exact classification for an arbitrary choice of base prime. -/
theorem orbit_criterion {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    (∃ j < n^2, (n:ℤ) ∣ tau (p^j)) ↔ ¬ p ∣ n ∨ (p:ℤ) ∣ tau p := by
  constructor
  · rintro ⟨j,_,h⟩
    by_cases hpn : p ∣ n
    · right
      have hdiv := dvd_trans (Int.natCast_dvd_natCast.mpr hpn) h
      by_contra hnd
      have avoid (i : ℕ) : ¬ (p:ℤ) ∣ tau (p^i) := by
        induction i using Nat.twoStepInduction with
        | zero =>
          rw [pow_zero,first]
          exact_mod_cast hp.not_dvd_one
        | one => rwa [pow_one]
        | more k _ ih =>
          rw [rec_step local_identity hp k]
          intro hh
          have ht : (p:ℤ) ∣ (p:ℤ)^11 * tau (p^k) :=
            dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
          have hm : (p:ℤ) ∣ tau p * tau (p^(k+1)) := (dvd_sub_left ht).mp hh
          exact ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hm).elim hnd ih
      exact avoid j hdiv
    · exact Or.inl hpn
  · rintro (h|h)
    · exact coprime_orbit hp hn h
    obtain ⟨a,b,hb,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
    have hb' : 0 < b := Nat.pos_of_ne_zero (fun e => by simp [e] at hn)
    obtain ⟨j,hj,hw⟩ := prime_power_bound hp h hb' hb a
    have hpa : a+1 ≤ p^a :=
      (show a+1 ≤ 2^a from Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hp.two_le a)
    have hk : a+b^2 ≤ (p^a*b)^2 := by
      rw [mul_pow]
      have he : a+1 ≤ (p^a)^2 := by nlinarith
      nlinarith [Nat.mul_le_mul_right (b^2) he, Nat.mul_le_mul_left a
        (show 1 ≤ b^2 by nlinarith)]
    exact ⟨j,hj.trans_le hk,hw⟩

/-- The existence assertion of A376336, with an explicit power-of-two
witness bound. The quadratic bound on the index is a separate question. -/
theorem existence (n : ℕ) (hn : 0 < n) :
    ∃ j < n^2, (n:ℤ) ∣ tau (2^j) :=
  (orbit_criterion Nat.prime_two hn).mpr (Or.inr (by rw [tau_two]; norm_num))

theorem least_exists (n : ℕ) (hn : 0 < n) :
    ∃ m < 2^(n^2), IsLeast {v : ℕ | 0 < v ∧ (n:ℤ) ∣ tau v} m := by
  obtain ⟨j,hj,h⟩ := existence n hn
  let s := {v : ℕ | 0 < v ∧ (n:ℤ) ∣ tau v}
  have hw : 2^j ∈ s := ⟨by positivity,h⟩
  have hl := isLeast_csInf (show s.Nonempty from ⟨_,hw⟩)
  exact ⟨_,(hl.2 hw).trans_lt (Nat.pow_lt_pow_right (by decide) hj),hl⟩

/-- The index n itself works if every prime factor is nonordinary. -/
theorem self_divides (n : ℕ) (hn : 0 < n)
    (ha : ∀ p : ℕ, p.Prime → p ∣ n → (p:ℤ) ∣ tau p) :
    (n:ℤ) ∣ tau n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · simp [he]
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime he
    have hd : p ∣ n := Nat.minFac_dvd n
    obtain ⟨a,c,hc,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
    have ha' : 0 < a := by
      by_contra! hz
      simp [show a = 0 by omega] at h
      exact hc (h ▸ hd)
    have hcp : 0 < c := by
      by_contra! hz
      simp [show c = 0 by omega] at h
      omega
    have hcn : c < n := by
      rw [h]
      exact lt_mul_of_one_lt_left hcp (one_lt_pow₀ hp.one_lt ha'.ne')
    have hdiv : c ∣ n := h.symm ▸ dvd_mul_left _ _
    have hw := ih c hcn hcp (fun q hq hqc => ha q hq (dvd_trans hqc hdiv))
    rw [h,separate local_identity hp hcp hc,Nat.cast_mul,Nat.cast_pow]
    exact mul_dvd_mul (local_dvd local_identity hp (ha p hp hd) a) hw

/-- Along every ray p^a b with p nonordinary and b fixed and coprime
to p, the requested square bound holds once a reaches b². -/
theorem ray {p b : ℕ} (hp : p.Prime) (hd : (p:ℤ) ∣ tau p)
    (hb : 0 < b) (hpb : ¬ p ∣ b) {a : ℕ} (ha : b^2 ≤ a) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ (p^a*b)^2 ∧ ((p^a*b:ℕ):ℤ) ∣ tau m := by
  obtain ⟨j,hj,hw⟩ := prime_power_bound hp hd hb hpb a
  refine ⟨p^j,pow_pos hp.pos _,?_,hw⟩
  calc
    p^j ≤ p^(a*2) := Nat.pow_le_pow_right hp.pos (by omega)
    _ = (p^a)^2 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hb) _

end OMA.R_oeis_a376336_R1_H2_R1_H2_R1
