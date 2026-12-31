import OMAStatements.S_kohnen_period_conjecture_modular_forms

-- Reduction kohnen-period-conjecture-modular-forms.R1 of Kohnen's period conjecture on algebraicity of even and odd periods of cusp forms
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_kohnen_period_conjecture_modular_forms_R1

/- Prime Hecke operators and the two outer critical values.

H1 concerns a single path from a rational cusp. Reflection gives the action on
each parity. A finite-dimensional argument then isolates an eigenform in the
algebraic subspace. Removing prime multiples proves nonvanishing at the chosen
critical point. Its periods give a finite integral module for all eigenvalues.
H2 is the remaining arithmetic separation on this restricted class.

For the critical-value normalization and the connection with eigenperiods see
S. Jin, On Kohnen's period conjecture, arXiv:2612.20752, (1.1) and Corollary 5.2.
The latter is conditional. Neither the corollary nor its hypotheses are used.
-/

open MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped CongruenceSubgroup MatrixGroups
open OMA.S_kohnen_period_conjecture_modular_forms (period)

/-- Spanning by the ordinary modular symbols. The integral on the left,
after division by p, is the integral from b/p to infinity against
(p z - b)^m. The same integer coefficients work for all f. -/
def H1 : Prop :=
  ∀ k : ℕ, 12 ≤ k → Even k → ∀ p : ℕ, p.Prime → ∀ b : ℕ, b < p →
    ∀ m : ℕ, m ≤ k - 2 → ∃ c : ℕ → ℤ, ∀ f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ),
      (p : ℂ)⁻¹ * (∫ y in Set.Ioi (0 : ℝ),
        f (ofComplex ((Complex.I * (y : ℂ) + b) / p)) *
          (Complex.I * (y : ℂ)) ^ m * Complex.I) =
        ∑ j ∈ Finset.range (k - 1), (c j : ℂ) * period k f j

/-- Only the two rightmost critical points, for normalized simultaneous eigenforms.
No assertion about mixed eigenspaces, convergence, or nonvanishing is required. -/
def H2 : Prop :=
  ∀ k : ℕ, 12 ≤ k → Even k → ∀ g : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ),
    (qExpansion 1 ⇑g).coeff 1 = 1 →
    (let R := Algebra.adjoin ℤ (Set.range fun n => (qExpansion 1 ⇑g).coeff n)
     R.toSubmodule.FG ∧ Module.finrank ℤ R.toSubmodule ≤ k / 2) →
    (∀ p : ℕ, p.Prime → ∀ n : ℕ, (qExpansion 1 ⇑g).coeff (p * n) +
      (if p ∣ n then (p : ℂ) ^ (k - 1) * (qExpansion 1 ⇑g).coeff (n / p) else 0) =
        (qExpansion 1 ⇑g).coeff p * (qExpansion 1 ⇑g).coeff n) →
    ∀ s : ℕ, s + 1 = k ∨ s + 2 = k →
    ∀ c : ℂ, IsAlgebraic ℚ c → c ≠ 0 →
      ¬ HasSum (fun n : ℕ => (qExpansion 1 ⇑g).coeff n / (n : ℂ) ^ s) (c * (Real.pi : ℂ) ^ s)

lemma onePeriod : (1 : ℝ) ∈ (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)).strictPeriods :=
  Gamma_one_coe_eq_SL.symm ▸ one_mem_strictPeriods_SL

lemma small {k : ℕ} (hk : k < 12) : ∀ f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ), f = 0 := by
  rw [Gamma_one_coe_eq_SL]
  exact rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (by omega))

lemma finiteS (k : ℕ) : FiniteDimensional ℂ (CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) := by
  have h : ∀ (G : Subgroup (GL (Fin 2) ℝ)) [G.HasDetOne], G = 𝒮ℒ →
      FiniteDimensional ℂ (CuspForm G (k : ℤ)) := by
    intro G _ he
    subst G
    exact CuspForm.discriminantEquiv.symm.finiteDimensional
  exact h _ Gamma_one_coe_eq_SL

lemma qzero {k : ℕ} (f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) (h : ∀ n : ℕ, (qExpansion 1 ⇑f).coeff n = 0) : f = 0 := by
  have hq : qExpansion 1 ⇑f = 0 := by
    ext n
    rw [h, map_zero]
  have he := (ModularForm.qExpansion_eq_zero_iff one_pos onePeriod (CuspForm.toModularFormₗ f)).mp hq
  ext z
  exact DFunLike.congr_fun he z

section
open ModularForm SlashInvariantForm ModularGroup Function.Periodic
open scoped ModularForm Real Manifold

open scoped ComplexConjugate
open Filter Topology

lemma im_high {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0 < z.im) :
    0 < ((p : ℂ) * z).im := by
  simpa [Complex.mul_im] using mul_pos (Nat.cast_pos (α := ℝ) |>.mpr hp.pos) hz

lemma im_low {p : ℕ} (hp : p.Prime) (b : ℕ) {z : ℂ} (hz : 0 < z.im) :
    0 < ((z + b) / (p : ℂ)).im := by
  simpa using div_pos hz (Nat.cast_pos (α := ℝ) |>.mpr hp.pos)

lemma q_high {p : ℕ} (z : ℂ) :
    qParam 1 (p * z) = qParam 1 z ^ p := by
  simp only [qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  ring_nf

/- Summing over the translations removes exactly the modes whose index is not divisible by p. -/
lemma q_low {p : ℕ} (hp : p.Prime) (z : ℂ) (i : ℕ) :
    (∑ b ∈ Finset.range p, qParam 1 ((z + b) / p) ^ i) =
      if p ∣ i then (p : ℂ) * qParam 1 z ^ (i / p) else 0 := by
  let w := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / p)
  have hw : IsPrimitiveRoot w p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have e (b : ℕ) : qParam 1 ((z + b) / p) ^ i =
      qParam 1 (z / p) ^ i * (w ^ i) ^ b := by
    rw [← pow_mul, Nat.mul_comm i, pow_mul, ← mul_pow]
    apply congrArg (· ^ i)
    simp only [qParam, Complex.ofReal_one, div_one, w, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    ring
  simp_rw [e, ← Finset.mul_sum]
  by_cases hi : p ∣ i
  · rw [if_pos hi, (hw.pow_eq_one_iff_dvd i).mpr hi]
    have ez : qParam 1 (z / p) ^ i = qParam 1 z ^ (i / p) := by
      have h : qParam 1 (z / p) ^ p = qParam 1 z := by
        rw [← q_high, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
      rw [← h, ← pow_mul, Nat.mul_div_cancel' hi]
    simp [ez, mul_comm]
  · rw [if_neg hi]
    have hs := geom_sum_mul (w ^ i) p
    rw [← pow_mul, Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow, sub_self] at hs
    have h := (mul_eq_zero.mp hs).resolve_right
      (sub_ne_zero.mpr (mt (hw.pow_eq_one_iff_dvd i).mp hi))
    rw [h, mul_zero]

lemma expansion_low {k p : ℕ} (hp : p.Prime) (f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) (z : ℍ) :
    HasSum (fun n : ℕ => (qExpansion 1 ⇑f).coeff (p * n) * qParam 1 z ^ n)
      ((p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, f (ofComplex (((z : ℂ) + b) / p))) := by
  have inj : Function.Injective (fun n => p * n) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left hp.pos h
  let u (n : ℕ) := if p ∣ n then (qExpansion 1 ⇑f).coeff n * qParam 1 z ^ (n / p) else 0
  have h (b : ℕ) : HasSum (fun i => (qExpansion 1 ⇑f).coeff i * qParam 1 (((z : ℂ) + b) / p) ^ i)
      (f (ofComplex (((z : ℂ) + b) / p))) := by
    simpa only [ofComplex_apply_of_im_pos (im_low hp b z.coe_im_pos), UpperHalfPlane.coe_mk] using
      ModularForm.hasSum_qExpansion f one_pos onePeriod (ofComplex (((z : ℂ) + b) / p))
  have hsum := (hasSum_sum (s := Finset.range p) (fun b _ => h b)).mul_left (p : ℂ)⁻¹
  have hsum' : HasSum u
      ((p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, f (ofComplex (((z : ℂ) + b) / p))) := by
    refine hsum.congr_fun (fun i => ?_)
    rw [← Finset.mul_sum, q_low hp]
    dsimp [u]
    split
    · have hne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      field_simp
    · simp
  have hs := (inj.hasSum_iff (f := u) (by
    intro n hn
    exact if_neg (show ¬p ∣ n from fun ⟨d, hd⟩ => hn ⟨d, hd.symm⟩))).mpr hsum'
  simpa [u, Function.comp_def, Nat.mul_div_cancel_left _ hp.pos] using hs

lemma expansion_hecke {k p : ℕ} (hp : p.Prime) (f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) (z : ℍ) :
    HasSum (fun n : ℕ => ((qExpansion 1 ⇑f).coeff (p * n) +
      if p ∣ n then (p : ℂ) ^ (k - 1) * (qExpansion 1 ⇑f).coeff (n / p) else 0) • qParam 1 z ^ n)
      ((p : ℂ) ^ (k - 1) * f (ofComplex (p * (z : ℂ))) +
        (p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, f (ofComplex (((z : ℂ) + b) / p))) := by
  have inj : Function.Injective (fun n => p * n) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left hp.pos h
  let v (n : ℕ) := (if p ∣ n then (p : ℂ) ^ (k - 1) * (qExpansion 1 ⇑f).coeff (n / p) else 0) *
    qParam 1 z ^ n
  have h : HasSum v ((p : ℂ) ^ (k - 1) * f (ofComplex (p * (z : ℂ)))) := by
    apply (inj.hasSum_iff ?_).mp
    · have hs := (ModularForm.hasSum_qExpansion f one_pos onePeriod
        (ofComplex (p * (z : ℂ)))).mul_left ((p : ℂ) ^ (k - 1))
      simpa [v, Function.comp_def, Nat.mul_div_cancel_left _ hp.pos,
        ofComplex_apply_of_im_pos (im_high hp z.coe_im_pos), q_high, pow_mul,
        mul_assoc] using hs
    · intro n hn
      have hpn : ¬p ∣ n := fun ⟨d, hd⟩ => hn ⟨d, hd.symm⟩
      simp [v, hpn]
  refine (h.add (expansion_low hp f z)).congr_fun fun n => ?_
  rw [smul_eq_mul, add_mul, add_comm]

lemma holomorphic_hecke {k p : ℕ} (hp : p.Prime) (f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) :
    MDiff (fun z : ℍ => (p : ℂ) ^ (k - 1) * f (ofComplex (p * (z : ℂ))) +
        (p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, f (ofComplex (((z : ℂ) + b) / p))) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hd := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)
  have h1 : DifferentiableOn ℂ (fun z : ℂ => f (ofComplex (p * z))) {z | 0 < z.im} :=
    hd.comp (f := fun z : ℂ => p * z) (by fun_prop) (fun _ h => im_high hp h)
  have h2 (b : ℕ) : DifferentiableOn ℂ (fun z : ℂ => f (ofComplex ((z + b) / p)))
      {z | 0 < z.im} :=
    hd.comp (f := fun z : ℂ => (z + b) / p) (by fun_prop) (fun _ h => im_low hp b h)
  refine ((h1.const_mul ((p : ℂ) ^ (k - 1))).add
    ((DifferentiableOn.fun_sum (u := Finset.range p) (fun b _ => h2 b)).const_mul
      (p : ℂ)⁻¹)).congr ?_
  intro z hz
  simp [ofComplex_apply_of_im_pos (show 0 < z.im from hz)]

lemma denom_int (γ : SL(2, ℤ)) (z : ℂ) :
    denom (Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) z =
      ((γ.1 1 0 : ℤ) : ℂ) * z + ((γ.1 1 1 : ℤ) : ℂ) := by
  change (((γ.1 1 0 : ℤ) : ℝ) : ℂ) * z + (((γ.1 1 1 : ℤ) : ℝ) : ℂ) = _
  simp

lemma invert_form {k : ℕ} (f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) {z : ℂ} (hz : 0 < z.im) :
    f (ofComplex ((-z)⁻¹)) = z ^ k * f (ofComplex z) := by
  have h := slash_action_eqn_SL'' f (mem_Gamma_one S) ⟨z, hz⟩
  have hh : ofComplex ((-z)⁻¹) = S • (⟨z, hz⟩ : ℍ) := by
    simpa only [modular_S_smul, UpperHalfPlane.coe_mk] using
      ofComplex_apply (S • (⟨z, hz⟩ : ℍ))
  rw [hh, ofComplex_apply_of_im_pos hz, h]
  rw [denom_int]
  simp [S]

/- The matrix with rows (b,-c) and (p,-d) has determinant one when bd+1=pc. -/
lemma invert_term {k p : ℕ} (hp : p.Prime) (f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) (z : ℍ)
    (b d : ℕ) (h : p ∣ b * d + 1) :
    f (ofComplex (((-(z : ℂ))⁻¹ + b) / p)) =
      (z : ℂ) ^ k * f (ofComplex (((z : ℂ) + d) / p)) := by
  obtain ⟨c, hc⟩ := h
  have he : (b : ℤ) * d + 1 = p * (c : ℤ) := by exact_mod_cast hc
  let γ : SL(2, ℤ) := ⟨!![(b : ℤ), -(c : ℤ); (p : ℤ), -(d : ℤ)], by
    simp [Matrix.det_fin_two]
    linarith⟩
  let w : ℍ := ofComplex (((z : ℂ) + d) / p)
  have hw : (w : ℂ) = ((z : ℂ) + d) / p := by
    simp [w, ofComplex_apply_of_im_pos (im_low hp d z.coe_im_pos)]
  have hne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hz : (z : ℂ) ≠ 0 := fun hz => z.coe_im_pos.ne' (by rw [hz]; rfl)
  have hd : (p : ℂ) * (w : ℂ) + -(d : ℂ) = z := by
    rw [hw, mul_div_cancel₀ _ hne]
    ring
  have hm : (↑(γ • w) : ℂ) = ((-(z : ℂ))⁻¹ + b) / p := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [γ]
    have he' : (b : ℂ) * d + 1 = p * (c : ℂ) := by exact_mod_cast hc
    rw [hd, hw]
    field_simp
    linear_combination he'
  rw [← hm, ofComplex_apply, slash_action_eqn_SL'' f (mem_Gamma_one γ) w]
  rw [denom_int, zpow_natCast]
  congr 2
  simpa [γ] using hd

lemma invert_others {k p : ℕ} (hp : p.Prime) (f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) (z : ℍ) :
    (∑ b ∈ (Finset.range p).erase 0, f (ofComplex (((-(z : ℂ))⁻¹ + b) / p))) =
      (z : ℂ) ^ k * ∑ d ∈ (Finset.range p).erase 0, f (ofComplex (((z : ℂ) + d) / p)) := by
  have : Fact p.Prime := ⟨hp⟩
  let r (b : ℕ) := (-(b : ZMod p)⁻¹).val
  let U := (Finset.range p).erase 0
  have hb (b : ℕ) (h : b ∈ U) : (b : ZMod p) ≠ 0 :=
    (ZMod.val_ne_zero _).mp (by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp
      (Finset.mem_erase.mp h).2)]; exact (Finset.mem_erase.mp h).1)
  have hr (b : ℕ) (h : b ∈ U) : r b ∈ U :=
    Finset.mem_erase.mpr ⟨(ZMod.val_ne_zero _).mpr (neg_ne_zero.mpr
      (inv_ne_zero (hb b h))), Finset.mem_range.mpr (ZMod.val_lt _)⟩
  have hr2 (b : ℕ) (h : b ∈ U) : r (r b) = b := by
    simp [r, ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_erase.mp h).2)]
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun b _ => r b) (fun b _ => r b) hr hr hr2 hr2 ?_
  intro b h
  apply invert_term hp
  rw [← ZMod.natCast_eq_zero_iff]
  simp [r, hb b h]

lemma invert_hecke {k p : ℕ} (hk : 12 ≤ k) (hp : p.Prime) (f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) (z : ℍ) :
    (p : ℂ) ^ (k - 1) * f (ofComplex (p * (↑(S • z) : ℂ))) +
        (p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, f (ofComplex (((↑(S • z) : ℂ) + b) / p)) =
      (z : ℂ) ^ k * ((p : ℂ) ^ (k - 1) * f (ofComplex (p * (z : ℂ))) +
        (p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, f (ofComplex (((z : ℂ) + b) / p))) := by
  have h0 := Finset.mem_range.mpr hp.pos
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase (Finset.range p)
    (fun b => f (ofComplex (((z : ℂ) + b) / p))) h0]
  simp only [modular_S_smul, UpperHalfPlane.coe_mk, Nat.cast_zero, add_zero, invert_others hp]
  have hl : 0 < ((z : ℂ) / p).im := by simpa using im_low hp 0 z.coe_im_pos
  have hh := im_high hp z.coe_im_pos
  have hne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1 : (p : ℂ) * (-(z : ℂ))⁻¹ = (-((z : ℂ) / p))⁻¹ := by
    rw [← neg_div, inv_div, div_eq_mul_inv]
  have h2 : (-(z : ℂ))⁻¹ / (p : ℂ) = (-(p * (z : ℂ)))⁻¹ := by
    rw [← mul_neg, mul_inv_rev, div_eq_mul_inv]
  rw [h1, h2, invert_form f hl, invert_form f hh, div_pow, mul_pow,
    show (p : ℂ) ^ (k - 1) = (p : ℂ) ^ k / p by
      rw [eq_div_iff hne, ← pow_succ, Nat.sub_add_cancel (by omega)]]
  field_simp
  ring

/- Use the two standard generators and recover the cusp condition from the constant coefficient. -/
lemma make_cusp {k : ℕ} (g : ℍ → ℂ) (a : ℕ → ℂ) (ha : a 0 = 0)
    (hq : ∀ z : ℍ, HasSum (fun n => a n • qParam 1 z ^ n) (g z)) (hd : MDiff g)
    (hs : ∀ z : ℍ, g (S • z) = (z : ℂ) ^ k * g z) :
    ∃ w : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ), (∀ z, w z = g z) ∧ ∀ n, (qExpansion 1 ⇑w).coeff n = a n := by
  have hS : g ∣[(k : ℤ)] S = g := by
    funext z
    have hz : (z : ℂ) ≠ 0 := fun hz => z.coe_im_pos.ne' (by rw [hz]; rfl)
    rw [SL_slash_apply, denom_int, hs, zpow_neg, zpow_natCast]
    simp [S]
    field_simp
  have hT : g ∣[(k : ℤ)] T = g := by
    funext z
    have eq : qParam 1 ↑(T • z) = qParam 1 z := by
      rw [modular_T_smul, coe_vadd]
      simp [qParam, mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]
    have ht := hq (T • z)
    rw [eq] at ht
    rw [SL_slash_apply, denom_int, ht.unique (hq z)]
    simp [T]
  have hall := slash_action_generators_SL2Z hS hT
  let G : ModularForm 𝒮ℒ (k : ℤ) :=
    { toFun := g
      slash_action_eq' := by
        rintro _ ⟨γ, rfl⟩
        exact hall γ
      holo' := hd
      bdd_at_cusps' := by
        intro c hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hall]
        exact isBoundedAtImInfty_of_hasSum_qExpansion one_pos hq }
  have hcoeff := ModularFormClass.qExpansion_coeff_unique (f := G) one_pos
    one_mem_strictPeriods_SL hq
  have hc : G.IsCuspForm := (ModularForm.isCuspForm_iff_coeffZero_eq_zero G).mpr
    ((hcoeff 0).symm.trans ha)
  obtain ⟨w, hw⟩ := hc
  rw [Gamma_one_coe_eq_SL]
  refine ⟨w, fun z => ?_, fun n => ?_⟩
  · exact DFunLike.congr_fun hw z
  · change (qExpansion 1 ⇑(CuspForm.toModularFormₗ w)).coeff n = _
    rw [hw]
    exact (hcoeff n).symm

lemma hecke_exists {k p : ℕ} (hk : 12 ≤ k) (hp : p.Prime) (f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) :
    ∃ w : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ), (∀ n, (qExpansion 1 ⇑w).coeff n =
      (qExpansion 1 ⇑f).coeff (p * n) + if p ∣ n then (p : ℂ) ^ (k - 1) * (qExpansion 1 ⇑f).coeff (n / p) else 0) ∧
    ∀ z : ℍ, w z = (p : ℂ) ^ (k - 1) * f (ofComplex (p * (z : ℂ))) +
      (p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, f (ofComplex (((z : ℂ) + b) / p)) := by
  let g (z : ℍ) := (p : ℂ) ^ (k - 1) * f (ofComplex (p * (z : ℂ))) +
    (p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, f (ofComplex (((z : ℂ) + b) / p))
  let a (n : ℕ) := (qExpansion 1 ⇑f).coeff (p * n) + if p ∣ n then
        (p : ℂ) ^ (k - 1) * (qExpansion 1 ⇑f).coeff (n / p) else 0
  have ha : a 0 = 0 := by
    simp [a, CuspFormClass.qExpansion_coeff_zero f one_pos onePeriod]
  obtain ⟨w, hfun, hw⟩ := make_cusp (k := k) g a ha (expansion_hecke hp f)
    (holomorphic_hecke hp f) (invert_hecke hk hp f)
  exact ⟨w, hw, hfun⟩

/- Reflection across the imaginary axis conjugates the Fourier coefficients. -/
lemma reflect_exists {k : ℕ} (he : Even k) (f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) :
    ∃ g : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ), (∀ z : ℍ, g z = conj (f (ofComplex (-conj (z : ℂ))))) ∧
    ∀ n, (qExpansion 1 ⇑g).coeff n = conj ((qExpansion 1 ⇑f).coeff n) := by
  let F (z : ℍ) := conj (f (ofComplex (-conj (z : ℂ))))
  let a (n : ℕ) := conj ((qExpansion 1 ⇑f).coeff n)
  have ha : a 0 = 0 := by
    simp [a, CuspFormClass.qExpansion_coeff_zero f one_pos onePeriod]
  have hr (z : ℍ) : 0 < (-conj (z : ℂ)).im := by simpa using z.coe_im_pos
  have hq (z : ℍ) : HasSum (fun n => a n • qParam 1 z ^ n) (F z) := by
    have hs := ModularForm.hasSum_qExpansion f one_pos onePeriod (ofComplex (-conj (z : ℂ)))
    have ht := hs.map (starRingEnd ℂ) (by fun_prop)
    have hc : conj (qParam 1 (-conj (z : ℂ))) = qParam 1 z := by
      simp [qParam, ← Complex.exp_conj, map_ofNat]
    simpa only [Function.comp_def, ofComplex_apply_of_im_pos (hr z), UpperHalfPlane.coe_mk,
      map_mul, map_pow, hc, F, a, smul_eq_mul] using ht
  have hd : MDiff F := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have h := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)
    let G (w : ℂ) := f (ofComplex (-w))
    have h' : DifferentiableOn ℂ (conj ∘ G ∘ conj) {z : ℂ | 0 < z.im} := by
      intro z hz
      apply DifferentiableAt.differentiableWithinAt
      apply differentiableAt_conj_conj_iff.mpr
      have hp : 0 < (-conj z).im := by simpa using (show 0 < z.im from hz)
      exact (h.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        hp)).comp (f := fun w : ℂ => -w) (conj z) (by fun_prop)
    exact h'.congr (fun z hz => by simp [F, G, ofComplex_apply_of_im_pos (show 0 < z.im from hz)])
  have hS (z : ℍ) : F (S • z) = (z : ℂ) ^ k * F z := by
    have hh := congrArg (starRingEnd ℂ) (invert_form f (hr z))
    rw [modular_S_smul]
    simpa [F, he.neg_pow] using hh
  obtain ⟨g, hg, hgc⟩ := make_cusp (k := k) F a ha hq hd hS
  exact ⟨g, hg, hgc⟩

lemma moment_conv {G : Subgroup (GL (Fin 2) ℝ)} [G.IsArithmetic]
    {k : ℕ} (hk : 12 ≤ k) (f : CuspForm G (k : ℤ)) (m : ℕ) :
    IntegrableOn (fun y : ℝ => f (ofComplex (Complex.I * y)) *
      (Complex.I * (y : ℂ)) ^ m * Complex.I) (Set.Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((m : ℂ) + 1 - 1) •
      f (ofComplex (Complex.I * t))) (Set.Ioi (0 : ℝ)) :=
    ((CuspForm.isStrongFEPair (by omega) f).hasMellin (m + 1)).1
  have h' := Integrable.const_mul h (Complex.I ^ (m + 1))
  apply IntegrableOn.congr_fun h' _ measurableSet_Ioi
  intro y _
  dsimp
  rw [add_sub_cancel_right, Complex.cpow_natCast, mul_pow, pow_succ]
  ring

/- Translation by a rational matrix gives a cusp form on an arithmetic conjugate subgroup. -/
lemma low_conv {k p : ℕ} (hk : 12 ≤ k) (hp : p.Prime) (f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) (m b : ℕ) :
    IntegrableOn (fun y : ℝ => f (ofComplex ((Complex.I * (y : ℂ) + b) / p)) *
      (Complex.I * (y : ℂ)) ^ m * Complex.I) (Set.Ioi 0) := by
  let A : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![1, (b : ℚ); 0, (p : ℚ)] (by simp [Matrix.det_fin_two, hp.ne_zero])
  let B := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) A
  have hd : (Matrix.GeneralLinearGroup.det B : ℝ) = p := by
    change (B.val).det = _
    simp [Matrix.det_fin_two, B, A,
      Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hp' : 0 < (Matrix.GeneralLinearGroup.det B : ℝ) := by
    rw [hd]
    exact Nat.cast_pos.mpr hp.pos
  have hden (z : ℂ) : denom B z = p := by
    simp [denom, B, Matrix.GeneralLinearGroup.map_apply, A, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hnum (z : ℂ) : num B z = z + b := by
    simp [num, B, Matrix.GeneralLinearGroup.map_apply, A, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  let c : ℂ := (p : ℂ) ^ ((k : ℤ) - 1) * (p : ℂ) ^ (-(k : ℤ))
  have hc : c ≠ 0 := mul_ne_zero (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
    (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
  have he (z : ℍ) : CuspForm.translate f B z = f (ofComplex (((z : ℂ) + b) / p)) * c := by
    change (⇑f ∣[(k : ℤ)] B) z = _
    have hw : ofComplex (((z : ℂ) + b) / p) = B • z := by
      have hh := ofComplex_apply (B • z)
      rwa [coe_smul_of_det_pos hp', hnum, hden] at hh
    rw [ModularForm.slash_apply, hw, hden, abs_of_pos hp', hd]
    have hd' : 0 < (B.val).det := hp'
    simp [σ, hd', mul_assoc, c]
  have had := Subgroup.IsArithmetic.conj
    (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) A⁻¹
  rw [map_inv] at had
  have h := Integrable.const_mul (moment_conv hk (CuspForm.translate f B) m) c⁻¹
  apply IntegrableOn.congr_fun h _ measurableSet_Ioi
  intro y hy
  have hy' : 0 < (Complex.I * (y : ℂ)).im := by simpa using (Set.mem_Ioi.mp hy)
  dsimp only
  rw [he, ofComplex_apply_of_im_pos hy', UpperHalfPlane.coe_mk]
  field_simp

lemma qext {k : ℕ} (g w : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) (h : ∀ n, (qExpansion 1 ⇑g).coeff n = (qExpansion 1 ⇑w).coeff n) : g = w := by
  apply sub_eq_zero.mp
  apply qzero
  intro n
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos onePeriod, map_sub, h, sub_self]

lemma transform_period {k p : ℕ} (hk : 12 ≤ k) (hp : p.Prime) (f g : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ))
    (hg : ∀ n, (qExpansion 1 ⇑g).coeff n =
      (qExpansion 1 ⇑f).coeff (p * n) + if p ∣ n then (p : ℂ) ^ (k - 1) * (qExpansion 1 ⇑f).coeff (n / p) else 0)
    (m : ℕ) (hm : m ≤ k - 2) :
    period k g m = (p : ℂ) ^ (k - 2 - m) * period k f m +
      ∑ b ∈ Finset.range p, (p : ℂ)⁻¹ * (∫ y in Set.Ioi (0 : ℝ),
        f (ofComplex ((Complex.I * (y : ℂ) + b) / p)) *
          (Complex.I * (y : ℂ)) ^ m * Complex.I) := by
  obtain ⟨w, hw, hfun⟩ := hecke_exists hk hp f
  have hgw := qext g w (fun n => (hg n).trans (hw n).symm)
  subst g
  let G (t : ℝ) := f (ofComplex (Complex.I * t)) * (Complex.I * (t : ℂ)) ^ m * Complex.I
  let L (b : ℕ) (y : ℝ) := f (ofComplex ((Complex.I * (y : ℂ) + b) / p)) *
    (Complex.I * (y : ℂ)) ^ m * Complex.I
  let c := (p : ℂ) ^ (k - 2 - m) * p
  have hpp := Nat.cast_pos (α := ℝ) |>.mpr hp.pos
  have hh : IntegrableOn (fun t : ℝ => G (p * t)) (Set.Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff _ _ hpp, mul_zero]
    exact moment_conv hk f m
  have hl (b : ℕ) (_ : b ∈ Finset.range p) : Integrable (L b)
      (volume.restrict (Set.Ioi 0)) := low_conv hk hp f m b
  have hh' := Integrable.const_mul hh c
  have hl' := Integrable.const_mul (integrable_finsetSum _ hl) (p : ℂ)⁻¹
  have hi : period k w m = ∫ y in Set.Ioi (0 : ℝ),
      c * G (p * y) + (p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, L b y := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy' : 0 < (Complex.I * (y : ℂ)).im := by simpa using Set.mem_Ioi.mp hy
    dsimp only
    rw [hfun, ofComplex_apply_of_im_pos hy', UpperHalfPlane.coe_mk, add_mul, add_mul]
    congr 1
    · have hk' : k - 1 = k - 2 - m + 1 + m := by omega
      simp only [G, c, Complex.ofReal_mul, Complex.ofReal_natCast, hk', pow_add, pow_one]
      rw [show Complex.I * ((p : ℂ) * y) = p * (Complex.I * y) by ring, mul_pow]
      ring
    · simp only [L, ← Finset.sum_mul]
      ring
  rw [hi, integral_add hh' hl', integral_const_mul, integral_comp_mul_left_Ioi G 0 hpp,
    mul_zero, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    integral_const_mul, integral_finsetSum _ hl, ← Finset.mul_sum]
  change c * ((p : ℂ)⁻¹ * period k f m) + _ = _
  have hne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [show c = (p : ℂ) ^ (k - 2 - m) * p from rfl, mul_assoc, mul_inv_cancel_left₀ hne]

lemma raw_action (hs : H1) {k p : ℕ} (hk : 12 ≤ k) (he : Even k) (hp : p.Prime)
    (m : ℕ) (hm : m ≤ k - 2) :
    ∃ c : ℕ → ℤ, ∀ f g : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ), (∀ n, (qExpansion 1 ⇑g).coeff n =
        (qExpansion 1 ⇑f).coeff (p * n) + if p ∣ n then (p : ℂ) ^ (k - 1) * (qExpansion 1 ⇑f).coeff (n / p) else 0) →
      period k g m = ∑ j ∈ Finset.range (k - 1), (c j : ℂ) * period k f j := by
  choose! d hd using (show ∀ b : ℕ, b < p → ∃ c : ℕ → ℤ, ∀ f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ),
      (p : ℂ)⁻¹ * (∫ y in Set.Ioi (0 : ℝ),
        f (ofComplex ((Complex.I * (y : ℂ) + b) / p)) *
          (Complex.I * (y : ℂ)) ^ m * Complex.I) =
        ∑ j ∈ Finset.range (k - 1), (c j : ℂ) * period k f j
        from fun b hb => hs k hk he p hp b hb m hm)
  refine ⟨fun j => (if j = m then (p : ℤ) ^ (k - 2 - m) else 0) +
    ∑ b ∈ Finset.range p, d b j, fun f g hg => ?_⟩
  rw [transform_period hk hp f g hg m hm]
  simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · have hmem : m ∈ Finset.range (k - 1) := Finset.mem_range.mpr (by omega)
    simp [apply_ite, ite_mul, hmem]
  · simp only [Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.range (k - 1))]
    exact Finset.sum_congr rfl (fun b hb => hd b (Finset.mem_range.mp hb) f)

lemma conjugate_period {k : ℕ} (f g : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ))
    (hg : ∀ z : ℍ, g z = conj (f (ofComplex (-conj (z : ℂ))))) (j : ℕ) :
    conj (period k g j) = (-1 : ℂ) ^ (j + 1) * period k f j := by
  unfold period
  rw [← integral_conj, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy' : 0 < (Complex.I * (y : ℂ)).im := by simpa using Set.mem_Ioi.mp hy
  dsimp only
  rw [hg]
  simp only [ofComplex_apply_of_im_pos hy', UpperHalfPlane.coe_mk, map_mul, map_pow,
    Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg, starRingEnd_self_apply]
  rw [neg_eq_neg_one_mul (Complex.I * (y : ℂ)), mul_pow, pow_succ]
  ring

/- Average the original identity with the relation from the conjugate form. -/
lemma parity_of_sign (m N : ℕ) (L : ℂ) (w : ℕ → ℂ)
    (h : L = ∑ j ∈ Finset.range N, w j)
    (h' : (-1 : ℂ) ^ (m + 1) * L =
      ∑ j ∈ Finset.range N, (-1 : ℂ) ^ (j + 1) * w j) :
    L = ∑ j ∈ Finset.range N, if j % 2 = m % 2 then w j else 0 := by
  have hs : (-1 : ℂ) ^ (m + 1) * ((-1) ^ (m + 1) * L) = L := by
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [two_mul]
  nth_rw 2 [← hs]
  rw [h', h, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, ← pow_add]
  by_cases he : j % 2 = m % 2
  · have he' : Even (m + 1 + (j + 1)) := Nat.even_iff.mpr (by omega)
    rw [if_pos he, he'.neg_pow, one_pow, one_mul, two_mul]
  · have he' : Odd (m + 1 + (j + 1)) := Nat.odd_iff.mpr (by omega)
    rw [if_neg he, he'.neg_pow, one_pow, neg_one_mul, add_neg_cancel, mul_zero]

lemma action (hs : H1) {k p : ℕ} (hk : 12 ≤ k) (he : Even k) (hp : p.Prime)
    (f g : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) (hg : ∀ n, (qExpansion 1 ⇑g).coeff n =
      (qExpansion 1 ⇑f).coeff (p * n) + if p ∣ n then (p : ℂ) ^ (k - 1) * (qExpansion 1 ⇑f).coeff (n / p) else 0)
    (m : ℕ) (hm : m ≤ k - 2) :
    ∃ c : ℕ → ℤ, period k g m = ∑ j ∈ Finset.range (k - 1),
      if j % 2 = m % 2 then (c j : ℂ) * period k f j else 0 := by
  obtain ⟨c, hc⟩ := raw_action hs hk he hp m hm
  obtain ⟨F, hF, eF⟩ := reflect_exists he f
  obtain ⟨G, hG, eG⟩ := reflect_exists he g
  have heq : ∀ n, (qExpansion 1 ⇑G).coeff n =
      (qExpansion 1 ⇑F).coeff (p * n) + if p ∣ n then (p : ℂ) ^ (k - 1) * (qExpansion 1 ⇑F).coeff (n / p) else 0 := by
    intro n
    by_cases h : p ∣ n <;> simp [eF, eG, hg, h]
  refine ⟨c, parity_of_sign m (k - 1) (period k g m)
    (fun j => (c j : ℂ) * period k f j) (hc f g hg) ?_⟩
  rw [← conjugate_period g G hG m, hc F G heq, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, map_intCast, conjugate_period f F hF]
  ring
end

/- Finite determination follows from the descending chain of kernels of truncated expansions. -/
lemma qbound (k : ℕ) : ∃ N : ℕ, ∀ f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ), (∀ n < N, (qExpansion 1 ⇑f).coeff n = 0) → f = 0 := by
  let := finiteS k
  let V : ℕ →o (Submodule ℂ (CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)))ᵒᵈ :=
    { toFun := fun N => OrderDual.toDual
        { carrier := {f | ∀ n < N, (qExpansion 1 ⇑f).coeff n = 0}
          zero_mem' := by
            intro n _
            rw [FunLike.coe_zero, qExpansion_zero, map_zero]
          add_mem' := by
            intro f g hf hg n hn
            rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos onePeriod, map_add,
              hf n hn, hg n hn, zero_add]
          smul_mem' := by
            intro c f hf n hn
            rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos onePeriod,
              PowerSeries.coeff_smul, hf n hn, smul_zero] }
      monotone' := by
        intro i j hij f hf n hn
        exact hf n (lt_of_lt_of_le hn hij) }
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes V
  refine ⟨N, fun f hf => qzero f fun n => ?_⟩
  have h : f ∈ (V N).ofDual := hf
  rw [hN (N + n + 1) (by omega)] at h
  exact h n (by omega)

lemma period_mellin {k : ℕ} (hk : 0 < (k : ℤ)) (f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) (m : ℕ) :
    period k f m = Complex.I ^ (m + 1) * ModularForm.Λ hk f (m + 1) := by
  rw [CuspForm.Λ_eq_mellin, mellin, ← integral_const_mul]
  unfold period
  congr 1
  funext y
  rw [add_sub_cancel_right, Complex.cpow_natCast, smul_eq_mul, mul_pow, pow_succ]
  ring

lemma period_add {k : ℕ} (hk : 0 < (k : ℤ)) (f g : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) (m : ℕ) :
    period k (f + g) m = period k f m + period k g m := by
  have conv (w : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) :
      IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((m : ℂ) + 1 - 1) •
        w (ofComplex (Complex.I * t))) (Set.Ioi (0 : ℝ)) :=
    ((CuspForm.isStrongFEPair hk w).hasMellin (m + 1)).1
  simp only [period_mellin hk, CuspForm.Λ_eq_mellin, mellin, FunLike.coe_add,
    Pi.add_apply, smul_add, integral_add (conv f) (conv g), mul_add]

lemma period_scale {k : ℕ} (c : ℂ) (f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) (m : ℕ) :
    period k (c • f) m = c * period k f m := by
  unfold period
  rw [← integral_const_mul]
  congr 1
  funext y
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma width_one : (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty = 1 := by
  rw [Gamma_one_coe_eq_SL, Subgroup.strictWidthInfty_SL2Z]

lemma dirichlet {k : ℕ} (hk : 0 < (k : ℤ)) (f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) (m : ℕ)
    (hm : (k : ℝ) / 2 < m) :
    HasSum (fun n : ℕ => (qExpansion 1 ⇑f).coeff n / (n : ℂ) ^ (m + 1))
      (ModularForm.L hk f (↑m + 1)) := by
  have hs : ((k : ℤ) : ℝ) / 2 + 1 < ((m : ℂ) + 1).re := by
    simpa using hm
  have h := CuspForm.hasSum_L hk f hs
  rw [width_one] at h
  have hpow (n : ℕ) : (n : ℂ) ^ ((m : ℂ) + 1) = (n : ℂ) ^ (m + 1) := by
    rw [← Nat.cast_succ, Complex.cpow_natCast]
  simpa only [Complex.ofReal_one, Complex.one_cpow, one_mul, hpow] using h

lemma algebraic_critical {k : ℕ} (hk : 0 < (k : ℤ)) (f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) (m : ℕ)
    (ha : IsAlgebraic ℚ (period k f m)) :
    IsAlgebraic ℚ (ModularForm.L hk f (↑m + 1) / (Real.pi : ℂ) ^ (m + 1)) := by
  rw [period_mellin hk] at ha
  have hi : IsAlgebraic ℚ Complex.I :=
    IsAlgebraic.of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
  have h := IsAlgebraic.of_mul (mem_nonZeroDivisors_iff_ne_zero.mpr
    (pow_ne_zero _ Complex.I_ne_zero)) (hi.pow _) ha
  have htwo : IsAlgebraic ℚ (2 : ℂ) := by simpa using (isAlgebraic_natCast (R := ℚ) (A := ℂ) 2)
  suffices he : ModularForm.L hk f (↑m + 1) / (Real.pi : ℂ) ^ (m + 1) =
      ModularForm.Λ hk f (↑m + 1) * (2 ^ (m + 1) * (m.factorial : ℂ)⁻¹) by
    rw [he]
    exact h.mul ((htwo.pow (m + 1)).mul (isAlgebraic_natCast m.factorial).inv)
  rw [ModularForm.L, Complex.Gammaℂ_def, Complex.cpow_neg, Complex.Gamma_nat_eq_factorial,
    show (2 * (Real.pi : ℂ)) ^ ((m : ℂ) + 1) = (2 * (Real.pi : ℂ)) ^ (m + 1) by
      rw [← Nat.cast_succ, Complex.cpow_natCast], mul_pow]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/- Inside a minimal nonzero stable space, each nonzero eigenspace is the whole space. -/
lemma simultaneous {F M ι : Type} [Field F] [IsAlgClosed F] [AddCommGroup M]
    [Module F M] [FiniteDimensional F M] [Nontrivial M] (T : ι → Module.End F M)
    (comm : ∀ i j x, T i (T j x) = T j (T i x)) :
    ∃ x : M, x ≠ 0 ∧ ∀ i, ∃ c : F, T i x = c • x := by
  let P (W : Submodule F M) := W ≠ ⊥ ∧ ∀ i, ∀ x ∈ W, T i x ∈ W
  obtain ⟨W, ⟨hne, hW⟩, hmin⟩ := exists_minimal_of_wellFoundedLT P
    ⟨⊤, top_ne_bot, fun _ _ _ => Submodule.mem_top⟩
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨x, hx, hx0⟩ := W.ne_bot_iff.mp hne
  refine ⟨x, hx0, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((T i).restrict (hW i))
  obtain ⟨y, hy⟩ := hc.exists_hasEigenvector
  have hy' : T i y = c • (y : M) :=
    congrArg (fun t : W => (t : M)) hy.apply_eq_smul
  have hE : P (W ⊓ (T i).eigenspace c) := by
    constructor
    · exact (Submodule.ne_bot_iff _).mpr ⟨y, ⟨y.property, Module.End.mem_eigenspace_iff.mpr hy'⟩,
        fun h => hy.2 (Subtype.ext h)⟩
    · intro j z hz
      refine ⟨hW j z hz.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
      rw [comm, Module.End.mem_eigenspace_iff.mp hz.2, map_smul]
  exact ⟨c, Module.End.mem_eigenspace_iff.mp ((hmin hE inf_le_left hx).2)⟩

lemma prime_comm {F : Type} [Field F] (k : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (u : ℕ → F) (n : ℕ) :
    let T (r : ℕ) (x : ℕ → F) (i : ℕ) :=
      x (r * i) + if r ∣ i then (r : F) ^ (k - 1) * x (i / r) else 0
    T p (T q u) n = T q (T p u) n := by
  intro T
  by_cases he : p = q
  · rw [he]
  have hqp : ¬ q ∣ p := fun h => he ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  have hpq : ¬ p ∣ q := fun h => he ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have ha (h : p ∣ n) : q ∣ n / p ↔ q ∣ n := by
    conv => rhs; rw [← Nat.mul_div_cancel' h]
    simp [hq.dvd_mul, hqp]
  have hb (h : q ∣ n) : p ∣ n / q ↔ p ∣ n := by
    conv => rhs; rw [← Nat.mul_div_cancel' h]
    simp [hp.dvd_mul, hpq]
  by_cases h : p ∣ n <;> by_cases h' : q ∣ n
  · simp only [T, hp.dvd_mul, hq.dvd_mul, hpq, hqp, false_or, if_true, h, h', ha h, hb h',
      Nat.mul_div_assoc _ h, Nat.mul_div_assoc _ h', Nat.div_div_eq_div_mul,
      mul_comm q p, mul_left_comm q p]
    ring
  · simp [T, hp.dvd_mul, hq.dvd_mul, hpq, hqp, h, h', ha h, Nat.mul_div_assoc _ h,
      mul_left_comm q p]
  · simp [T, hp.dvd_mul, hq.dvd_mul, hpq, hqp, h, h', hb h', Nat.mul_div_assoc _ h',
      mul_left_comm q p]
  · simp [T, hp.dvd_mul, hq.dvd_mul, hpq, hqp, h, h', mul_left_comm q p]

lemma first_ne_zero {F : Type} [Field F] (k : ℕ) (u : ℕ → F)
    (h0 : u 0 = 0) (hne : u ≠ 0)
    (h : ∀ p : ℕ, p.Prime → ∃ c : F, ∀ n : ℕ,
      u (p * n) + (if p ∣ n then (p : F) ^ (k - 1) * u (n / p) else 0) = c * u n) :
    u 1 ≠ 0 := by
  intro h1
  apply hne
  funext n
  change u n = 0
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact hn ▸ h0
    by_cases ho : n = 1
    · exact ho ▸ h1
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd ho
    obtain ⟨c, hc⟩ := h p hp
    have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
    have hlt' := lt_of_le_of_lt (Nat.div_le_self (n / p) p) hlt
    simpa only [Nat.mul_div_cancel' hpn, ih _ hlt, ih _ hlt', mul_zero, ite_self,
      add_zero] using hc (n / p)

lemma normalized {F : Type} [Field F] [IsAlgClosed F] (k : ℕ)
    (V : Submodule F (ℕ → F)) [FiniteDimensional F V]
    (hne : V ≠ ⊥) (h0 : ∀ u ∈ V, u 0 = 0)
    (stable : ∀ p : ℕ, p.Prime → ∀ u ∈ V,
      (fun n => u (p * n) + if p ∣ n then (p : F) ^ (k - 1) * u (n / p) else 0) ∈ V) :
    ∃ u ∈ V, u 1 = 1 ∧ ∀ p : ℕ, p.Prime → ∀ n : ℕ,
      u (p * n) + (if p ∣ n then (p : F) ^ (k - 1) * u (n / p) else 0) = u p * u n := by
  let T (p : ℕ) : Module.End F (ℕ → F) :=
    { toFun := fun u n => u (p * n) + if p ∣ n then (p : F) ^ (k - 1) * u (n / p) else 0
      map_add' := by
        intro u v
        funext n
        simp only [Pi.add_apply]
        split <;> ring
      map_smul' := by
        intro c u
        funext n
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        split <;> ring }
  let R (p : Nat.Primes) : Module.End F V := (T p).restrict (stable p p.property)
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨x, hx, h⟩ := simultaneous R (fun p q u =>
    Subtype.ext (funext (prime_comm k p.property q.property (u : ℕ → F))))
  have ev : ∀ p : ℕ, p.Prime → ∃ c : F, ∀ n : ℕ,
      x.val (p * n) + (if p ∣ n then (p : F) ^ (k - 1) * x.val (n / p) else 0) = c * x.val n := by
    intro p hp
    obtain ⟨c, hc⟩ := h ⟨p, hp⟩
    exact ⟨c, fun n => congrArg (fun t : V => t.val n) hc⟩
  have h1 := first_ne_zero k x.val (h0 _ x.property) (fun h => hx (Subtype.ext h)) ev
  let y := (x.val 1)⁻¹ • x.val
  have hy : y 1 = 1 := inv_mul_cancel₀ h1
  refine ⟨y, V.smul_mem _ x.property, hy, fun p hp => ?_⟩
  obtain ⟨c, hc⟩ := ev p hp
  have he : T p y = c • y := by
    have ex : T p x.val = c • x.val := funext hc
    unfold y
    rw [map_smul, ex, smul_comm]
  have ec : y p = c := by
    have he1 : y (p * 1) + (if p ∣ 1 then (p : F) ^ (k - 1) * y (1 / p) else 0) =
        c * y 1 := congrFun he 1
    simpa [hp.not_dvd_one, hy] using he1
  rw [ec]
  exact fun n => congrFun he n

lemma preserve (hs : H1) {k : ℕ} (hk : 12 ≤ k) (he : Even k)
    (b p : ℕ) (hp : p.Prime) (f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ))
    (hf : ∀ j : ℕ, j ≤ k - 2 → j % 2 = b → IsAlgebraic ℚ (period k f j)) :
    ∃ g : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ),
      (∀ n : ℕ, (qExpansion 1 ⇑g).coeff n =
        (qExpansion 1 ⇑f).coeff (p * n) + if p ∣ n then
          (p : ℂ) ^ (k - 1) * (qExpansion 1 ⇑f).coeff (n / p) else 0) ∧
      ∀ m : ℕ, m ≤ k - 2 → m % 2 = b → IsAlgebraic ℚ (period k g m) := by
  obtain ⟨g, hg, _⟩ := hecke_exists hk hp f
  refine ⟨g, hg, fun m hm hmb => ?_⟩
  obtain ⟨c, hc⟩ := action hs hk he hp f g hg m hm
  rw [hc, ← mem_algebraicClosure_iff]
  apply Subalgebra.sum_mem
  intro j hj
  apply mem_algebraicClosure_iff.mpr
  split
  · rename_i hjm
    exact (isAlgebraic_intCast _).mul (hf j (by have := Finset.mem_range.mp hj; omega)
      (hjm.trans hmb))
  · exact isAlgebraic_zero

lemma finiteSequences {k : ℕ}
    (V : Submodule (algebraicClosure ℚ ℂ) (ℕ → (algebraicClosure ℚ ℂ)))
    (realize : ∀ u ∈ V, ∃ f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ), ∀ n : ℕ, (u n : ℂ) = (qExpansion 1 ⇑f).coeff n) :
    FiniteDimensional (algebraicClosure ℚ ℂ) V := by
  obtain ⟨N, hN⟩ := qbound k
  let F : V →ₗ[(algebraicClosure ℚ ℂ)] (Fin N → (algebraicClosure ℚ ℂ)) :=
    { toFun := fun u i => u.val i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective F
  apply (injective_iff_map_eq_zero F).mpr
  intro x hx
  obtain ⟨f, hf⟩ := realize x.val x.property
  have h : f = 0 := by
    apply hN
    intro n hn
    have hz : x.val n = 0 := congrFun hx ⟨n, hn⟩
    rw [← hf, hz]
    rfl
  apply Subtype.ext
  funext n
  apply Subtype.ext
  change (x.val n : ℂ) = 0
  rw [hf, h, FunLike.coe_zero, qExpansion_zero, map_zero]

/- Work over the algebraic numbers. Finite determination lets us descend the dimension bound without choosing a rational basis of cusp forms. -/
set_option maxHeartbeats 800000 in
lemma isolate (hs : H1) {k : ℕ} (hk : 12 ≤ k) (he : Even k) (b : ℕ)
    (f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) (hf : f ≠ 0) (ha : ∀ n : ℕ, IsAlgebraic ℚ ((qExpansion 1 ⇑f).coeff n))
    (hb : ∀ j : ℕ, j ≤ k - 2 → j % 2 = b → IsAlgebraic ℚ (period k f j)) :
    ∃ g : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ), (qExpansion 1 ⇑g).coeff 1 = 1 ∧
      (∀ n : ℕ, IsAlgebraic ℚ ((qExpansion 1 ⇑g).coeff n)) ∧
      (∀ p : ℕ, p.Prime → ∀ n : ℕ, (qExpansion 1 ⇑g).coeff (p * n) +
        (if p ∣ n then (p : ℂ) ^ (k - 1) * (qExpansion 1 ⇑g).coeff (n / p) else 0) =
          (qExpansion 1 ⇑g).coeff p * (qExpansion 1 ⇑g).coeff n) ∧
      ∀ j : ℕ, j ≤ k - 2 → j % 2 = b → IsAlgebraic ℚ (period k g j) := by
  let : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgClosure ℚ ℂ
  let : IsAlgClosed (algebraicClosure ℚ ℂ) := IsAlgClosure.isAlgClosed ℚ
  let V : Submodule (algebraicClosure ℚ ℂ) (ℕ → (algebraicClosure ℚ ℂ)) :=
    { carrier := {u | ∃ g : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ), (∀ n : ℕ, (u n : ℂ) = (qExpansion 1 ⇑g).coeff n) ∧
        ∀ j : ℕ, j ≤ k - 2 → j % 2 = b → IsAlgebraic ℚ (period k g j)}
      zero_mem' := by
        refine ⟨0, fun n => ?_, fun j _ _ => ?_⟩
        · rw [FunLike.coe_zero, qExpansion_zero, map_zero]
          rfl
        · simp [period, isAlgebraic_zero]
      add_mem' := by
        rintro u v ⟨g, hg, ag⟩ ⟨w, hw, aw⟩
        refine ⟨g + w, fun n => ?_, fun j hj jb => ?_⟩
        · rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos onePeriod, map_add,
            ← hg, ← hw]
          rfl
        · rw [period_add (by omega)]
          exact (ag j hj jb).add (aw j hj jb)
      smul_mem' := by
        rintro c u ⟨g, hg, ag⟩
        refine ⟨(c : ℂ) • g, fun n => ?_, fun j hj jb => ?_⟩
        · rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos onePeriod,
            PowerSeries.coeff_smul, ← hg]
          rfl
        · rw [period_scale]
          exact (mem_algebraicClosure_iff.mp c.property).mul (ag j hj jb) }
  have hV : V ≠ ⊥ := by
    let x : ℕ → (algebraicClosure ℚ ℂ) := fun n => ⟨(qExpansion 1 ⇑f).coeff n, mem_algebraicClosure_iff.mpr (ha n)⟩
    refine V.ne_bot_iff.mpr ⟨x, ⟨f, fun _ => rfl, hb⟩, fun hz => hf (qzero f fun n => ?_)⟩
    exact congrArg (fun t : (algebraicClosure ℚ ℂ) => (t : ℂ)) (congrFun hz n)
  have : FiniteDimensional (algebraicClosure ℚ ℂ) V := finiteSequences (k := k) V (by
    rintro u ⟨g, hg, _⟩
    exact ⟨g, hg⟩)
  have h0 : ∀ u ∈ V, u 0 = 0 := by
    rintro u ⟨g, hg, _⟩
    apply Subtype.ext
    exact (hg 0).trans (CuspFormClass.qExpansion_coeff_zero g one_pos onePeriod)
  have stable : ∀ p : ℕ, p.Prime → ∀ u ∈ V,
      (fun n => u (p * n) + if p ∣ n then (p : (algebraicClosure ℚ ℂ)) ^ (k - 1) * u (n / p) else 0) ∈ V := by
    rintro p hp u ⟨g, hg, ag⟩
    obtain ⟨w, hw, aw⟩ := preserve hs hk he b p hp g ag
    refine ⟨w, fun n => ?_, aw⟩
    rw [hw, ← hg, ← hg]
    by_cases hpn : p ∣ n <;> simp [hpn]
  obtain ⟨u, ⟨g, hg, ag⟩, hu, eu⟩ := normalized k V hV h0 stable
  refine ⟨g, ?_, fun n => ?_, fun p hp n => ?_, ag⟩
  · rw [← hg, hu]
    rfl
  · rw [← hg]
    exact mem_algebraicClosure_iff.mp (u n).property
  · have herr := congrArg (fun x : (algebraicClosure ℚ ℂ) => (x : ℂ)) (eu p hp n)
    simp only [← hg]
    by_cases hpn : p ∣ n <;> simpa [hpn] using herr

open Filter Topology

/-- Discarding multiples of one prime preserves a hypothetical zero sum.
The first reindexing puts the correction term back on the original series. -/
lemma omit_prime (p : ℕ) (hp : p.Prime) (u : ℕ → ℂ) (hu : HasSum u 0) (x y : ℂ)
    (hr : ∀ n, u (p * n) = x * u n - if p ∣ n then y * u (n / p) else 0) :
    HasSum (fun n => if p ∣ n then 0 else u n) 0 := by
  let v (n : ℕ) := if p ∣ n then u (n / p) else 0
  have inj : Function.Injective (fun n => p * n) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left hp.pos h
  have hv : HasSum v 0 := by
    apply (inj.hasSum_iff ?_).mp
    · simpa [Function.comp_def, v, Nat.mul_div_cancel_left _ hp.pos] using hu
    · intro n hn
      exact if_neg (show ¬p ∣ n from fun ⟨d, hd⟩ => hn ⟨d, hd.symm⟩)
  let w (n : ℕ) := if p ∣ n then u n else 0
  have hw : HasSum w 0 := by
    apply (inj.hasSum_iff ?_).mp
    · have he : w ∘ (fun n => p * n) = fun n => x * u n - y * v n := by
        funext n
        simp [w, hr, v, mul_ite]
      rw [he]
      simpa using (hu.mul_left x).sub (hv.mul_left y)
    · intro n hn
      exact if_neg (show ¬p ∣ n from fun ⟨d, hd⟩ => hn ⟨d, hd.symm⟩)
  have he : (fun n => if p ∣ n then 0 else u n) = fun n => u n - w n := by
    funext n
    by_cases h : p ∣ n <;> simp [w, h]
  rw [he]
  simpa using hu.sub hw

lemma sift_nonzero (u : ℕ → ℂ) (hu : Summable u) (h1 : u 1 = 1)
    (recurrence : ∀ p : ℕ, p.Prime → ∃ x y : ℂ, ∀ n,
      u (p * n) = x * u n - if p ∣ n then y * u (n / p) else 0) :
    (∑' n, u n) ≠ 0 := by
  classical
  intro hz
  let P (N n : ℕ) := ∀ q < N, Nat.Prime q → ¬ q ∣ n
  let f (N n : ℕ) := if P N n then u n else 0
  have zeroes (N : ℕ) : HasSum (f N) 0 := by
    induction N with
    | zero =>
      simpa [f, P, hz] using hu.hasSum
    | succ N ih =>
      have hs (n : ℕ) : P (N + 1) n ↔ P N n ∧ (N.Prime → ¬N ∣ n) := by
        constructor
        · exact fun h => ⟨fun q hq => h q (by omega), h N (by omega)⟩
        · rintro ⟨h, h'⟩ q hq
          rcases Nat.lt_succ_iff_lt_or_eq.mp hq with lt | rfl
          · exact h q lt
          · exact h'
      by_cases hp : N.Prime
      · have hn (n : ℕ) : P N (N * n) ↔ P N n := by
          constructor
          · exact fun h q hq hpr hd => h q hq hpr (dvd_mul_of_dvd_right hd _)
          · intro h q hq hpr hd
            rcases hpr.dvd_mul.mp hd with hd | hd
            · exact hq.ne ((Nat.prime_dvd_prime_iff_eq hpr hp).mp hd)
            · exact h q hq hpr hd
        have he : f (N + 1) = fun n => if N ∣ n then 0 else f N n := by
          funext n
          by_cases hd : N ∣ n <;> simp [f, hs, hp, hd]
        obtain ⟨x, y, hr⟩ := recurrence N hp
        rw [he]
        apply omit_prime N hp _ ih x y
        intro n
        by_cases hd : N ∣ n
        · have hd' : P N n ↔ P N (n / N) := by
            simpa only [Nat.mul_div_cancel' hd] using hn (n / N)
          by_cases ht : P N n <;> simp [f, hn n, hr n, hd, ht, ← hd']
        · by_cases ht : P N n <;> simp [f, hn n, hr n, hd, ht]
      · have he : f (N + 1) = f N := by
          funext n
          simp [f, hs, hp]
        rwa [he]
  let g (n : ℕ) : ℂ := if n = 1 then 1 else 0
  have lim : Tendsto (fun N => ∑' n, f N n) atTop (𝓝 (∑' n, g n)) := by
    refine tendsto_tsum_of_dominated_convergence hu.norm ?_ ?_
    · intro n
      apply tendsto_const_nhds.congr'
      by_cases h : n = 1
      · subst n
        have ho (N : ℕ) : P N 1 := fun _ _ hq => hq.not_dvd_one
        exact Eventually.of_forall fun N => by simp [f, ho, g, h1]
      · obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd h
        filter_upwards [eventually_ge_atTop (q + 1)] with N hN
        have ho : ¬P N n := fun he => he q hN hq hd
        simp [f, ho, g, h]
    · exact Eventually.of_forall fun N n => by
        by_cases h : P N n <;> simp [f, h]
  have hlim : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have hg : ∑' n, g n = 1 := by simp [g]
    rw [hg] at lim
    exact lim.congr' (Eventually.of_forall fun n => (zeroes n).tsum_eq)
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)

lemma normalized_nonzero (k s : ℕ) (a : ℕ → ℂ) (ha : a 1 = 1)
    (he : ∀ p : ℕ, p.Prime → ∀ n : ℕ, a (p * n) +
      (if p ∣ n then (p : ℂ) ^ (k - 1) * a (n / p) else 0) = a p * a n)
    (hs : Summable (fun n : ℕ => a n / (n : ℂ) ^ s)) :
    (∑' n : ℕ, a n / (n : ℂ) ^ s) ≠ 0 := by
  apply sift_nonzero _ hs (by simp [ha])
  intro p hp
  refine ⟨a p / (p : ℂ) ^ s, (p : ℂ) ^ (k - 1) / ((p : ℂ) ^ s * (p : ℂ) ^ s), ?_⟩
  intro n
  rw [eq_sub_of_add_eq (he p hp n), Nat.cast_mul, mul_pow, sub_div, div_mul_div_comm]
  congr 1
  by_cases hd : p ∣ n
  · have hd' : (p : ℂ) ^ s * ((n / p : ℕ) : ℂ) ^ s = (n : ℂ) ^ s := by
      rw [← mul_pow, ← Nat.cast_mul, Nat.mul_div_cancel' hd]
    rw [if_pos hd, if_pos hd, div_mul_div_comm, mul_assoc, hd']
  · rw [if_neg hd, if_neg hd, zero_div]

/- An integral module containing one and preserved by the prime coefficients contains the full coefficient ring by the Hecke recurrence. -/
lemma coeff_order {k : ℕ} (a : ℕ → ℂ) (ha0 : a 0 = 0) (ha1 : a 1 = 1)
    (hrec : ∀ p : ℕ, p.Prime → ∀ n, a (p * n) +
      (if p ∣ n then (p : ℂ) ^ (k - 1) * a (n / p) else 0) = a p * a n)
    (v : Fin (k / 2) → ℂ) (h1 : (1 : ℂ) ∈ Submodule.span ℤ (Set.range v))
    (hv : ∀ p : ℕ, p.Prime → ∀ i, a p * v i ∈ Submodule.span ℤ (Set.range v)) :
    (Algebra.adjoin ℤ (Set.range a)).toSubmodule.FG ∧
      Module.finrank ℤ (Algebra.adjoin ℤ (Set.range a)).toSubmodule ≤ k / 2 := by
  classical
  let W := Submodule.span ℤ (Set.range v)
  have hW : W.FG := Submodule.fg_span (Set.finite_range v)
  have hP (p : ℕ) (hp : p.Prime) (w : ℂ) (hw : w ∈ W) : a p * w ∈ W := by
    induction hw using Submodule.span_induction with
    | mem y h =>
      obtain ⟨i, rfl⟩ := h
      exact hv p hp i
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact W.add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact W.smul_mem c hx
  have hA (n : ℕ) (w : ℂ) (hw : w ∈ W) : a n * w ∈ W := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · simp [hn, ha0]
      by_cases ho : n = 1
      · simpa [ho, ha1] using hw
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd ho
      have ht := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
      have he := eq_sub_of_add_eq (hrec p hp (n / p))
      rw [Nat.mul_div_cancel' hd] at he
      rw [he, sub_mul, mul_assoc]
      apply W.sub_mem (hP p hp _ (ih _ ht))
      split
      · rw [mul_assoc]
        have ht' := lt_of_le_of_lt (Nat.div_le_self (n / p) p) ht
        simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast] using
          W.smul_mem ((p : ℤ) ^ (k - 1)) (ih _ ht')
      · simp
  have hB : (Algebra.adjoin ℤ (Set.range a)).toSubmodule ≤ W := by
    intro x hx
    change x ∈ Algebra.adjoin ℤ (Set.range a) at hx
    suffices he : ∀ w ∈ W, x * w ∈ W by simpa using he 1 h1
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨n, rfl⟩ := hx; exact hA n
    | algebraMap c =>
      intro w hw
      simpa [zsmul_eq_mul] using W.smul_mem c hw
    | add x y _ _ hx hy =>
      intro w hw
      rw [add_mul]
      exact W.add_mem (hx w hw) (hy w hw)
    | mul x y _ _ hx hy =>
      intro w hw
      rw [mul_assoc]
      exact hx _ (hy w hw)
  have : Module.Finite ℤ W := Module.Finite.iff_fg.mpr hW
  refine ⟨hW.of_le hB, (Submodule.finrank_mono hB).trans ?_⟩
  apply (finrank_span_le_card (R := ℤ) (Set.range v)).trans
  simpa using (Finset.card_image_le (f := v) (s := Finset.univ))

lemma endpoint_ne {k : ℕ} (hp : 0 < (k : ℤ)) (g : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ))
    (hg : (qExpansion 1 ⇑g).coeff 1 = 1)
    (hrec : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (qExpansion 1 ⇑g).coeff (p * n) +
      (if p ∣ n then (p : ℂ) ^ (k - 1) * (qExpansion 1 ⇑g).coeff (n / p) else 0) = (qExpansion 1 ⇑g).coeff p * (qExpansion 1 ⇑g).coeff n)
    (m : ℕ) (hm : (k : ℝ) / 2 < m) :
    ModularForm.L hp g (↑m + 1) ≠ 0 ∧ period k g m ≠ 0 := by
  have hs := dirichlet hp g m hm
  have hz : ModularForm.L hp g (↑m + 1) ≠ 0 := by
    rw [← hs.tsum_eq]
    exact normalized_nonzero k (m + 1) (fun n => (qExpansion 1 ⇑g).coeff n) hg hrec hs.summable
  refine ⟨hz, ?_⟩
  rw [period_mellin hp]
  apply mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
  intro h
  apply hz
  rw [ModularForm.L, h, zero_mul]

/- Normalize the periods of one parity by a nonzero period. Their integral span has at most k/2 generators and is preserved by each prime eigenvalue. -/
lemma periods_order (hs : H1) {k : ℕ} (hk : 12 ≤ k) (he : Even k) (g : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ))
    (hg : (qExpansion 1 ⇑g).coeff 1 = 1)
    (hr : ∀ p : ℕ, p.Prime → ∀ n, (qExpansion 1 ⇑g).coeff (p * n) +
      (if p ∣ n then (p : ℂ) ^ (k - 1) * (qExpansion 1 ⇑g).coeff (n / p) else 0) = (qExpansion 1 ⇑g).coeff p * (qExpansion 1 ⇑g).coeff n)
    (m : ℕ) (hm : m ≤ k - 2) (hne : period k g m ≠ 0) :
    let R := Algebra.adjoin ℤ (Set.range fun n => (qExpansion 1 ⇑g).coeff n)
    R.toSubmodule.FG ∧ Module.finrank ℤ R.toSubmodule ≤ k / 2 := by
  let v (i : Fin (k / 2)) :=
    if 2 * i.val + m % 2 ≤ k - 2 then period k g (2 * i.val + m % 2) / period k g m else 0
  let W := Submodule.span ℤ (Set.range v)
  have hmem (j : ℕ) (hj : j ≤ k - 2) (hb : j % 2 = m % 2) :
      period k g j / period k g m ∈ W := by
    have hj' : j / 2 < k / 2 := by omega
    apply Submodule.mem_span_of_mem
    exact ⟨⟨j / 2, hj'⟩, by simp [v, show 2 * (j / 2) + m % 2 = j by omega, hj]⟩
  have h1 : (1 : ℂ) ∈ W := by simpa [hne] using hmem m hm rfl
  apply coeff_order (k := k) (fun n => (qExpansion 1 ⇑g).coeff n)
    (CuspFormClass.qExpansion_coeff_zero g one_pos onePeriod) hg hr v h1
  intro p hp i
  dsimp only [v]
  split
  · rename_i hi
    let j := 2 * i.val + m % 2
    have hcoeff (n : ℕ) : (qExpansion 1 ⇑((qExpansion 1 ⇑g).coeff p • g)).coeff n =
        (qExpansion 1 ⇑g).coeff (p * n) + if p ∣ n then (p : ℂ) ^ (k - 1) * (qExpansion 1 ⇑g).coeff (n / p) else 0 := by
      rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos onePeriod,
        PowerSeries.coeff_smul, smul_eq_mul, hr p hp]
    obtain ⟨c, hc⟩ := action hs hk he hp _ _ hcoeff j hi
    rw [period_scale] at hc
    rw [← mul_div_assoc, hc, Finset.sum_div]
    apply W.sum_mem
    intro l hl
    split
    · rename_i hh
      have hl' : l ≤ k - 2 := by have := Finset.mem_range.mp hl; omega
      rw [mul_div_assoc, ← zsmul_eq_mul]
      exact W.smul_mem _ (hmem l hl' (by unfold j at hh; omega))
    · rw [zero_div]
      exact W.zero_mem
  · rw [mul_zero]
    exact W.zero_mem

/- Use the rightmost critical point of the specified parity, where the series converges absolutely. -/
lemma vanish (ht : H1) (hx : H2) {k : ℕ} (hk : 12 ≤ k) (he : Even k)
    (f : CuspForm (↑(Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) (ha : ∀ n : ℕ, IsAlgebraic ℚ ((qExpansion 1 ⇑f).coeff n))
    (b : ℕ) (hb : b ≤ 1)
    (halg : ∀ j : ℕ, j ≤ k - 2 → j % 2 = b → IsAlgebraic ℚ (period k f j)) :
    f = 0 := by
  by_contra hf
  obtain ⟨g, hg, _, hrec, hper⟩ := isolate ht hk he b f hf ha halg
  let m := k - 2 - b
  have hp : 0 < (k : ℤ) := by omega
  have hm : (k : ℝ) / 2 < m := by
    have hl : k < 2 * m := by omega
    linarith [show (k : ℝ) < 2 * m from by exact_mod_cast hl]
  have hmb : m % 2 = b := by rw [Nat.even_iff] at he; omega
  have hc := algebraic_critical hp g m (hper m (by omega) hmb)
  have hs := dirichlet hp g m hm
  obtain ⟨hz, hne⟩ := endpoint_ne hp g hg hrec m hm
  have hR := periods_order ht hk he g hg hrec m (by omega) hne
  have hpi : (Real.pi : ℂ) ^ (m + 1) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  apply hx k hk he g hg hR hrec (m + 1) (by omega) _ hc (div_ne_zero hz hpi)
  rwa [div_mul_cancel₀ _ hpi]

theorem main : H1 → H2 → type_of% @OMA.S_kohnen_period_conjecture_modular_forms.main := by
  intro ht hx k _ he f ha
  by_cases hk : k < 12
  · exact ⟨fun _ => small hk f, fun _ => small hk f⟩
  constructor
  · exact fun h => vanish ht hx (le_of_not_gt hk) he f ha 0 (by decide)
      (fun j hj h0 => h j hj (Nat.even_iff.mpr h0))
  · exact fun h => vanish ht hx (le_of_not_gt hk) he f ha 1 (by decide)
      (fun j hj h1 => h j hj (Nat.odd_iff.mpr h1))
end OMA.R_kohnen_period_conjecture_modular_forms_R1
