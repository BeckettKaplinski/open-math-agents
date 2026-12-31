import OMAStatements.S_mo_405458

/-!
# Multiplicative closure and conjugation-symmetry reduction for period-ring automorphisms

Source: https://mathoverflow.net/questions/405458

Splits `mo-405458` into two hypotheses:
* `H1`: real periods (`∃ d, RealDegreeLE d x`) are closed under addition.
* `H2`: every degree-preserving ring automorphism of the period subring fixing `I` is the identity.

Unconditionally proved here:
1. `RealDegreeLE` holds for `0` and `1`, is invariant under negation, is monotone in `d`, and is
   closed under multiplication (`RealDegreeLE d₁ x → RealDegreeLE d₂ y → RealDegreeLE (d₁ + d₂) (x * y)`)
   via polynomial variable renaming and product Lebesgue measure on `Fin (n₁ + n₂) → ℝ`.
2. Combining multiplicative closure with `H1` constructs the period subring `P : Subring ℂ`,
   shows `Complex.I ∈ P`, and constructs the degree-preserving complex conjugation automorphism
   on `P`.
3. Every degree-preserving `σ : P ≃+* P` sends `I` to `I` or `-I`; twisting by conjugation in the
   second case reduces `σ = id ∨ σ = star` to `H2`.
-/

namespace OMA.R_mo_405458_R1

open MeasureTheory OMA.S_mo_405458
open scoped ENNReal

private lemma realDegreeLE_mono {d₁ d₂ : ℕ} {x : ℝ} (hle : d₁ ≤ d₂) (hx : RealDegreeLE d₁ x) :
    RealDegreeLE d₂ x := by
  rcases hx with rfl | ⟨n, s, hn, hnd, halg, hmeas, hfin, hvol⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨n, s, hn, le_trans hnd hle, halg, hmeas, hfin, hvol⟩

private lemma realDegreeLE_zero (d : ℕ) : RealDegreeLE d 0 :=
  Or.inl rfl

private lemma realDegreeLE_neg {d : ℕ} {x : ℝ} (hx : RealDegreeLE d x) :
    RealDegreeLE d (-x) := by
  rcases hx with rfl | ⟨n, s, hn, hnd, halg, hmeas, hfin, hvol⟩
  · exact Or.inl (by simp)
  · exact Or.inr ⟨n, s, hn, hnd, halg, hmeas, hfin, by rw [abs_neg]; exact hvol⟩

private lemma realDegreeLE_one : RealDegreeLE 1 1 := by
  let p₁ : MvPolynomial (Fin 1) ℝ := MvPolynomial.X (0 : Fin 1)
  let p₂ : MvPolynomial (Fin 1) ℝ := 1 - MvPolynomial.X (0 : Fin 1)
  let s : Set (Fin 1 → ℝ) := {x | 0 < p₁.eval x} ∩ {x | 0 < p₂.eval x}
  have hset : s = Set.univ.pi (fun _ : Fin 1 => Set.Ioo (0 : ℝ) 1) := by
    ext x
    simp [s, p₁, p₂, Set.mem_pi, Fin.forall_fin_one, sub_pos]
  have hvol : volume s = 1 := by
    rw [hset, MeasureTheory.volume_pi_pi]
    simp [Real.volume_Ioo]
  refine Or.inr ⟨1, s, Nat.one_pos, le_rfl, ?_, ?_, ?_, ?_⟩
  · refine AlgebraicSemialgebraic.inter ?_ ?_
    · refine AlgebraicSemialgebraic.positive p₁ fun m => ?_
      change IsAlgebraic ℚ ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).coeff m)
      rw [MvPolynomial.coeff_X]
      split_ifs
      · exact isAlgebraic_one
      · exact isAlgebraic_zero
    · refine AlgebraicSemialgebraic.positive p₂ fun m => ?_
      change IsAlgebraic ℚ ((1 - MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).coeff m)
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_X]
      refine IsAlgebraic.sub ?_ ?_
      · split_ifs
        · exact isAlgebraic_one
        · exact isAlgebraic_zero
      · split_ifs
        · exact isAlgebraic_one
        · exact isAlgebraic_zero
  · rw [hset]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  · rw [hvol]
    exact ENNReal.one_lt_top
  · rw [hvol]
    simp

private lemma algSemialg_preimage_comp {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    {s : Set (Fin m → ℝ)} (hs : AlgebraicSemialgebraic m s) :
    AlgebraicSemialgebraic n ((fun z : Fin n → ℝ => z ∘ f) ⁻¹' s) := by
  induction hs with
  | positive p hp =>
    have hpre : (fun z : Fin n → ℝ => z ∘ f) ⁻¹' {x | 0 < p.eval x} =
        {z | 0 < (MvPolynomial.rename f p).eval z} := by
      ext z
      simp [MvPolynomial.eval_rename]
    rw [hpre]
    refine AlgebraicSemialgebraic.positive (MvPolynomial.rename f p) fun d => ?_
    by_cases h : ∃ d' : Fin m →₀ ℕ, Finsupp.mapDomain f d' = d
    · rcases h with ⟨d', rfl⟩
      rw [MvPolynomial.coeff_rename_mapDomain f hf]
      exact hp d'
    · rw [MvPolynomial.coeff_rename_eq_zero f p d (fun u hu => absurd ⟨u, hu⟩ h)]
      exact isAlgebraic_zero
  | inter _ _ ih₁ ih₂ =>
    exact AlgebraicSemialgebraic.inter ih₁ ih₂
  | compl _ ih =>
    exact AlgebraicSemialgebraic.compl ih

private lemma realDegreeLE_mul {d₁ d₂ : ℕ} {x y : ℝ}
    (hx : RealDegreeLE d₁ x) (hy : RealDegreeLE d₂ y) :
    RealDegreeLE (d₁ + d₂) (x * y) := by
  rcases hx with rfl | ⟨n₁, s₁, hn₁, hnd₁, halg₁, hmeas₁, hfin₁, hvol₁⟩
  · exact Or.inl (zero_mul y)
  rcases hy with rfl | ⟨n₂, s₂, hn₂, hnd₂, halg₂, hmeas₂, hfin₂, hvol₂⟩
  · exact Or.inl (mul_zero x)
  let e₁ : (Fin (n₁ + n₂) → ℝ) ≃ᵐ (Fin n₁ ⊕ Fin n₂ → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n₁ ⊕ Fin n₂ => ℝ) finSumFinEquiv.symm
  let e₂ : (Fin n₁ ⊕ Fin n₂ → ℝ) ≃ᵐ ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n₁ ⊕ Fin n₂ => ℝ)
  let e : (Fin (n₁ + n₂) → ℝ) ≃ᵐ ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) := e₁.trans e₂
  have he_apply : ∀ z : Fin (n₁ + n₂) → ℝ,
      e z = (z ∘ Fin.castAdd n₂, z ∘ Fin.natAdd n₁) := by
    intro z
    apply Prod.ext
    · ext i
      change Equiv.piCongrLeft (fun _ : Fin n₁ ⊕ Fin n₂ => ℝ) finSumFinEquiv.symm z (Sum.inl i) =
        z (Fin.castAdd n₂ i)
      rw [Equiv.piCongrLeft_apply_eq_cast]
      simp [finSumFinEquiv]
    · ext j
      change Equiv.piCongrLeft (fun _ : Fin n₁ ⊕ Fin n₂ => ℝ) finSumFinEquiv.symm z (Sum.inr j) =
        z (Fin.natAdd n₁ j)
      rw [Equiv.piCongrLeft_apply_eq_cast]
      simp [finSumFinEquiv]
  have hmp : MeasurePreserving e volume volume := by
    have h1 : MeasurePreserving e₁ volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin n₁ ⊕ Fin n₂ => ℝ) finSumFinEquiv.symm
    have h2 : MeasurePreserving e₂ volume volume :=
      volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n₁ ⊕ Fin n₂ => ℝ)
    exact h2.comp h1
  let s : Set (Fin (n₁ + n₂) → ℝ) := e ⁻¹' (s₁ ×ˢ s₂)
  have hs_eq : s = ((fun z : Fin (n₁ + n₂) → ℝ => z ∘ Fin.castAdd n₂) ⁻¹' s₁) ∩
      ((fun z : Fin (n₁ + n₂) → ℝ => z ∘ Fin.natAdd n₁) ⁻¹' s₂) := by
    ext z
    simp [s, he_apply]
  have hvol_s : volume s = volume s₁ * volume s₂ := by
    rw [show s = e ⁻¹' (s₁ ×ˢ s₂) from rfl]
    rw [hmp.measure_preimage (hmeas₁.prod hmeas₂).nullMeasurableSet]
    rw [Measure.volume_eq_prod]
    exact Measure.prod_prod s₁ s₂
  refine Or.inr ⟨n₁ + n₂, s, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [hs_eq]
    exact AlgebraicSemialgebraic.inter
      (algSemialg_preimage_comp (Fin.castAdd n₂) (Fin.castAdd_injective n₁ n₂) halg₁)
      (algSemialg_preimage_comp (Fin.natAdd n₁) (Fin.natAdd_injective n₂ n₁) halg₂)
  · exact e.measurable (hmeas₁.prod hmeas₂)
  · rw [hvol_s]
    exact ENNReal.mul_lt_top hfin₁ hfin₂
  · rw [hvol_s, ENNReal.toReal_mul, hvol₁, hvol₂, abs_mul]

private lemma degreeLE_iff_re_im (z : ℂ) :
    (∃ d : ℕ, DegreeLE d z) ↔
      (∃ d₁ : ℕ, RealDegreeLE d₁ z.re) ∧ (∃ d₂ : ℕ, RealDegreeLE d₂ z.im) := by
  constructor
  · rintro ⟨d, hre, him⟩
    exact ⟨⟨d, hre⟩, ⟨d, him⟩⟩
  · rintro ⟨⟨d₁, hre⟩, ⟨d₂, him⟩⟩
    exact ⟨max d₁ d₂, realDegreeLE_mono (le_max_left _ _) hre,
      realDegreeLE_mono (le_max_right _ _) him⟩

private lemma degreeLE_star {d : ℕ} {z : ℂ} :
    DegreeLE d (star z) ↔ DegreeLE d z := by
  constructor
  · rintro ⟨hre, him⟩
    refine ⟨?_, ?_⟩
    · simpa using hre
    · have := realDegreeLE_neg him
      simpa using this
  · rintro ⟨hre, him⟩
    refine ⟨?_, ?_⟩
    · simpa using hre
    · simpa using realDegreeLE_neg him

private lemma exists_periodSubring
    (h1 : ∀ x y : ℝ, (∃ d₁ : ℕ, RealDegreeLE d₁ x) → (∃ d₂ : ℕ, RealDegreeLE d₂ y) →
      ∃ d : ℕ, RealDegreeLE d (x + y)) :
    ∃ P : Subring ℂ, ∀ z : ℂ, z ∈ P ↔ ∃ d : ℕ, DegreeLE d z := by
  have hreal_sub : ∀ x y : ℝ, (∃ d₁ : ℕ, RealDegreeLE d₁ x) → (∃ d₂ : ℕ, RealDegreeLE d₂ y) →
      ∃ d : ℕ, RealDegreeLE d (x - y) := by
    intro x y hx ⟨d₂, hy⟩
    rw [sub_eq_add_neg]
    exact h1 x (-y) hx ⟨d₂, realDegreeLE_neg hy⟩
  refine ⟨{
    carrier := {z : ℂ | ∃ d : ℕ, DegreeLE d z}
    zero_mem' := ⟨0, realDegreeLE_zero 0, realDegreeLE_zero 0⟩
    one_mem' := ⟨1, realDegreeLE_one, realDegreeLE_zero 1⟩
    neg_mem' := fun {z} ⟨d, hre, him⟩ =>
      ⟨d, by simpa using realDegreeLE_neg hre, by simpa using realDegreeLE_neg him⟩
    add_mem' := fun {z w} hz hw => by
      have hz' := (degreeLE_iff_re_im z).mp hz
      have hw' := (degreeLE_iff_re_im w).mp hw
      exact (degreeLE_iff_re_im (z + w)).mpr
        ⟨by simpa using h1 z.re w.re hz'.1 hw'.1,
         by simpa using h1 z.im w.im hz'.2 hw'.2⟩
    mul_mem' := fun {z w} hz hw => by
      rcases (degreeLE_iff_re_im z).mp hz with ⟨⟨d₁, hzre⟩, ⟨d₂, hzim⟩⟩
      rcases (degreeLE_iff_re_im w).mp hw with ⟨⟨d₃, hwre⟩, ⟨d₄, hwim⟩⟩
      refine (degreeLE_iff_re_im (z * w)).mpr ⟨?_, ?_⟩
      · simpa [Complex.mul_re] using hreal_sub (z.re * w.re) (z.im * w.im)
          ⟨d₁ + d₃, realDegreeLE_mul hzre hwre⟩ ⟨d₂ + d₄, realDegreeLE_mul hzim hwim⟩
      · simpa [Complex.mul_im] using h1 (z.re * w.im) (z.im * w.re)
          ⟨d₁ + d₄, realDegreeLE_mul hzre hwim⟩ ⟨d₂ + d₃, realDegreeLE_mul hzim hwre⟩
  }, fun _ => Iff.rfl⟩

/-- Real periods are closed under addition. -/
def H1 : Prop :=
  ∀ x y : ℝ, (∃ d₁ : ℕ, RealDegreeLE d₁ x) → (∃ d₂ : ℕ, RealDegreeLE d₂ y) →
    ∃ d : ℕ, RealDegreeLE d (x + y)

/-- Every degree-preserving ring automorphism of the period subring fixing `I` is the identity. -/
def H2 : Prop :=
  ∀ (P : Subring ℂ), (∀ z : ℂ, z ∈ P ↔ ∃ d : ℕ, DegreeLE d z) →
    ∀ σ : P ≃+* P,
      (∀ (z : P) (d : ℕ), DegreeLE d (z : ℂ) ↔ DegreeLE d (σ z : ℂ)) →
      (∀ z : P, (z : ℂ) = Complex.I → (σ z : ℂ) = Complex.I) →
      ∀ z : P, (σ z : ℂ) = (z : ℂ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_405458.main := by
  intro h1 h2
  obtain ⟨P, hP⟩ := exists_periodSubring h1
  refine ⟨P, hP, ?_⟩
  intro σ hdeg
  have hI_mem : Complex.I ∈ P :=
    (hP Complex.I).mpr ⟨1, by simpa using realDegreeLE_zero 1, by simpa using realDegreeLE_one⟩
  have hstar_mem : ∀ z : P, star (z : ℂ) ∈ P := fun z => by
    rcases (hP (z : ℂ)).mp z.2 with ⟨d, hd⟩
    exact (hP _).mpr ⟨d, degreeLE_star.mpr hd⟩
  let conjAut : P ≃+* P :=
    { toFun := fun z => ⟨star (z : ℂ), hstar_mem z⟩
      invFun := fun z => ⟨star (z : ℂ), hstar_mem z⟩
      left_inv := fun z => Subtype.ext (star_star (z : ℂ))
      right_inv := fun z => Subtype.ext (star_star (z : ℂ))
      map_mul' := fun x y => Subtype.ext (by
        change star ((x : ℂ) * (y : ℂ)) = star (x : ℂ) * star (y : ℂ)
        rw [star_mul, mul_comm])
      map_add' := fun x y => Subtype.ext (by
        change star ((x : ℂ) + (y : ℂ)) = star (x : ℂ) + star (y : ℂ)
        exact star_add (x : ℂ) (y : ℂ)) }
  let iP : P := ⟨Complex.I, hI_mem⟩
  have hi_sq : ((σ iP : P) : ℂ) ^ 2 = -1 := by
    have h1' : iP ^ 2 = -1 := Subtype.ext (by
      change (Complex.I : ℂ) ^ 2 = -1
      exact Complex.I_sq)
    have h2' : σ (iP ^ 2) = -1 := by rw [h1', map_neg, map_one]
    have h3' : (σ iP) ^ 2 = -1 := by rw [← map_pow, h2']
    have := congrArg (fun x : P => (x : ℂ)) h3'
    simpa using this
  have hi_cases : ((σ iP : P) : ℂ) = Complex.I ∨ ((σ iP : P) : ℂ) = -Complex.I := by
    have hfac : (((σ iP : P) : ℂ) - Complex.I) * (((σ iP : P) : ℂ) + Complex.I) = 0 := by
      have : (((σ iP : P) : ℂ) - Complex.I) * (((σ iP : P) : ℂ) + Complex.I) =
          ((σ iP : P) : ℂ) ^ 2 - Complex.I ^ 2 := by ring
      rw [this, hi_sq, Complex.I_sq]
      ring
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rcases hi_cases with hpos | hneg
  · left
    refine h2 P hP σ hdeg ?_
    intro z hz
    have hzi : z = iP := Subtype.ext hz
    rw [hzi]
    exact hpos
  · right
    let τ : P ≃+* P := σ.trans conjAut
    have hτdeg : ∀ (z : P) (d : ℕ), DegreeLE d (z : ℂ) ↔ DegreeLE d (τ z : ℂ) := by
      intro z d
      change DegreeLE d (z : ℂ) ↔ DegreeLE d (star (σ z : ℂ))
      rw [degreeLE_star]
      exact hdeg z d
    have hτI : ∀ z : P, (z : ℂ) = Complex.I → (τ z : ℂ) = Complex.I := by
      intro z hz
      have hzi : z = iP := Subtype.ext hz
      rw [hzi]
      change star ((σ iP : P) : ℂ) = Complex.I
      rw [hneg]
      simp
    have hτid := h2 P hP τ hτdeg hτI
    intro z
    have h := hτid z
    change star (σ z : ℂ) = (z : ℂ) at h
    calc (σ z : ℂ) = star (star (σ z : ℂ)) := (star_star _).symm
      _ = star (z : ℂ) := by rw [h]

end OMA.R_mo_405458_R1
