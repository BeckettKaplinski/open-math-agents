import OMAStatements.S_mo_307600

-- Reduction mo-307600.R1 of Curves on rational surfaces and Lang's conjecture for M_g
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_307600_R1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OMA.S_mo_307600
open Polynomial

/-!
The degree approach is due to @Cameron-Lyons, board notes 3284907 and
3284908. The proof below replaces the space of bounded maps by a prime
quotient of a product ring. It also works with fractional coordinates
on a single open chart.

The three geometric inputs below are still hypotheses.

* H1 asks for one nonempty chart with regular separating coordinates.
  An affine open of coarse smooth moduli with a closed affine embedding
  would give this directly by pulling back its coordinate functions.
* H2 is irreducibility and non-uniruledness in function-field form.
  The coordinate image is birational to smooth moduli if the chart
  descends to coarse moduli, by injectivity in characteristic zero.
  A rational map over a finitely generated extension with generic value
  at zero and different value at one would spread to a dominant rational
  family varying in the line direction. The intended geometric input
  is the general type theorem of Harris, Mumford and Eisenbud-Harris.
* H3 concerns only individual pencil traces. For the proposed route
  use a very ample multiple of 12λ − δ on compactified moduli. For a stable
  reduction of cover degree e, compare R¹ of the structure sheaf
  through a common resolution. The proposed map from the base change
  of the original bundle to the stable one is generically invertible.
  Their degrees −eg and −e deg λ would give deg λ ≤ g. Use a finite
  cover of the chart by principal opens in the embedding. On a patch
  meeting the pencil, substitute in the homogeneous fractions for the
  coordinates, cancelling on the parameter line. This bounds degrees
  uniformly even if other patches miss the pencil entirely. Precomposing
  with z ↦ [z²+1 : z] covers the entire projective line by finite
  parameters at cost of a factor of two in degree.
-/

private lemma transport_eval {n : ℕ} {R K : Type} [CommRing R] [CommRing K]
    [Algebra ℂ R] [Algebra ℂ K] (e : R →ₐ[ℂ] K) (x : Fin n → R)
    (P : MvPolynomial (Fin n) ℂ) :
    e (MvPolynomial.aeval x P) = MvPolynomial.aeval (fun i => e (x i)) P := by
  have h : e.comp (MvPolynomial.aeval x) = MvPolynomial.aeval (fun i => e (x i)) := by
    ext i
    simp
  exact DFunLike.congr_fun h P

private lemma lift_poly {A : Type} (u : A → ℂ[X]) (d : ℕ)
    (hu : ∀ a, (u a).natDegree ≤ d) :
    ∃ U : (A → ℂ)[X], ∀ a, U.map (Pi.evalRingHom (fun _ : A => ℂ) a) = u a := by
  refine ⟨∑ k ∈ Finset.range (d+1), C (fun a => (u a).coeff k) * X ^ k, ?_⟩
  intro a
  rw [Polynomial.map_sum]
  simpa only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Pi.evalRingHom_apply] using ((u a).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hu a))).symm

-- A map with coefficients in a large field already lives over a complex
-- function field. Only the latter fields occur in the geometric hypothesis.
private lemma finite_coefficients {n : ℕ} {K : Type} [Field K] [Algebra ℂ K]
    (p : Fin n → K[X]) (q : K[X]) :
    ∃ L : IntermediateField ℂ K, Algebra.EssFiniteType ℂ L ∧
      (∃ b : L[X], b.map L.val.toRingHom = q) ∧
      ∀ i, ∃ a : L[X], a.map L.val.toRingHom = p i := by
  classical
  let coeffSet : K[X] → Set K := fun u => ↑u.coeffs
  let s := coeffSet q ∪ ⋃ i, coeffSet (p i)
  have hs : s.Finite := (Finset.finite_toSet q.coeffs).union
    (Set.finite_iUnion fun i => Finset.finite_toSet (p i).coeffs)
  let L := IntermediateField.adjoin ℂ s
  have hl (u : K[X]) (hu : coeffSet u ⊆ s) :
      ∃ a : L[X], a.map L.val.toRingHom = u := by
    have ha : u ∈ Polynomial.lifts L.val.toRingHom := by
      apply (Polynomial.lifts_iff_coeff_lifts u).mpr
      intro j
      by_cases he : u.coeff j = 0
      · exact ⟨0, by rw [map_zero, he]⟩
      have hj : u.coeff j ∈ coeffSet u := by
        exact coeff_mem_coeffs he
      exact ⟨⟨_,IntermediateField.subset_adjoin ℂ s (hu hj)⟩,rfl⟩
    exact ha
  exact ⟨L, IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_of_finite hs),
    hl _ Set.subset_union_left, fun i => hl (p i) (fun _ hx => Or.inr (Set.mem_iUnion.mpr ⟨i,hx⟩))⟩

private lemma descend_generic {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))
    (h : ∀ (K : Type) [Field K] [Algebra ℂ K] [Algebra.EssFiniteType ℂ K]
      (p : Fin n → K[X]) (q : K[X]),
      let z := fun t : K => fun i => (p i).eval t / q.eval t
      q.eval 0 ≠ 0 → q.eval 1 ≠ 0 →
      (∀ P, MvPolynomial.aeval (z 0) P = 0 → P ∈ I) →
      (∀ t, q.eval t ≠ 0 → ∀ P ∈ I, MvPolynomial.aeval (z t) P = 0) →
      z 0 = z 1) :
    ∀ (K : Type) [Field K] [Algebra ℂ K] (p : Fin n → K[X]) (q : K[X]),
      let z := fun t : K => fun i => (p i).eval t / q.eval t
      q.eval 0 ≠ 0 → q.eval 1 ≠ 0 →
      (∀ P, MvPolynomial.aeval (z 0) P = 0 → P ∈ I) →
      (∀ t, q.eval t ≠ 0 → ∀ P ∈ I, MvPolynomial.aeval (z t) P = 0) →
      z 0 = z 1 := by
  intro K _ _ p q z h₀ h₁ hg hz
  obtain ⟨L,hL,⟨b,hb⟩,hp⟩ := finite_coefficients p q
  choose a ha using hp
  let w := fun t : L => fun i => (a i).eval t / b.eval t
  have hq (t : L) : q.eval (L.val t) = L.val (b.eval t) := by
    rw [← hb]
    exact eval_map_apply L.val.toRingHom t
  have hw (t : L) : z (L.val t) = (fun i => L.val (w t i)) := by
    funext i
    dsimp only [z,w]
    rw [hq, map_div₀, ← ha i]
    exact congrArg (fun t => t / L.val (b.eval _)) (eval_map_apply (p := a i) L.val.toRingHom t)
  have ht (t : L) : q.eval (L.val t) ≠ 0 ↔ b.eval t ≠ 0 := by
    rw [hq, map_ne_zero_iff L.val L.val.injective]
  have he : w 0 = w 1 := by
    refine h L a b ((ht 0).mp (by simpa using h₀)) ((ht 1).mp (by simpa using h₁)) ?_ ?_
    · intro P hP
      apply hg P
      have heq := hw 0
      rw [map_zero] at heq
      rw [heq, ← transport_eval]
      exact (congrArg L.val hP).trans (map_zero L.val)
    · intro t hbt P hP
      have hh := hz (L.val t) ((ht t).mpr hbt) P hP
      rw [hw, ← transport_eval] at hh
      exact L.val.injective (hh.trans (map_zero L.val).symm)
  have heq := hw 0
  rw [map_zero, he] at heq
  exact heq.trans (by simpa using (hw 1).symm)

-- Clearing a common denominator commutes with every specialization.
private lemma clear_poly {n : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (p : Fin n → R[X]) (q : R[X]) (P : MvPolynomial (Fin n) ℂ) :
    ∃ (b : R[X]) (m : ℕ), ∀ (K : Type) [Field K] [Algebra ℂ K]
      (e : R →ₐ[ℂ] K) (z : K), (q.map e.toRingHom).eval z ≠ 0 →
      (b.map e.toRingHom).eval z =
        MvPolynomial.aeval (fun i => ((p i).map e.toRingHom).eval z /
          (q.map e.toRingHom).eval z) P * (q.map e.toRingHom).eval z ^ m := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C (algebraMap ℂ R a), 0, ?_⟩
    intro K _ _ e z _
    simp
  | add P Q hp hq =>
    obtain ⟨b,m,hb⟩ := hp
    obtain ⟨c,k,hc⟩ := hq
    refine ⟨b * q ^ k + c * q ^ m, m + k, ?_⟩
    intro K _ _ e z h
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, eval_add,
      eval_mul, eval_pow, hb K e z h, hc K e z h, map_add, pow_add]
    ring
  | mul_X P i hp =>
    obtain ⟨b,m,hb⟩ := hp
    refine ⟨b * p i, m + 1, ?_⟩
    intro K _ _ e z h
    simp only [Polynomial.map_mul, eval_mul, hb K e z h, map_mul, MvPolynomial.aeval_X, pow_succ]
    field_simp

private lemma transfer_zero {n : ℕ} {A : Type} (p : Fin n → (A → ℂ)[X])
    (q : (A → ℂ)[X]) (P : MvPolynomial (Fin n) ℂ)
    (h : ∀ a : A, let e := Pi.evalRingHom (fun _ : A => ℂ) a
      {z : ℂ | (q.map e).eval z ≠ 0 ∧
        MvPolynomial.aeval (fun i => ((p i).map e).eval z / (q.map e).eval z) P = 0}.Infinite)
    {K : Type} [Field K] [Algebra ℂ K] (e : (A → ℂ) →ₐ[ℂ] K) (z : K)
    (hz : (q.map e.toRingHom).eval z ≠ 0) :
    MvPolynomial.aeval (fun i => ((p i).map e.toRingHom).eval z /
      (q.map e.toRingHom).eval z) P = 0 := by
  obtain ⟨b,m,hb⟩ := clear_poly p q P
  have hzero (a : A) : b.map (Pi.evalRingHom (fun _ : A => ℂ) a) = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (h a).mono ?_
    rintro t ⟨h₁,h₂⟩
    apply (hb ℂ (Pi.evalAlgHom ℂ (fun _ : A => ℂ) a) t h₁).trans
    exact (congrArg (fun x : ℂ => x * ((q.map (Pi.evalRingHom (fun _ : A => ℂ) a)).eval t)^m)
      h₂).trans (by simp)
  have bz : b = 0 := by
    ext k a
    simpa using congrArg (fun u : ℂ[X] => u.coeff k) (hzero a)
  have hm := (hb K e z hz).symm
  rw [bz, Polynomial.map_zero, eval_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_right (pow_ne_zero _ hz)

-- A dense set admits a specialization of its ring of all functions to a
-- field, taking the coordinate tuple to a generic point.
private lemma generic_point {n : ℕ} {A : Type} (x : Fin n → A → ℂ)
    (I : Ideal (MvPolynomial (Fin n) ℂ)) (hi : I.IsPrime)
    (hd : ∀ P, MvPolynomial.aeval x P = 0 → P ∈ I) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (e : (A → ℂ) →ₐ[ℂ] K),
      ∀ P, MvPolynomial.aeval (fun i => e (x i)) P = 0 → P ∈ I := by
  let S := I.primeCompl.map (MvPolynomial.aeval x)
  have hs : Disjoint ((⊥ : Ideal (A → ℂ)) : Set (A → ℂ)) (S : Set (A → ℂ)) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨P,hp,rfl⟩
    exact hp (hd P (Ideal.mem_bot.mp h))
  obtain ⟨J, hj, _, hdis⟩ := Ideal.exists_le_prime_disjoint _ S hs
  let K := FractionRing ((A → ℂ) ⧸ J)
  let e := (IsScalarTower.toAlgHom ℂ ((A → ℂ) ⧸ J) K).comp (Ideal.Quotient.mkₐ ℂ J)
  refine ⟨K, inferInstance, inferInstance, e, ?_⟩
  intro P hP
  rw [← transport_eval] at hP
  have hjp : MvPolynomial.aeval x P ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsFractionRing.injective _ K
    rw [map_zero]
    exact hP
  by_contra hp
  exact Set.disjoint_left.mp hdis hjp ⟨P,hp,rfl⟩

private lemma everywhere_ne {A K : Type} [Field K] [Algebra ℂ K]
    (e : (A → ℂ) →ₐ[ℂ] K) (u : A → ℂ) (hu : ∀ a, u a ≠ 0) : e u ≠ 0 := by
  have h : u * (fun a => (u a)⁻¹) = 1 := by
    funext a
    exact mul_inv_cancel₀ (hu a)
  intro he
  apply_fun e at h
  simp [he] at h

-- Coordinates separating the marks may vary from member to member.
private lemma separate_marks {A K : Type} {n : ℕ} [Field K] [Algebra ℂ K]
    (e : (A → ℂ) →ₐ[ℂ] K) (x y : Fin n → A → ℂ)
    (h : ∀ a, (fun i => y i a) ≠ (fun i => x i a)) :
    (fun i => e (x i)) ≠ (fun i => e (y i)) := by
  classical
  choose j hj using fun a => Function.ne_iff.mp (h a)
  let r : Fin n → A → ℂ := fun i a => if i = j a then 1 else 0
  let s := ∑ i, (y i - x i) * r i
  have hs : ∀ a, s a ≠ 0 := by
    intro a
    simpa [s, Finset.sum_apply, r, mul_ite] using sub_ne_zero.mpr (hj a)
  intro he
  apply everywhere_ne e s hs
  simp only [s, map_sum, map_mul, map_sub]
  exact Finset.sum_eq_zero fun i _ => by rw [show e (x i) = e (y i) from congrFun he i, sub_self, zero_mul]

private lemma specialize_mark {A K : Type} {n : ℕ} [Field K] [Algebra ℂ K]
    (e : (A → ℂ) →ₐ[ℂ] K) (p : Fin n → (A → ℂ)[X]) (q : (A → ℂ)[X])
    (t : ℂ) (x : Fin n → A → ℂ)
    (h : ∀ a : A, let r := Pi.evalRingHom (fun _ : A => ℂ) a
      (q.map r).eval t ≠ 0 ∧ ∀ i, ((p i).map r).eval t / (q.map r).eval t = x i a) :
    (q.map e.toRingHom).eval (algebraMap ℂ K t) ≠ 0 ∧
    (fun i => ((p i).map e.toRingHom).eval (algebraMap ℂ K t) /
      (q.map e.toRingHom).eval (algebraMap ℂ K t)) = (fun i => e (x i)) := by
  let c : A → ℂ := algebraMap ℂ (A → ℂ) t
  have proj (b : (A → ℂ)[X]) (a : A) :
      (b.map (Pi.evalRingHom (fun _ : A => ℂ) a)).eval t = b.eval c a := by
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ : A => ℂ) a) c
  have sp (b : (A → ℂ)[X]) :
      (b.map e.toRingHom).eval (algebraMap ℂ K t) = e (b.eval c) := by
    rw [Polynomial.eval_map, ← e.commutes t]
    exact Polynomial.eval₂_at_apply e.toRingHom c
  have hn : e (q.eval c) ≠ 0 := by
    apply everywhere_ne
    intro a
    rw [← proj]
    exact (h a).1
  refine ⟨(sp q).symm ▸ hn, ?_⟩
  funext i
  rw [sp, sp, div_eq_iff hn, ← map_mul]
  apply congrArg e
  funext a
  rw [Pi.mul_apply, ← proj, ← proj]
  exact (div_eq_iff (h a).1).mp ((h a).2 i)

-- A single polynomial cuts out all the marked points carried by bounded maps.
private lemma bounded_locus {n : ℕ} {B : Set (Fin n → ℂ)}
    (I : Ideal (MvPolynomial (Fin n) ℂ)) (hI : I = MvPolynomial.vanishingIdeal ℂ B)
    (hi : I.IsPrime)
    (hgen : ∀ (K : Type) [Field K] [Algebra ℂ K] (p : Fin n → K[X]) (q : K[X]),
      let z := fun t : K => fun i => (p i).eval t / q.eval t
      q.eval 0 ≠ 0 → q.eval 1 ≠ 0 →
      (∀ P, MvPolynomial.aeval (z 0) P = 0 → P ∈ I) →
      (∀ t, q.eval t ≠ 0 → ∀ P ∈ I, MvPolynomial.aeval (z t) P = 0) →
      z 0 = z 1)
    (d : ℕ) : ∃ P : MvPolynomial (Fin n) ℂ, P ∉ I ∧
      ∀ x : Fin n → ℂ, (∃ (p : Fin n → ℂ[X]) (q : ℂ[X]),
        (∀ i, (p i).natDegree ≤ d) ∧ q.natDegree ≤ d ∧
        q.eval 0 ≠ 0 ∧ q.eval 1 ≠ 0 ∧
        (fun i => (p i).eval 0 / q.eval 0) = x ∧
        (fun i => (p i).eval 1 / q.eval 1) ≠ x ∧
        {z : ℂ | q.eval z ≠ 0 ∧ (fun i => (p i).eval z / q.eval z) ∈ B}.Infinite) → MvPolynomial.aeval x P = 0 := by
  classical
  let A := {x : Fin n → ℂ // ∃ (p : Fin n → ℂ[X]) (q : ℂ[X]),
        (∀ i, (p i).natDegree ≤ d) ∧ q.natDegree ≤ d ∧
        q.eval 0 ≠ 0 ∧ q.eval 1 ≠ 0 ∧
        (fun i => (p i).eval 0 / q.eval 0) = x ∧
        (fun i => (p i).eval 1 / q.eval 1) ≠ x ∧
        {z : ℂ | q.eval z ≠ 0 ∧ (fun i => (p i).eval z / q.eval z) ∈ B}.Infinite}
  let x : Fin n → A → ℂ := fun i a => a.val i
  by_contra! hn
  have hd : ∀ P, MvPolynomial.aeval x P = 0 → P ∈ I := by
    intro P hP
    by_contra hp
    obtain ⟨v,hv,hne⟩ := hn P hp
    let a : A := ⟨v,hv⟩
    have ht := transport_eval (Pi.evalAlgHom ℂ (fun _ : A => ℂ) a) x P
    rw [hP, map_zero] at ht
    exact hne ht.symm
  obtain ⟨K, fk, ak, e, he⟩ := generic_point x I hi hd
  choose p q hp hq h0 h1 hv hw hin using fun a : A => a.property
  choose u hu using fun i => lift_poly (fun a => p a i) d (fun a => hp a i)
  obtain ⟨v,hv'⟩ := lift_poly q d hq
  let y : Fin n → A → ℂ := fun i a => (p a i).eval 1 / (q a).eval 1
  have hsep := separate_marks e x y (fun a => hw a)
  have zero := specialize_mark e u v 0 x (by
    intro a
    dsimp only
    rw [hv']
    refine ⟨h0 a, ?_⟩
    intro i
    rw [hu]
    exact congrFun (hv a) i)
  have one := specialize_mark e u v 1 y (by
    intro a
    dsimp only
    rw [hv']
    refine ⟨h1 a, ?_⟩
    intro i
    rw [hu])
  rw [map_zero] at zero
  rw [map_one] at one
  apply hsep
  rw [← zero.2, ← one.2]
  apply hgen K (fun i => (u i).map e.toRingHom) (v.map e.toRingHom) zero.1 one.1
  · intro P h
    apply he P
    rw [← zero.2]
    exact h
  · intro t ht P hP
    apply transfer_zero u v P _ e t ht
    intro a
    dsimp only
    simp only [hu, hv']
    rw [hI, MvPolynomial.mem_vanishingIdeal_iff] at hP
    exact (hin a).mono fun z hz => ⟨hz.1, hP _ hz.2⟩

-- The structure map to Spec ℂ supplies the constant coefficients.
private lemma poly_section {n : ℕ} {T : Space} (W : T.left.Opens)
    (v : Pt T → Fin n → ℂ)
    (hv : ∀ i, ∃ a : Γ(W.toScheme, ⊤), ∀ (t : Pt T) (y : Base ⟶ W.toScheme),
        y ≫ W.ι = t.mor → v t i =
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (y.appTop a))
    (P : MvPolynomial (Fin n) ℂ) :
    ∃ a : Γ(W.toScheme, ⊤), ∀ (t : Pt T) (y : Base ⟶ W.toScheme),
        y ≫ W.ι = t.mor → MvPolynomial.aeval (v t) P =
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (y.appTop a) := by
  let e := Scheme.ΓSpecIso (CommRingCat.of ℂ)
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨(W.ι ≫ T.hom).appTop (e.inv c), ?_⟩
    intro t y hy
    have eq : y ≫ W.ι ≫ T.hom = 𝟙 Base := by rw [← Category.assoc, hy, t.overBase]
    rw [MvPolynomial.aeval_C, ← CommRingCat.comp_apply (W.ι ≫ T.hom).appTop y.appTop,
      ← Scheme.Hom.comp_appTop,
      eq, Scheme.Hom.id_appTop]
    exact (ConcreteCategory.congr_hom e.inv_hom_id c).symm
  | add P Q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b, fun t y hy => by rw [map_add, ha t y hy, hb t y hy, map_add, map_add]⟩
  | mul_X P i hp =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hv i
    refine ⟨a*b, ?_⟩
    intro t y hy
    rw [map_mul, MvPolynomial.aeval_X, ha t y hy, hb t y hy, map_mul, map_mul]

private lemma factors_iff {Y Z : Scheme} (j : Y ⟶ Z) [IsOpenImmersion j] (t : Base ⟶ Z) :
    (∃ y : Base ⟶ Y, y ≫ j = t) ↔ Set.range t ⊆ Set.range j := by
  constructor
  · rintro ⟨y, rfl⟩ _ ⟨x, rfl⟩
    exact ⟨y x, rfl⟩
  · intro h
    exact ⟨IsOpenImmersion.lift j t h, IsOpenImmersion.lift_fac j t h⟩

private lemma basic_test {Y : Scheme} (a : Γ(Y, ⊤)) (y : Base ⟶ Y) :
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (y.appTop a) ≠ 0 ↔
      ∃ z : Base ⟶ (Y.basicOpen a).toScheme, z ≫ (Y.basicOpen a).ι = y := by
  let e := Scheme.ΓSpecIso (CommRingCat.of ℂ)
  have he : e.inv (e.hom (y.appTop a)) = y.appTop a :=
    ConcreteCategory.congr_hom e.hom_inv_id _
  rw [factors_iff, Scheme.Opens.range_ι]
  constructor
  · intro h
    have hu : IsUnit (e.hom (y.appTop a) : ℂ) := isUnit_iff_ne_zero.mpr h
    have hv : IsUnit (y.appTop a) := he ▸ hu.map e.inv.hom
    have ht : y ⁻¹ᵁ (Y.basicOpen a) = ⊤ :=
      (Scheme.preimage_basicOpen_top y a).trans (Base.basicOpen_of_isUnit hv)
    rintro _ ⟨x, rfl⟩
    change x ∈ y ⁻¹ᵁ (Y.basicOpen a)
    rw [ht]
    trivial
  · intro h hz
    have ha : y.appTop a = 0 := he.symm.trans ((congrArg (fun u => e.inv u) hz).trans (map_zero e.inv.hom))
    obtain ⟨x⟩ : Nonempty Base := inferInstance
    have hx : x ∈ y ⁻¹ᵁ (Y.basicOpen a) := h (Set.mem_range_self (f := y) x)
    rw [Scheme.preimage_basicOpen_top, ha, Scheme.basicOpen_zero] at hx
    exact hx

private lemma family_open {n : ℕ} {g : ℕ} {U : Set Space} {F : Space → Fin n → ℂ}
    (h : ∀ (X T : Space) (f : X ⟶ T), LocallyOfFiniteType T.hom → QuasiCompact T.hom →
      Smooth f.left → IsProper f.left → (∀ t : Pt T, Curve g (fiberAt f t)) →
      ∃ W : T.left.Opens, (∀ t : Pt T, fiberAt f t ∈ U ↔
        ∃ y : Base ⟶ W.toScheme, y ≫ W.ι = t.mor) ∧
      ∀ i, ∃ a : Γ(W.toScheme, ⊤), ∀ (t : Pt T) (y : Base ⟶ W.toScheme),
        y ≫ W.ι = t.mor → F (fiberAt f t) i =
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (y.appTop a))
    (P : MvPolynomial (Fin n) ℂ)
    (X T : Space) (f : X ⟶ T) (hl : LocallyOfFiniteType T.hom) (hc : QuasiCompact T.hom)
    (hs : Smooth f.left) (hp : IsProper f.left) (hf : ∀ t : Pt T, Curve g (fiberAt f t)) :
    ZariskiOpen {t : Pt T | fiberAt f t ∈ U ∧ MvPolynomial.aeval (F (fiberAt f t)) P ≠ 0} := by
  obtain ⟨W, hw, ha⟩ := h X T f hl hc hs hp hf
  obtain ⟨a, he⟩ := poly_section W (fun t => F (fiberAt f t)) ha P
  let j := (W.toScheme.basicOpen a).ι ≫ W.ι
  refine ⟨j.opensRange, ?_⟩
  ext t
  simp only [Set.mem_ofPred_eq, hw]
  rw [factors_iff j.opensRange.ι, Scheme.Opens.range_ι, Scheme.Hom.coe_opensRange, ← factors_iff j]
  constructor
  · rintro ⟨⟨y, hy⟩, hn⟩
    rw [he t y hy, basic_test] at hn
    obtain ⟨z,hz⟩ := hn
    exact ⟨z, by rw [← hy, ← hz, Category.assoc]⟩
  · rintro ⟨z,hz⟩
    let y := z ≫ (W.toScheme.basicOpen a).ι
    have hy : y ≫ W.ι = t.mor := (Category.assoc _ _ _).trans hz
    refine ⟨⟨y, hy⟩, ?_⟩
    rw [he t y hy, basic_test]
    exact ⟨z,rfl⟩

-- Pass from separate coordinate fractions to one denominator.
private lemma common_denom {n d : ℕ} {L : Set (Fin n → ℂ)} (p q : Fin n → ℂ[X])
    (hb : ∀ i, (p i).natDegree ≤ d ∧ (q i).natDegree ≤ d)
    (hl : ∀ x ∈ L, ∃ z : ℂ, ∀ i, (q i).eval z ≠ 0 ∧ (p i).eval z / (q i).eval z = x i) :
    ∃ (u : Fin n → ℂ[X]) (v : ℂ[X]),
      (∀ i, (u i).natDegree ≤ d + n * d) ∧ v.natDegree ≤ d + n * d ∧
      ∀ x ∈ L, ∃ z : ℂ, v.eval z ≠ 0 ∧ (fun i => (u i).eval z / v.eval z) = x := by
  let v := ∏ i, q i
  let w (i : Fin n) := ∏ j ∈ Finset.univ.erase i, q j
  have hd (s : Finset (Fin n)) : (∏ i ∈ s, q i).natDegree ≤ n * d := by
    apply (natDegree_prod_le s q).trans
    calc
      _ ≤ ∑ _i ∈ s, d := Finset.sum_le_sum fun i _ => (hb i).2
      _ = s.card * d := by simp
      _ ≤ n * d := Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ s)
  refine ⟨fun i => p i * w i, v, fun i => natDegree_mul_le.trans
    (Nat.add_le_add (hb i).1 (hd _)), (hd _).trans (Nat.le_add_left _ _), ?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := hl x hx
  have hv : v.eval z ≠ 0 := by
    rw [show v = ∏ i, q i from rfl, eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hz i).1
  refine ⟨z,hv,?_⟩
  funext i
  rw [div_eq_iff hv, eval_mul, (div_eq_iff (hz i).1).mp (hz i).2]
  have heq : v = q i * w i := (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  rw [heq, eval_mul, mul_assoc]

private lemma marked_arc {n d : ℕ} {L B : Set (Fin n → ℂ)} (hL : L.Infinite)
    (hs : L ⊆ B) (p : Fin n → ℂ[X]) (q : ℂ[X])
    (hp : ∀ i, (p i).natDegree ≤ d) (hq : q.natDegree ≤ d)
    (h : ∀ x ∈ L, ∃ z : ℂ, q.eval z ≠ 0 ∧ (fun i => (p i).eval z / q.eval z) = x)
    (x : Fin n → ℂ) (hx : x ∈ L) :
    ∃ (p : Fin n → ℂ[X]) (q : ℂ[X]),
        (∀ i, (p i).natDegree ≤ d) ∧ q.natDegree ≤ d ∧
        q.eval 0 ≠ 0 ∧ q.eval 1 ≠ 0 ∧
        (fun i => (p i).eval 0 / q.eval 0) = x ∧
        (fun i => (p i).eval 1 / q.eval 1) ≠ x ∧
        {z : ℂ | q.eval z ≠ 0 ∧ (fun i => (p i).eval z / q.eval z) ∈ B}.Infinite := by
  obtain ⟨y,hy,hyx⟩ := Set.exists_of_ssubset
    (show ({x} : Set (Fin n → ℂ)) ⊂ L from
      ⟨Set.singleton_subset_iff.mpr hx, fun hs' => hL ((Set.finite_singleton x).subset hs')⟩)
  obtain ⟨a,ha,hxa⟩ := h x hx
  obtain ⟨b,hb,hyb⟩ := h y hy
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (by
    rintro rfl
    exact hyx (hyb.symm.trans hxa))
  let r : ℂ[X] := C a + C (b - a) * X
  have hr : r.natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ?_))
    · simp
    · simp
  have hd (u : ℂ[X]) (hu : u.natDegree ≤ d) : (u.comp r).natDegree ≤ d :=
    natDegree_comp_le.trans ((Nat.mul_le_mul hu hr).trans (Nat.mul_one _).le)
  have r₀ : r.eval 0 = a := by simp [r]
  have r₁ : r.eval 1 = b := by simp [r]
  refine ⟨fun i => (p i).comp r, q.comp r, fun i => hd _ (hp i), hd _ hq, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [eval_comp, r₀] using ha
  · simpa only [eval_comp, r₁] using hb
  · simpa only [eval_comp, r₀] using hxa
  · simp only [eval_comp, r₁, hyb]
    exact hyx
  · intro hfin
    apply hL
    apply (hfin.image (fun t => fun i => ((p i).comp r).eval t / (q.comp r).eval t)).subset
    intro w hw
    obtain ⟨z,hz,hwz⟩ := h w hw
    have he : r.eval ((z - a) / (b - a)) = z := by
      simp only [r, eval_add, eval_C, eval_mul, eval_X, mul_div_cancel₀ _ hba]
      ring
    refine ⟨(z-a)/(b-a), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, eval_comp, he, hwz]
      exact ⟨hz,hs hw⟩
    · simpa only [eval_comp, he] using hwz

def H1 : Prop :=
  ∀ g : ℕ, 24 ≤ g → ∃ (n : ℕ) (U : Set Space) (F : Space → Fin n → ℂ),
    U.Nonempty ∧ (∀ C ∈ U, Curve g C) ∧
    (∀ C ∈ U, ∀ D : Space, Nonempty (C ≅ D) → D ∈ U ∧ F C = F D) ∧
    (∀ C ∈ U, ∀ D ∈ U, F C = F D → Nonempty (C ≅ D)) ∧
    (∀ (X T : Space) (f : X ⟶ T), LocallyOfFiniteType T.hom → QuasiCompact T.hom →
      Smooth f.left → IsProper f.left → (∀ t : Pt T, Curve g (fiberAt f t)) →
      ∃ W : T.left.Opens, (∀ t : Pt T, fiberAt f t ∈ U ↔
        ∃ y : Base ⟶ W.toScheme, y ≫ W.ι = t.mor) ∧
      ∀ i, ∃ a : Γ(W.toScheme, ⊤), ∀ (t : Pt T) (y : Base ⟶ W.toScheme),
        y ≫ W.ι = t.mor → F (fiberAt f t) i =
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (y.appTop a))

def H2 : Prop :=
  ∀ g : ℕ, 24 ≤ g → ∀ (n : ℕ) (U : Set Space) (F : Space → Fin n → ℂ),
    (U.Nonempty ∧ (∀ C ∈ U, Curve g C) ∧
    (∀ C ∈ U, ∀ D : Space, Nonempty (C ≅ D) → D ∈ U ∧ F C = F D) ∧
    (∀ C ∈ U, ∀ D ∈ U, F C = F D → Nonempty (C ≅ D)) ∧
    (∀ (X T : Space) (f : X ⟶ T), LocallyOfFiniteType T.hom → QuasiCompact T.hom →
      Smooth f.left → IsProper f.left → (∀ t : Pt T, Curve g (fiberAt f t)) →
      ∃ W : T.left.Opens, (∀ t : Pt T, fiberAt f t ∈ U ↔
        ∃ y : Base ⟶ W.toScheme, y ≫ W.ι = t.mor) ∧
      ∀ i, ∃ a : Γ(W.toScheme, ⊤), ∀ (t : Pt T) (y : Base ⟶ W.toScheme),
        y ≫ W.ι = t.mor → F (fiberAt f t) i =
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (y.appTop a))) →
    let I := MvPolynomial.vanishingIdeal ℂ (F '' U)
    I.IsPrime ∧ ∀ (K : Type) [Field K] [Algebra ℂ K] [Algebra.EssFiniteType ℂ K]
      (p : Fin n → K[X]) (q : K[X]),
      let z := fun t : K => fun i => (p i).eval t / q.eval t
      q.eval 0 ≠ 0 → q.eval 1 ≠ 0 →
      (∀ P, MvPolynomial.aeval (z 0) P = 0 → P ∈ I) →
      (∀ t, q.eval t ≠ 0 → ∀ P ∈ I, MvPolynomial.aeval (z t) P = 0) →
      z 0 = z 1

def H3 : Prop :=
  ∀ g : ℕ, 24 ≤ g → ∀ (n : ℕ) (U : Set Space) (F : Space → Fin n → ℂ),
    (U.Nonempty ∧ (∀ C ∈ U, Curve g C) ∧
    (∀ C ∈ U, ∀ D : Space, Nonempty (C ≅ D) → D ∈ U ∧ F C = F D) ∧
    (∀ C ∈ U, ∀ D ∈ U, F C = F D → Nonempty (C ≅ D)) ∧
    (∀ (X T : Space) (f : X ⟶ T), LocallyOfFiniteType T.hom → QuasiCompact T.hom →
      Smooth f.left → IsProper f.left → (∀ t : Pt T, Curve g (fiberAt f t)) →
      ∃ W : T.left.Opens, (∀ t : Pt T, fiberAt f t ∈ U ↔
        ∃ y : Base ⟶ W.toScheme, y ≫ W.ι = t.mor) ∧
      ∀ i, ∃ a : Γ(W.toScheme, ⊤), ∀ (t : Pt T) (y : Base ⟶ W.toScheme),
        y ≫ W.ι = t.mor → F (fiberAt f t) i =
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (y.appTop a))) →
    ∃ d : ℕ, ∀ (S : Space) (f : S ⟶ projSpace 1), SmoothRationalSurface S → IsDominant f.left →
      ∀ V : Set (Pt (projSpace 1)), ZariskiOpen V →
      (∀ t ∈ V, Curve g (fiberAt f t)) →
      (∃ s ∈ V, ∃ t ∈ V, ¬ Nonempty (fiberAt f s ≅ fiberAt f t)) →
      let L := F '' (U ∩ fiberAt f '' V)
      L.Nonempty → L.Infinite ∧ ∃ (p q : Fin n → ℂ[X]),
        (∀ i, (p i).natDegree ≤ d ∧ (q i).natDegree ≤ d) ∧
        ∀ x ∈ L, ∃ z : ℂ, ∀ i, (q i).eval z ≠ 0 ∧ (p i).eval z / (q i).eval z = x i

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_307600.main := by
  intro h₁ h₂ h₃
  refine ⟨24, by decide, ?_⟩
  intro g hg
  obtain ⟨n,U,F,hU⟩ := h₁ g hg
  obtain ⟨hi, hgen⟩ := h₂ g hg n U F hU
  obtain ⟨d, hd⟩ := h₃ g hg n U F hU
  obtain ⟨P,hP,ha⟩ := bounded_locus (B := F '' U) _ rfl hi (descend_generic _ hgen) (d + n * d)
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hP
  push Not at hP
  obtain ⟨_, ⟨C,hC,rfl⟩, hn⟩ := hP
  refine ⟨{D | D ∈ U ∧ MvPolynomial.aeval (F D) P ≠ 0}, ?_, ?_⟩
  · refine ⟨⟨C,hC,hn⟩, fun D hD => hU.2.1 D hD.1, ?_, family_open hU.2.2.2.2 P⟩
    rintro D ⟨hD,hnD⟩ E iso
    obtain ⟨he,heq⟩ := hU.2.2.1 D hD E iso
    exact ⟨he, by rw [← heq]; exact hnD⟩
  · intro S f hs hf V ho hc hvar t ht hm
    let L := F '' (U ∩ fiberAt f '' V)
    have hx : F (fiberAt f t) ∈ L := ⟨_, ⟨hm.1, t, ht, rfl⟩, rfl⟩
    have hsL : L ⊆ F '' U := Set.image_mono Set.inter_subset_left
    obtain ⟨hL, p, q, hb, hl⟩ := hd S f hs hf V ho hc hvar ⟨_,hx⟩
    obtain ⟨u,v,hu,hv,hcvr⟩ := common_denom p q hb hl
    exact hm.2 (ha _ (marked_arc hL hsL u v hu hv hcvr _ hx))

end OMA.R_mo_307600_R1
