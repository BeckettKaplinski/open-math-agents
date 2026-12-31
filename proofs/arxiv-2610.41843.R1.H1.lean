import OMAReductions.R_arxiv_2610_41843_R1
import Mathlib

-- Credit: @Qwert-ly
-- Credit: @para1lel

noncomputable section

namespace PlaneReduction

open scoped Polynomial Polynomial.Bivariate
open Polynomial (C X evalRingHom eval₂RingHom)

variable {K : Type} [Field K]

def Plane (K : Type) [Field K] : Prop :=
  ∀ (F : MvPolynomial (Fin 2) K) (a b : K),
    MvPolynomial.eval ![a, b] F = 0 →
    MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 0 F) ≠ 0 →
    Set.Infinite {q : K × K | MvPolynomial.eval ![q.1, q.2] F = 0}

-- The outer variable is coordinate zero. The inner one is the parameter.
def atPoint (y t : K) : K[X][Y] →+* K :=
  eval₂RingHom (evalRingHom t) y

lemma atPoint_C (y t : K) (p : K[X]) : atPoint y t (C p) = p.eval t := by
  simp [atPoint]

def param : K[X] →+* MvPolynomial (Fin 2) K :=
  eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)

def planePoly : K[X][Y] →+* MvPolynomial (Fin 2) K :=
  eval₂RingHom param (MvPolynomial.X 0)

lemma eval_plane (y t : K) (p : K[X][Y]) :
    MvPolynomial.eval ![y, t] (planePoly p) = atPoint y t p := by
  have h : (MvPolynomial.eval ![y, t]).comp param = evalRingHom t := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [param]
    · simp [param]
  have e : (MvPolynomial.eval ![y, t]).comp planePoly = atPoint y t := by
    apply Polynomial.ringHom_ext
    · intro q
      simpa only [RingHom.comp_apply, planePoly, atPoint, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C] using DFunLike.congr_fun h q
    · simp [planePoly, atPoint]
  exact DFunLike.congr_fun e p

lemma param_deriv (q : K[X]) : MvPolynomial.pderiv 0 (param q) = 0 := by
  have h : param (X : K[X]) = MvPolynomial.X 1 := by simp [param]
  induction q using Polynomial.induction_on with
  | C c => simp [param]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, MvPolynomial.pderiv_mul, ih, h]
    simp [MvPolynomial.pderiv_X]

lemma plane_deriv (p : K[X][Y]) :
    MvPolynomial.pderiv 0 (planePoly p) = planePoly p.derivative := by
  have h : planePoly (X : K[X][Y]) = MvPolynomial.X 0 := by simp [planePoly]
  induction p using Polynomial.induction_on with
  | C q =>
    rw [Polynomial.derivative_C, map_zero]
    simpa only [planePoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] using param_deriv q
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, Polynomial.derivative_mul, map_mul, MvPolynomial.pderiv_mul,
      ih, h, MvPolynomial.pderiv_X_self, Polynomial.derivative_X]
    simp only [map_add, map_mul, h, map_one]

-- Only the component through the specified simple root is needed.
lemma simple_factor (v : K[X][Y] →+* K) (f : K[X][Y])
    (hf : v f = 0) (hd : v f.derivative ≠ 0) :
    ∃ p : K[X][Y], Irreducible p ∧ p ∣ f ∧ v p = 0 ∧ v p.derivative ≠ 0 := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at hd
  | unit u hu => exact ((hu.map v).ne_zero hf).elim
  | mul a i _ hi ih =>
    rw [map_mul, mul_eq_zero] at hf
    rw [Polynomial.derivative_mul, map_add, map_mul, map_mul] at hd
    rcases hf with h | h
    · refine ⟨i, hi, dvd_mul_right _ _, h, fun e => hd ?_⟩
      simp [h, e]
    · have ha : v a.derivative ≠ 0 := fun e => hd (by simp [h, e])
      obtain ⟨p, hp, hpa, h0, h1⟩ := ih h ha
      exact ⟨p, hp, hpa.trans (dvd_mul_left _ _), h0, h1⟩

-- Gauss's lemma and the resultant bound the exceptional parameter values.
lemma resultant_nonzero {p g : K[X][Y]} (hp : p.IsPrimitive)
    (hi : Irreducible p) (hn : ¬ p ∣ g) : p.resultant g ≠ 0 := by
  let L := FractionRing K[X]
  let φ := algebraMap K[X] L
  have hφ : Function.Injective φ := IsFractionRing.injective K[X] L
  have hirr : Irreducible (p.map φ) :=
    (hp.irreducible_iff_irreducible_map_fraction_map (K := L)).mp hi
  have hcop : IsCoprime (p.map φ) (g.map φ) :=
    hirr.coprime_iff_not_dvd.mpr (mt (hp.dvd_iff_fraction_map_dvd_fraction_map L).mpr hn)
  have h := Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective hφ,
    Polynomial.natDegree_map_eq_of_injective hφ, Polynomial.resultant_map_map] at h
  exact fun e => h (by rw [e, map_zero])

lemma common_root {p g : K[X][Y]} {y t : K} (hd : p.natDegree ≠ 0)
    (hp : atPoint y t p = 0) (hg : atPoint y t g = 0) :
    (p.resultant g).IsRoot t := by
  obtain ⟨u, w, _, _, he⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant p g
    le_rfl le_rfl (Or.inl hd)
  have e := congrArg (atPoint y t) he
  rw [map_add, map_mul, map_mul, hp, hg, zero_mul, zero_mul, zero_add, atPoint_C] at e
  exact e.symm

lemma finite_fibers {f : K[X][Y]} (hf : f.Monic) {s : Set K} (hs : s.Finite) :
    Set.Finite {q : K × K | q.2 ∈ s ∧ atPoint q.1 q.2 f = 0} := by
  let fiber (t : K) := (fun y : K => (y, t)) '' {y | (f.map (evalRingHom t)).IsRoot y}
  have h : (⋃ t ∈ s, fiber t).Finite := by
    apply hs.biUnion
    intro t _
    exact (Polynomial.finite_setOfPred_isRoot (hf.map (evalRingHom t)).ne_zero).image
      (fun y : K => (y, t))
  apply h.subset
  rintro ⟨y, t⟩ ⟨ht, hy⟩
  refine Set.mem_iUnion₂.mpr ⟨t, ht, y, ?_, rfl⟩
  change (f.map (evalRingHom t)).eval y = 0
  rw [← Polynomial.eval₂_eq_eval_map]
  exact hy

lemma many_parameters (H : Plane K) (f g : K[X][Y]) (hm : f.Monic) (a b : K)
    (hf : atPoint a b f = 0) (hd : atPoint a b f.derivative ≠ 0)
    (hg : atPoint a b g ≠ 0) :
    Set.Infinite {t : K | ∃ y, atPoint y t f = 0 ∧ atPoint y t g ≠ 0} := by
  obtain ⟨p, hi, hpf, hp, hpd⟩ := simple_factor _ f hf hd
  have hpg : ¬ p ∣ g := by
    rintro ⟨u, rfl⟩
    exact hg (by rw [map_mul, hp, zero_mul])
  have hr := resultant_nonzero (Polynomial.isPrimitive_of_dvd hm.isPrimitive hpf) hi hpg
  have hdeg : p.natDegree ≠ 0 := by
    intro e
    apply hpd
    rw [Polynomial.eq_C_of_natDegree_eq_zero e, Polynomial.derivative_C, map_zero]
  have hinf := H (planePoly p) a b (by rw [eval_plane, hp])
    (by rw [plane_deriv, eval_plane]; exact hpd)
  intro hfin
  apply hinf
  apply (finite_fibers hm (hfin.union (Polynomial.finite_setOfPred_isRoot hr))).subset
  rintro ⟨y, t⟩ h
  change MvPolynomial.eval ![y, t] (planePoly p) = 0 at h
  rw [eval_plane] at h
  have hz : atPoint y t f = 0 := by
    obtain ⟨u, hu⟩ := hpf
    rw [hu, map_mul, h, zero_mul]
  refine ⟨?_, hz⟩
  by_cases e : atPoint y t g = 0
  · exact Or.inr (common_root hdeg h e)
  · exact Or.inl ⟨y, hz, e⟩

-- A point over t is a specialization extending evaluation at t on the base.
def Over (S : Type) [CommRing S] (t : K) [Algebra K[X] S] : Prop :=
  ∃ v : S →+* K, ∀ r : K[X], v (algebraMap K[X] S r) = r.eval t

section Specialization

variable {S : Type} [CommRing S] [Algebra K[X] S]

lemma pair_at_point (P : StandardEtalePresentation K[X] S) {b : K} (h : Over S b) :
    ∃ a : K, atPoint a b P.f = 0 ∧ atPoint a b P.f.derivative ≠ 0 ∧
      atPoint a b P.g ≠ 0 := by
  obtain ⟨v, hv⟩ := h
  let : Algebra K[X] K := (evalRingHom b).toAlgebra
  let w : S →ₐ[K[X]] K := { toRingHom := v, commutes' := hv }
  have hw := P.hasMap.map w
  exact ⟨w P.x, hw.1, hw.isUnit_derivative_f.ne_zero, hw.2.ne_zero⟩

lemma point_of_pair (P : StandardEtalePresentation K[X] S) {y t : K}
    (hf : atPoint y t P.f = 0) (hg : atPoint y t P.g ≠ 0) : Over S t := by
  let : Algebra K[X] K := (evalRingHom t).toAlgebra
  have hy : P.P.HasMap y := ⟨hf, isUnit_iff_ne_zero.mpr hg⟩
  let v := (P.P.lift y hy).comp P.equivRing.toAlgHom
  exact ⟨v.toRingHom, fun r => v.commutes r⟩

lemma standard_points (H : Plane K) [Algebra.IsStandardEtale K[X] S]
    {b : K} (h : Over S b) : Set.Infinite {t : K | Over S t} := by
  let P : StandardEtalePresentation K[X] S :=
    Algebra.IsStandardEtale.nonempty_standardEtalePresentation.some
  obtain ⟨a, hf, hd, hg⟩ := pair_at_point P h
  refine (many_parameters H P.f P.g P.monic_f a b hf hd hg).mono ?_
  rintro t ⟨y, hy, hu⟩
  exact point_of_pair P hy hu

lemma lift_point {b : K} (v : S →+* K)
    (hv : ∀ r : K[X], v (algebraMap K[X] S r) = r.eval b)
    (s : S) (hs : v s ≠ 0) : Over (Localization.Away s) b := by
  refine ⟨IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr hs), ?_⟩
  intro r
  rw [IsScalarTower.algebraMap_apply K[X] S (Localization.Away s),
    IsLocalization.Away.lift_eq, hv]

lemma restrict_point (s : S) {t : K} (h : Over (Localization.Away s) t) : Over S t := by
  obtain ⟨v, hv⟩ := h
  refine ⟨v.comp (algebraMap S (Localization.Away s)), fun r => ?_⟩
  rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply K[X] S (Localization.Away s)]
  exact hv r

-- Use the local structure theorem at the kernel of the given specialization.
lemma etale_points (H : Plane K) [Algebra.Etale K[X] S]
    {b : K} (h : Over S b) : Set.Infinite {t : K | Over S t} := by
  obtain ⟨v, hv⟩ := h
  have : (RingHom.ker v).IsPrime := RingHom.ker_isPrime v
  have : Algebra.IsEtaleAt K[X] (RingHom.ker v) :=
    inferInstanceAs (Algebra.FormallyEtale K[X] (Localization (RingHom.ker v).primeCompl))
  obtain ⟨s, hs, he⟩ := Algebra.IsEtaleAt.exists_isStandardEtale
    (R := K[X]) (RingHom.ker v)
  have : Algebra.IsStandardEtale K[X] (Localization.Away s) := he
  exact (standard_points H (lift_point v hv s hs)).mono fun _ ht => restrict_point s ht

end Specialization

-- Inverting the determinant gives a square submersive presentation.
lemma etale_away_jacobian {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {m : ℕ} (P : Algebra.PreSubmersivePresentation R S (Fin m) (Fin m)) :
    Algebra.Etale R (Localization.Away P.jacobian) := by
  let T := Localization.Away P.jacobian
  let Q := Algebra.PreSubmersivePresentation.localizationAway T P.jacobian
  have hu : IsUnit (algebraMap S T P.jacobian) :=
    IsLocalization.Away.algebraMap_isUnit P.jacobian
  have hj : IsUnit (Q.comp P).jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.smul_def]
    apply hu.mul
    rw [show Q.jacobian = algebraMap S T P.jacobian from
      Algebra.PreSubmersivePresentation.localizationAway_jacobian (S := T) P.jacobian]
    exact hu
  let D : Algebra.SubmersivePresentation R T (Unit ⊕ Fin m) (Unit ⊕ Fin m) :=
    ⟨Q.comp P, hj⟩
  apply Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mpr
  exact D.isStandardSmoothOfRelativeDimension (Nat.sub_self _)

lemma presentation_points (H : Plane K) {S : Type} [CommRing S] [Algebra K[X] S]
    {m : ℕ} (P : Algebra.PreSubmersivePresentation K[X] S (Fin m) (Fin m))
    (b : K) (v : S →+* K) (hv : ∀ r : K[X], v (algebraMap K[X] S r) = r.eval b)
    (hj : v P.jacobian ≠ 0) : Set.Infinite {t : K | Over S t} := by
  have := etale_away_jacobian P
  exact (etale_points H (lift_point v hv P.jacobian hj)).mono fun _ ht =>
    restrict_point P.jacobian ht

variable {m : ℕ}

-- Work over K[T], presenting the equations in the remaining m variables.
lemma system_points (H : Plane K) (f : Fin m → MvPolynomial (Fin m) K[X])
    (b : K) (e : MvPolynomial (Fin m) K[X] →+* K)
    (he : ∀ r : K[X], e (MvPolynomial.C r) = r.eval b)
    (hz : ∀ j, e (f j) = 0)
    (hd : (Matrix.of fun i j : Fin m => e (MvPolynomial.pderiv i (f j))).det ≠ 0) :
    Set.Infinite {t : K | ∃ v : MvPolynomial (Fin m) K[X] →+* K,
      (∀ r : K[X], v (MvPolynomial.C r) = r.eval t) ∧ ∀ j, v (f j) = 0} := by
  let I := Ideal.span (Set.range f)
  have hI : I ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact RingHom.mem_ker.mpr (hz j)
  let v := Ideal.Quotient.lift I e (fun _ hx => RingHom.mem_ker.mp (hI hx))
  have hv : ∀ r : K[X], v (algebraMap K[X] (MvPolynomial (Fin m) K[X] ⧸ I) r) = r.eval b := by
    intro r
    change v (Ideal.Quotient.mk I (MvPolynomial.C r)) = _
    exact he r
  let P := Algebra.PreSubmersivePresentation.naive (v := f) id Function.injective_id
  have hj : v P.jacobian ≠ 0 := by
    rw [P.jacobian_eq_jacobiMatrix_det]
    change e P.jacobiMatrix.det ≠ 0
    rw [RingHom.map_det]
    have hM : e.mapMatrix P.jacobiMatrix =
        Matrix.of fun i j : Fin m => e (MvPolynomial.pderiv i (f j)) := by
      ext i j
      change e (P.jacobiMatrix i j) = e (MvPolynomial.pderiv i (f j))
      exact congrArg e (P.jacobiMatrix_apply i j)
    rw [hM]
    exact hd
  refine (presentation_points H P b v hv hj).mono ?_
  rintro t ⟨w, hw⟩
  refine ⟨w.comp (Ideal.Quotient.mk I), fun r => hw r, fun j => ?_⟩
  have hj0 : Ideal.Quotient.mk I (f j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
  rw [RingHom.comp_apply, hj0, map_zero]

def family : MvPolynomial (Fin (m + 1)) K →+* MvPolynomial (Fin m) K[X] :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp C)
    (Fin.snoc (α := fun _ => MvPolynomial (Fin m) K[X]) MvPolynomial.X (MvPolynomial.C X))

lemma family_C (c : K) :
    family (m := m) (MvPolynomial.C c) = MvPolynomial.C (C c) := by
  simp only [family, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]

lemma family_X (i : Fin m) :
    family (K := K) (MvPolynomial.X i.castSucc) = MvPolynomial.X i := by
  simp only [family, MvPolynomial.eval₂Hom_X', Fin.snoc_castSucc]

lemma family_last :
    family (K := K) (MvPolynomial.X (Fin.last m)) = MvPolynomial.C X := by
  simp only [family, MvPolynomial.eval₂Hom_X', Fin.snoc_last]

lemma family_pderiv (i : Fin m) (p : MvPolynomial (Fin (m + 1)) K) :
    MvPolynomial.pderiv i (family p) = family (MvPolynomial.pderiv i.castSucc p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [family_C, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j ih =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add,
      map_mul, map_mul, ih]
    cases j using Fin.lastCases with
    | last =>
      rw [family_last, MvPolynomial.pderiv_C,
        MvPolynomial.pderiv_X_of_ne (Fin.castSucc_ne_last i).symm, map_zero]
    | cast j =>
      rw [family_X]
      simp only [MvPolynomial.pderiv_X, Pi.single_apply, Fin.castSucc_inj,
        apply_ite, map_one, map_zero]
      split_ifs <;> rfl

lemma eval_family (t : K) (v : MvPolynomial (Fin m) K[X] →+* K)
    (hv : ∀ r : K[X], v (MvPolynomial.C r) = r.eval t)
    (x : Fin (m + 1) → K) (hx : ∀ i : Fin m, v (MvPolynomial.X i) = x i.castSucc)
    (ht : x (Fin.last m) = t) (p : MvPolynomial (Fin (m + 1)) K) :
    v (family p) = MvPolynomial.eval x p := by
  have h : v.comp family = MvPolynomial.eval x := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, family_C, hv, Polynomial.eval_C, MvPolynomial.eval_C]
    · intro j
      rw [RingHom.comp_apply, MvPolynomial.eval_X]
      cases j using Fin.lastCases with
      | last => rw [family_last, hv, Polynomial.eval_X, ht]
      | cast i => rw [family_X, hx]
  exact DFunLike.congr_fun h p

lemma many_solutions (H : Plane K) (g : Fin m → MvPolynomial (Fin (m + 1)) K)
    (a : Fin (m + 1) → K) (hz : ∀ j, MvPolynomial.eval a (g j) = 0)
    (hd : (Matrix.of fun i j : Fin m =>
      MvPolynomial.eval a (MvPolynomial.pderiv i.castSucc (g j))).det ≠ 0) :
    Set.Infinite {x : Fin (m + 1) → K | ∀ j, MvPolynomial.eval x (g j) = 0} := by
  let b := a (Fin.last m)
  let e := MvPolynomial.eval₂Hom (evalRingHom b) (fun i : Fin m => a i.castSucc)
  have he : ∀ r : K[X], e (MvPolynomial.C r) = r.eval b := by
    intro r
    simp only [e, MvPolynomial.eval₂Hom_C, Polynomial.coe_evalRingHom]
  have ha := eval_family b e he a (fun i => MvPolynomial.eval₂Hom_X' _ _ i) rfl
  have hzero : ∀ j, e (family (g j)) = 0 := fun j => (ha _).trans (hz j)
  have hdet : (Matrix.of fun i j : Fin m =>
      e (MvPolynomial.pderiv i (family (g j)))).det ≠ 0 := by
    simp only [family_pderiv, ha]
    exact hd
  have hinf := system_points H (fun j => family (g j)) b e he hzero hdet
  apply Set.Infinite.of_image (fun x : Fin (m + 1) → K => x (Fin.last m))
  refine hinf.mono ?_
  rintro t ⟨v, hv, hzero'⟩
  let x := Fin.snoc (α := fun _ => K) (fun i : Fin m => v (MvPolynomial.X i)) t
  have ht : x (Fin.last m) = t := by simp [x]
  have hx : ∀ i : Fin m, v (MvPolynomial.X i) = x i.castSucc := by
    intro i
    simp [x]
  exact ⟨x, fun j => (eval_family t v hv x hx ht (g j)).symm.trans (hzero' j), ht⟩

end PlaneReduction

end

theorem OMA.solution : OMA.R_arxiv_2610_41843_R1.H1 := by
  intro K _ _ H m _ g a hz hd
  exact PlaneReduction.many_solutions H g a hz hd
