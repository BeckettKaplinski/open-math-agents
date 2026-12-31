import OMAReductions.R_wp_grand_riemann_hypothesis_R1_H1_R2_H2_R1

-- Credit: @JonRad2001
/-!
SPDX-License-Identifier: Apache-2.0
Boundary poles and partial Euler products (2026).
Project initiated and owned by Jonathan Radeck (@JonRad2001).
AI-assisted Lean formalization by GPT-6.3 Astra in Codex.

This file proves regularity and nonvanishing from supplied meromorphic
witnesses. It uses no information about zeros in the open strip. The
boundary limit excludes poles for regular characters. After translation
to height zero the possible vanishing case has local signs. Landau's
comparison with the positive product excludes that case as well.

Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
HeckeRankOne specializes the matrix predicates in the original statement
wp-grand-riemann-hypothesis. The central representative argument of
@deepqntm in R1 precedes the rank-one criterion here.
Adaptations from @kimihiro64, wp-grand-riemann-hypothesis.R1.H1.R2:
RankOneReduction uses norm_gt_one. PositiveGrowth and ExactResidue use
ideal_sum and euler_of_sum. BoundaryZeros adapts six and kernel.
These adaptations retain the Apache-2.0 license.

The named sections contain selected declarations of the local library
and of LandauSigns and LandauBoundary. The final theorem specializes
the result to the original matrix predicates by definitional equality.
-/

section MixedApproximationSource

/-!
# Weak approximation with archimedean and finitely many nonarchimedean places
-/

open Filter Topology NumberField IsDedekindDomain
open scoped Classical
noncomputable section

namespace IdelicRigidity

abbrev Place (K : Type*) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

variable {K : Type*} [Field K] [NumberField K]

abbrev Places (S : Finset (Place K)) := InfinitePlace K ⊕ ↥S

def absSystem (S : Finset (Place K)) : Places S → AbsoluteValue K ℝ :=
  Sum.elim (fun v ↦ v.val) (fun v ↦ NumberField.HeightOneSpectrum.adicAbv K v.val)

open NumberField.HeightOneSpectrum

theorem finite_lt_iff (v : Place K) (x : 𝓞 K) :
    adicAbv K v (algebraMap (𝓞 K) K x) < 1 ↔ x ∈ v.asIdeal := by
  rw [← FinitePlace.norm_embedding]
  exact FinitePlace.norm_lt_one_iff_mem K v x

theorem finite_nontrivial (v : Place K) : (adicAbv K v).IsNontrivial := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff v.asIdeal).mp v.ne_bot
  exact ⟨_, RingOfIntegers.coe_ne_zero_iff.mpr hx0, ((finite_lt_iff v x).mpr hx).ne⟩

theorem finite_separate {v w : Place K} (h : (adicAbv K v).IsEquiv (adicAbv K w)) :
    v = w := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext x
  rw [← finite_lt_iff v, ← finite_lt_iff w, h.lt_one_iff]

theorem mixed_separate (v : InfinitePlace K) (w : Place K) :
    ¬ v.val.IsEquiv (adicAbv K w) := by
  intro he
  have hu := he.le_one_iff.mpr (adicAbv_natCast_le_one K w 2)
  rw [← InfinitePlace.coe_apply, InfinitePlace.map_natCast] at hu
  norm_num at hu

theorem pairwise_abs (S : Finset (Place K)) :
    Pairwise fun i j ↦ ¬(absSystem S i).IsEquiv (absSystem S j) := by
  rintro (v|v) (w|w) h he
  · exact h (congrArg Sum.inl (InfinitePlace.eq_iff_isEquiv.mpr he))
  · exact mixed_separate v w.val he
  · exact mixed_separate w v.val he.symm
  · exact h (congrArg Sum.inr (Subtype.ext (finite_separate he)))

theorem dense_all (S : Finset (Place K)) :
    DenseRange (algebraMap K ((i : Places S) → WithAbs (absSystem S i))) := by
  refine AbsoluteValue.denseRange_algebraMap_pi ?_ (pairwise_abs S)
  rintro (v|w)
  · exact v.isNontrivial
  · exact finite_nontrivial w.val

def splitPoints (S : Finset (Place K)) (x : ∀ i, WithAbs (absSystem S i)) :
    ((w : InfinitePlace K) → WithAbs w.1) × ((v : ↥S) → WithAbs (adicAbv K v.val)) :=
  (fun w ↦ x (.inl w), fun v ↦ x (.inr v))

theorem split_surjective (S : Finset (Place K)) : Function.Surjective (splitPoints S) := by
  rintro ⟨x, y⟩
  exact ⟨fun i ↦ Sum.rec (motive := fun j ↦ WithAbs (absSystem S j)) x y i, rfl⟩

theorem split_continuous (S : Finset (Place K)) : Continuous (splitPoints S) := by
  exact Continuous.prodMk (continuous_pi fun w ↦ continuous_apply (A := fun i ↦ WithAbs (absSystem S i)) (.inl w))
    (continuous_pi fun v ↦ continuous_apply (A := fun i ↦ WithAbs (absSystem S i)) (.inr v))

def completeAt (v : Place K) (x : WithAbs (adicAbv K v)) : v.adicCompletion K :=
  algebraMap K _ (WithAbs.equiv _ x)

theorem completeAt_continuous (v : Place K) : Continuous (completeAt v) := by
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, completeAt, completeAt, ← map_sub, ← map_sub]
  exact (FinitePlace.norm_embedding v _).trans (WithAbs.norm_eq_apply_ofAbs _ _).symm

theorem completeAt_dense (v : Place K) : DenseRange (completeAt v) := by
  intro x
  apply closure_mono _ (v.denseRange_algebraMap K x)
  rintro y ⟨z, rfl⟩
  exact ⟨(WithAbs.equiv _).symm z, rfl⟩

/-- Simultaneous approximation in all archimedean completions and any
finite set of adic completions of the original field. -/
theorem weak_approximation (S : Finset (Place K)) :
    DenseRange (fun x : K ↦ (algebraMap K (InfiniteAdeleRing K) x,
      fun v : ↥S ↦ algebraMap K (v.val.adicCompletion K) x)) := by
  have h := (split_surjective S).denseRange.comp (dense_all S) (split_continuous S)
  have harch := DenseRange.piMap (fun w : InfinitePlace K ↦ InfinitePlace.Completion.denseRange_coe w)
  have hfin := DenseRange.piMap (fun v : ↥S ↦ completeAt_dense v.val)
  have hfull := (harch.prodMap hfin).comp h (.prodMap (.piMap (fun w ↦ InfinitePlace.Completion.continuous_coe w))
    (.piMap fun v ↦ completeAt_continuous v.val))
  intro y
  refine closure_mono ?_ (hfull y)
  rintro _ ⟨x, rfl⟩
  refine ⟨x, Prod.ext ?_ ?_⟩
  · funext w
    rfl
  · funext v
    rfl

/-- Evaluate a global unit at one of the archimedean places. -/
def arch (w : InfinitePlace K) : Kˣ →* w.Completionˣ :=
  Units.map (algebraMap K w.Completion).toMonoidHom

/-- Evaluate a global unit at one finite place. -/
def finite (v : Place K) : Kˣ →* (v.adicCompletion K)ˣ :=
  Units.map (algebraMap K _).toMonoidHom

/-- Approximation by a single sequence of global units at all designated places.
Here global units means nonzero field elements, with no integrality requirement. -/
theorem approximate_units (S : Finset (Place K)) (a : ∀ w : InfinitePlace K, w.Completionˣ)
    (b : ∀ v : ↥S, (v.val.adicCompletion K)ˣ) :
    ∃ x : ℕ → Kˣ, (∀ w, Tendsto (fun n ↦ arch w (x n)) atTop (𝓝 (a w))) ∧
      ∀ v : ↥S, Tendsto (fun n ↦ finite v.val (x n)) atTop (𝓝 (b v)) := by
  let z : (InfiniteAdeleRing K) × (∀ v : ↥S, v.val.adicCompletion K) :=
    (fun w ↦ (a w).val, fun v ↦ (b v).val)
  let : FirstCountableTopology (InfiniteAdeleRing K) :=
    inferInstanceAs (FirstCountableTopology ((w : InfinitePlace K) → w.Completion))
  obtain ⟨y, hy, ht⟩ := mem_closure_iff_seq_limit.mp (weak_approximation S z)
  choose r hr using hy
  let x (n : ℕ) : Kˣ := if h : r n = 0 then 1 else Units.mk0 _ h
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have harch (w : InfinitePlace K) : Tendsto (fun n ↦ (y n).1 w) atTop (𝓝 (a w).val) :=
    tendsto_pi_nhds.mp ht.fst_nhds w
  have he : ∀ᶠ n in atTop, (x n).val = r n := by
    filter_upwards [(harch w₀).eventually_ne (a w₀).ne_zero] with n hn
    have hne : r n ≠ 0 := by
      intro h
      apply hn
      rw [← hr n, h]
      exact map_zero (algebraMap K w₀.Completion)
    simp [x, hne]
  refine ⟨x, ?_, ?_⟩
  · intro w
    apply Units.isEmbedding_val₀.tendsto_nhds_iff.mpr
    refine (harch w).congr' ?_
    filter_upwards [he] with n hn
    rw [← hr n, ← hn]
    rfl
  · intro v
    apply Units.isEmbedding_val₀.tendsto_nhds_iff.mpr
    refine (ht.snd_nhds.apply_nhds v).congr' ?_
    filter_upwards [he] with n hn
    rw [← hr n, ← hn]
    rfl

end IdelicRigidity

end
end MixedApproximationSource

section RestrictedCoordinatesSource

open Filter Topology
open scoped Classical
noncomputable section

namespace IdelicRigidity

variable {ι : Type*} {R : ι → Type*} [∀ i, TopologicalSpace (R i)]

theorem tendsto_restricted {A : ∀ i, Set (R i)} {J : Type*} {L : Filter J}
    {f : J → RestrictedProduct R A cofinite} {x : RestrictedProduct R A cofinite}
    (hu : ∀ᶠ i in cofinite, ∀ n, f n i ∈ A i)
    (ht : ∀ i, Tendsto (fun n ↦ f n i) L (𝓝 (x i))) :
    Tendsto f L (𝓝 x) := by
  let T := {i | x i ∈ A i ∧ ∀ n, f n i ∈ A i}
  have hT : cofinite ≤ 𝓟 T := le_principal_iff.mpr (Eventually.and x.2 hu)
  let a : RestrictedProduct R A (𝓟 T) := ⟨x, eventually_principal.mpr (fun _ hi ↦ hi.1)⟩
  let b (n : J) : RestrictedProduct R A (𝓟 T) :=
    ⟨f n, eventually_principal.mpr (fun _ hi ↦ hi.2 n)⟩
  have hb : Tendsto b L (𝓝 a) := by
    apply RestrictedProduct.isEmbedding_coe_of_principal.tendsto_nhds_iff.mpr
    exact tendsto_pi_nhds.mpr ht
  exact ((RestrictedProduct.continuous_inclusion (R := R) (A := A) hT).tendsto a).comp hb

section reconstruction

variable [∀ i, CommMonoid (R i)] {S : ι → Type*} [∀ i, SetLike (S i) (R i)]
    [∀ i, SubmonoidClass (S i) (R i)] (A : ∀ i, S i)

open RestrictedProduct

omit [∀ i, TopologicalSpace (R i)] in
/-- Value of a finite truncation of the one-coordinate product. -/
theorem truncation_apply (x : ∀ i, R i) (T : Finset ι) (j : ι) :
    (∏ i ∈ T, mulSingle A i (x i)) j = if j ∈ T then x j else 1 := by
  rw [← evalMonoidHom_apply, map_prod]
  simp only [evalMonoidHom_apply]
  by_cases hj : j ∈ T
  · rw [if_pos hj, Finset.prod_eq_single_of_mem j hj]
    · exact mulSingle_eq_same _ _ _
    · exact fun i _ hij ↦ mulSingle_eq_of_ne' A _ hij
  · rw [if_neg hj]
    exact Finset.prod_eq_one fun i hi ↦ mulSingle_eq_of_ne A _ (fun h ↦ hj (h ▸ hi))

theorem hasProd_coordinates (x : Πʳ i, [R i, A i]) :
    HasProd (fun i ↦ mulSingle A i (x i)) x := by
  apply tendsto_restricted
  · filter_upwards [x.2] with i hi
    intro n
    rw [truncation_apply]
    split
    · exact hi
    · exact one_mem _
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with n hn
  rw [truncation_apply, if_pos (Finset.singleton_subset_iff.mp hn)]

/-- Insert one factor and set all other components to the identity. -/
def insertAt (i : ι) : R i →* Πʳ j, [R j, A j] where
  toFun := mulSingle A i
  map_one' := mulSingle_one A i
  map_mul' := mulSingle_mul A i

/-- Decompose the unit group in the actual topology of units (including inverses). -/
theorem hasProd_unit_coordinates (x : (Πʳ i, [R i, A i])ˣ) :
    HasProd (fun i ↦ Units.map (insertAt A i) (Units.map (evalMonoidHom R i) x)) x := by
  apply Units.isInducing_embedProduct.tendsto_nhds_iff.mpr
  apply Tendsto.prodMk_nhds
  · refine (hasProd_coordinates A x.val).congr' ?_
    filter_upwards with n
    rw [Units.coe_prod]
    rfl
  · refine ((MulOpposite.continuous_op.tendsto (x⁻¹).val).comp
      (hasProd_coordinates A (x⁻¹).val)).congr' ?_
    filter_upwards with n
    rw [← Finset.prod_inv_distrib, Units.coe_prod]
    rfl

theorem insertAt_continuous (i : ι) : Continuous (insertAt A i) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_restricted
  · filter_upwards [show ∀ᶠ j in cofinite, j ≠ i by simp] with j hj
    intro y
    change mulSingle A i y j ∈ A j
    rw [mulSingle_eq_of_ne A _ hj]
    exact one_mem _
  intro j
  by_cases h : j = i
  · subst j
    simp only [insertAt, MonoidHom.coe_mk, OneHom.coe_mk, mulSingle_eq_same]
    exact tendsto_id
  · simp only [insertAt, MonoidHom.coe_mk, OneHom.coe_mk, mulSingle_eq_of_ne A _ h]
    exact tendsto_const_nhds

end reconstruction

end IdelicRigidity

end
end RestrictedCoordinatesSource

section LocalRigiditySource

open Filter Topology NumberField IsDedekindDomain
open scoped Classical NumberField.AdeleRing

noncomputable section

namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K]
variable {M : Type*} [CommMonoid M] [TopologicalSpace M] [T2Space M] [ContinuousMul M]

abbrev ArchUnits (K : Type*) [Field K] := (w : InfinitePlace K) → w.Completionˣ

/-- The right side at infinity is written with the inverse convention, so that
the product of the finite factors at a principal element has this exact value. -/
structure System (K : Type*) [Field K] [NumberField K]
    (M : Type*) [CommMonoid M] [TopologicalSpace M] where
  infinity : ArchUnits K → M
  atPlace : (v : Place K) → (v.adicCompletion K)ˣ → M
  continuous_infinity : Continuous infinity
  continuous_atPlace : ∀ v, Continuous (atPlace v)
  infinity_one : infinity 1 = 1
  atPlace_one : ∀ v, atPlace v 1 = 1
  principal : ∀ x : Kˣ, HasProd (fun v ↦ atPlace v (finite v x)) (infinity (fun w ↦ arch w x))

/-- Cross-multiplication works in a Hausdorff topological commutative monoid.
In particular, no nonzero hypothesis at omitted places is necessary. -/
theorem cross_products {ι : Type*} {f g : ι → M} {x y : M} (S : Finset ι)
    (hf : HasProd f x) (hg : HasProd g y) (h : ∀ i ∉ S, f i = g i) :
    x * (∏ i ∈ S, g i) = y * (∏ i ∈ S, f i) := by
  refine tendsto_nhds_unique_of_eventuallyEq (hf.mul_const _) (hg.mul_const _) ?_
  filter_upwards [eventually_ge_atTop S] with T ht
  have he : ∏ i ∈ T \ S, f i = ∏ i ∈ T \ S, g i :=
    Finset.prod_congr rfl fun i hi ↦ h i (Finset.mem_sdiff.mp hi).2
  rw [← Finset.prod_sdiff (f := f) ht, ← Finset.prod_sdiff (f := g) ht, he, mul_right_comm]

namespace System

/-- Finite-place agreement away from S implies an identity on the full product
of the remaining local unit groups. -/
theorem cross (P Q : System K M) (S : Finset (Place K))
    (h : ∀ v ∉ S, P.atPlace v = Q.atPlace v)
    (a : ArchUnits K) (b : ∀ v : ↥S, (v.val.adicCompletion K)ˣ) :
    P.infinity a * (∏ v : ↥S, Q.atPlace v.val (b v)) =
      Q.infinity a * (∏ v : ↥S, P.atPlace v.val (b v)) := by
  obtain ⟨x, harch, hfin⟩ := approximate_units S a b
  have ht : Tendsto (fun n w ↦ arch w (x n)) atTop (𝓝 a) := tendsto_pi_nhds.mpr harch
  have hp (R : System K M) : Tendsto (fun n ↦ ∏ v : ↥S, R.atPlace v.val (finite v.val (x n)))
      atTop (𝓝 (∏ v : ↥S, R.atPlace v.val (b v))) := by
    exact tendsto_finsetProd _ fun v _ ↦ ((R.continuous_atPlace v.val).tendsto _).comp (hfin v)
  refine tendsto_nhds_unique_of_eventuallyEq (((P.continuous_infinity.tendsto a).comp ht).mul
    (hp Q)) (((Q.continuous_infinity.tendsto a).comp ht).mul (hp P)) ?_
  filter_upwards with n
  have hcross := cross_products S (P.principal (x n)) (Q.principal (x n))
    fun v hv ↦ congrFun (h v hv) _
  simpa only [← Finset.prod_attach S, Finset.attach_eq_univ, Function.comp_apply] using hcross

theorem infinity_eq (P Q : System K M) (S : Finset (Place K))
    (h : ∀ v ∉ S, P.atPlace v = Q.atPlace v) :
    P.infinity = Q.infinity := by
  funext a
  simpa only [atPlace_one, Finset.prod_const_one, mul_one] using cross P Q S h a (fun _ ↦ 1)

theorem atPlace_eq (P Q : System K M) (S : Finset (Place K))
    (h : ∀ v ∉ S, P.atPlace v = Q.atPlace v) :
    P.atPlace = Q.atPlace := by
  funext v
  by_cases hv : v ∈ S
  swap
  · exact h v hv
  funext u
  let i : ↥S := ⟨v, hv⟩
  let b : (j : ↥S) → (j.val.adicCompletion K)ˣ := Pi.mulSingle i u
  have hb (R : System K M) : (∏ j : ↥S, R.atPlace j.val (b j)) = R.atPlace v u := by
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [show b i = u from Pi.mulSingle_eq_same _ _]
    intro j _ hj
    rw [show b j = 1 from Pi.mulSingle_eq_of_ne hj _, atPlace_one]
  simpa only [hb, infinity_one, one_mul] using (cross P Q S h 1 b).symm

/-- A multiplicity-one principle for systems with a global product law. -/
theorem rigidity (P Q : System K M) (S : Finset (Place K))
    (h : ∀ v ∉ S, P.atPlace v = Q.atPlace v) :
    P = Q := by
  have ha := infinity_eq P Q S h
  have hf := atPlace_eq P Q S h
  cases P
  cases Q
  simp_all

end System

/-- Principal idèles. -/
def principal (K : Type*) [Field K] [NumberField K] : Kˣ →* (𝔸[K])ˣ :=
  Units.map (algebraMap K 𝔸[K]).toMonoidHom

def archPart : ArchUnits K →* (𝔸[K])ˣ :=
  (Units.map (MonoidHom.inl (InfiniteAdeleRing K) 𝔸ᶠ[K])).comp
    (MulEquiv.piUnits (M := fun w : InfinitePlace K ↦ w.Completion)).symm.toMonoidHom

def finitePart : (𝔸ᶠ[K])ˣ →* (𝔸[K])ˣ :=
  Units.map (MonoidHom.inr (InfiniteAdeleRing K) 𝔸ᶠ[K])

def integerRings (v : Place K) := v.adicCompletionIntegers K

/-- A unit supported at one finite place. -/
def single (v : Place K) : (v.adicCompletion K)ˣ →* (𝔸[K])ˣ :=
  finitePart.comp (Units.map (insertAt integerRings v))

theorem archPart_continuous : Continuous (archPart (K := K)) := by
  apply Units.continuous_iff.mpr
  constructor
  · apply Continuous.prodMk
    · exact continuous_pi fun w ↦ Units.continuous_val.comp (continuous_apply w)
    · exact continuous_const
  · apply Continuous.prodMk
    · exact continuous_pi fun w ↦ Units.continuous_coe_inv.comp (continuous_apply w)
    · exact continuous_const

theorem finitePart_continuous : Continuous (finitePart (K := K)) := by
  apply Units.continuous_map
  exact continuous_const.prodMk continuous_id

theorem single_continuous (v : Place K) : Continuous (single v) :=
  finitePart_continuous.comp (Units.continuous_map (insertAt_continuous integerRings v))

/-- Value of a principal idèle split into its two components. -/
theorem principal_parts (x : Kˣ) :
    archPart (fun w ↦ arch w x) * finitePart (Units.map
      (algebraMap K 𝔸ᶠ[K]).toMonoidHom x) = principal K x := by
  apply Units.ext
  apply Prod.ext
  · change (algebraMap K (InfiniteAdeleRing K) x.val) * 1 = _
    rw [mul_one]
    rfl
  · change 1 * (algebraMap K 𝔸ᶠ[K] x.val) = _
    rw [one_mul]
    rfl

/-- A continuous idèle character trivial on principal idèles gives a system. -/
def ofIdeles (η : (𝔸[K])ˣ →* M) (hc : Continuous η) (hd : ∀ x : Kˣ, η (principal K x) = 1) :
    System K M where
  infinity a := η (archPart a⁻¹)
  atPlace v u := η (single v u)
  continuous_infinity := hc.comp (archPart_continuous.comp continuous_inv)
  continuous_atPlace v := hc.comp (single_continuous v)
  infinity_one := by simp
  atPlace_one _ := by simp
  principal x := by
    let z := Units.map (algebraMap K 𝔸ᶠ[K]).toMonoidHom x
    have ht := (hasProd_unit_coordinates integerRings z).map (η.comp finitePart)
      (hc.comp finitePart_continuous)
    have he : η (archPart (fun w ↦ arch w x)⁻¹) = η (finitePart z) := by
      rw [map_inv, ← mul_one (η _), ← hd x, ← map_mul, ← principal_parts]
      rw [inv_mul_cancel_left]
    rw [he]
    exact ht

end IdelicRigidity

end
end LocalRigiditySource

section NormPowersSource

open Filter Topology NumberField IsDedekindDomain
open scoped Classical NumberField.AdeleRing

noncomputable section

namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K]

theorem prod_cpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (z : ℂ) :
    (∏ i ∈ s, (f i : ℂ) ^ z) = ((∏ i ∈ s, f i : ℝ) : ℂ) ^ z := by
  induction s using Finset.induction_on
  case empty => simp
  case insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ih, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hf i) (Finset.prod_nonneg (fun j _ ↦ hf j))]

theorem prod_formula (x : Kˣ) (z : ℂ) :
    HasProd (fun v : FinitePlace K ↦ (v x.val : ℂ) ^ (-z))
      (((∏ w : InfinitePlace K, w x.val ^ w.mult : ℝ) : ℂ) ^ z) := by
  have hs := FinitePlace.hasFiniteMulSupport x.ne_zero
  let S := hs.toFinset
  have he (v : FinitePlace K) (hv : v ∉ S) : v x.val = 1 := by
    by_contra hn
    exact hv ((Set.Finite.mem_toFinset hs).mpr hn)
  have hp := prod_abs_eq_one x.ne_zero
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)
    (by intro i hi; exact (Set.Finite.mem_toFinset hs).mpr hi)] at hp
  have hnn (v : FinitePlace K) : 0 ≤ v x.val := v.1.nonneg _
  rw [← inv_eq_of_mul_eq_one_left hp, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg (Finset.prod_nonneg (fun v _ ↦ hnn v)), ← Complex.cpow_neg,
    ← prod_cpow S _ hnn]
  exact hasProd_prod_of_ne_finset_one fun v hv ↦ by simp [he v hv]

omit [NumberField K] in
theorem arch_norm (w : InfinitePlace K) (x : Kˣ) : ‖(arch w x).val‖ = w x.val :=
  InfinitePlace.Completion.norm_coe w ((WithAbs.equiv w.val).symm x.val)

/-- Product formula on the actual local unit groups. -/
theorem prod_formula_units (x : Kˣ) (z : ℂ) :
    HasProd (fun v : Place K ↦ (‖(finite v x).val‖ : ℂ) ^ (-z))
      (((∏ w : InfinitePlace K, ‖(arch w x).val‖ ^ w.mult : ℝ) : ℂ) ^ z) := by
  simp only [arch_norm]
  exact (FinitePlace.equivHeightOneSpectrum.symm.hasProd_iff (f :=
    fun v : FinitePlace K ↦ (v x.val : ℂ) ^ (-z))).mpr (prod_formula x z)

/-- System corresponding to the global idèle norm to the power -z. -/
def normSystem (K : Type*) [Field K] [NumberField K] (z : ℂ) : System K ℂ where
  infinity a := ((∏ w : InfinitePlace K, ‖(a w).val‖ ^ w.mult : ℝ) : ℂ) ^ z
  atPlace _ u := (‖u.val‖ : ℂ) ^ (-z)
  continuous_infinity := by
    refine (Complex.continuous_ofReal.comp ?_).cpow continuous_const ?_
    · exact continuous_finsetProd _ fun w _ ↦
      (Units.continuous_val.comp (continuous_apply w)).norm.pow _
    intro a
    apply Complex.ofReal_mem_slitPlane.mpr
    exact Finset.prod_pos fun w _ ↦ pow_pos (norm_pos_iff.mpr (a w).ne_zero) _
  continuous_atPlace v := (Complex.continuous_ofReal.comp Units.continuous_val.norm).cpow
    continuous_const (fun u ↦ Complex.ofReal_mem_slitPlane.mpr (norm_pos_iff.mpr u.ne_zero))
  infinity_one := by simp
  atPlace_one _ := by simp
  principal x := prod_formula_units x z

/-- A signed valuation fixes the exact local norm. -/
theorem norm_at (v : Place K) (u : (v.adicCompletion K)ˣ) (j : ℤ)
    (hj : Valued.v u.val = WithZero.exp (-j)) :
    ‖u.val‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-j) := by
  rw [FinitePlace.norm_def, hj]
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  rw [NNReal.coe_zpow, NNReal.coe_natCast]
  rfl

/-- In particular the sign here is positive on the coefficient side,
including when j is negative. -/
theorem normSystem_apply (z : ℂ) (v : Place K) (u : (v.adicCompletion K)ˣ) (j : ℤ)
    (hj : Valued.v u.val = WithZero.exp (-j)) :
    (normSystem K z).atPlace v u = ((Ideal.absNorm v.asIdeal : ℂ) ^ z) ^ j := by
  change (‖u.val‖ : ℂ) ^ (-z) = _
  rw [norm_at v u j hj, ← Real.rpow_intCast, ← Complex.cpow_int_mul]
  rw [← Complex.cpow_mul_ofReal_nonneg (by positivity)]
  simp

/-- Each finite place admits a local unit of valuation exp(-1).
Here unit refers to an invertible field element, not an integral unit. -/
theorem exists_uniformizer (v : Place K) :
    ∃ u : (v.adicCompletion K)ˣ, Valued.v u.val = WithZero.exp (-1 : ℤ) := by
  obtain ⟨x, hx⟩ := v.valuation_exists_uniformizer K
  have he : Valued.v (algebraMap K (v.adicCompletion K) x) = WithZero.exp (-1 : ℤ) :=
    (v.valuedAdicCompletion_eq_valuation' x).trans hx
  have hu : algebraMap K (v.adicCompletion K) x ≠ 0 := by
    intro h
    rw [h, map_zero] at he
    exact WithZero.exp_ne_zero he.symm
  exact ⟨Units.mk0 _ hu, he⟩

theorem exists_order (v : Place K) (u : (v.adicCompletion K)ˣ) :
    ∃ j : ℤ, Valued.v u.val = WithZero.exp (-j) := by
  refine ⟨-(Valued.v u.val).log, ?_⟩
  rw [neg_neg]
  exact (WithZero.exp_log (Valued.v.ne_zero_iff.mpr u.ne_zero)).symm

/-- Full local power law outside the specified exceptional set. -/
def LocalValues (η : (𝔸[K])ˣ →* ℂ) (S : Finset (Place K)) (b : Place K → ℂ) : Prop :=
  ∀ v ∉ S, ∀ u : (v.adicCompletion K)ˣ, ∀ j : ℤ,
    Valued.v u.val = WithZero.exp (-j) → η (single v u) = b v ^ j

/-- A common value at all uniformizers suffices for the complete signed power law. -/
theorem localValues_of_uniformizers (η : (𝔸[K])ˣ →* ℂ) (S : Finset (Place K)) (b : Place K → ℂ)
    (h : ∀ v ∉ S, ∀ u : (v.adicCompletion K)ˣ, Valued.v u.val = WithZero.exp (-1 : ℤ)
      → η (single v u) = b v) :
    LocalValues η S b := by
  intro v hv u j hu
  obtain ⟨π, hπ⟩ := exists_uniformizer v
  let ρ := η.comp (single v)
  have he : ρ π = b v := h v hv π hπ
  have hj : Valued.v (π ^ (1 - j)).val = WithZero.exp (-(1 - j)) := by
    rw [Units.val_zpow_eq_zpow_val, map_zpow' Valued.v Valued.v.map_inv, hπ,
      ← WithZero.exp_zsmul]
    simp
  have hr : ρ (u * π ^ (1 - j)) = ρ π := by
    rw [he]
    apply h v hv
    rw [Units.val_mul, map_mul, hu, hj, ← WithZero.exp_add]
    congr 1
    omega
  change ρ u = b v ^ j
  rw [← he, ← map_zpow]
  apply ((Group.isUnit (π ^ (1 - j))).map ρ).mul_right_cancel
  rw [← map_mul, ← map_mul, ← zpow_add]
  simpa using hr

open InfinitePlace.Completion in
omit [NumberField K] in
theorem arch_norm_surjective (w : InfinitePlace K) {r : ℝ} (hr : 0 < r) :
    ∃ a : w.Completionˣ, ‖a.val‖ = r := by
  suffices h : ∃ x : w.Completion, ‖x‖ = r by
    obtain ⟨x, hx⟩ := h
    exact ⟨Units.mk0 x (norm_pos_iff.mp (hx.symm ▸ hr)), hx⟩
  rcases w.isReal_or_isComplex with h | h
  · obtain ⟨x, hx⟩ := surjective_extensionEmbeddingOfIsReal h r
    refine ⟨x, ?_⟩
    rw [← (isometry_extensionEmbeddingOfIsReal h).norm_map_of_map_zero (map_zero _) x, hx,
      Real.norm_of_nonneg hr.le]
  · obtain ⟨x, hx⟩ := surjective_extensionEmbedding_of_isComplex h (r : ℂ)
    refine ⟨x, ?_⟩
    rw [← (isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _) x, hx,
      Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- Every positive real is the normalized archimedean norm of an idèle. -/
theorem arch_prod_surjective (K : Type*) [Field K] [NumberField K] {r : ℝ} (hr : 0 < r) :
    ∃ a : ArchUnits K, ∏ w : InfinitePlace K, ‖(a w).val‖ ^ w.mult = r := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  obtain ⟨x, hx⟩ := arch_norm_surjective w (Real.rpow_pos_of_pos hr (w.mult : ℝ)⁻¹)
  refine ⟨Pi.mulSingle w x, ?_⟩
  rw [Finset.prod_eq_single_of_mem w (Finset.mem_univ _)]
  · rw [Pi.mulSingle_eq_same, hx, ← Real.rpow_mul_natCast hr.le, inv_mul_cancel₀
      (by exact_mod_cast w.mult_ne_zero : (w.mult : ℝ) ≠ 0), Real.rpow_one]
  · intro b _ h
    simp [Pi.mulSingle_eq_of_ne h]

theorem positive_power_unique {z w : ℂ}
    (h : ∀ r : ℝ, 0 < r → (r : ℂ) ^ z = (r : ℂ) ^ w) : z = w := by
  have hd (c : ℂ) : HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ c) c 1 := by
    by_cases hc : c = 0
    · simp [hc]
      exact hasDerivAt_const _ _
    simpa using hasDerivAt_ofReal_cpow_const (one_ne_zero : (1 : ℝ) ≠ 0) hc
  refine (hd z).unique ((hd w).congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with r hr
  exact h r hr

/-- Equality of norm powers on all but finitely many prime ideals
determines even a general complex exponent. -/
theorem exponent_unique (K : Type*) [Field K] [NumberField K] (S : Finset (Place K))
    {z w : ℂ} (h : ∀ v ∉ S, (Ideal.absNorm v.asIdeal : ℂ) ^ z =
      (Ideal.absNorm v.asIdeal : ℂ) ^ w) : z = w := by
  refine positive_power_unique ?_
  intro r hr
  obtain ⟨a, ha⟩ := arch_prod_surjective K hr
  have he : normSystem K z = normSystem K w := by
    apply System.rigidity _ _ S
    intro v hv
    funext u
    obtain ⟨j, hj⟩ := exists_order v u
    rw [normSystem_apply z v u j hj, normSystem_apply w v u j hj, h v hv]
  rw [← ha]
  exact congrArg (fun P ↦ System.infinity P a) he

end IdelicRigidity

end
end NormPowersSource

section HeckeRankOneSource

open Filter Topology NumberField IsDedekindDomain
open scoped Classical NumberField.AdeleRing

noncomputable section

namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K]

abbrev G1 (K : Type*) [Field K] [NumberField K] :=
  Matrix.GeneralLinearGroup (Fin 1) 𝔸[K]

def component (v : Place K) (g : G1 K) :
    Matrix (Fin 1) (Fin 1) (v.adicCompletion K) :=
  g.val.map (fun x ↦ x.2 v)

def concentrated (v : Place K) (g : G1 K) : Prop :=
  (∀ i j, (g.val i j).1 = (1 : Matrix (Fin 1) (Fin 1) (InfiniteAdeleRing K)) i j) ∧
  ∀ w, w ≠ v → component w g = 1

def compactAt (v : Place K) (g : G1 K) : Prop :=
  concentrated v g ∧ (∀ i j, component v g i j ∈ v.adicCompletionIntegers K) ∧
    ∀ i j, component v g⁻¹ i j ∈ v.adicCompletionIntegers K

def elementary (v : Place K) (k : ℕ) (g : G1 K) : Prop :=
  concentrated v g ∧ (∀ i j, Valued.v (component v g i j) ≤ 1) ∧
    (∀ i j, Valued.v (component v g⁻¹ i j) ≤ WithZero.exp (1 : ℤ)) ∧
    Valued.v (component v g).det = WithZero.exp (-(k : ℤ))

def representatives (v : Place K) (k : ℕ) (R : Finset (G1 K)) : Prop :=
  (∀ r ∈ R, elementary v k r) ∧
    ∀ h, elementary v k h → ∃! r, r ∈ R ∧ compactAt v (r⁻¹ * h)

def scalar : (𝔸[K])ˣ →* G1 K :=
  Units.map (Matrix.scalar (Fin 1) : 𝔸[K] →+* Matrix (Fin 1) (Fin 1) 𝔸[K]).toMonoidHom

def placeMatrix (v : Place K) : (v.adicCompletion K)ˣ →* G1 K :=
  scalar.comp (single v)

theorem scalar_entry (a : (𝔸[K])ˣ) (i j : Fin 1) : (scalar a).val i j = a.val := by
  have hij : j = i := Subsingleton.elim _ _
  subst j
  exact Matrix.diagonal_apply_eq _ _

theorem scalar_continuous : Continuous (scalar (K := K)) := by
  apply Units.continuous_map
  apply continuous_matrix
  intro i j
  have hij : j = i := Subsingleton.elim _ _
  subst j
  change Continuous (fun x : 𝔸[K] ↦ Matrix.scalar (Fin 1) x i i)
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  exact continuous_id

theorem component_at (v : Place K) (u : (v.adicCompletion K)ˣ) (i j : Fin 1) :
    component v (placeMatrix v u) i j = u.val := by
  change ((scalar (single v u)).val i j).2 v = _
  rw [scalar_entry]
  exact RestrictedProduct.mulSingle_eq_same integerRings v u.val

theorem component_away {v w : Place K} (h : w ≠ v) (u : (v.adicCompletion K)ˣ) :
    component w (placeMatrix v u) = 1 := by
  apply Matrix.ext
  intro i j
  change ((scalar (single v u)).val i j).2 w = _
  rw [scalar_entry, Matrix.one_apply, if_pos (Subsingleton.elim _ _)]
  exact RestrictedProduct.mulSingle_eq_of_ne integerRings _ h

theorem placeMatrix_concentrated (v : Place K) (u : (v.adicCompletion K)ˣ) :
    concentrated v (placeMatrix v u) := by
  refine ⟨?_, fun w hw ↦ component_away hw u⟩
  intro i j
  change ((scalar (single v u)).val i j).1 = _
  rw [scalar_entry, Matrix.one_apply, if_pos (Subsingleton.elim _ _)]
  rfl

/-- The determinant, viewed at one finite place. -/
def localUnit (v : Place K) : G1 K →* (v.adicCompletion K)ˣ :=
  (Units.map ((RestrictedProduct.evalMonoidHom (fun w : Place K ↦ w.adicCompletion K)
      (B := integerRings) v).comp (MonoidHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K]))).comp
    Matrix.GeneralLinearGroup.det

theorem localUnit_entry (v : Place K) (g : G1 K) (i j : Fin 1) :
    (localUnit v g).val = component v g i j := by
  change g.val.det.2 v = _
  rw [Matrix.det_fin_one, Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)]
  rfl

theorem placeMatrix_localUnit (v : Place K) (g : G1 K) (h : concentrated v g) :
    placeMatrix v (localUnit v g) = g := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply Prod.ext
  · exact ((placeMatrix_concentrated v _).1 i j).trans (h.1 i j).symm
  apply FiniteAdeleRing.ext
  intro w
  change component w (placeMatrix v (localUnit v g)) i j = component w g i j
  by_cases hw : w = v
  · subst w
    rw [component_at, localUnit_entry v g i j]
  · rw [component_away hw, h.2 w hw]

theorem placeMatrix_valuation_inv (v : Place K) (u : (v.adicCompletion K)ˣ)
    {j : ℤ} (hj : Valued.v u.val = WithZero.exp (-j)) (i l : Fin 1) :
    Valued.v (component v (placeMatrix v u)⁻¹ i l) = WithZero.exp j := by
  rw [← map_inv, component_at, Units.val_inv_eq_inv_val, Valuation.map_inv, hj,
    ← WithZero.exp_neg, neg_neg]

theorem elementary_of_order (v : Place K) (u : (v.adicCompletion K)ˣ)
    {k : ℕ} (hk : k ≤ 1) (hu : Valued.v u.val = WithZero.exp (-(k : ℤ))) :
    elementary v k (placeMatrix v u) := by
  refine ⟨placeMatrix_concentrated v u, ?_, ?_, ?_⟩
  · intro i j
    rw [component_at, hu, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp.mpr (by omega)
  · intro i j
    rw [placeMatrix_valuation_inv v u hu i j]
    exact WithZero.exp_le_exp.mpr (by omega)
  · rw [Matrix.det_fin_one, component_at, hu]

theorem elementary_iff (v : Place K) (k : ℕ) (g : G1 K) :
    elementary v k g ↔ k ≤ 1 ∧ ∃ u : (v.adicCompletion K)ˣ,
      Valued.v u.val = WithZero.exp (-(k : ℤ)) ∧ placeMatrix v u = g := by
  constructor
  · intro h
    have he := placeMatrix_localUnit v g h.1
    have hu : Valued.v (localUnit v g).val = WithZero.exp (-(k : ℤ)) := by
      rw [localUnit_entry v g 0 0, ← Matrix.det_fin_one (component v g)]
      exact h.2.2.2
    refine ⟨?_, localUnit v g, hu, he⟩
    have ht := h.2.2.1 0 0
    have hi := placeMatrix_valuation_inv v (localUnit v g) hu 0 0
    rw [he] at hi
    rw [hi, WithZero.exp_le_exp] at ht
    omega
  · rintro ⟨hk, u, hu, rfl⟩
    exact elementary_of_order v u hk hu

theorem compact_of_valuation_one (v : Place K) (u : (v.adicCompletion K)ˣ)
    (hu : Valued.v u.val = 1) : compactAt v (placeMatrix v u) := by
  refine ⟨placeMatrix_concentrated v u, ?_, ?_⟩
  · intro i j
    rw [component_at]
    exact hu.le
  intro i j
  rw [← map_inv, component_at]
  change Valued.v (u⁻¹).val ≤ 1
  rw [Units.val_inv_eq_inv_val, Valuation.map_inv, hu, inv_one]

/-- Two matrices in the same elementary double coset differ by a member
of the local maximal compact. -/
theorem same_coset {v : Place K} {k : ℕ} {g h : G1 K}
    (hg : elementary v k g) (hh : elementary v k h) : compactAt v (g⁻¹ * h) := by
  obtain ⟨_, a, ha, rfl⟩ := (elementary_iff v k g).mp hg
  obtain ⟨_, b, hb, rfl⟩ := (elementary_iff v k h).mp hh
  rw [← map_inv, ← map_mul]
  apply compact_of_valuation_one
  rw [Units.val_mul, Units.val_inv_eq_inv_val, Valuation.map_mul, Valuation.map_inv,
    ha, hb, inv_mul_cancel₀ WithZero.exp_ne_zero]

theorem representatives_singleton {v : Place K} {k : ℕ} {g : G1 K}
    (hg : elementary v k g) : representatives v k {g} := by
  refine ⟨?_, ?_⟩
  · simpa using hg
  intro h hh
  refine ⟨g, ⟨Finset.mem_singleton_self _, same_coset hg hh⟩, ?_⟩
  exact fun r hr ↦ Finset.mem_singleton.mp hr.1

/-- Each of the two relevant cosets is inhabited. -/
theorem elementary_nonempty (v : Place K) {k : ℕ} (hk : k ≤ 1) :
    ∃ g : G1 K, elementary v k g := by
  obtain ⟨u, hu⟩ := exists_uniformizer v
  interval_cases k
  · exact ⟨_, elementary_of_order v 1 hk (by simp)⟩
  · exact ⟨_, elementary_of_order v u hk (by simpa using hu)⟩

/-- Exact classification, including the converse for arbitrary finite sets. -/
theorem representatives_iff (v : Place K) {k : ℕ} (hk : k ≤ 1) (R : Finset (G1 K)) :
    representatives v k R ↔ ∃ u : (v.adicCompletion K)ˣ,
      Valued.v u.val = WithZero.exp (-(k : ℤ)) ∧ R = {placeMatrix v u} := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := elementary_nonempty v hk
    obtain ⟨r, hr, huniq⟩ := h.2 g hg
    obtain ⟨_, u, hu, he⟩ := (elementary_iff v k r).mp (h.1 r hr.1)
    refine ⟨u, hu, ?_⟩
    rw [he]
    ext z
    rw [Finset.mem_singleton]
    exact ⟨fun hz ↦ huniq z ⟨hz, same_coset (h.1 z hz) hg⟩, fun hzr ↦ hzr.symm ▸ hr.1⟩
  · rintro ⟨u, hu, rfl⟩
    exact representatives_singleton (elementary_of_order v u hk hu)

/-- A multiplicative function of unit modulus gives a character by restriction
to scalar matrices. -/
def scalarCharacter (χ : G1 K → ℂ) (hm : ∀ x y, χ (x * y) = χ x * χ y)
    (hn : ∀ x, ‖χ x‖ = 1) : (𝔸[K])ˣ →* ℂ where
  toFun x := χ (scalar x)
  map_one' := by
    rw [map_one]
    have hne := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero : ‖χ 1‖ ≠ 0)
    exact mul_left_cancel₀ hne (by rw [← hm, one_mul, mul_one])
  map_mul' x y := by rw [map_mul, hm]

/-- The diagonal of the number field is covered by the rank-one rational
invariance condition. -/
theorem scalar_principal (χ : G1 K → ℂ) (hm : ∀ x y, χ (x * y) = χ x * χ y)
    (hn : ∀ x, ‖χ x‖ = 1)
    (hd : ∀ g : Matrix.GeneralLinearGroup (Fin 1) K,
      χ (Matrix.GeneralLinearGroup.map (algebraMap K 𝔸[K]) g) = 1) (x : Kˣ) :
    scalarCharacter χ hm hn (principal K x) = 1 := by
  let g := Units.map (Matrix.scalar (Fin 1) : K →+* Matrix (Fin 1) (Fin 1) K).toMonoidHom x
  change χ (scalar (principal K x)) = _
  refine Eq.trans (congrArg χ ?_) (hd g)
  apply Units.ext
  apply Matrix.ext
  intro i j
  rw [scalar_entry, Matrix.GeneralLinearGroup.map_apply]
  rw [Subsingleton.elim j i]
  change _ = algebraMap K 𝔸[K] (Matrix.diagonal (fun _ : Fin 1 ↦ x.val) i i)
  rw [Matrix.diagonal_apply_eq]
  rfl

/-- For a character the identity of Hecke sums is exactly the power law on
every local unit. The value also determines triviality on the maximal compact. -/
theorem hecke_iff_local (χ : G1 K → ℂ) (hm : ∀ x y, χ (x * y) = χ x * χ y)
    (hn : ∀ x, ‖χ x‖ = 1) (S : Finset (Place K)) (b : Place K → ℂ) :
    (∀ v ∉ S, ∀ R, representatives v 1 R → R.sum χ = b v) ↔
      LocalValues (scalarCharacter χ hm hn) S b := by
  constructor
  · intro h
    apply localValues_of_uniformizers
    intro v hv u hu
    have hr := representatives_singleton (elementary_of_order v u (le_refl 1) (by simpa using hu))
    exact (Finset.sum_singleton χ (placeMatrix v u)).symm.trans (h v hv _ hr)
  · intro h v hv R hr
    obtain ⟨u, hu, rfl⟩ := (representatives_iff v (le_refl 1) R).mp hr
    rw [Finset.sum_singleton]
    exact (h v hv u 1 (by simpa using hu)).trans (zpow_one _)

theorem valuation_one_of_compact {v : Place K} {g : G1 K} (h : compactAt v g) :
    Valued.v (localUnit v g).val = 1 := by
  have hp : Valued.v (localUnit v g).val ≤ 1 := by
    rw [localUnit_entry v g 0 0]
    exact h.2.1 0 0
  have hi : Valued.v (localUnit v g⁻¹).val ≤ 1 := by
    rw [localUnit_entry v g⁻¹ 0 0]
    exact h.2.2 0 0
  rw [map_inv, Units.val_inv_eq_inv_val, Valuation.map_inv] at hi
  exact le_antisymm hp ((inv_le_one₀ (Valued.v.pos_iff.mpr (localUnit v g).ne_zero)).mp hi)

/-- For rank one, the Hecke sums already force triviality on the local
maximal compacts and unit modulus of the specified coefficients. -/
theorem hecke_consequences (χ : G1 K → ℂ) (hm : ∀ x y, χ (x * y) = χ x * χ y)
    (hn : ∀ x, ‖χ x‖ = 1) (S : Finset (Place K)) (b : Place K → ℂ)
    (hs : ∀ v ∉ S, ∀ R, representatives v 1 R → R.sum χ = b v) :
    ∀ v ∉ S, (∀ g, compactAt v g → χ g = 1) ∧ ‖b v‖ = 1 := by
  have hp := (hecke_iff_local χ hm hn S b).mp hs
  intro v hv
  constructor
  · intro g hg
    have he := hp v hv (localUnit v g) 0 (by simpa using valuation_one_of_compact hg)
    change χ (placeMatrix v (localUnit v g)) = _ at he
    simpa only [placeMatrix_localUnit _ _ hg.1, zpow_zero] using he
  · obtain ⟨u, hu⟩ := exists_uniformizer v
    have he := hp v hv u 1 hu
    change χ (placeMatrix v u) = _ at he
    rw [zpow_one] at he
    rw [← he, hn]

end IdelicRigidity

end
end HeckeRankOneSource

section BoundaryPolesSource

open Filter Topology
open scoped Classical
noncomputable section

namespace BoundaryPoles

/-- Remove finitely many inverse factors directly in a complex-valued
unconditional product. No absolute convergence lemma is required. -/
theorem omit_finite {J : Type*} (S : Finset J) (g : J → ℂ) {w : ℂ}
    (h : HasProd (fun b ↦ (g b)⁻¹) w) (hn : ∀ b ∈ S, g b ≠ 0) :
    HasProd (fun b : {b // b ∉ S} ↦ (g b.val)⁻¹) (w * ∏ b ∈ S, g b) := by
  let f := (S : Set J).mulIndicator g
  have hf : HasProd f (∏ b ∈ S, g b) := by
    have hh : HasProd f (∏ b ∈ S, f b) :=
      hasProd_prod_of_ne_finset_one fun b hb ↦ Set.mulIndicator_of_notMem hb g
    rwa [Finset.prod_congr (s₂ := S) (g := g) rfl (fun b hb ↦ Set.mulIndicator_of_mem hb g)] at hh
  apply (hasProd_subtype_iff_mulIndicator (s := {b | b ∉ S}) (f := fun b ↦ (g b)⁻¹)).mpr
  apply (h.mul hf).congr_fun
  intro b
  by_cases hb : b ∈ S
  · simp [Set.mulIndicator, f, hb, hn b hb]
  · simp [Set.mulIndicator, f, hb]

/-- All rank-one local polynomials with coefficients in the closed unit disk
are zero-free on the open right half-plane. -/
theorem local_nonzero {q : ℕ} (hq : 1 < q) {b z : ℂ}
    (hb : ‖b‖ ≤ 1) (hz : 0 < z.re) : 1 - b * (q : ℂ) ^ (-z) ≠ 0 := by
  have ht : ‖(q : ℂ) ^ (-z)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < q), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq) (neg_lt_zero.mpr hz)
  have hl : ‖b * (q : ℂ) ^ (-z)‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hb) ht
  exact sub_ne_zero.mpr (fun he ↦ (ne_of_lt hl) (by rw [← he, norm_one]))

/-- A twist by a positive exponent in the local coefficient places
the exceptional point at `1 + t I`. -/
def line (t : ℝ) : ℂ := 1 + (t : ℂ) * Complex.I

@[simp] theorem line_re (t : ℝ) : (line t).re = 1 := by simp [line]

@[simp] theorem line_im (t : ℝ) : (line t).im = t := by simp [line]

end BoundaryPoles

end
end BoundaryPolesSource

section SeparateContinuationsSource

open Filter Topology
open scoped Classical
noncomputable section

namespace BoundaryPoles

/-- Adjoin to a convergent product an arbitrary finite collection of
inverse factors. This step does not use a cancellation theorem. -/
theorem insert_finite {J : Type*} (S : Finset J) (g : J → ℂ) {w : ℂ}
    (h : HasProd (fun b : {b // b ∉ S} ↦ (g b.val)⁻¹) w) :
    HasProd (fun b ↦ (g b)⁻¹) (w / ∏ b ∈ S, g b) := by
  let f := (S : Set J).mulIndicator (fun b ↦ (g b)⁻¹)
  have hf : HasProd f (∏ b ∈ S, (g b)⁻¹) := by
    have hh : HasProd f (∏ b ∈ S, f b) :=
      hasProd_prod_of_ne_finset_one fun b hb ↦ Set.mulIndicator_of_notMem hb _
    rwa [Finset.prod_congr (s₂ := S) (g := fun b ↦ (g b)⁻¹) rfl
      (fun b hb ↦ Set.mulIndicator_of_mem hb _)] at hh
  rw [Finset.prod_inv_distrib] at hf
  have h' := (hasProd_subtype_iff_mulIndicator
    (s := {b | b ∉ S}) (f := fun b ↦ (g b)⁻¹)).mp h
  rw [div_eq_mul_inv]
  apply (h'.mul hf).congr_fun
  intro b
  by_cases hb : b ∈ S <;> simp [Set.mulIndicator, f, hb]

/-- A general family of finite-place Euler polynomials, with no arithmetic
assumptions on the index type. -/
def factor {J : Type*} (q : J → ℕ) (b : J → ℂ) (z : ℂ) (v : J) : ℂ :=
  1 - b v * (q v : ℂ) ^ (-z)

variable {J : Type*} {q : J → ℕ} {b : J → ℂ}

def omitted (q : J → ℕ) (b : J → ℂ) (E : Finset J) (z : ℂ) : ℂ :=
  ∏ v ∈ E, factor q b z v

theorem omitted_ne (hq : ∀ v, 1 < q v) (hb : ∀ v, ‖b v‖ ≤ 1) (E : Finset J)
    {z : ℂ} (hz : 0 < z.re) : omitted q b E z ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun v _ => local_nonzero (hq v) (hb v) hz

theorem omitted_diff (hq : ∀ v, 1 < q v) (b : J → ℂ) (E : Finset J) :
    Differentiable ℂ (omitted q b E) := by
  apply Differentiable.fun_finsetProd (f := fun v z ↦ factor q b z v)
  intro v _
  have h : (q v : ℂ) ≠ 0 := by exact_mod_cast (show q v ≠ 0 from (Nat.zero_lt_of_lt (hq v)).ne')
  exact (differentiable_const _).sub
    ((differentiable_id.neg.const_cpow (Or.inl h)).const_mul (b v))

def FullOn (q : J → ℕ) (b : J → ℂ) (r : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, r < z.re → HasProd (fun v ↦ (factor q b z v)⁻¹) (F z)

def half (r : ℝ) := {z : ℂ | r < z.re}

theorem half_open (r : ℝ) : IsOpen (half r) := by
  exact isOpen_lt continuous_const Complex.continuous_re

theorem half_connected (r : ℝ) : IsPreconnected (half r) := by
  exact (convex_halfSpace_gt Complex.reLm.isLinear r).isPreconnected

end BoundaryPoles

end
end SeparateContinuationsSource

section RankOneReductionSource

open Filter Topology NumberField IsDedekindDomain BoundaryPoles
open scoped Classical NumberField.AdeleRing

noncomputable section
namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K]

abbrev Away (S : Finset (Place K)) := {v // v ∉ S}

def residueSize (S : Finset (Place K)) (v : Away S) : ℕ :=
  Ideal.absNorm v.val.asIdeal

def valuesAway (S : Finset (Place K)) (b : Place K → ℂ) (v : Away S) := b v.val

/-- Cardinality argument adapted from @kimihiro64, R2, lemma norm_gt_one. -/
theorem size_gt_one (S : Finset (Place K)) (v : Away S) : 1 < residueSize S v := by
  have := Ring.HasFiniteQuotients.finiteQuotient v.val.ne_bot
  have := Ideal.Quotient.nontrivial_iff.mpr v.val.isPrime.ne_top
  rw [residueSize, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact Finite.one_lt_card

/-- Twists are tested only outside the indicated finite set. -/
def Twist (S : Finset (Place K)) (b : Place K → ℂ) : Prop :=
  ∃ t : ℝ, ∀ v ∉ S, b v = (Ideal.absNorm v.asIdeal : ℂ) ^ ((t : ℂ) * Complex.I)

end IdelicRigidity

end
end RankOneReductionSource

section ProductGapsSource

open Filter Topology
open scoped Classical
noncomputable section

namespace BoundaryPoles

variable {ι : Type*}

theorem finite_gap (F : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, 1 ≤ a i) (hab : ∀ i, a i ≤ b i) :
    ∑ i ∈ F, (b i - a i) ≤ (∏ i ∈ F, b i) - ∏ i ∈ F, a i := by
  induction F using Finset.induction_on
  case empty =>
    simp
  case insert i F hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    have hB : 1 ≤ ∏ j ∈ F, b j := Finset.one_le_prod (fun j _ => (ha j).trans (hab j))
    have hAB : (∏ j ∈ F, a j) ≤ ∏ j ∈ F, b j := Finset.prod_le_prod (fun j _ => zero_le_one.trans (ha j)) (fun j _ => hab j)
    nlinarith only [ih, mul_nonneg (sub_nonneg.mpr (hab i)) (sub_nonneg.mpr hB), mul_nonneg (sub_nonneg.mpr (ha i)) (sub_nonneg.mpr hAB)]

theorem prod_gap {a b : ι → ℝ} {A B : ℝ} (ha : ∀ i, 1 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (pa : HasProd a A) (pb : HasProd b B) (F : Finset ι) :
    ∑ i ∈ F, (b i - a i) ≤ B - A := by
  apply ge_of_tendsto (pb.sub pa)
  filter_upwards [eventually_ge_atTop F] with T ht
  refine le_trans ?_ (finite_gap T a b ha hab)
  exact Finset.sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => sub_nonneg.mpr (hab i))

theorem prod_excess {a : ι → ℝ} {A : ℝ} (ha : ∀ i, 1 ≤ a i)
    (pa : HasProd a A) (F : Finset ι) :
    ∑ i ∈ F, (a i - 1) ≤ A - 1 := by
  exact prod_gap (a := fun _ => 1) (fun _ => le_rfl) ha hasProd_one pa F

/-- A local factor of the squared modulus ratio. -/
def ratioTerm (d x : ℝ) := 1 + d^2 * (x / (1-x)^2)

theorem ratioTerm_one {d x : ℝ} (hx : 0 ≤ x) : 1 ≤ ratioTerm d x := by
  rw [ratioTerm,le_add_iff_nonneg_right]
  positivity

theorem ratioTerm_gap {x y d : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x < 1) :
    d^2 * (x-y) ≤ ratioTerm d x - ratioTerm d y := by
  rw [ratioTerm,ratioTerm,add_sub_add_left_eq_sub, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg d)
  have h₁ : (x-y) ≤ (x-y)/(1-x)^2 := le_div_self (sub_nonneg.mpr hyx) (by positivity) (by nlinarith)
  have h₂ : y/(1-x)^2 ≥ y/(1-y)^2 := div_le_div_of_nonneg_left hy (by positivity) (by nlinarith)
  rw [sub_div] at h₁
  linarith

end BoundaryPoles

end
end ProductGapsSource

section BoundaryRaySource

open Filter Topology
open scoped Classical
noncomputable section

namespace BoundaryPoles

variable {ι : Type*} {q : ι → ℕ} {z : ι → ℂ}

/-- The real weight at parameter h, evaluated also at the boundary h=0. -/
def weight (q : ι → ℕ) (h : ℝ) (i : ι) := (q i : ℝ) ^ (-(1+h))

def rayFactor (q : ι → ℕ) (z : ι → ℂ) (h : ℝ) (i : ι) : ℂ :=
  (1 - z i * (weight q h i : ℂ))⁻¹

theorem weight_zero (q : ι → ℕ) (i : ι) : weight q 0 i = (q i : ℝ)⁻¹ := by
  simp [weight,Real.rpow_neg]

theorem weight_cont (hq : ∀ i, 1 < q i) (i : ι) :
    ContinuousAt (fun h => weight q h i) 0 := by
  have hp : 1 < (q i:ℝ) := by exact_mod_cast hq i
  refine continuousAt_const.rpow ?_ (Or.inl (ne_of_gt (by linarith)))
  fun_prop

theorem weight_pos (hq : ∀ i, 1 < q i) {h : ℝ} (hh : 0 ≤ h) (i : ι) :
    0 < weight q h i ∧ weight q h i < 1 ∧ weight q (4*h) i ≤ weight q h i := by
  have hp : 1 < (q i:ℝ) := by exact_mod_cast hq i
  unfold weight
  exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans hp) _, Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith), Real.rpow_le_rpow_of_exponent_le hp.le (by linarith)⟩

theorem dist_formula {b : ℂ} (hb : ‖b‖ = 1) (x : ℝ) :
    ‖1 - b * (x : ℂ)‖^2 = (1-x)^2 + ‖1-b‖^2 * x := by
  have e := Complex.sq_norm b
  rw [hb,one_pow,Complex.normSq_apply] at e
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
  linear_combination (x - x^2) * e

theorem factor_formula {b : ℂ} (hb : ‖b‖ = 1) {x : ℝ} (hx : x < 1) :
    (‖(1 - 1 * (x : ℂ))⁻¹‖ / ‖(1 - b * (x : ℂ))⁻¹‖)^2 =
      ratioTerm ‖1-b‖ x := by
  rw [norm_inv, norm_inv, inv_div_inv, div_pow,dist_formula hb, dist_formula norm_one]
  simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,add_zero,ratioTerm]
  have hn := sub_ne_zero.mpr hx.ne'
  field_simp

theorem positive_factor {x : ℝ} (hx : x < 1) :
    ‖(1 - 1 * (x : ℂ))⁻¹‖ = (1-x)⁻¹ := by
  rw [norm_inv, one_mul, ← Complex.ofReal_one,← Complex.ofReal_sub, Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hx.le)]

theorem positive_product {h : ℝ} {a : ℂ} (hq : ∀ i, 1 < q i) (hh : 0 ≤ h)
    (hp : HasProd (rayFactor q (fun _ => 1) h) a) :
    HasProd (fun i => (1 - weight q h i)⁻¹) ‖a‖ := by
  convert hp.norm using 1
  funext i
  exact (positive_factor (weight_pos hq hh i).2.1).symm

theorem factor_le {b : ℂ} (hb : ‖b‖ = 1) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    ‖(1 - b * (x : ℂ))⁻¹‖ ≤ (1-x)⁻¹ := by
  rw [norm_inv]
  apply inv_anti₀ (sub_pos.mpr hx')
  simpa only [norm_one,norm_mul,hb,Complex.norm_real,Real.norm_of_nonneg hx,one_mul] using norm_sub_norm_le (1:ℂ) (b * (x:ℂ))

theorem product_le {h : ℝ} {a b : ℂ} (hq : ∀ i, 1 < q i) (hh : 0 ≤ h)
    (hz : ∀ i, ‖z i‖ = 1)
    (pa : HasProd (rayFactor q (fun _ => 1) h) a)
    (pb : HasProd (rayFactor q z h) b) : ‖b‖ ≤ ‖a‖ := by
  refine le_of_tendsto_of_tendsto' pb.norm (positive_product hq hh pa) fun F => ?_
  apply Finset.prod_le_prod (fun i _ => norm_nonneg _)
  exact fun i _ => factor_le (hz i) (weight_pos hq hh i).1.le (weight_pos hq hh i).2.1

end BoundaryPoles

end
end BoundaryRaySource

section PolarTestSource

open Filter Topology
open scoped Classical
noncomputable section

namespace BoundaryPoles

variable {ι : Type*} {q : ι → ℕ} {b : ι → ℂ}

/-- Coefficients after moving a proposed pole at `1 + it` to 1. -/
def moved (q : ι → ℕ) (b : ι → ℂ) (t : ℝ) (i : ι) :=
  b i * (q i : ℂ)^(-((t : ℂ) * Complex.I))

theorem moved_norm (hq : ∀ i, 1 < q i) (hb : ∀ i, ‖b i‖ = 1) (t : ℝ) (i : ι) :
    ‖moved q b t i‖ = 1 := by
  rw [moved,norm_mul,hb,Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt (hq i))]
  simp

theorem moved_factor (hq : ∀ i, 1 < q i) (b : ι → ℂ) (t h : ℝ) (i : ι) :
    (factor q b (line t + h) i)⁻¹ = rayFactor q (moved q b t) h i := by
  have hn : (q i : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (hq i)).ne'
  unfold factor line rayFactor moved weight
  rw [Complex.ofReal_cpow (by positivity),Complex.ofReal_natCast,mul_assoc,←Complex.cpow_add _ _ hn]
  push_cast
  ring_nf

end BoundaryPoles

end
end PolarTestSource

section PositiveGrowthSource

open Filter Topology NumberField IsDedekindDomain BoundaryPoles
open scoped Classical
noncomputable section

namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K]

/-- At real arguments with nonzero zeta value, group the positive series
by norms. We will apply this only in a right neighborhood of one. -/
theorem real_ideal_sum (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 0 < s)
    (hn : dedekindZeta K s ≠ 0) :
    HasSum (fun I : Ideal (𝓞 K) => (I.absNorm : ℝ)^(-s)) (dedekindZeta K s).re := by
  let a (n : ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}
  have hζ : HasSum (LSeries.term a (s:ℂ)) (dedekindZeta K s) := by
    suffices Summable (LSeries.term a (s:ℂ)) from this.hasSum
    by_contra h
    exact hn (tsum_eq_zero_of_not_summable h)
  let F (n : ℕ) := {I : Ideal (𝓞 K) | I.absNorm = n}
  let w (I : Ideal (𝓞 K)) := (I.absNorm : ℝ)^(-s)
  have hfin (n) : (F n).Finite := Ideal.finite_setOfPred_absNorm_eq n
  have term (n) : (∑' I : F n, w I.val) = (LSeries.term a (s:ℂ) n).re := by
    let := (hfin n).fintype
    have hw (I : F n) : w I.val = (n:ℝ)^(-s) := by simp only [w,show I.val.absNorm = n from I.property]
    rw [LSeries.term_of_ne_zero' (Complex.ofReal_ne_zero.mpr hs.ne'),tsum_fintype]
    change _ = ((Nat.card (F n):ℂ) / (n:ℂ)^(s:ℂ)).re
    simp only [hw,Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card,nsmul_eq_mul]
    rw [div_eq_mul_inv, ←Complex.cpow_neg,←Complex.ofReal_neg,←Complex.ofReal_natCast n,←Complex.ofReal_cpow (by positivity)]
    simp
  have hζr := Complex.hasSum_re hζ
  have hall : HasSum (fun n => ∑' I : F n, w I.val) (dedekindZeta K s).re := by
    exact hζr.congr_fun term
  have hsumm : Summable w := by
    refine (summable_partition (s := F) (fun I => Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_).mpr ⟨?_,hall.summable⟩
    · exact fun I => ⟨I.absNorm,rfl,fun _ e => e.symm⟩
    intro n
    let := (hfin n).fintype
    exact (hasSum_fintype _).summable
  exact hsumm.hasSum_iff.mpr ((hsumm.hasSum.tsum_fiberwise Ideal.absNorm).unique hall)

/-- Finite removal by an ideal sieve. Derived from the inclusion step
in @kimihiro64's proof of euler_of_sum, with real weights and an
arbitrary injective indexing of prime ideals. -/
theorem finite_sieve {ι : Type*} (P : ι → Place K) (hi : Function.Injective P)
    {c : Ideal (𝓞 K) → ℝ} {M : ℝ} (hc : HasSum c M)
    (hm : ∀ I J, c (I*J) = c I * c J) (F : Finset ι) :
    HasSum (fun I => if ∀ i ∈ F, ¬ (P i).asIdeal ∣ I then c I else 0)
      ((∏ i ∈ F, (1 - c (P i).asIdeal)) * M) := by
  let good (T : Finset ι) (I : Ideal (𝓞 K)) := ∀ i ∈ T, ¬ (P i).asIdeal ∣ I
  let g (T : Finset ι) (I : Ideal (𝓞 K)) := if good T I then c I else 0
  let f (i : ι) := 1 - c (P i).asIdeal
  have sieve (T : Finset ι) : HasSum (g T) ((∏ i ∈ T, f i) * M) := by
    induction T using Finset.cons_induction
    case empty => simpa [g,good] using hc
    case cons i T ht ih =>
      let d (I : Ideal (𝓞 K)) := if (P i).asIdeal ∣ I then g T I else 0
      have hinj : Function.Injective (fun J => (P i).asIdeal * J) := IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (show (P i).asIdeal ≠ 0 from (P i).ne_bot)
      have hg (J) : good T ((P i).asIdeal * J) ↔ good T J := by
        constructor
        · exact fun h j hj hdiv => h j hj (dvd_mul_of_dvd_right hdiv _)
        intro h j hj hd
        rcases (P j).prime.dvd_or_dvd hd with hd | hd
        · have eq := (P i).isMaximal.eq_of_le (P j).isPrime.ne_top (Ideal.dvd_iff_le.mp hd)
          have he := hi (HeightOneSpectrum.asIdeal_injective eq)
          exact ht (he.symm ▸ hj)
        exact h j hj hd
      have removed : HasSum d (c (P i).asIdeal * ((∏ j ∈ T, f j) * M)) := by
        refine (hinj.hasSum_iff (f := d) ?_).mp ?_
        · intro J h
          apply if_neg
          intro hd
          exact h ⟨hd.choose,hd.choose_spec.symm⟩
        refine (ih.mul_left _).congr_fun ?_
        intro J
        simp [Function.comp,d,g,hg,hm,mul_ite]
      have he : g (T.cons i ht) = fun I => g T I - d I := by
        funext I
        by_cases h : (P i).asIdeal ∣ I
        · simp [d,g,good,h]
        simp [d,g,good,h]
      rw [he,Finset.prod_cons,mul_assoc,show f i = 1 - c (P i).asIdeal from rfl,one_sub_mul]
      exact ih.sub removed
  exact sieve F

/-- A finite sieve bounds every finite Euler subproduct by the full mass.
Primes outside the chosen subproduct can be omitted without restriction. -/
theorem finite_euler_le {ι : Type*} (P : ι → Place K) (hi : Function.Injective P)
    {c : Ideal (𝓞 K) → ℝ} {M : ℝ} (hc : HasSum c M) (h1 : c 1 = 1)
    (hn : ∀ I, 0 ≤ c I) (hl : ∀ i, c (P i).asIdeal < 1)
    (hm : ∀ I J, c (I*J) = c I * c J) (F : Finset ι) :
    (∏ i ∈ F, (1 - c (P i).asIdeal)⁻¹) ≤ M := by
  let good (T : Finset ι) (I : Ideal (𝓞 K)) := ∀ i ∈ T, ¬ (P i).asIdeal ∣ I
  let g (T : Finset ι) (I : Ideal (𝓞 K)) := if good T I then c I else 0
  let f (i : ι) := 1 - c (P i).asIdeal
  have sieve (T : Finset ι) : HasSum (g T) ((∏ i ∈ T, f i) * M) :=
    finite_sieve P hi hc hm T
  have hunit : good F 1 := fun i _ => (P i).prime.not_dvd_one
  have hp : 0 < ∏ i ∈ F, f i := Finset.prod_pos (fun i _ => sub_pos.mpr (hl i))
  rw [Finset.prod_inv_distrib,inv_le_iff_one_le_mul₀ hp,mul_comm M,← (sieve F).tsum_eq]
  have hg1 : g F 1 = 1 := (if_pos hunit).trans h1
  rw [← hg1]
  apply (sieve F).summable.le_tsum
  intro I _
  exact ite_nonneg (hn I) le_rfl

theorem positive_upper (S : Finset (Place K)) {h : ℝ} (hh : 0 < h)
    (hn : dedekindZeta K ((1+h:ℝ):ℂ) ≠ 0) {a : ℂ}
    (hp : HasProd (rayFactor (residueSize S) (fun _ => 1) h) a) :
    ‖a‖ ≤ (dedekindZeta K ((1+h:ℝ):ℂ)).re := by
  have hu := positive_product (size_gt_one S) hh.le hp
  apply le_of_tendsto hu
  refine Eventually.of_forall fun F => ?_
  have hsum := real_ideal_sum K (by linarith : 0 < 1+h) hn
  refine finite_euler_le (fun i : Away S => i.val) Subtype.val_injective hsum ?_ ?_ ?_ ?_ F
  · simp
  · exact fun _ => Real.rpow_nonneg (by positivity) _
  · exact fun i => (weight_pos (size_gt_one S) hh.le i).2.1
  intro I J
  rw [map_mul,Nat.cast_mul]
  exact Real.mul_rpow (by positivity) (by positivity)

theorem dedekind_ray (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun h : ℝ => (h:ℂ) * dedekindZeta K ((1+h:ℝ):ℂ))
      (𝓝[>] 0) (𝓝 (dedekindZeta_residue K : ℂ)) := by
  have h₁ : Tendsto (fun h : ℝ => 1+h) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := (0:ℝ)))).const_add 1
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact lt_add_of_pos_right 1 (show 0<h from hh)
  let Z (h : ℝ) := dedekindZeta K ((1+h:ℝ):ℂ)
  simpa [Function.comp_def,Z] using (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp h₁

end IdelicRigidity

end
end PositiveGrowthSource

section PrimeWeightsSource

/-!
# Absolute convergence on the open half-plane of Euler products

We use the right-hand asymptotic for Dedekind zeta. It suffices to
start at some real point between one and the desired exponent, and to
dominate the weights of prime ideals by all integral ideal weights.
-/

open Filter Topology NumberField Module IsDedekindDomain BoundaryPoles
open scoped Classical
noncomputable section

namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K]

theorem dedekind_ray_nonzero (K : Type*) [Field K] [NumberField K] :
    ∀ᶠ h : ℝ in 𝓝[>] 0, dedekindZeta K ((1+h:ℝ):ℂ) ≠ 0 := by
  have hn := (dedekind_ray K).eventually_ne (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
  exact hn.mono fun _ h => right_ne_zero_of_mul h

/-- Prime-ideal weights are summable for every real exponent above one. -/
theorem prime_weights (S : Finset (Place K)) {s : ℝ} (hs : 1 < s) :
    Summable (fun i : Away S => (residueSize S i:ℝ)^(-s)) := by
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, h < s-1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hs))
  obtain ⟨h,hh,hh',hn⟩ := ((show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).and (he.and (dedekind_ray_nonzero K))).exists
  have hu := (real_ideal_sum K (by linarith : 0 < 1+h) hn).summable
  have hi : Function.Injective (fun i : Away S => i.val.asIdeal) := HeightOneSpectrum.asIdeal_injective.comp Subtype.val_injective
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hu.comp_injective hi)
  intro i
  change (residueSize S i:ℝ)^(-s) ≤ (residueSize S i:ℝ)^(-(1+h))
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (size_gt_one S i).le) (by linarith)

theorem square_weights (S : Finset (Place K)) :
    Summable (fun i : Away S => (1:ℝ) / (residueSize S i:ℝ)^2) := by
  simpa only [one_div,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_two] using (prime_weights S (by norm_num : (1:ℝ)<2))

variable {S : Finset (Place K)} {b : Away S → ℂ}

/-- The incomplete Euler product over the complement of S. -/
def eulerValue (S : Finset (Place K)) (b : Away S → ℂ) (s : ℂ) :=
  ∏' i : Away S, (factor (residueSize S) b s i)⁻¹

/-- On Re(s)>1 the partial product is well-defined and nonzero.
No character law is required for this step. -/
theorem euler_value (hb : ∀ i, ‖b i‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun i => (factor (residueSize S) b s i)⁻¹) (eulerValue S b s) ∧
      eulerValue S b s ≠ 0 := by
  let f (i : Away S) := -(b i * (residueSize S i:ℂ)^(-s))
  have hsum : Summable (fun i => ‖f i‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (prime_weights S hs)
    intro i
    rw [show f i = _ from rfl,norm_neg,norm_mul,Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt (size_gt_one S i)),Complex.neg_re]
    exact mul_le_of_le_one_left (by positivity) (hb i)
  have hn : ∀ i, 1 + f i ≠ 0 := by
    exact fun i => local_nonzero (size_gt_one S i) (hb i) (zero_lt_one.trans hs)
  have hne := tprod_one_add_ne_zero_of_summable hn hsum
  have hp := (multipliable_one_add_of_summable hsum).hasProd.inv₀ hne
  have heq : eulerValue S b s = (∏' i, (1 + f i))⁻¹ := hp.tprod_eq
  rw [heq]
  exact ⟨hp,inv_ne_zero hne⟩

def rayValue (S : Finset (Place K)) (z : Away S → ℂ) (h : ℝ) :=
  ∏' i : Away S, rayFactor (residueSize S) z h i

theorem on_ray (b : Away S → ℂ) (t h : ℝ) :
    eulerValue S b (line t + h) = rayValue S (moved (residueSize S) b t) h := by
  simp only [eulerValue,rayValue,moved_factor (size_gt_one S)]

theorem ray_value (hb : ∀ i, ‖b i‖ ≤ 1) {h : ℝ} (hh : 0 < h) :
    HasProd (rayFactor (residueSize S) b h) (rayValue S b h) ∧ rayValue S b h ≠ 0 := by
  have hp := euler_value hb (s := line 0 + h) (by simpa [line] using hh)
  have heq : moved (residueSize S) b 0 = b := by ext i; simp [moved]
  simpa only [on_ray,moved_factor (size_gt_one S),heq] using hp

/-- A finite discrepancy sum is bounded by the square of the ratio of
the positive and twisted products. -/
theorem ray_energy (hb : ∀ i, ‖b i‖ = 1) {h : ℝ} (hh : 0 < h) (F : Finset (Away S)) :
    ∑ i ∈ F, ‖1-b i‖^2 * weight (residueSize S) h i ≤
      (‖(h:ℂ) * rayValue S (fun _ => 1) h‖ / ‖(h:ℂ) * rayValue S b h‖)^2 - 1 := by
  have hp := (ray_value (S:=S) (b:=fun _ => 1) (fun _ => (norm_one : ‖(1:ℂ)‖ = 1).le) hh).1
  obtain ⟨hl,hn⟩ := ray_value (fun i => (hb i).le) hh
  have hh' : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hr : HasProd (fun i => ratioTerm ‖1-b i‖ (weight (residueSize S) h i))
      ((‖rayValue S (fun _ => 1) h‖ / ‖rayValue S b h‖)^2) := by
    convert! (hp.norm.div₀ hl.norm (norm_ne_zero_iff.mpr hn)).pow 2 using 1
    funext i
    exact (factor_formula (hb i) (weight_pos (size_gt_one S) hh.le i).2.1).symm
  rw [norm_mul,norm_mul,mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hh')]
  refine le_trans (Finset.sum_le_sum ?_) (prod_excess (fun i => ratioTerm_one (weight_pos (size_gt_one S) hh.le i).1.le) hr F)
  intro i _
  have hw := weight_pos (size_gt_one S) hh.le i
  simpa only [ratioTerm,sub_zero,div_eq_mul_inv,zero_mul,mul_zero,add_zero] using ratioTerm_gap (d:=‖1-b i‖) le_rfl hw.1.le hw.2.1

theorem positive_bounded (S : Finset (Place K)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖(h:ℂ) * rayValue S (fun _ => 1) h‖ ≤ B := by
  let r := ‖(dedekindZeta_residue K : ℂ)‖
  have hr : 0 ≤ r := norm_nonneg _
  refine ⟨r+1,by linarith,?_⟩
  have ht := (dedekind_ray K).norm.eventually (gt_mem_nhds (show r < r+1 by linarith))
  filter_upwards [self_mem_nhdsWithin,dedekind_ray_nonzero K,ht] with h hh hn hlt
  have hh' : 0 < h := hh
  have hp := (ray_value (S:=S) (b:=fun _ => 1) (fun _ => (norm_one : ‖(1:ℂ)‖ = 1).le) hh').1
  refine le_trans ?_ (le_of_lt (show ‖(h:ℂ) * _‖ < r+1 from hlt))
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left ((positive_upper S hh' hn hp).trans (Complex.re_le_norm _)) (norm_nonneg _)

/-- Even a frequent lower bound for the scaled modulus forces square
summability. No meromorphic comparison function occurs here. -/
theorem square_of_frequent (hb : ∀ i, ‖b i‖ = 1) {ε : ℝ} (he : 0 < ε)
    (hl : ∃ᶠ h : ℝ in 𝓝[>] 0, ε ≤ ‖(h:ℂ) * rayValue S b h‖) :
    Summable (fun i => ‖1-b i‖^2 / (residueSize S i:ℝ)) := by
  obtain ⟨B,hB,hu⟩ := positive_bounded S
  refine summable_of_sum_le (c := (B/ε)^2-1) (fun _ => by dsimp; positivity) ?_
  intro F
  have ht (i : Away S) (_ : i ∈ F) : Tendsto (fun h => ‖1-b i‖^2 * weight (residueSize S) h i)
      (𝓝[>] (0:ℝ)) (𝓝 (‖1-b i‖^2 / (residueSize S i:ℝ))) := by
    rw [div_eq_mul_inv,← weight_zero (residueSize S) i]
    exact (tendsto_nhdsWithin_of_tendsto_nhds (weight_cont (size_gt_one S) i)).const_mul _
  refine le_of_tendsto_of_frequently (tendsto_finsetSum F ht) ?_
  refine (hl.and_eventually (hu.and self_mem_nhdsWithin)).mono ?_
  rintro h ⟨hl',hu',hh⟩
  refine (ray_energy hb hh F).trans (sub_le_sub ?_ le_rfl)
  exact pow_le_pow_left₀ (by positivity) (div_le_div₀ hB.le hu' he hl') _

theorem vanish_of_not_summable (hb : ∀ i, ‖b i‖ = 1)
    (hn : ¬Summable (fun i => ‖1-b i‖^2 / (residueSize S i:ℝ))) :
    Tendsto (fun h : ℝ => (h:ℂ) * rayValue S b h) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  simp only [dist_zero_right]
  by_contra hp
  apply hn
  exact square_of_frequent hb he ((not_eventually.mp hp).mono (fun _ h => le_of_not_gt h))

end IdelicRigidity

end
end PrimeWeightsSource

section WeightedReductionSource

open Filter Topology NumberField IsDedekindDomain BoundaryPoles
open scoped Classical NumberField.AdeleRing

noncomputable section
namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K]

/-- A local power law on the good primes only. -/
def PowerLaw (P : System K ℂ) (S : Finset (Place K)) (z : Away S → ℂ) : Prop :=
  ∀ i : Away S, ∀ u : (i.val.adicCompletion K)ˣ, ∀ j : ℤ,
    Valued.v u.val = WithZero.exp (-j) → P.atPlace i.val u = z i ^ j

/-- Pointwise multiplication preserves the principal product identity. -/
def System.times (P Q : System K ℂ) : System K ℂ where
  infinity a := P.infinity a * Q.infinity a
  atPlace v u := P.atPlace v u * Q.atPlace v u
  continuous_infinity := P.continuous_infinity.mul Q.continuous_infinity
  continuous_atPlace v := (P.continuous_atPlace v).mul (Q.continuous_atPlace v)
  infinity_one := by simp [P.infinity_one, Q.infinity_one]
  atPlace_one v := by simp [P.atPlace_one, Q.atPlace_one]
  principal x := (P.principal x).mul (Q.principal x)

theorem power_moved (η : (𝔸[K])ˣ →* ℂ) (hc : Continuous η)
    (hd : ∀ x : Kˣ, η (principal K x) = 1)
    {S : Finset (Place K)} {b : Place K → ℂ} (hl : LocalValues η S b) (t : ℝ) :
    PowerLaw ((ofIdeles η hc hd).times (normSystem K (-((t:ℂ)*Complex.I))))
      S (moved (residueSize S) (valuesAway S b) t) := by
  intro i u j hj
  simp only [System.times, normSystem_apply _ _ _ _ hj]
  change η (single i.val u) * _ = _
  simp only [hl _ i.property u j hj,moved,mul_zpow,residueSize,valuesAway]

end IdelicRigidity

end
end WeightedReductionSource

section IntegralBoxesSource

/-!
# Integral boxes and a packing estimate for congruences

We use one integral basis of a number field throughout. A box of side n
has n^d elements. For a congruence with an invertible linear coefficient,
adding a sufficiently small second box embeds its solution set times the
second box in a larger box. This gives bounds with no dependence on the
shape of an ideal in the chosen coordinates.
-/

open Filter Topology NumberField Module
open scoped Classical
noncomputable section

namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K]

/-- The absolute norm of an ideal cannot exceed the absolute field norm
of any nonzero member. Bound the latter at the infinite places. -/
theorem ideal_norm_bound {I : Ideal (𝓞 K)} {x : 𝓞 K} (hx : x ≠ 0) (hi : x ∈ I)
    {A : ℕ} (h : ∀ w : InfinitePlace K, w (x:K) ≤ A) :
    I.absNorm ≤ A ^ finrank ℚ K := by
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).mpr hi)
  have hne := mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hx)
  refine (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd).trans ?_
  rw [Ideal.absNorm_span_singleton]
  have hxw (w : InfinitePlace K) := pow_le_pow_left₀ (w.1.nonneg (x:K)) (h w) w.mult
  have hprod := Finset.prod_le_prod (s := Finset.univ) (fun w _ => pow_nonneg (w.1.nonneg (x:K)) w.mult) (fun w _ => hxw w)
  change (∏ w : InfinitePlace K, w (x:K)^w.mult) ≤ _ at hprod
  rw [InfinitePlace.prod_eq_abs_norm,Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq,←Algebra.coe_norm_int, Rat.cast_abs, Rat.cast_intCast] at hprod
  rw [← Int.cast_abs, ← Int.natCast_natAbs] at hprod
  exact_mod_cast hprod

abbrev BoxIndex (K : Type*) [Field K] [NumberField K] :=
  Free.ChooseBasisIndex ℤ (𝓞 K)

def boxBasis (K : Type*) [Field K] [NumberField K] :
    Basis (BoxIndex K) ℤ (𝓞 K) := Free.chooseBasis ℤ (𝓞 K)

def box (K : Type*) [Field K] [NumberField K] (n : ℕ) : Finset (𝓞 K) :=
  (Fintype.piFinset (fun _ : BoxIndex K => Finset.Ico (0:ℤ) (n:ℤ))).map
    (boxBasis K).equivFun.symm.toEquiv.toEmbedding

theorem box_card (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    (box K n).card = n ^ finrank ℚ K := by
  rw [box,Finset.card_map,Fintype.card_piFinset,←RingOfIntegers.rank,finrank_eq_card_basis (boxBasis K)]
  simp

theorem mem_box {x : 𝓞 K} {n : ℕ} : x ∈ box K n ↔
    ∀ i, 0 ≤ (boxBasis K).equivFun x i ∧ (boxBasis K).equivFun x i < n := by
  rw [box,Finset.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    change ∀ i, 0 ≤ (boxBasis K).equivFun ((boxBasis K).equivFun.symm a) i ∧ (boxBasis K).equivFun ((boxBasis K).equivFun.symm a) i < n
    rw [LinearEquiv.apply_symm_apply]
    simpa only [Fintype.mem_piFinset, Finset.mem_Ico] using ha
  intro h
  refine ⟨(boxBasis K).equivFun x,?_,?_⟩
  · simpa [Fintype.mem_piFinset] using h
  exact (boxBasis K).equivFun.symm_apply_apply _

theorem add_box {x y : 𝓞 K} {n k : ℕ} (hx : x ∈ box K n) (hy : y ∈ box K (k+1)) :
    x+y ∈ box K (n+k) := by
  rw [mem_box]
  intro i
  rw [map_add,Pi.add_apply,Nat.cast_add]
  have hx' := mem_box.mp hx i
  have hy' := mem_box.mp hy i
  omega

theorem uniform_arch (f : InfinitePlace K → ℝ) :
    ∃ C : ℕ, 0 < C ∧ ∀ w, f w ≤ C := by
  obtain ⟨r,hr⟩ := Set.finite_range f |>.bddAbove
  obtain ⟨C,hC⟩ := exists_nat_gt r
  refine ⟨C+1,Nat.succ_pos _,?_⟩
  intro w
  have hw : f w ≤ r := hr (Set.mem_range_self w)
  exact hw.trans (hC.le.trans (by simp))

/-- B bounds each archimedean norm in a side n+1 box by B n. -/
def BoxBound (K : Type*) [Field K] [NumberField K] (B : ℕ) : Prop :=
  0 < B ∧ ∀ (n : ℕ) (x : 𝓞 K), x ∈ box K (n+1) →
    ∀ w : InfinitePlace K, w (x:K) ≤ B * (n:ℝ)

theorem exists_box_bound (K : Type*) [Field K] [NumberField K] :
    ∃ B, BoxBound K B := by
  obtain ⟨B,hB,h⟩ := uniform_arch (fun w : InfinitePlace K => ∑ i, w ((boxBasis K i : 𝓞 K):K))
  refine ⟨B,hB,?_⟩
  intro n x hx w
  let a := (boxBasis K).equivFun x
  have he : (x:K) = ∑ i, (a i:K) * ((boxBasis K i : 𝓞 K):K) := by
    have h' : (boxBasis K).equivFun.symm a = x := LinearEquiv.symm_apply_apply _ _
    rw [Basis.equivFun_symm_apply] at h'
    rw [← h']
    simp [zsmul_eq_mul]
  rw [he]
  refine (w.1.sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h w) (Nat.cast_nonneg n))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have ha : 0 ≤ a i ∧ a i ≤ n := by
    have hi := mem_box.mp hx i
    change 0 ≤ (boxBasis K).equivFun x i ∧ (boxBasis K).equivFun x i ≤ n
    omega
  rw [map_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (w.1.nonneg _)
  change w (a i:K) ≤ _
  rw [InfinitePlace.map_intCast,Int.norm_eq_abs]
  rw [abs_of_nonneg (by exact_mod_cast ha.1)]
  exact_mod_cast ha.2

theorem BoxBound.small {B k : ℕ} (hB : BoxBound K B) {I : Ideal (𝓞 K)}
    (hk : (2*B*k) ^ finrank ℚ K < I.absNorm)
    {x y : 𝓞 K} (hx : x ∈ box K (k+1)) (hy : y ∈ box K (k+1)) (hd : x-y ∈ I) :
    x = y := by
  by_contra hn
  apply hk.not_ge
  refine ideal_norm_bound (sub_ne_zero.mpr hn) hd ?_
  intro w
  push_cast
  have h := w.1.add_le (x:K) (-(y:K))
  rw [← sub_eq_add_neg, map_neg_eq_map] at h
  refine h.trans ?_
  have h₁ := hB.2 k x hx w
  have h₂ := hB.2 k y hy w
  change w (x:K) + w (y:K) ≤ _
  linarith

/-- Solutions of one affine congruence in a side n box. -/
def hits (n : ℕ) (A N : 𝓞 K) (I : Ideal (𝓞 K)) :=
  (box K n).filter (fun x => A + N * x ∈ I)

/-- Addition of the smaller box is injective on the space of pairs. -/
theorem BoxBound.pack {B k : ℕ} (hB : BoxBound K B) {I : Ideal (𝓞 K)}
    (hk : (2*B*k) ^ finrank ℚ K < I.absNorm)
    {N : 𝓞 K} (hc : ∀ x, N * x ∈ I → x ∈ I) (A : 𝓞 K) (n : ℕ) :
    (hits n A N I).card * (k+1)^finrank ℚ K ≤ (n+k)^finrank ℚ K := by
  rw [← box_card K (n+k),←box_card K (k+1),← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => p.1+p.2) ?_ ?_
  · rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    exact add_box (Finset.mem_filter.mp hx).1 hy
  rintro ⟨x,y⟩ hp ⟨u,v⟩ hq he
  change x+y = u+v at he
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp hq
  have hd := I.sub_mem (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hx).2
  dsimp only at hd
  rw [add_sub_add_left_eq_sub,←mul_sub] at hd
  have hdiff : y - v = u - x := by rw [sub_eq_sub_iff_add_eq_add, add_comm y, he]
  have e : y = v := hB.small hk hy hv (hdiff.symm ▸ hc _ hd)
  subst v
  exact Prod.ext (add_right_cancel he) rfl

/-- Choose a side length k+1 whose box still injects modulo an ideal of
norm q but has at least q/(2B)^d elements. -/
theorem packing_scale {q B d u : ℕ} (hq : 0 < q) (hb : 0 < B) (hd : 0 < d)
    (hu : q ≤ u^d) :
    ∃ k ≤ u, (2*B*k)^d < q ∧ q ≤ (2*B*(k+1))^d := by
  have hp : q ≤ (2*B*(u+1))^d := hu.trans (Nat.pow_le_pow_left (by nlinarith) d)
  have h : ∃ k : ℕ, q ≤ (2*B*(k+1))^d := ⟨u,hp⟩
  refine ⟨Nat.find h,Nat.find_min' h hp,?_,Nat.find_spec h⟩
  by_cases he : Nat.find h = 0
  · simpa [he,zero_pow hd.ne'] using hq
  have hmin := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h),not_le] using hmin

/-- Put D=1 for all ideals of norm ≤ n^d. A larger uniform D will cover
the remaining ideals encountered by a fixed family of translates. -/
theorem BoxBound.hits_le {B : ℕ} (hB : BoxBound K B) {I : Ideal (𝓞 K)}
    {N : 𝓞 K} (hc : ∀ x, N * x ∈ I → x ∈ I) (A : 𝓞 K) (n D : ℕ)
    (hm : I.absNorm ≤ (D*n)^finrank ℚ K) :
    (hits n A N I).card * I.absNorm ≤ (2*B*(1+D))^finrank ℚ K * n^finrank ℚ K := by
  by_cases he : I.absNorm = 0
  · simp [he]
  obtain ⟨k,hk,hlo,hhi⟩ := packing_scale (Nat.pos_of_ne_zero he) hB.1 Module.finrank_pos hm
  have hp := hB.pack hlo hc A n
  refine (Nat.mul_le_mul_left _ hhi).trans ?_
  rw [mul_pow, mul_left_comm]
  refine (Nat.mul_le_mul_left _ hp).trans ?_
  rw [←mul_pow,←mul_pow,mul_assoc (2*B) (1+D),add_mul,one_mul]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left hk _)) _

end IdelicRigidity

end
end IntegralBoxesSource

section TranslatedBoxesSource

/-!
# Translates with large conjugates

The same translation by a rational integer pushes every point of the
integral box away from zero at all infinite places. The test elements
A + N w and 1 + N w remain congruent to their prescribed residues.
Their quotient tends uniformly to 1 at each infinite place.
-/

open Filter Topology NumberField Module
open scoped Classical
noncomputable section

namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K]

def offset (B n : ℕ) (x : 𝓞 K) : 𝓞 K := ((B+1)*n : ℕ) + x

def point (B N n : ℕ) (A x : 𝓞 K) : 𝓞 K :=
  A + N * offset B n x

theorem BoxBound.offset_bounds {B n : ℕ} (hB : BoxBound K B) {x : 𝓞 K}
    (hx : x ∈ box K n) (w : InfinitePlace K) :
    (n:ℝ) ≤ w (offset B n x : K) ∧ w (offset B n x : K) ≤ (2*B+1) * (n:ℝ) := by
  have hh : x ∈ box K (n+1) := by
    refine mem_box.mpr fun i => ?_
    have h := mem_box.mp hx i
    omega
  have h := hB.2 n x hh w
  have he : w (((B+1)*n:ℕ) : K) = (B+1:ℝ)*n := by
    rw [InfinitePlace.map_natCast]
    push_cast
    rfl
  have he' : (offset B n x : K) = (((B+1)*n:ℕ) : K) + (x:K) := by simp [offset]
  rw [he']
  constructor
  · refine le_trans ?_ (w.1.le_add _ _)
    change _ ≤ w (((B+1)*n:ℕ) : K) - w (x:K)
    linarith
  refine (w.1.add_le _ _).trans ?_
  change w (((B+1)*n:ℕ) : K) + w (x:K) ≤ _
  linarith

theorem BoxBound.point_bounds {B N n : ℕ} (hB : BoxBound K B) (hN : 0 < N)
    (A : 𝓞 K) {x : 𝓞 K} (hx : x ∈ box K n) (w : InfinitePlace K) :
    (n:ℝ) - w (A:K) ≤ w (point B N n A x : K) ∧
    w (point B N n A x : K) ≤ w (A:K) + (N:ℝ)*((2*B+1)*n) := by
  have hp : (point B N n A x : K) = (N:K) * (offset B n x : K) + (A:K) := by simp [point,add_comm]
  rw [hp]
  have h := hB.offset_bounds hx w
  have hmul : w ((N:K)*(offset B n x : K)) = (N:ℝ) * w (offset B n x : K) := by rw [map_mul,InfinitePlace.map_natCast]
  constructor
  · refine le_trans ?_ (w.1.le_add _ _)
    refine sub_le_sub_right ?_ _
    change _ ≤ w ((N:K)*(offset B n x : K))
    rw [hmul]
    exact h.1.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans h.1) (by exact_mod_cast hN))
  refine (w.1.add_le _ _).trans ?_
  change w ((N:K)*(offset B n x : K)) + w (A:K) ≤ _
  rw [hmul,add_comm]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h.2 (by positivity)) _

/-- For sufficiently large boxes none of the test elements vanish, and
any ideal dividing one of the test elements has norm at most (D n)^d. -/
theorem BoxBound.divisor_bounds {B N : ℕ} (hB : BoxBound K B) (hN : 0 < N)
    (A : 𝓞 K) :
    ∃ D : ℕ, ∀ᶠ n : ℕ in atTop, ∀ x ∈ box K n, point B N n A x ≠ 0 ∧
      ∀ I : Ideal (𝓞 K), point B N n A x ∈ I → I.absNorm ≤ (D*n)^finrank ℚ K := by
  obtain ⟨C,hC,h⟩ := uniform_arch (fun w : InfinitePlace K => w (A:K))
  refine ⟨C+N*(2*B+1),?_⟩
  filter_upwards [eventually_gt_atTop C] with n hn
  intro x hx
  have hx' : point B N n A x ≠ 0 := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have h' := (hB.point_bounds hN A hx w).1
    intro he
    simp [he] at h'
    linarith [h w, show (C:ℝ) < n by exact_mod_cast hn]
  refine ⟨hx',fun I hi => ideal_norm_bound hx' hi ?_⟩
  intro w
  refine (hB.point_bounds hN A hx w).2.trans ?_
  push_cast
  have hnc : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  nlinarith only [h w,mul_le_mul_of_nonneg_left hnc (Nat.cast_nonneg C : (0:ℝ) ≤ C)]

/-- Uniform closeness at infinity of the test quotient. -/
theorem BoxBound.ratio_near {B N : ℕ} (hB : BoxBound K B) (hN : 0 < N)
    (A : 𝓞 K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ box K n, ∀ w : InfinitePlace K,
      w ((point B N n A x : K) / (point B N n 1 x : K) - 1) < ε := by
  obtain ⟨C,_,h⟩ := uniform_arch (fun w : InfinitePlace K => w ((A:K)-1))
  obtain ⟨_, hb⟩ := hB.divisor_bounds hN (1:𝓞 K)
  filter_upwards [hb,tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((C:ℝ) / ε + 1))] with n hn hn'
  intro x hx w
  have hne := RingOfIntegers.coe_ne_zero_iff.mpr (hn x hx).1
  rw [div_sub_one hne]
  have heq : (point B N n A x : K) - (point B N n 1 x : K) = (A:K)-1 := by simp [point]
  rw [heq,map_div₀]
  have hl := (hB.point_bounds hN 1 hx w).1
  simp only [map_one] at hl
  have hpos : 0 < w (point B N n 1 x : K) := (w.1.pos_iff.mpr hne)
  apply (div_lt_iff₀ hpos).mpr
  refine (h w).trans_lt ?_
  have hc : (C:ℝ) / ε < w (point B N n 1 x : K) := by linarith
  simpa only [mul_comm] using (div_lt_iff₀ he).mp hc

def volumeConstant (K : Type*) [Field K] [NumberField K] (B D : ℕ) : ℝ :=
  ((2*B*(1+D))^finrank ℚ K : ℕ)

/-- Weight a hit by a nonnegative real number. The norm restriction is
needed only when the congruence actually has a solution. -/
theorem BoxBound.hit_weight_le {B N n D : ℕ} (hB : BoxBound K B) {I : Ideal (𝓞 K)}
    (hi : 0 < I.absNorm) (hc : ∀ x, (N:𝓞 K)*x ∈ I → x ∈ I) (A : 𝓞 K)
    (hu : ∀ x ∈ box K n, point B N n A x ∈ I → I.absNorm ≤ (D*n)^finrank ℚ K)
    {r : ℝ} (hr : 0 ≤ r) :
    (∑ x ∈ box K n, if point B N n A x ∈ I then r else 0) ≤
      ((box K n).card:ℝ) * (volumeConstant K B D * (r / I.absNorm)) := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  let b := A + (N:𝓞 K) * (((B+1)*n:ℕ) : 𝓞 K)
  have he : (box K n).filter (fun x => point B N n A x ∈ I) = hits n b N I := by
    simp only [hits,point,offset,b,mul_add,add_assoc]
  rw [he]
  have hv : 0 ≤ volumeConstant K B D := Nat.cast_nonneg _
  by_cases hs : (hits n b N I).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨x,hx⟩ := hs
  obtain ⟨hx',he'⟩ := Finset.mem_filter.mp hx
  have h' := hu x hx' (by simpa only [point,offset,mul_add,add_assoc,b] using he')
  have hhit := hB.hits_le hc b n D h'
  have hl : ((hits n b N I).card:ℝ) * (I.absNorm:ℝ) ≤ volumeConstant K B D * (box K n).card := by
    rw [box_card,volumeConstant]
    exact_mod_cast hhit
  rw [←mul_div_assoc,←mul_div_assoc]
  rw [le_div_iff₀ (by exact_mod_cast hi : 0 < (I.absNorm:ℝ))]
  nlinarith only [mul_le_mul_of_nonneg_right hl hr]

end IdelicRigidity

end
end TranslatedBoxesSource

section DominatedChoiceSource

open Filter Topology
open scoped Classical
noncomputable section

namespace IdelicRigidity

variable {ι α : Type*}

/-- Control every finite tail in mean, uniformly over subsets. -/
theorem dominated_mean (X : ℕ → Finset α) (hx : ∀ᶠ n in atTop, (X n).Nonempty)
    {w : ι → ℝ} (hw : Summable w) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ T : Finset ι, ∀ U : Finset ι, T ⊆ U → ∀ g : ℕ → α → ι → ℝ,
      (∀ i ∉ U, ∀ᶠ n in atTop, ∑ x ∈ X n, g n x i ≤ (X n).card * (C * w i)) →
      (∃ D : ℝ, ∀ᶠ n in atTop, ∀ i ∉ U, ∑ x ∈ X n, g n x i ≤ (X n).card * (D * w i)) →
      ∀ᶠ n in atTop, ∀ F : Finset ι, Disjoint F U → (∑ i ∈ F, ∑ x ∈ X n, g n x i) < (X n).card * ε := by
  have hp : Set.Iio (ε/2) ∈ 𝓝 (0:ℝ) := gt_mem_nhds (half_pos he)
  obtain ⟨T,ht⟩ := summable_iff_vanishing.mp (hw.mul_left C) _ hp
  refine ⟨T,?_⟩
  rintro U hu g hc ⟨D,hd⟩
  obtain ⟨V,hv⟩ := summable_iff_vanishing.mp (hw.mul_left D) _ hp
  have hc' : ∀ᶠ n in atTop, ∀ i ∈ V \ U, ∑ x ∈ X n, g n x i ≤ (X n).card * (C * w i) := by
    exact (Finset.eventually_all _).mpr (fun i hi => hc i (Finset.mem_sdiff.mp hi).2)
  filter_upwards [hx,hc',hd] with n hx' hc' hd'
  intro F hf
  have hcard : (0:ℝ) < (X n).card := by exact_mod_cast Finset.card_pos.mpr hx'
  rw [← Finset.sum_inter_add_sum_sdiff F V]
  have h₁ : ∑ i ∈ F ∩ V, C*w i < ε/2 := ht _ (hf.mono Finset.inter_subset_left hu)
  have h₂ : ∑ i ∈ F \ V, D*w i < ε/2 := hv _ (Finset.disjoint_left.mpr fun _ hi => (Finset.mem_sdiff.mp hi).2)
  have hsum := add_lt_add h₁ h₂
  rw [add_halves] at hsum
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hsum hcard)
  rw [mul_add,Finset.mul_sum,Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum ?_) (Finset.sum_le_sum ?_)
  · intro i hi
    obtain ⟨hiF,hiV⟩ := Finset.mem_inter.mp hi
    exact hc' i (Finset.mem_sdiff.mpr ⟨hiV,Finset.disjoint_left.mp hf hiF⟩)
  exact fun i hi => hd' i (Finset.disjoint_left.mp hf (Finset.mem_sdiff.mp hi).1)

end IdelicRigidity

end
end DominatedChoiceSource

section PrimeCostsSource

open Filter Topology NumberField Module IsDedekindDomain
open scoped Classical
noncomputable section

namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K] {S : Finset (Place K)}

/-- Local upper bound on a unitary phase error at an integral element. -/
def cost (v : Place K) (r : ℝ) (x : 𝓞 K) : ℝ :=
  (if x ∈ v.asIdeal then r else 0) + (if x ∈ v.asIdeal^2 then 2 else 0)

def avgCost (v : Place K) (r : ℝ) : ℝ :=
  r / v.asIdeal.absNorm + 2 / (v.asIdeal.absNorm : ℝ)^2

theorem cost_nonneg (v : Place K) {r : ℝ} (hr : 0 ≤ r) (x : 𝓞 K) : 0 ≤ cost v r x := by
  exact add_nonneg (ite_nonneg hr le_rfl) (ite_nonneg (by norm_num) le_rfl)

theorem cancel_outside (v : Place K) {N : 𝓞 K} (ho : N ∉ v.asIdeal)
    (k : ℕ) (x : 𝓞 K) (hx : N*x ∈ v.asIdeal^k) : x ∈ v.asIdeal^k := by
  rw [←Ideal.dvd_span_singleton,←Ideal.span_singleton_mul_span_singleton] at hx
  exact Ideal.dvd_span_singleton.mp (v.prime.pow_dvd_of_dvd_mul_left k (mt Ideal.dvd_span_singleton.mp ho) hx)

theorem BoxBound.cost_le {B N n D : ℕ} (hB : BoxBound K B) {v : Place K}
    (ho : (N:𝓞 K) ∉ v.asIdeal) (A : 𝓞 K)
    (hu : ∀ x ∈ box K n, ∀ I : Ideal (𝓞 K), I = v.asIdeal ∨ I = v.asIdeal^2 →
      point B N n A x ∈ I → I.absNorm ≤ (D*n)^finrank ℚ K)
    {r : ℝ} (hr : 0 ≤ r) :
    (∑ x ∈ box K n, cost v r (point B N n A x)) ≤
      ((box K n).card:ℝ) * (volumeConstant K B D * avgCost v r) := by
  have hp := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
  have hs : 0 < (v.asIdeal^2).absNorm := by simpa only [map_pow] using pow_pos hp 2
  have h1 := hB.hit_weight_le hp (fun x hx => (v.isPrime.mem_or_mem hx).resolve_left ho) A (D := D) (n := n) (fun x hx => hu x hx _ (.inl rfl)) hr
  have h2 := hB.hit_weight_le hs (cancel_outside v ho 2) A (D := D) (n := n) (fun x hx => hu x hx _ (.inr rfl)) (by norm_num : (0:ℝ) ≤ 2)
  simp only [map_pow,Nat.cast_pow] at h2
  simp only [cost,avgCost,Finset.sum_add_distrib,mul_add]
  exact add_le_add h1 h2

/-- The good test points will be chosen simultaneously for A and 1. -/
def pairCost (v : Place K) (r : ℝ) (A : 𝓞 K) (B N n : ℕ) (x : 𝓞 K) : ℝ :=
  cost v r (point B N n A x) + cost v r (point B N n 1 x)

theorem BoxBound.fixed_cost {B N : ℕ} (hB : BoxBound K B) {v : Place K}
    (ho : (N:𝓞 K) ∉ v.asIdeal) (A : 𝓞 K) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ n in atTop, ∑ x ∈ box K n, pairCost v r A B N n x ≤
      ((box K n).card:ℝ) * ((volumeConstant K B 1 + volumeConstant K B 1) * avgCost v r) := by
  filter_upwards [eventually_ge_atTop v.asIdeal.absNorm,eventually_ge_atTop (v.asIdeal^2).absNorm] with n h₁ h₂
  have hu (I : Ideal (𝓞 K)) (he : I = v.asIdeal ∨ I = v.asIdeal^2) : I.absNorm ≤ (1*n)^finrank ℚ K := by
    rw [one_mul]
    refine le_trans ?_ (Nat.le_self_pow Module.finrank_pos.ne' n)
    exact he.elim (fun h => h ▸ h₁) (fun h => h ▸ h₂)
  rw [add_mul,mul_add]
  simp only [pairCost,Finset.sum_add_distrib]
  exact add_le_add (hB.cost_le ho A (fun _ _ I he _ => hu I he) hr) (hB.cost_le ho 1 (fun _ _ I he _ => hu I he) hr)

theorem BoxBound.uniform_cost {B N : ℕ} (hB : BoxBound K B) (hN : 0 < N) (A : 𝓞 K) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ v : Place K, (N:𝓞 K) ∉ v.asIdeal → ∀ r : ℝ, 0 ≤ r →
      ∑ x ∈ box K n, pairCost v r A B N n x ≤
        ((box K n).card:ℝ) * (C * avgCost v r) := by
  obtain ⟨D,hD⟩ := hB.divisor_bounds hN A
  obtain ⟨E,hE⟩ := hB.divisor_bounds hN 1
  refine ⟨volumeConstant K B D + volumeConstant K B E,?_⟩
  filter_upwards [hD,hE] with n hd he
  intro v ho r hr
  rw [add_mul,mul_add]
  simp only [pairCost,Finset.sum_add_distrib]
  exact add_le_add (hB.cost_le ho A (fun x hx I _ => (hd x hx).2 I) hr) (hB.cost_le ho 1 (fun x hx I _ => (he x hx).2 I) hr)

theorem summable_cost {r : Away S → ℝ}
    (h₁ : Summable (fun i => r i / (residueSize S i : ℝ)))
    (h₂ : Summable (fun i => (1:ℝ) / (residueSize S i : ℝ)^2)) :
    Summable (fun i => avgCost i.val (r i)) := by
  simpa only [avgCost,residueSize,←mul_div_assoc,mul_one] using h₁.add (h₂.mul_left 2)

/-- The mean estimate, before selecting any test point. -/
theorem BoxBound.mean_cost {B : ℕ} (hB : BoxBound K B) {r : Away S → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hs : Summable (fun i => avgCost i.val (r i)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ T : Finset (Away S), ∀ U : Finset (Away S), T ⊆ U →
      ∀ N : ℕ, 0 < N → (∀ i ∉ U, (N:𝓞 K) ∉ i.val.asIdeal) → ∀ A : 𝓞 K,
      ∀ᶠ n in atTop, ∀ F : Finset (Away S), Disjoint F U →
        (∑ i ∈ F, ∑ x ∈ box K n, pairCost i.val (r i) A B N n x) < (box K n).card * ε := by
  have hx : ∀ᶠ n in atTop, (box K n).Nonempty := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← Finset.card_pos,box_card]
    exact pow_pos hn _
  obtain ⟨T,ht⟩ := dominated_mean (box K) hx hs (volumeConstant K B 1 + volumeConstant K B 1) he
  refine ⟨T,?_⟩
  intro U hu N hN hU A
  obtain ⟨C,hC⟩ := hB.uniform_cost hN A
  refine ht U hu (fun n x i => pairCost i.val (r i) A B N n x) ?_ ⟨C,?_⟩
  · exact fun i hi => hB.fixed_cost (hU i hi) A (hr i)
  filter_upwards [hC] with n hn
  exact fun i hi => hn i.val (hU i hi) _ (hr i)

end IdelicRigidity

end
end PrimeCostsSource

section BoxCovarianceSource

/-!
# A finite mean-square estimate for translated residue conditions

The discrepancy of two divisibility indicators at v has a translation
identity against the indicators at any other prime. The translation can
be chosen in a small box. Bounding only the boundary of the enlarged
box avoids an asymptotic formula for lattice-point counts.
-/

open Filter Topology NumberField Module IsDedekindDomain
open scoped Classical
noncomputable section

namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K]

/-- Every residue class modulo l has a representative in the side l box. -/
theorem box_residue (x : 𝓞 K) {l : ℕ} (hl : 0 < l) :
    ∃ y ∈ box K l, (l:𝓞 K) ∣ x-y := by
  let e := (boxBasis K).equivFun
  have hl' : 0 < (l:ℤ) := by exact_mod_cast hl
  refine ⟨e.symm (fun i => (e x i) % (l:ℤ)),?_,e.symm (fun i => (e x i) / (l:ℤ)),?_⟩
  · rw [mem_box]
    dsimp only [e]
    rw [LinearEquiv.apply_symm_apply]
    exact fun i => ⟨Int.emod_nonneg _ hl'.ne',Int.emod_lt_of_pos _ hl'⟩
  apply e.injective
  rw [map_sub,LinearEquiv.apply_symm_apply,← nsmul_eq_mul,map_nsmul,LinearEquiv.apply_symm_apply]
  funext i
  rw [Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul]
  exact sub_eq_iff_eq_add.mpr (Int.mul_ediv_add_emod _ _).symm

/-- A translation aligning the two residue tests modulo v and acting
as zero modulo p, with each coordinate below the product of the norms. -/
theorem short_translation {v p : Place K} (hvp : v ≠ p) {N : 𝓞 K}
    (ho : N ∉ v.asIdeal) (t : 𝓞 K) :
    ∃ y ∈ box K (v.asIdeal.absNorm * p.asIdeal.absNorm),
      N*y-t ∈ v.asIdeal ∧ y ∈ p.asIdeal := by
  obtain ⟨a,b,hb,hab⟩ := v.isMaximal.exists_inv ho
  obtain ⟨c,hc,d,hd,hcd⟩ := (v.isCoprime_of_ne p hvp).exists
  let x := a*t*d
  have hx : x ∈ p.asIdeal := p.asIdeal.mul_mem_left _ hd
  have hx' : N*x - t ∈ v.asIdeal := by
    have he : N*x - t = -(t*(d*b+c)) := by
      dsimp [x]
      linear_combination t*d * hab + t * hcd
    rw [he]
    exact v.asIdeal.neg_mem (v.asIdeal.mul_mem_left _ (v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hb) hc))
  have h₁ := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
  have h₂ := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)
  obtain ⟨y,hy,hdv⟩ := box_residue x (Nat.mul_pos h₁ h₂)
  rw [Nat.cast_mul] at hdv
  have hyv := v.asIdeal.mem_of_dvd hdv (v.asIdeal.mul_mem_right _ v.asIdeal.absNorm_mem)
  have hyp := p.asIdeal.mem_of_dvd hdv (p.asIdeal.mul_mem_left _ p.asIdeal.absNorm_mem)
  refine ⟨y,hy,?_,?_⟩
  · have hsub := v.asIdeal.sub_mem hx' (v.asIdeal.mul_mem_left N hyv)
    simpa only [mul_sub,sub_sub_sub_cancel_left] using hsub
  simpa using p.asIdeal.sub_mem hx hyp

def hit (v : Place K) (A N x : 𝓞 K) : ℝ :=
  if A + N * x ∈ v.asIdeal then 1 else 0

def delta (v : Place K) (A b N x : 𝓞 K) : ℝ :=
  hit v A N x - hit v b N x

theorem hit_range (v : Place K) (A N x : 𝓞 K) :
    0 ≤ hit v A N x ∧ hit v A N x ≤ 1 := by
  unfold hit
  split <;> norm_num

theorem delta_bound (v : Place K) (A b N x : 𝓞 K) : |delta v A b N x| ≤ 1 := by
  have h := hit_range v A N x
  have h' := hit_range v b N x
  rw [delta,abs_le]
  constructor <;> linarith

theorem hit_move {v : Place K} {A b N y : 𝓞 K}
    (h : N*y - (A-b) ∈ v.asIdeal) (x : 𝓞 K) :
    hit v b N (x+y) = hit v A N x := by
  have he : b + N*(x+y) ∈ v.asIdeal ↔ A + N*x ∈ v.asIdeal := by
    rw [show b + N*(x+y) = (N*y - (A-b)) + (A+N*x) by ring]
    exact v.asIdeal.add_mem_iff_right h
  simp only [hit,he]

theorem delta_shift {p : Place K} {y : 𝓞 K} (h : y ∈ p.asIdeal) (A b N x : 𝓞 K) :
    delta p A b N (x+y) = delta p A b N x := by
  have e (a : 𝓞 K) : N*y - (a-a) ∈ p.asIdeal := by simpa using p.asIdeal.mul_mem_left N h
  rw [delta,delta,hit_move (e A),hit_move (e b)]

theorem missing_sum {α : Type*} (f : α → ℝ) (hf : ∀ a, |f a| ≤ 1) {X Y : Finset α}
    (h : X ⊆ Y) :
    |(∑ y ∈ Y, f y) - ∑ x ∈ X, f x| ≤ (Y.card:ℝ) - X.card := by
  rw [← Finset.sum_sdiff_eq_sub h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => hf i)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset h]
  rw [Nat.cast_sub (Finset.card_le_card h),mul_one]

theorem box_mono {n l : ℕ} (h : n ≤ l) : box K n ⊆ box K l := by
  intro x hx
  exact mem_box.mpr fun i => ⟨(mem_box.mp hx i).1,(mem_box.mp hx i).2.trans_le (by exact_mod_cast h)⟩

/-- A first difference summed over the box sees only its boundary. -/
theorem sum_translate {n k : ℕ} {y : 𝓞 K} (hy : y ∈ box K (k+1))
    (f : 𝓞 K → ℝ) (hf : ∀ a, |f a| ≤ 1) :
    |∑ x ∈ box K n, (f (x+y) - f x)| ≤
      2 * (((n:ℝ)+k)^finrank ℚ K - (n:ℝ)^finrank ℚ K) := by
  let X := box K n
  let Y := box K (n+k)
  let Z := X.image (fun x => x+y)
  have h₁ : X ⊆ Y := box_mono (Nat.le_add_right _ _)
  have h₂ : Z ⊆ Y := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact add_box hx hy
  have hi : Function.Injective (fun x : 𝓞 K => x+y) := fun _ _ he => add_right_cancel he
  have hz : Z.card = X.card := Finset.card_image_of_injective X hi
  have h := abs_sub_le (∑ z ∈ Z,f z) (∑ z ∈ Y,f z) (∑ x ∈ X,f x)
  rw [abs_sub_comm (∑ z ∈ Z,f z) (∑ z ∈ Y,f z)] at h
  have h' := h.trans (add_le_add (missing_sum f hf h₂) (missing_sum f hf h₁))
  rw [hz,←two_mul] at h'
  rw [Finset.sum_sub_distrib]
  dsimp only [Z,Y,X] at h'
  rw [Finset.sum_image hi.injOn,box_card,box_card,Nat.cast_pow,Nat.cast_pow,Nat.cast_add] at h'
  exact h'

/-- Uniform decorrelation for distinct small prime ideals. The centres of
the two residue tests and their common multiplier can be arbitrary. -/
theorem delta_cross {v p : Place K} (hvp : v ≠ p) {N : 𝓞 K} (ho : N ∉ v.asIdeal)
    (A b : 𝓞 K) (n : ℕ) {m : ℕ} (hv : v.asIdeal.absNorm ≤ m) (hp : p.asIdeal.absNorm ≤ m) :
    |∑ x ∈ box K n, delta v A b N x * delta p A b N x| ≤
      2 * (((n:ℝ)+(m:ℝ)^2)^finrank ℚ K - (n:ℝ)^finrank ℚ K) := by
  obtain ⟨y,hy,hyv,hyp⟩ := short_translation hvp ho (A-b)
  have hs : y ∈ box K (m^2+1) := box_mono ((Nat.mul_le_mul hv hp).trans (by simpa only [sq] using Nat.le_succ (m*m))) hy
  let f (x : 𝓞 K) := hit v b N x * delta p A b N x
  have hf (x) : |f x| ≤ 1 := by
    rw [show f x = hit v b N x * delta p A b N x from rfl,abs_mul]
    rw [abs_of_nonneg (hit_range v b N x).1]
    exact mul_le_one₀ (hit_range v b N x).2 (abs_nonneg _) (delta_bound p A b N x)
  have he (x) : f (x+y)-f x = delta v A b N x * delta p A b N x := by
    unfold f
    rw [hit_move hyv,delta_shift hyp,←sub_mul]
    rfl
  have h := sum_translate (n := n) hs f hf
  simpa only [he,Nat.cast_pow] using h

end IdelicRigidity

end
end BoxCovarianceSource

section VarianceBoundsSource

/-!
# Finite variance estimates with explicit dependence on the cutoff

The estimates in this file are elementary. No independence assumption on
the underlying finite measure is needed. The small-index covariance
contribution and the bounded overlap contribution are kept separate.
-/

open Filter Topology NumberField Module
open scoped Classical
noncomputable section

namespace IdelicRigidity

variable {ι α : Type*}

theorem variance_bound (X : Finset α) (F : Finset ι) (f : ι → α → ℝ)
    {E : ℝ} (he : 0 ≤ E)
    (hc : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∑ x ∈ X, f i x * f j x ≤ E) :
    (∑ x ∈ X, (∑ i ∈ F, f i x)^2) ≤
      (∑ x ∈ X, ∑ i ∈ F, (f i x)^2) + (F.card:ℝ)^2 * E := by
  have hh (i) (hi : i ∈ F) (j) (hj : j ∈ F) : ∑ x ∈ X, f i x * f j x ≤ (if i = j then ∑ x ∈ X, (f i x)^2 else 0) + E := by
    by_cases h : i = j
    · subst j
      simp only [if_true,sq]
      exact le_add_of_nonneg_right he
    simpa only [if_neg h,zero_add] using hc i hi j hj h
  simp only [sq,Finset.sum_mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s := X) (t := F)]
  have hcard : (F.card:ℝ) * F.card * E = ∑ _ ∈ F, (F.card:ℝ) * E := by simp [mul_assoc]
  rw [hcard,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i hi => ?_)
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (s := F) (hh i hi)).trans ?_
  rw [Finset.sum_add_distrib]
  simp [hi,sq]

/-- Bounded overlap is enough for the complementary family. -/
theorem variance_overlap (F : Finset ι) (f : ι → ℝ) {D : ℝ}
    (hd : ((F.filter (fun i => f i ≠ 0)).card:ℝ) ≤ D) :
    (∑ i ∈ F, f i)^2 ≤ D * ∑ i ∈ F, (f i)^2 := by
  let G := F.filter (fun i => f i ≠ 0)
  have he : ∑ i ∈ G, f i = ∑ i ∈ F, f i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hi : f i = 0 <;> simp [hi]
  have h := Finset.sum_mul_sq_le_sq_mul_sq G (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,he] at h
  refine h.trans (mul_le_mul hd ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) ((Nat.cast_nonneg _).trans hd))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)

theorem power_increment {x y : ℝ} (hy : 0 ≤ y) (hle : y ≤ x) (d : ℕ) :
    x * ((x+y)^d - x^d) ≤ 2^d * y * x^d := by
  have hx := hy.trans hle
  induction d
  case zero => simp [hy]
  case succ d ih =>
    have h := pow_le_pow_left₀ (add_nonneg hx hy) (show x+y ≤ 2*x by linarith) d
    rw [mul_pow] at h
    simp only [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left ih hx, mul_le_mul_of_nonneg_left h (mul_nonneg hx hy)]

/-- Uniform error after summing at most (M m²)² covariances.
Here the side of the box is m⁸. -/
theorem covariance_total {m c M L : ℝ} (hm : 1 ≤ m) (hc : 0 ≤ c)
    (hb : c ≤ M*m^2) (d : ℕ) :
    c^2 * (L^2 * (2*((m^8+m^2)^d - (m^8)^d))) ≤
      (m^8)^d * ((M^2*L^2*2*2^d) / m^2) := by
  have hp : 0 < m := by linarith
  have hle : m^2 ≤ m^8 := pow_le_pow_right₀ hm (by norm_num)
  have hl : 0 ≤ (m^8+m^2)^d - (m^8)^d := sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hb 2) (by positivity : 0 ≤ L^2 * (2*((m^8+m^2)^d - (m^8)^d)))).trans ?_
  have h := power_increment (sq_nonneg m) hle d
  rw [←mul_div_assoc,le_div_iff₀ (by positivity : 0 < m^2)]
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ M^2*L^2*2 by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  convert h' using 1 <;> ring

/-- A second-moment bound on inverse norms controls the size of every
finite subfamily up to the cutoff. -/
theorem count_small {q : ι → ℕ} (hq : ∀ i, 0 < q i)
    (hs : Summable (fun i => (1:ℝ)/(q i:ℝ)^2)) {m : ℕ} {F : Finset ι}
    (hu : ∀ i ∈ F, q i ≤ m) :
    (F.card:ℝ) ≤ (∑' i, (1:ℝ)/(q i:ℝ)^2) * (m:ℝ)^2 := by
  have hsum := hs.sum_le_tsum F (fun i _ => div_nonneg zero_le_one (sq_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (sq_nonneg _))
  rw [Finset.sum_mul]
  have hc : (F.card:ℝ) = ∑ _ ∈ F, (1:ℝ) := by simp
  rw [hc]
  refine Finset.sum_le_sum fun i hi => ?_
  have hp : (0:ℝ) < q i := by exact_mod_cast hq i
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < (q i:ℝ)^2),one_mul]
  exact pow_le_pow_left₀ hp.le (by exact_mod_cast hu i hi) 2

variable {K : Type*} [Field K] [NumberField K] {S : Finset (Place K)}

/-- There are at most 9d distinct prime divisors above the cutoff,
provided that the norm of every divisor is at most (D m⁸)^d, D ≤ m. -/
theorem count_large {x : 𝓞 K} {D m : ℕ} (hm : 1 < m) (hD : D ≤ m)
    (hu : ∀ I : Ideal (𝓞 K), x ∈ I → I.absNorm ≤ (D*m^8)^finrank ℚ K)
    {F : Finset (Away S)} (hl : ∀ i ∈ F, m < residueSize S i)
    (hx : ∀ i ∈ F, x ∈ i.val.asIdeal) :
    F.card ≤ 9 * finrank ℚ K := by
  let P (i : Away S) := i.val.asIdeal
  have hc : (F : Set (Away S)).Pairwise (Function.onFun IsCoprime P) := by
    intro i _ j _ hij
    exact i.val.isCoprime_of_ne _ (mt Subtype.ext hij)
  have hd := Finset.prod_dvd_of_coprime hc (z := Ideal.span {x}) (fun i hi => Ideal.dvd_span_singleton.mpr (hx i hi))
  have h := hu _ (Ideal.dvd_span_singleton.mp hd)
  rw [map_prod] at h
  rw [← pow_le_pow_iff_right₀ hm,pow_mul]
  refine le_trans ?_ (h.trans (Nat.pow_le_pow_left ?_ _))
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun i hi => (hl i hi).le
  exact (Nat.mul_le_mul_right _ hD).trans_eq (pow_succ' m 8).symm

end IdelicRigidity

end
end VarianceBoundsSource

section BoxVarianceSource

/-!
# Variance of the sum of local phase differences

For the small primes use the translation bound for each distinct pair.
For large primes count the prime divisors of the two test elements.
All estimates are uniform over finite subsets of the good primes.
-/

open Filter Topology NumberField Module IsDedekindDomain
open scoped Classical
noncomputable section

namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K] {S : Finset (Place K)}

/-- The real increment that will be exponentiated at a good place. -/
def increment (i : Away S) (a : ℝ) (A : 𝓞 K) (B N n : ℕ) (x : 𝓞 K) :=
  a * ((if point B N n A x ∈ i.val.asIdeal then (1:ℝ) else 0) -
    (if point B N n 1 x ∈ i.val.asIdeal then (1:ℝ) else 0))

theorem diagonal_le (i : Away S) (a : ℝ) (A : 𝓞 K) (B N n : ℕ) (x : 𝓞 K) :
    (increment i a A B N n x)^2 ≤ pairCost i.val (a^2) A B N n x := by
  unfold increment pairCost cost
  split_ifs <;> norm_num <;> nlinarith [sq_nonneg a]

theorem increment_repr (i : Away S) (a : ℝ) (A : 𝓞 K) (B N n : ℕ) (x : 𝓞 K) :
    increment i a A B N n x = a *
      delta i.val (point B N n A 0) (point B N n 1 0) N x := by
  simp only [increment,delta,hit,point,offset,add_zero,mul_add,add_assoc]

theorem increment_cross {i j : Away S} (hij : i ≠ j) (A : 𝓞 K)
    {B N n m : ℕ} (hN : (N:𝓞 K) ∉ i.val.asIdeal)
    (hi : residueSize S i ≤ m) (hj : residueSize S j ≤ m)
    {a b L : ℝ} (ha : |a| ≤ L) (hb : |b| ≤ L) :
    (∑ x ∈ box K n, increment i a A B N n x * increment j b A B N n x) ≤
      L^2 * (2 * (((n:ℝ)+(m:ℝ)^2)^finrank ℚ K - (n:ℝ)^finrank ℚ K)) := by
  have h := delta_cross (p := j.val) (mt Subtype.ext hij) hN (point B N n A 0) (point B N n 1 0) n hi hj
  simp_rw [increment_repr, mul_mul_mul_comm a _ b]
  rw [← Finset.mul_sum]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,sq L]
  exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)) h (abs_nonneg _) (mul_self_nonneg L)

def varianceConstant (S : Finset (Place K)) (L : ℝ) :=
  (∑' i : Away S, (1:ℝ)/(residueSize S i:ℝ)^2)^2 * L^2 * 2 * 2^finrank ℚ K

theorem small_cutoff (hs : Summable (fun i : Away S => (1:ℝ)/(residueSize S i:ℝ)^2))
    (A : 𝓞 K) (B N : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {F : Finset (Away S)} (hF : ∀ i ∈ F, residueSize S i ≤ m)
    (ho : ∀ i ∈ F, (N:𝓞 K) ∉ i.val.asIdeal)
    {a : Away S → ℝ} {L : ℝ} (ha : ∀ i, |a i| ≤ L) :
    (∑ x ∈ box K (m^8), (∑ i ∈ F, increment i (a i) A B N (m^8) x)^2) ≤
      (∑ x ∈ box K (m^8), ∑ i ∈ F, (increment i (a i) A B N (m^8) x)^2) +
      (box K (m^8)).card * (varianceConstant S L / (m:ℝ)^2) := by
  have hcount := count_small (fun i => Nat.zero_lt_of_lt (size_gt_one S i)) hs hF
  have hbound := covariance_total (L := L) (by exact_mod_cast hm : 1 ≤ (m:ℝ)) (Nat.cast_nonneg _) hcount (finrank ℚ K)
  let f (i : Away S) := increment i (a i) A B N (m^8)
  have hl : (0:ℝ) ≤ ((m:ℝ)^8+(m:ℝ)^2)^finrank ℚ K - ((m:ℝ)^8)^finrank ℚ K := sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) _)
  refine (variance_bound (box K (m^8)) F f (E := L^2 * (2 * (((m:ℝ)^8+(m:ℝ)^2)^finrank ℚ K - ((m:ℝ)^8)^finrank ℚ K))) (by positivity) ?_).trans (add_le_add le_rfl ?_)
  · intro i hi j hj hne
    have e : ((m^8:ℕ):ℝ) = (m:ℝ)^8 := by norm_cast
    rw [←e]
    exact increment_cross (B:=B) (n:=m^8) hne A (ho i hi) (hF i hi) (hF j hj) (ha i) (ha j)
  simpa only [box_card,Nat.cast_pow,varianceConstant] using hbound

/-- Each of the two test elements has at most 9d large prime divisors. -/
theorem large_cutoff (A : 𝓞 K) (B N : ℕ) {m : ℕ} (hm : 1 < m)
    {F : Finset (Away S)} (hF : ∀ i ∈ F, m < residueSize S i)
    (a : Away S → ℝ) (x : 𝓞 K)
    (hA : ∀ I : Ideal (𝓞 K), point B N (m^8) A x ∈ I → I.absNorm ≤ (m*m^8)^finrank ℚ K)
    (h1 : ∀ I : Ideal (𝓞 K), point B N (m^8) 1 x ∈ I → I.absNorm ≤ (m*m^8)^finrank ℚ K) :
    (∑ i ∈ F, increment i (a i) A B N (m^8) x)^2 ≤
      ((18 * finrank ℚ K : ℕ):ℝ) * ∑ i ∈ F, (increment i (a i) A B N (m^8) x)^2 := by
  let support (a₀ : 𝓞 K) := F.filter fun i => point B N (m^8) a₀ x ∈ i.val.asIdeal
  have hc (a₀ : 𝓞 K) (h : ∀ I : Ideal (𝓞 K), point B N (m^8) a₀ x ∈ I → I.absNorm ≤ (m*m^8)^finrank ℚ K) : (support a₀).card ≤ 9 * finrank ℚ K := by
    exact count_large hm le_rfl h (fun i hi => hF i (Finset.mem_filter.mp hi).1) (fun _ hi => (Finset.mem_filter.mp hi).2)
  apply variance_overlap
  rw [Nat.cast_le]
  refine le_trans (Finset.card_le_card (t := support A ∪ support 1) ?_) ?_
  · intro i hi
    obtain ⟨hiF,hi'⟩ := Finset.mem_filter.mp hi
    by_contra hn
    simp only [support,Finset.mem_union,Finset.mem_filter,hiF,true_and,not_or] at hn
    exact hi' (by simp only [increment,if_neg hn.1,if_neg hn.2,sub_self,mul_zero])
  refine (Finset.card_union_le _ _).trans ?_
  linarith only [hc A hA,hc 1 h1]

/-- The diagonal cost and a uniformly vanishing error control the
variance over the entire finite family. -/
theorem box_variance (hs : Summable (fun i : Away S => (1:ℝ)/(residueSize S i:ℝ)^2))
    (A : 𝓞 K) (B N : ℕ) {m : ℕ} (hm : 1 < m)
    (hu : ∀ x ∈ box K (m^8), ∀ b : 𝓞 K, b = A ∨ b = 1 →
      ∀ I : Ideal (𝓞 K), point B N (m^8) b x ∈ I → I.absNorm ≤ (m*m^8)^finrank ℚ K)
    {F : Finset (Away S)} (ho : ∀ i ∈ F, (N:𝓞 K) ∉ i.val.asIdeal)
    {a : Away S → ℝ} {L : ℝ} (ha : ∀ i, |a i| ≤ L) :
    (∑ x ∈ box K (m^8), (∑ i ∈ F, increment i (a i) A B N (m^8) x)^2) ≤
      (2 + 2 * ((18*finrank ℚ K:ℕ):ℝ)) *
        (∑ x ∈ box K (m^8), ∑ i ∈ F, pairCost i.val ((a i)^2) A B N (m^8) x) +
      (box K (m^8)).card * (2 * varianceConstant S L / (m:ℝ)^2) := by
  let J := F.filter fun i => residueSize S i ≤ m
  let H := F \ J
  let X := box K (m^8)
  let f (x : 𝓞 K) (i) := increment i (a i) A B N (m^8) x
  let d (x : 𝓞 K) (i : Away S) := pairCost i.val ((a i)^2) A B N (m^8) x
  let D := ∑ x ∈ X, ∑ i ∈ F, d x i
  let c := ((18*finrank ℚ K:ℕ):ℝ)
  have hJ : J ⊆ F := Finset.filter_subset _ _
  have hH : H ⊆ F := Finset.sdiff_subset
  have hc (G : Finset (Away S)) (hg : G ⊆ F) : ∑ x ∈ X, ∑ i ∈ G, (f x i)^2 ≤ D := by
    refine Finset.sum_le_sum (fun x _ => ?_)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (f x i)^2) hg (fun _ _ _ => sq_nonneg _)).trans ?_
    exact Finset.sum_le_sum fun i _ => diagonal_le i _ _ _ _ _ _
  have hlow := small_cutoff hs A B N hm.le (F:=J) (fun _ hi => (Finset.mem_filter.mp hi).2) (fun i hi => ho i (hJ hi)) ha
  have hlow' : (∑ x ∈ X, (∑ i ∈ J, f x i)^2) ≤ D + X.card * (varianceConstant S L / (m:ℝ)^2) := hlow.trans (add_le_add (hc J hJ) le_rfl)
  have hlarge (i) (hi : i ∈ H) : m < residueSize S i := lt_of_not_ge (fun e => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,e⟩))
  have hhi : (∑ x ∈ X, (∑ i ∈ H,f x i)^2) ≤ c*D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc H hH) (Nat.cast_nonneg _))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun x hx => large_cutoff A B N hm hlarge a x (hu x hx A (.inl rfl)) (hu x hx 1 (.inr rfl)))
  have hcomb : (∑ x ∈ X, (∑ i ∈ F,f x i)^2) ≤ 2*(∑ x ∈ X, (∑ i ∈ H,f x i)^2) + 2*(∑ x ∈ X, (∑ i ∈ J,f x i)^2) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [←Finset.sum_sdiff hJ]
    change ((∑ i ∈ H, f x i) + (∑ i ∈ J, f x i))^2 ≤ _
    nlinarith only [sq_nonneg ((∑ i ∈ H,f x i) - ∑ i ∈ J,f x i)]
  refine hcomb.trans ?_
  change _ ≤ (2+2*c)*D+ (X.card:ℝ)*(2 * varianceConstant S L / (m:ℝ)^2)
  rw [mul_div_assoc]
  nlinarith only [hhi,hlow']

end IdelicRigidity

end
end BoxVarianceSource

section LocalErrorsSource

open Filter Topology NumberField IsDedekindDomain
open scoped Classical
noncomputable section

namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K] {S : Finset (Place K)}

def quotientOf {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) : Kˣ :=
  Units.mk0 ((x:K)/(y:K)) (div_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr hx)
    (RingOfIntegers.coe_ne_zero_iff.mpr hy))

theorem quotient_value (v : Place K) {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) :
    Valued.v (finite v (quotientOf hx hy)).val = v.intValuation x / v.intValuation y := by
  change Valued.v (algebraMap K (v.adicCompletion K) ((x:K)/(y:K))) = _
  refine (v.valuedAdicCompletion_eq_valuation' (K := K) ((x:K)/(y:K))).trans ?_
  rw [map_div₀]
  exact congrArg₂ (· / ·) (v.valuation_of_algebraMap (K := K) x) (v.valuation_of_algebraMap (K := K) y)

theorem PowerLaw.norm_one {P : System K ℂ} {z : Away S → ℂ}
    (h : PowerLaw P S z) (i : Away S) (hz : ‖z i‖ = 1) (u : (i.val.adicCompletion K)ˣ) :
    ‖P.atPlace i.val u‖ = 1 := by
  obtain ⟨j,hj⟩ := exists_order i.val u
  rw [h i u j hj,norm_zpow,hz,one_zpow]

/-- A product of unit phases accumulates at most the sum of their
individual errors. -/
theorem sum_error {ι : Type*} (F : Finset ι) (f : ι → ℂ)
    (hu : ∀ i ∈ F, ‖f i‖ = 1) :
    ‖1 - ∏ i ∈ F, f i‖ ≤ ∑ i ∈ F, ‖1 - f i‖ := by
  induction F using Finset.induction_on
  case empty => simp
  case insert i F hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    rw [show 1 - f i * ∏ j ∈ F, f j = (1-f i) + f i * (1-∏ j ∈ F,f j) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,hu i (Finset.mem_insert_self _ _),one_mul]
    exact add_le_add le_rfl (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

/-- A prescribed simple valuation in the numerator and an integral unit
in the denominator single out the chosen coefficient. -/
theorem PowerLaw.at_mark {P : System K ℂ} {z : Away S → ℂ}
    (h : PowerLaw P S z) (i : Away S) {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0)
    (ha : i.val.intValuation x = WithZero.exp (-1:ℤ)) (hb : i.val.intValuation y = 1) :
    P.atPlace i.val (finite i.val (quotientOf hx hy)) = z i := by
  have e := h i (finite i.val (quotientOf hx hy)) 1 (by rw [quotient_value,ha,hb,div_one])
  simpa only [zpow_one] using e

theorem PowerLaw.at_unit {P : System K ℂ} {z : Away S → ℂ}
    (h : PowerLaw P S z) (i : Away S) {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0)
    (ha : i.val.intValuation x = 1) (hb : i.val.intValuation y = 1) :
    P.atPlace i.val (finite i.val (quotientOf hx hy)) = 1 := by
  have e := h i (finite i.val (quotientOf hx hy)) 0 (by rw [quotient_value,ha,hb,div_one,neg_zero,WithZero.exp_zero])
  simpa only [zpow_zero] using e

end IdelicRigidity

end
end LocalErrorsSource

section PhaseComparisonSource

/-!
# Comparing a finite principal product with a sum of arguments

We keep first powers in a signed phase sum. Only repeated prime
divisors cost an error. This gives a bound for the squared distance to 1.
-/

open Filter Topology NumberField Module IsDedekindDomain
open scoped Classical Real
noncomputable section

namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K] {S : Finset (Place K)}

def phase (a : ℝ) : ℂ := Complex.exp (Complex.I * a)

theorem phase_arg {z : ℂ} (h : ‖z‖ = 1) : phase z.arg = z := by
  simpa only [phase,h,Complex.ofReal_one,one_mul,mul_comm Complex.I] using Complex.norm_mul_exp_arg_mul_I z

theorem phase_norm (a : ℝ) : ‖phase a‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal a

theorem phase_sub (a b : ℝ) : phase (a-b) = phase a / phase b := by
  rw [phase,Complex.ofReal_sub,mul_sub,Complex.exp_sub,phase,phase]

theorem phase_sum {ι : Type*} (F : Finset ι) (g : ι → ℝ) :
    (∏ i ∈ F, phase (g i)) = phase (∑ i ∈ F, g i) := by
  simp only [phase,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]

theorem arg_bound {z : ℂ} (h : ‖z‖ = 1) : |z.arg| ≤ π / 2 * ‖1-z‖ := by
  have hr : |z.arg/2| ≤ π/2 := by
    rw [abs_div,abs_of_pos (zero_lt_two' ℝ)]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by norm_num)
  have hl := Real.mul_abs_le_abs_sin hr
  rw [abs_div,abs_of_pos (zero_lt_two' ℝ)] at hl
  have hd : ‖1-z‖ = 2 * |Real.sin (z.arg / 2)| := by
    conv_lhs => rw [norm_sub_rev,←phase_arg h]
    rw [phase,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (zero_lt_two' ℝ)]
  rw [hd]
  field_simp [Real.pi_pos] at hl
  nlinarith only [hl]

theorem summable_arg {z : Away S → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (hs : Summable (fun i => ‖1-z i‖^2 / (residueSize S i:ℝ))) :
    Summable (fun i => (z i).arg^2 / (residueSize S i:ℝ)) := by
  refine Summable.of_nonneg_of_le (fun i => by positivity) ?_ (hs.mul_left ((π/2)^2))
  intro i
  rw [←mul_div_assoc,←mul_pow,←sq_abs (Complex.arg _)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (arg_bound (hz i)) _) (by positivity)

theorem phase_cost (v : Place K) {x : 𝓞 K} (hx : x ≠ 0) {b : ℂ} (hb : ‖b‖ = 1) :
    ∃ j : ℤ, v.intValuation x = WithZero.exp (-j) ∧
      ‖phase (b.arg * (if x ∈ v.asIdeal then 1 else 0)) - b^j‖ ≤ cost v (b.arg^2) x := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, v.intValuation x = WithZero.exp (-(j:ℤ)) := ⟨_,v.intValuation_eq_exp_neg_multiplicity hx⟩
  refine ⟨j,hj,?_⟩
  rcases j with _ | j
  · have h₀ : x ∉ v.asIdeal := HeightOneSpectrum.intValuation_eq_one_iff.mp (by simpa using hj)
    simp only [if_neg h₀,mul_zero,Nat.cast_zero,zpow_zero,phase,Complex.ofReal_zero,Complex.exp_zero,sub_self,norm_zero]
    exact cost_nonneg _ (sq_nonneg _) _
  have h₁ : x ∈ v.asIdeal := by
    apply (v.intValuation_lt_one_iff_mem x).mp
    rw [hj, ← WithZero.exp_zero,WithZero.exp_lt_exp]
    omega
  rw [if_pos h₁,mul_one,phase_arg hb]
  rcases j with _ | j
  · simp only [show (0:ℕ)+1 = 1 by rfl,Nat.cast_one,zpow_one,sub_self,norm_zero]
    exact cost_nonneg _ (sq_nonneg _) _
  have h₂ : x ∈ v.asIdeal^2 := by
    rw [← v.intValuation_le_pow_iff_mem x 2,hj,WithZero.exp_le_exp]
    omega
  rw [cost,if_pos h₁,if_pos h₂]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_zpow,hb,one_zpow]
  linarith [sq_nonneg b.arg]

theorem div_pair {a b c d : ℂ} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
    ‖a/b-c/d‖ ≤ ‖a-c‖ + ‖b-d‖ := by
  have hb' : b ≠ 0 := norm_ne_zero_iff.mp (by simp [hb])
  have hd' : d ≠ 0 := norm_ne_zero_iff.mp (by simp [hd])
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c/b) _).trans ?_
  rw [div_sub_div_same,div_sub_div _ _ hb' hd', mul_comm b c,←mul_sub,norm_div,norm_div,norm_mul,norm_mul,hb,hc,hd,norm_sub_rev d b]
  simp

/-- Only powers of order at least two produce a local phase error. -/
theorem PowerLaw.phase_estimate {P : System K ℂ} {z : Away S → ℂ}
    (h : PowerLaw P S z) (i : Away S) (hz : ‖z i‖ = 1)
    (A : 𝓞 K) (B N n : ℕ) (x : 𝓞 K)
    (hx : point B N n A x ≠ 0) (hy : point B N n 1 x ≠ 0) :
    ‖phase (increment i (z i).arg A B N n x) - P.atPlace i.val (finite i.val (quotientOf hx hy))‖ ≤
      pairCost i.val ((z i).arg^2) A B N n x := by
  obtain ⟨j,hj,bj⟩ := phase_cost i.val hx hz
  obtain ⟨k,hk,bk⟩ := phase_cost i.val hy hz
  have he : Valued.v (finite i.val (quotientOf hx hy)).val = WithZero.exp (-(j-k)) := by
    rw [quotient_value,hj,hk,←WithZero.exp_sub]
    congr 1
    abel
  have hne := norm_ne_zero_iff.mp (by simp [hz] : ‖z i‖ ≠ 0)
  rw [increment,mul_sub,phase_sub,h i _ _ he,zpow_sub₀ hne]
  exact (div_pair (phase_norm _) (by simp [norm_zpow,hz]) (by simp [norm_zpow,hz])).trans (add_le_add bj bk)

theorem norm_ratio {a b : ℂ} (hb : ‖b‖ = 1) :
    ‖a-b‖ = ‖1-a/b‖ := by
  have hn : b ≠ 0 := norm_ne_zero_iff.mp (by simp [hb])
  rw [one_sub_div hn,norm_div,hb,div_one,norm_sub_rev]

theorem prod_error {ι : Type*} (F : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ F, ‖f i‖ = 1) (hg : ∀ i ∈ F, ‖g i‖ = 1) :
    ‖(∏ i ∈ F, f i) - ∏ i ∈ F, g i‖ ≤ ∑ i ∈ F, ‖f i-g i‖ := by
  have hu : ‖∏ i ∈ F, g i‖ = 1 := by rw [norm_prod]; exact Finset.prod_eq_one hg
  rw [norm_ratio hu,← Finset.prod_div_distrib]
  refine (sum_error _ _ ?_).trans ?_
  · intro i hi
    rw [norm_div,hf i hi,hg i hi,div_one]
  exact Finset.sum_le_sum fun i hi => (norm_ratio (a:=f i) (hg i hi)).ge

/-- A first-moment total error suffices for the mean square of a
unitary product because the distance between phases is at most two. -/
theorem phase_square {ι : Type*} (F : Finset ι) (f : ι → ℂ) (a e : ι → ℝ)
    (hf : ∀ i ∈ F, ‖f i‖ = 1)
    (hee : ∀ i ∈ F, ‖phase (a i) - f i‖ ≤ e i) :
    ‖1 - ∏ i ∈ F, f i‖^2 ≤ 2 * (∑ i ∈ F, a i)^2 + 4 * (∑ i ∈ F, e i) := by
  let t := ∑ i ∈ F, a i
  let p := ∏ i ∈ F, f i
  have hp : ‖p‖ = 1 := by rw [show p = ∏ i ∈ F, f i by rfl,norm_prod]; exact Finset.prod_eq_one hf
  have hr : ‖phase t - p‖ ≤ ∑ i ∈ F, e i := by
    rw [←phase_sum F a]
    exact (prod_error F (fun i => phase (a i)) f (fun _ _ => phase_norm _) hf).trans (Finset.sum_le_sum hee)
  have hd : ‖phase t - p‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    norm_num [phase_norm,hp]
  have h₁ : ‖1-phase t‖ ≤ |t| := by
    rw [norm_sub_rev,←Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have h₂ := (norm_sub_le_norm_sub_add_norm_sub 1 (phase t) p).trans (add_le_add h₁ le_rfl)
  refine (pow_le_pow_left₀ (norm_nonneg _) h₂ 2).trans ?_
  change _ ≤ 2 * t^2 + _
  nlinarith only [sq_nonneg (|t|-‖phase t-p‖),sq_abs t,mul_le_mul_of_nonneg_right hd (norm_nonneg (phase t-p)),hr]

def phaseBudget (F : Finset (Away S)) (a : Away S → ℝ)
    (A : 𝓞 K) (B N n : ℕ) (x : 𝓞 K) :=
  2 * (∑ i ∈ F, increment i (a i) A B N n x)^2 +
    4 * (∑ i ∈ F, pairCost i.val ((a i)^2) A B N n x)

theorem PowerLaw.product_square {P : System K ℂ} {z : Away S → ℂ}
    (h : PowerLaw P S z) (hz : ∀ i, ‖z i‖ = 1) (F : Finset (Away S))
    (A : 𝓞 K) (B N n : ℕ) (x : 𝓞 K)
    (hx : point B N n A x ≠ 0) (hy : point B N n 1 x ≠ 0) :
    ‖1 - ∏ i ∈ F, P.atPlace i.val (finite i.val (quotientOf hx hy))‖^2 ≤
      phaseBudget F (fun i => (z i).arg) A B N n x := by
  unfold phaseBudget
  exact phase_square F _ _ _ (fun j _ => h.norm_one j (hz j) _) (fun i _ => h.phase_estimate i (hz i) A B N n x hx hy)

def diagonalFactor (K : Type*) [Field K] [NumberField K] :=
  2 * (2 + 2 * ((18*finrank ℚ K:ℕ):ℝ)) + 4

theorem budget_sum (hs : Summable (fun i : Away S => (1:ℝ)/(residueSize S i:ℝ)^2))
    (A : 𝓞 K) (B N : ℕ) {m : ℕ} (hm : 1 < m)
    (hu : ∀ x ∈ box K (m^8), ∀ b : 𝓞 K, b = A ∨ b = 1 →
      ∀ I : Ideal (𝓞 K), point B N (m^8) b x ∈ I → I.absNorm ≤ (m*m^8)^finrank ℚ K)
    {F : Finset (Away S)} (ho : ∀ i ∈ F, (N:𝓞 K) ∉ i.val.asIdeal)
    {a : Away S → ℝ} {L : ℝ} (ha : ∀ i, |a i| ≤ L) :
    (∑ x ∈ box K (m^8), phaseBudget F a A B N (m^8) x) ≤
      diagonalFactor K * (∑ i ∈ F, ∑ x ∈ box K (m^8), pairCost i.val ((a i)^2) A B N (m^8) x) +
      (box K (m^8)).card * (4 * varianceConstant S L / (m:ℝ)^2) := by
  have hv := box_variance hs A B N hm hu ho ha
  simp only [phaseBudget,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [Finset.sum_comm (s := F)]
  rw [diagonalFactor,mul_div_assoc]
  rw [mul_div_assoc] at hv
  linarith only [hv]

end IdelicRigidity

end
end PhaseComparisonSource

section ProtectedPrimesSource

/-!
# Integral congruences for the translated test

The modulus is chosen first. Prime ideals dividing its rational integer
value are all protected in the Chinese remainder step, including any
additional places over the same rational primes.
-/

open Filter Topology NumberField IsDedekindDomain
open scoped Classical
noncomputable section

namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K] {S : Finset (Place K)}

theorem prescribe (V : Finset (Place K)) (g : Place K → 𝓞 K) (l : ℕ) :
    ∃ A : 𝓞 K, ∀ v ∈ V, A - g v ∈ v.asIdeal^l := by
  let I (v : ↥V) := v.val.asIdeal^l
  have hp : Pairwise (Function.onFun IsCoprime I) := by
    intro i j h
    exact i.val.isCoprime_pow_of_ne j.val (mt Subtype.ext h) l l
  obtain ⟨A,ha⟩ := Ideal.pi_mkQ_surjective hp (fun v => (I v).mkQ (g v.val))
  refine ⟨A,?_⟩
  intro v hv
  exact Ideal.Quotient.eq.mp (congrFun ha ⟨v,hv⟩)

/-- A rational integer with a specified finite part of its support. Keep
the entire support for the second step. -/
theorem full_support (T : Finset (Place K)) (k : ℕ) :
    ∃ (V : Finset (Place K)) (N : ℕ), T ⊆ V ∧ 0 < N ∧
      (∀ v ∈ V, (N:𝓞 K) ∈ v.asIdeal^(k+2)) ∧ ∀ v ∉ V, (N:𝓞 K) ∉ v.asIdeal := by
  let L := ∏ v ∈ T, v.asIdeal.absNorm
  have hL : 0 < L := Finset.prod_pos (fun v _ => Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot))
  have hn : (L:𝓞 K) ≠ 0 := by exact_mod_cast hL.ne'
  have hfin := Ideal.finite_factors (show Ideal.span {(L:𝓞 K)} ≠ 0 from mt Ideal.span_singleton_eq_bot.mp hn)
  let V := hfin.toFinset
  have he (v : Place K) : v ∈ V ↔ (L:𝓞 K) ∈ v.asIdeal := by
    exact (Set.Finite.mem_toFinset hfin).trans Ideal.dvd_span_singleton
  refine ⟨V,L^(k+2),?_,pow_pos hL _,?_,?_⟩
  · intro v hv
    have hd : v.asIdeal.absNorm ∣ L := Finset.dvd_prod_of_mem _ hv
    apply (he v).mpr
    exact v.asIdeal.mem_of_dvd (map_dvd (Nat.castRingHom (𝓞 K)) hd) v.asIdeal.absNorm_mem
  · intro v hv
    rw [Nat.cast_pow]
    exact Ideal.pow_mem_pow ((he v).mp hv) _
  intro v hv h
  rw [Nat.cast_pow] at h
  exact hv ((he v).mpr (v.isPrime.mem_of_pow_mem _ h))

/-- All conclusions needed of a simultaneous residue assignment. -/
structure Protection (i : Away S) (k : ℕ) (U : Finset (Away S)) (N : ℕ) (A : 𝓞 K) : Prop where
  pos : 0 < N
  marked : i ∈ U
  outside : ∀ j ∉ U, (N:𝓞 K) ∉ j.val.asIdeal
  bad : ∀ v ∈ S, A-1 ∈ v.asIdeal^(k+2) ∧ ∀ w : 𝓞 K, v.intValuation (1 + N*w) = 1
  denom : ∀ j ∈ U, ∀ w : 𝓞 K, j.val.intValuation (1 + N*w) = 1
  special : ∀ w : 𝓞 K, i.val.intValuation (A + N*w) = WithZero.exp (-1:ℤ)
  rest : ∀ j ∈ U, j ≠ i → ∀ w : 𝓞 K, j.val.intValuation (A + N*w) = 1

theorem same_value (v : Place K) {a b : 𝓞 K} {k : ℕ}
    (h : a-b ∈ v.asIdeal^(k+2))
    (hb : WithZero.exp (-1:ℤ) ≤ v.intValuation b) : v.intValuation a = v.intValuation b := by
  apply v.intValuation.map_eq_of_sub_lt
  refine ((v.intValuation_le_pow_iff_mem _ _).mpr h).trans_lt (lt_of_lt_of_le ?_ hb)
  rw [WithZero.exp_lt_exp]
  omega

/-- Realize the power law at the marked good place, neutralize the
other protected ones and prescribe arbitrary precision on S. -/
theorem protect (i : Away S) (k : ℕ) (T : Finset (Away S)) :
    ∃ (U : Finset (Away S)) (N : ℕ) (A : 𝓞 K), T ⊆ U ∧ Protection i k U N A := by
  obtain ⟨V,N,hs,hN,hv,ho⟩ := full_support (S ∪ (insert i T).image Subtype.val) k
  let U := V.preimage (fun j : Away S => j.val) Subtype.val_injective.injOn
  have hvu (j : Away S) : j ∈ U ↔ j.val ∈ V := Finset.mem_preimage
  have hin (j) (hj : j ∈ insert i T) : j ∈ U := (hvu j).mpr (hs (Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ hj))))
  have hi := hin i (Finset.mem_insert_self _ _)
  obtain ⟨p,hp⟩ := i.val.intValuation_exists_uniformizer
  let g (v : Place K) : 𝓞 K := if v = i.val then p else 1
  obtain ⟨A,hA⟩ := prescribe V g (k+2)
  have hle : WithZero.exp (-1:ℤ) ≤ 1 := by
    rw [← WithZero.exp_zero,WithZero.exp_le_exp]
    norm_num
  have hd (v) (h : v ∈ V) (w : 𝓞 K) : v.intValuation (1 + N*w) = 1 := by
    refine (same_value v (b:=1) (k:=k) ?_ (by simpa only [map_one] using hle)).trans (map_one _)
    rw [add_sub_cancel_left]
    exact Ideal.mul_mem_right w _ (hv v h)
  have hn (v) (h : v ∈ V) (w : 𝓞 K) : v.intValuation (A + N*w) = v.intValuation (g v) := by
    refine same_value v (k:=k) ?_ ?_
    · simpa only [sub_add_eq_add_sub] using (v.asIdeal^(k+2)).add_mem (hA v h) (Ideal.mul_mem_right w _ (hv v h))
    by_cases e : v = i.val
    · simp [e,g,hp]
    simpa only [g,if_neg e,map_one] using hle
  refine ⟨U,N,A,fun j hj => hin j (Finset.mem_insert_of_mem hj),hN,hi,?_,?_,?_,?_,?_⟩
  · exact fun j hj => ho _ (mt (hvu j).mpr hj)
  · intro v h
    have hh := hs (Finset.mem_union.mpr (.inl h))
    have hne : v ≠ i.val := fun e => i.property (e ▸ h)
    exact ⟨by simpa only [g,if_neg hne] using hA v hh, hd v hh⟩
  · exact fun j hj => hd _ ((hvu j).mp hj)
  · intro w
    simpa only [g,if_pos rfl,hp] using hn i.val ((hvu i).mp hi) w
  intro j hj hji w
  have hne : j.val ≠ i.val := mt Subtype.ext hji
  simpa only [g,if_neg hne,map_one] using hn j.val ((hvu j).mp hj) w

/-- The completion norm of any difference controlled modulo v^k is
bounded by the k-th power of the inverse residue-field size. -/
theorem norm_small (v : Place K) {x : v.adicCompletion K} {k : ℕ}
    (hx : Valued.v x ≤ WithZero.exp (-(k:ℤ))) :
    ‖x‖ ≤ ((Ideal.absNorm v.asIdeal : ℝ)⁻¹)^k := by
  rw [FinitePlace.norm_def]
  have h := (WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone hx
  refine (NNReal.coe_le_coe.mpr h).trans_eq ?_
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero,NNReal.coe_zpow,NNReal.coe_natCast]
  change (Ideal.absNorm v.asIdeal : ℝ)^(-(k:ℤ)) = _
  rw [zpow_neg,zpow_natCast,inv_pow]

theorem finite_near (v : Place K) {x : ℕ → Kˣ}
    (h : ∀ k : ℕ, Valued.v ((finite v (x k)).val - 1) ≤ WithZero.exp (-(k:ℤ))) :
    Tendsto (fun k => finite v (x k)) atTop (𝓝 1) := by
  apply Units.isEmbedding_val₀.tendsto_nhds_iff.mpr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hp : 1 < (v.asIdeal.absNorm:ℝ) := by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => norm_small v (h k)) ?_
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)

end IdelicRigidity

end
end ProtectedPrimesSource

section PrincipalTestsSource

open Filter Topology NumberField IsDedekindDomain
open scoped Classical
noncomputable section

namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K] {S : Finset (Place K)}

theorem small_at_bad (v : Place K) {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) {k : ℕ}
    (hd : x-y ∈ v.asIdeal^(k+2)) (hu : v.intValuation y = 1) :
    Valued.v ((finite v (quotientOf hx hy)).val - 1) ≤ WithZero.exp (-(k:ℤ)) := by
  change Valued.v (algebraMap K (v.adicCompletion K) ((x:K)/(y:K)) - 1) ≤ _
  rw [← map_one (algebraMap K (v.adicCompletion K)),←map_sub,div_sub_one (RingOfIntegers.coe_ne_zero_iff.mpr hy)]
  refine le_trans (le_of_eq (v.valuedAdicCompletion_eq_valuation' (K := K) _)) ?_
  change v.valuation K (((x:K)-(y:K))/(y:K)) ≤ _
  rw [map_div₀]
  have hx' : v.valuation K ((x:K)-(y:K)) = v.intValuation (x-y) := by simpa only [map_sub] using v.valuation_of_algebraMap (K := K) (x-y)
  have hy' : v.valuation K (y:K) = 1 := (v.valuation_of_algebraMap (K := K) y).trans hu
  rw [hx',hy',div_one]
  exact (v.intValuation_le_pow_iff_mem _ _).mpr (Ideal.pow_le_pow_right (by omega : k ≤ k+2) hd)

variable {P : System K ℂ} {z : Away S → ℂ}

def localAt (P : System K ℂ) (u : Kˣ) (j : Away S) : ℂ :=
  P.atPlace j.val (finite j.val u)

/-- The expected principal value when only S and the marked prime
contribute. -/
def markedProduct (P : System K ℂ) (S : Finset (Place K)) (c : ℂ) (u : Kˣ) : ℂ :=
  c * ∏ v ∈ S, P.atPlace v (finite v u)

/-- It suffices to control the remaining product frequently as the
finite subset tends to the full family.
There is no division by the omitted local values. -/
theorem principal_frequent {u : Kˣ} {i : Away S} {c : ℂ} {ε : ℝ}
    (hm : localAt P u i = c)
    (ht : ∃ᶠ F : Finset (Place K) in atTop,
      ‖1 - ∏ j ∈ (F.subtype (· ∉ S)).erase i, localAt P u j‖ < ε) :
    ‖markedProduct P S c u - P.infinity (fun w => arch w u)‖ ≤
      ‖markedProduct P S c u‖ * ε := by
  let f (v : Place K) := P.atPlace v (finite v u)
  have hl : Tendsto (fun F : Finset (Place K) => ∏ v ∈ F, f v) atTop (𝓝 (P.infinity (fun w => arch w u))) := P.principal u
  refine le_of_tendsto_of_frequently ((hl.const_sub (markedProduct P S c u)).norm) ?_
  refine (ht.and_eventually (eventually_ge_atTop (insert i.val S))).mono ?_
  rintro F ⟨htop,hF⟩
  have hs : S ⊆ F := Finset.Subset.trans (Finset.subset_insert _ _) hF
  let G : Finset (Away S) := F.subtype (· ∉ S)
  have hi : i ∈ G := Finset.mem_subtype.mpr (hF (Finset.mem_insert_self _ _))
  have he : ∏ j ∈ G, localAt P u j = ∏ v ∈ F \ S, f v := by
    refine (Finset.prod_subtype_eq_prod_filter (s := F) (p := (· ∉ S)) f).trans ?_
    rw [Finset.sdiff_eq_filter]
  rw [← Finset.prod_sdiff hs,← he,← Finset.mul_prod_erase _ _ hi,hm]
  rw [mul_right_comm]
  change ‖markedProduct P S c u - markedProduct P S c u * _‖ ≤ _
  rw [← mul_one_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left htop.le (norm_nonneg _)

omit [NumberField K] in
theorem arch_near {x : ℕ → Kˣ} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ k, ∀ w : InfinitePlace K, w ((x k).val - 1) < e k) :
    Tendsto (fun k w => arch w (x k)) atTop (𝓝 (1 : ArchUnits K)) := by
  refine tendsto_pi_nhds.mpr fun w => Units.isEmbedding_val₀.tendsto_nhds_iff.mpr ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) ?_ he
  intro k
  change ‖algebraMap K w.Completion (x k).val - 1‖ ≤ _
  rw [← map_one (algebraMap K w.Completion),←map_sub]
  refine le_trans (le_of_eq ?_) (h k w).le
  exact InfinitePlace.Completion.norm_coe w ((WithAbs.equiv w.val).symm ((x k).val - 1))

theorem marked_limit {x : ℕ → Kˣ} (c : ℂ)
    (h : ∀ k : ℕ, ∀ v ∈ S, Valued.v ((finite v (x k)).val - 1) ≤ WithZero.exp (-(k:ℤ))) :
    Tendsto (fun k => markedProduct P S c (x k)) atTop (𝓝 c) := by
  have hf (v : Place K) (hv : v ∈ S) : Tendsto (fun k => P.atPlace v (finite v (x k))) atTop (𝓝 1) := by
    rw [← P.atPlace_one v]
    exact ((P.continuous_atPlace v).tendsto _).comp (finite_near v (fun k => h k v hv))
  have hl := tendsto_finsetProd (a := fun _ => (1:ℂ)) (f := fun v k => P.atPlace v (finite v (x k))) S hf
  simpa [markedProduct] using hl.const_mul c

end IdelicRigidity

end
end PrincipalTestsSource

section SquareTestsSource

/-!
# Rigidity from square-summable local deviations

A uniform variance bound gives a good point for each finite product.
The box is finite, so a single point works frequently along the filter
of finite subsets. This avoids any monotonicity assumption on signed sums.
-/

open Filter Topology NumberField Module IsDedekindDomain
open scoped Classical Real
noncomputable section

namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K] {S : Finset (Place K)}

theorem scaled_divisors {B N : ℕ} (hB : BoxBound K B) (hN : 0 < N) (A : 𝓞 K) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ box K (m^8),
      ∀ I : Ideal (𝓞 K), point B N (m^8) A x ∈ I → I.absNorm ≤ (m*m^8)^finrank ℚ K := by
  obtain ⟨D,hD⟩ := hB.divisor_bounds hN A
  have ht : Tendsto (fun m : ℕ => m^8) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [ht.eventually hD,eventually_ge_atTop D] with m hd hm
  intro x hx I hi
  exact ((hd x hx).2 I hi).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hm) _)

theorem small_budget {C V D X ε : ℝ} (hc : 0 < C) (hx : 0 ≤ X)
    (hd : D < X * ((ε/2)/C)) (hv : V < ε/2) : C*D + X*V < X*ε := by
  have h := mul_lt_mul_of_pos_left hd hc
  rw [mul_left_comm C,mul_div_cancel₀ _ hc.ne'] at h
  linarith only [h,mul_le_mul_of_nonneg_left hv.le hx]

/-- Choose the protected set before fixing the two translates. The
test point may initially depend on the finite set of prime ideals. -/
theorem BoxBound.small_phases {B : ℕ} (hB : BoxBound K B)
    {a : Away S → ℝ} {L : ℝ} (ha : ∀ i, |a i| ≤ L)
    (h₁ : Summable (fun i => (a i)^2 / (residueSize S i:ℝ)))
    (h₂ : Summable (fun i : Away S => (1:ℝ)/(residueSize S i:ℝ)^2))
    {ε : ℝ} (he : 0 < ε) :
    ∃ T : Finset (Away S), ∀ U : Finset (Away S), T ⊆ U →
      ∀ N : ℕ, 0 < N → (∀ i ∉ U, (N:𝓞 K) ∉ i.val.asIdeal) → ∀ A : 𝓞 K,
      ∀ᶠ m : ℕ in atTop, ∀ F : Finset (Away S), Disjoint F U →
        ∃ x ∈ box K (m^8), phaseBudget F a A B N (m^8) x < ε := by
  have hd : 0 < diagonalFactor K := by unfold diagonalFactor; positivity
  have hs := summable_cost (r:=fun j => (a j)^2) h₁ h₂
  obtain ⟨T,ht⟩ := hB.mean_cost (fun _ => sq_nonneg _) hs (div_pos (half_pos he) hd)
  refine ⟨T,?_⟩
  intro U hu N hN hU A
  have hpow : Tendsto (fun m : ℕ => m^8) atTop atTop := tendsto_pow_atTop (by decide)
  have hc := hpow.eventually (ht U hu N hN hU A)
  have hl : Tendsto (fun m : ℕ => (m:ℝ)^2) atTop atTop := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hv := (hl.const_div_atTop (4 * varianceConstant S L)).eventually (gt_mem_nhds (half_pos he))
  filter_upwards [eventually_gt_atTop 1,hc,hv,scaled_divisors hB hN A,scaled_divisors hB hN 1] with m hm hc' hv' hA h1
  intro F hf
  have ho : ∀ i ∈ F, (N:𝓞 K) ∉ i.val.asIdeal := fun i hi => hU i (Finset.disjoint_left.mp hf hi)
  apply Finset.exists_lt_of_sum_lt (g := fun _ => ε)
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (budget_sum h₂ A B N hm ?_ ho ha).trans_lt (small_budget hd (Nat.cast_nonneg _) (hc' F hf) hv')
  intro x hx b hb
  rcases hb with rfl | rfl <;> first | exact hA x hx | exact h1 x hx

variable {P : System K ℂ} {z : Away S → ℂ}

theorem drop_protected (h : PowerLaw P S z)
    {i : Away S} {k B N n : ℕ} {U : Finset (Away S)} {A x : 𝓞 K}
    (p : Protection i k U N A) (ha : point B N n A x ≠ 0) (hb : point B N n 1 x ≠ 0)
    (F : Finset (Away S)) (hi : i ∉ F) :
    (∏ j ∈ F, localAt P (quotientOf ha hb) j) =
      ∏ j ∈ F \ U, localAt P (quotientOf ha hb) j := by
  symm
  apply Finset.prod_subset Finset.sdiff_subset
  intro j hj hne
  have hu : j ∈ U := by_contra fun hh => hne (Finset.mem_sdiff.mpr ⟨hj,hh⟩)
  have hji : j ≠ i := fun e => hi (e ▸ hj)
  exact h.at_unit j ha hb (p.rest j hu hji (offset B n x)) (p.denom j hu _)

/-- A common test element for a cofinal collection of finite products. -/
theorem square_test (h : PowerLaw P S z) (hz : ∀ i, ‖z i‖ = 1)
    (h₁ : Summable (fun i => (z i).arg^2 / (residueSize S i:ℝ)))
    (h₂ : Summable (fun i : Away S => (1:ℝ)/(residueSize S i:ℝ)^2)) (i : Away S)
    (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ u : Kˣ, (∀ w : InfinitePlace K, w (u.val - 1) < ε) ∧
      (∀ v ∈ S, Valued.v ((finite v u).val - 1) ≤ WithZero.exp (-(k:ℤ))) ∧
      ‖markedProduct P S (z i) u - P.infinity (fun w => arch w u)‖ ≤
        ‖markedProduct P S (z i) u‖ * ε := by
  obtain ⟨B,hB⟩ := exists_box_bound K
  obtain ⟨T,ht⟩ := hB.small_phases (a := fun j => (z j).arg) (fun j => Complex.abs_arg_le_pi _) h₁ h₂ (pow_pos he 2)
  obtain ⟨U,N,A,hu,p⟩ := protect i k T
  have hgood := ht U hu N p.pos p.outside A
  obtain ⟨_,hA⟩ := hB.divisor_bounds p.pos A
  obtain ⟨_,hD⟩ := hB.divisor_bounds p.pos 1
  have harch := hB.ratio_near p.pos A he
  have hpow : Tendsto (fun m : ℕ => m^8) atTop atTop := tendsto_pow_atTop (by decide)
  obtain ⟨m,hm,⟨ha,hb⟩,hnear⟩ := (hgood.and (hpow.eventually ((hA.and hD).and harch))).exists
  let J (F : Finset (Place K)) := (F.subtype (· ∉ S)).erase i
  have hr : ∃ᶠ F : Finset (Place K) in atTop, ∃ x ∈ box K (m^8),
      phaseBudget (J F \ U) (fun j => (z j).arg) A B N (m^8) x < ε^2 := by
    apply Eventually.frequently
    refine Eventually.of_forall fun F => hm _ ?_
    exact Finset.disjoint_left.mpr fun _ hj => (Finset.mem_sdiff.mp hj).2
  obtain ⟨x,hx,he'⟩ := (Finset.frequently_exists _).mp hr
  have hx₁ := (ha x hx).1
  have hx₂ := (hb x hx).1
  refine ⟨quotientOf hx₁ hx₂,hnear x hx,?_,?_⟩
  · intro v hv
    obtain ⟨hmem,hunit⟩ := p.bad v hv
    refine small_at_bad v hx₁ hx₂ ?_ (hunit _)
    simpa only [point,add_sub_add_right_eq_sub] using hmem
  have hmark := h.at_mark i hx₁ hx₂ (p.special _) (p.denom i p.marked _)
  refine principal_frequent (i := i) hmark (he'.mono ?_)
  intro F hF
  rw [drop_protected h p hx₁ hx₂ _ (Finset.notMem_erase _ _)]
  have hlt := (h.product_square hz (J F \ U) A B N (m^8) x hx₁ hx₂).trans_lt hF
  exact lt_of_pow_lt_pow_left₀ 2 he.le hlt

/-- Square-summable local deviations force every good coefficient
to be exactly one. This proof assumes no analytic continuation. -/
theorem square_test_rigidity (hz : ∀ i, ‖z i‖ = 1) (h : PowerLaw P S z)
    (h₁ : Summable (fun i => ‖1-z i‖^2 / (residueSize S i:ℝ)))
    (h₂ : Summable (fun i : Away S => (1:ℝ)/(residueSize S i:ℝ)^2)) :
    ∀ i, z i = 1 := by
  intro i
  let e (k : ℕ) := 1 / ((k:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hep (k) : 0 < e k := by
    unfold e
    positivity
  have hs := summable_arg hz h₁
  choose x hx hf hm using fun k => square_test h hz hs h₂ i k (hep k)
  have hl := marked_limit (P := P) (z i) hf
  have hr : Tendsto (fun k => P.infinity (fun w => arch w (x k))) atTop (𝓝 1) := by
    rw [← P.infinity_one]
    exact (P.continuous_infinity.tendsto _).comp (arch_near he hx)
  have hle := le_of_tendsto_of_tendsto' (hl.sub hr).norm (hl.norm.mul he) hm
  rw [mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end IdelicRigidity

end
end SquareTestsSource

section BoundaryVanishingSource

open Filter Topology NumberField Module IsDedekindDomain BoundaryPoles
open scoped Classical NumberField.AdeleRing

noncomputable section
namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K]
variable {P : System K ℂ} {S : Finset (Place K)} {z : Away S → ℂ}

/-- An arithmetic uniqueness theorem for arbitrary number fields. -/
theorem square_rigidity (hz : ∀ i, ‖z i‖ = 1) (h : PowerLaw P S z)
    (hs : Summable (fun i => ‖1-z i‖^2 / (residueSize S i:ℝ))) :
    ∀ i, z i = 1 := by
  exact square_test_rigidity hz h hs (square_weights S)

theorem system_vanishing (hz : ∀ i, ‖z i‖ = 1) (h : PowerLaw P S z)
    (hne : ¬∀ i, z i = 1) :
    Tendsto (fun u : ℝ => (u:ℂ) * rayValue S z u) (𝓝[>] 0) (𝓝 0) := by
  exact vanish_of_not_summable hz (fun hs => hne (square_rigidity hz h hs))

/-- At each fixed height only that precise twist is exceptional. -/
theorem boundary_vanishing (η : (𝔸[K])ˣ →* ℂ) (hc : Continuous η)
    (hd : ∀ x : Kˣ, η (principal K x) = 1)
    {b : Place K → ℂ} (hl : LocalValues η S b) (hb : ∀ v ∉ S, ‖b v‖ = 1)
    (t : ℝ) (hne : ¬∀ v ∉ S, b v = (Ideal.absNorm v.asIdeal : ℂ)^((t:ℂ)*Complex.I)) :
    Tendsto (fun u : ℝ => (u:ℂ) * eulerValue S (valuesAway S b) (line t + u))
      (𝓝[>] 0) (𝓝 0) := by
  simp only [on_ray]
  have hv (i : Away S) : ‖valuesAway S b i‖ = 1 := hb _ i.property
  refine system_vanishing (moved_norm (size_gt_one S) hv t) (power_moved η hc hd hl t) ?_
  intro ht
  apply hne
  intro v h
  have hh := ht ⟨v,h⟩
  simp only [moved,residueSize,valuesAway,Complex.cpow_neg,←div_eq_mul_inv] at hh
  exact eq_of_div_eq_one hh

end IdelicRigidity

end
end BoundaryVanishingSource

section ExactResidueSource

open Filter Topology NumberField Module IsDedekindDomain BoundaryPoles
open scoped Classical NumberField.AdeleRing

noncomputable section
namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K]

/-- Evaluate the real positive product by the full sieve. The limiting
step adapts the method in @kimihiro64's euler_of_sum. -/
theorem ideal_product {c : Ideal (𝓞 K) → ℝ} {M : ℝ} (hc : HasSum c M)
    (h0 : c 0 = 0) (h1 : c 1 = 1) (hn : ∀ I, 0 ≤ c I)
    (hm : ∀ I J, c (I*J) = c I * c J) :
    HasProd (fun v : Place K => (1 - c v.asIdeal)⁻¹) M := by
  let g (F : Finset (Place K)) (I : Ideal (𝓞 K)) := if ∀ v ∈ F, ¬ v.asIdeal ∣ I then c I else 0
  let δ (I : Ideal (𝓞 K)) : ℝ := if I = 1 then 1 else 0
  have limit (I) : Tendsto (fun F => g F I) atTop (𝓝 (δ I)) := by
    apply tendsto_nhds_of_eventually_eq
    by_cases hi : I = 1
    · have he (v : Place K) : ¬ v.asIdeal ∣ 1 := v.prime.not_dvd_one
      exact Eventually.of_forall fun F => by simp only [hi,g,δ,if_pos (show ∀ v ∈ F, ¬ v.asIdeal ∣ 1 from fun v _ => he v),if_pos rfl,h1]
    by_cases hz : I = 0
    · exact Eventually.of_forall fun _ => by simp only [g,δ,if_neg zero_ne_one,hz,h0,ite_self]
    obtain ⟨J,hJ,hIJ⟩ := Ideal.exists_le_maximal I (by rwa [← Ideal.one_eq_top])
    have hj : J ≠ 0 := fun e => hz (le_bot_iff.mp (hIJ.trans_eq e))
    let v : Place K := ⟨J,hJ.isPrime,hj⟩
    filter_upwards [eventually_ge_atTop ({v} : Finset (Place K))] with F hF
    have he : ¬∀ w ∈ F, ¬ w.asIdeal ∣ I := fun h => h v (hF (Finset.mem_singleton_self _)) (Ideal.dvd_iff_le.mpr hIJ)
    simp only [g,δ,if_neg hi,if_neg he]
  have bound (F I) : ‖g F I‖ ≤ c I := by
    unfold g
    split
    · exact le_of_eq (Real.norm_of_nonneg (hn I))
    simpa only [norm_zero] using hn I
  have hsum : ∑' I, δ I = 1 := by simp [δ]
  have hlim := tendsto_tsum_of_dominated_convergence (f:=g) (g:=δ) hc.summable limit (Eventually.of_forall bound)
  have hprod (F) : ∑' I, g F I = (∏ v ∈ F, (1-c v.asIdeal))*M := (finite_sieve (fun v : Place K => v) Function.injective_id hc hm F).tsum_eq
  simp only [hprod,hsum] at hlim
  have hm1 : 1 ≤ M := by
    rw [← hc.tsum_eq,← h1]
    exact hc.summable.le_tsum 1 (fun _ _ => hn _)
  have hne : M ≠ 0 := (zero_lt_one.trans_le hm1).ne'
  have hp : HasProd (fun v : Place K => 1-c v.asIdeal) M⁻¹ := by
    change Tendsto (fun F : Finset (Place K) => ∏ v ∈ F, (1-c v.asIdeal)) atTop (𝓝 M⁻¹)
    simpa [hne] using hlim.mul_const M⁻¹
  simpa only [inv_inv] using hp.inv₀ (inv_ne_zero hne)

/-- Equality with the real part suffices for the radial limit. -/
theorem full_positive (K : Type*) [Field K] [NumberField K] {h : ℝ} (hh : 0 < h)
    (hn : dedekindZeta K ((1+h:ℝ):ℂ) ≠ 0) :
    HasProd (fun v : Place K => (1 - ((v.asIdeal.absNorm:ℝ)^(-(1+h)):ℝ))⁻¹)
      (dedekindZeta K ((1+h:ℝ):ℂ)).re := by
  have hp : 0 < 1+h := by linarith
  refine ideal_product (K := K) (c := fun J : Ideal (𝓞 K) => (J.absNorm:ℝ)^(-(1+h))) (real_ideal_sum K hp hn) ?_ ?_ ?_ ?_
  · simp only [map_zero,Nat.cast_zero,Real.zero_rpow (neg_ne_zero.mpr hp.ne')]
  · simp
  · exact fun _ => Real.rpow_nonneg (by positivity) _
  intro I J
  rw [map_mul,Nat.cast_mul]
  exact Real.mul_rpow (by positivity) (by positivity)

def deleted (S : Finset (Place K)) (h : ℝ) : ℂ :=
  ∏ v ∈ S, (1 - (((v.asIdeal.absNorm:ℝ)^(-(1+h)):ℝ):ℂ))

theorem positive_identity (S : Finset (Place K)) {h : ℝ} (hh : 0 < h)
    (hn : dedekindZeta K ((1+h:ℝ):ℂ) ≠ 0) :
    rayValue S (fun _ => 1) h = ((dedekindZeta K ((1+h:ℝ):ℂ)).re:ℂ) * deleted S h := by
  have hfull := (full_positive K hh hn).map Complex.ofRealHom Complex.continuous_ofReal
  let f (v : Place K) : ℂ := 1 - (((v.asIdeal.absNorm:ℝ)^(-(1+h)):ℝ):ℂ)
  have hp : HasProd (fun v => (f v)⁻¹) ((dedekindZeta K ((1+h:ℝ):ℂ)).re:ℂ) := by
    simpa only [Function.comp_def,Complex.ofRealHom_eq_coe,Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one,f] using hfull
  have hx (v : Place K) : f v ≠ 0 := by
    have hq : 1 < (v.asIdeal.absNorm:ℝ) := by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hr : (v.asIdeal.absNorm:ℝ)^(-(1+h)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
    dsimp only [f]
    rw [← Complex.ofReal_one,←Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hr).ne'
  have hsub := omit_finite S f hp (fun v _ => hx v)
  simpa only [rayValue,rayFactor,one_mul,residueSize,weight,f,deleted] using hsub.tprod_eq

/-- Residue of the positive product after the indicated finite omissions. -/
def partialResidue (S : Finset (Place K)) : ℂ :=
  (dedekindZeta_residue K:ℂ) * ∏ v ∈ S, (1 - (v.asIdeal.absNorm:ℂ)⁻¹)

theorem residue_ne (S : Finset (Place K)) : partialResidue S ≠ 0 := by
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)) (Finset.prod_ne_zero_iff.mpr ?_)
  intro v _
  have hq : 1 < (v.asIdeal.absNorm:ℝ) := by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hn := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  simpa only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_inv,Complex.ofReal_natCast] using Complex.ofReal_ne_zero.mpr hn.ne'

theorem positive_residue (S : Finset (Place K)) :
    Tendsto (fun h : ℝ => (h:ℂ) * rayValue S (fun _ => 1) h)
      (𝓝[>] 0) (𝓝 (partialResidue S)) := by
  have hr : Tendsto (fun h : ℝ => (h:ℂ)*((dedekindZeta K ((1+h:ℝ):ℂ)).re:ℂ))
      (𝓝[>] 0) (𝓝 (dedekindZeta_residue K:ℂ)) := by
    have ht := (Complex.continuous_re.tendsto _).comp (dedekind_ray K)
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp ht
  have hd : ContinuousAt (deleted S) 0 := by
    unfold deleted
    apply Continuous.continuousAt
    apply continuous_finsetProd
    intro v _
    have hq : 1 < (v.asIdeal.absNorm:ℝ) := by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    fun_prop (disch := linarith)
  have he : partialResidue S = (dedekindZeta_residue K:ℂ) * deleted S 0 := by
    simp [partialResidue,deleted,Real.rpow_neg]
  rw [he]
  refine (hr.mul (hd.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,dedekind_ray_nonzero K] with h hh hn
  rw [positive_identity S hh hn,mul_assoc]

variable {S : Finset (Place K)} {b : Place K → ℂ}

/-- For each height, a unitary norm power has the positive residue. -/
theorem twist_residue (t : ℝ)
    (ht : ∀ v ∉ S, b v = (v.asIdeal.absNorm:ℂ)^((t:ℂ)*Complex.I)) :
    Tendsto (fun u : ℝ => (u:ℂ) * eulerValue S (valuesAway S b) (line t + u))
      (𝓝[>] 0) (𝓝 (partialResidue S)) := by
  have hm : moved (residueSize S) (valuesAway S b) t = fun _ => 1 := by
    funext i
    have hq : (i.val.asIdeal.absNorm:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm i.val)).ne'
    rw [moved,residueSize,valuesAway,ht _ i.property,←Complex.cpow_add _ _ hq]
    simp
  simpa only [on_ray,hm] using positive_residue S

end IdelicRigidity

end
end ExactResidueSource

section BoundaryZerosSource

open Filter Topology NumberField Module IsDedekindDomain BoundaryPoles
open scoped Classical NumberField.AdeleRing

noncomputable section
namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K]

theorem six_factors (D A B : Real) (hd : 0 ≤ D) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : D * (1 + 4 * A + B) ≤ 6) : D ^ 6 * A ^ 4 * B ≤ 1 := by
  have e (x : Real) : x ≤ Real.exp (x - 1) := by
    linarith only [Real.add_one_le_exp (x - 1)]
  calc
    _ = D * (D * A) ^ 4 * (D * B) := by ring
    _ ≤ Real.exp (D - 1) * Real.exp (D * A - 1) ^ 4 * Real.exp (D * B - 1) :=
      mul_le_mul (mul_le_mul (e _) (show (D * A) ^ 4 ≤ Real.exp (D * A - 1) ^ 4 by gcongr; exact e _)
        (by positivity) (by positivity)) (e _) (mul_nonneg hd hb) (by positivity)
    _ ≤ 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
      push_cast
      linarith

open Complex in
theorem poussin_kernel (r : Real) (hr : 0 < r) (hr1 : r < 1)
    (z w : Complex) (hz : Norm.norm z = r) (hw : Norm.norm w = r)
    (eq : z * z = (r : Complex) * w) :
    Norm.norm ((1 - (r : Complex)) ^ 3 * (1 - z) ^ 4 * (1 - w)) ≤ 1 := by
  have relation := congrArg Complex.re eq
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at relation
  have ns (u : Complex) (he : Norm.norm u = r) :
      u.re * u.re + u.im * u.im = r ^ 2 := by
    rw [← he, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have sq (u : Complex) (he : Norm.norm u = r) :
      Norm.norm (1 - u) ^ 2 = 1 - 2 * u.re + r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, one_re, one_im]
    linarith only [ns u he]
  have identity : r * (6 - (1 - r) * (1 + 4 * Norm.norm (1 - z) ^ 2 +
      Norm.norm (1 - w) ^ 2)) =
      r ^ 3 + 5 * r ^ 4 + 4 * (1 - r) * (r + z.re) ^ 2 := by
    rw [sq z hz, sq w hw]
    linear_combination -2 * (1 - r) * (ns z hz) - 2 * (1 - r) * relation
  have h : (1 - r) * (1 + 4 * Norm.norm (1 - z) ^ 2 + Norm.norm (1 - w) ^ 2) ≤ 6 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hr
    rw [identity]
    have hd := sub_pos.mpr hr1
    positivity
  have d : Norm.norm (1 - (r : Complex)) = 1 - r := by
    simpa using Complex.norm_of_nonneg (sub_nonneg.mpr hr1.le)
  apply le_of_sq_le_sq _ zero_le_one
  rw [norm_mul, norm_mul, norm_pow, d, norm_pow, one_pow]
  calc
    _ = (1 - r) ^ 6 * (Norm.norm (1 - z) ^ 2) ^ 4 * Norm.norm (1 - w) ^ 2 := by ring
    _ ≤ 1 := six_factors _ _ _ (sub_nonneg.mpr hr1.le) (sq_nonneg _) (sq_nonneg _) h

/-- de la Vallée Poussin's three-four-one inequality at one prime. -/
theorem local_three_four {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    1 ≤ ‖(1 - (r:ℂ))⁻¹‖^3 * ‖(1 - z * (r:ℂ))⁻¹‖^4 * ‖(1 - z^2 * (r:ℂ))⁻¹‖ := by
  have h₁ : ‖z * (r:ℂ)‖ = r := by rw [norm_mul,hz,one_mul,Complex.norm_of_nonneg hr.le]
  have h₂ : ‖z^2 * (r:ℂ)‖ = r := by rw [norm_mul,norm_pow,hz,one_pow,one_mul,Complex.norm_of_nonneg hr.le]
  have h := poussin_kernel r hr hr1 _ _ h₁ h₂ (by ring)
  have hn (w : ℂ) (hw : ‖w‖ = r) : 1 - w ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e,norm_one] at hw
    exact hr1.ne hw.symm
  have hne := mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (hn _ (Complex.norm_of_nonneg hr.le))) (pow_ne_zero 4 (hn _ h₁))) (hn _ h₂)
  have he := (one_le_inv₀ (norm_pos_iff.mpr hne)).mpr h
  simpa only [norm_inv,norm_mul,norm_pow,mul_inv,inv_pow] using he

variable {S : Finset (Place K)} {z : Away S → ℂ}

theorem three_four (hz : ∀ i, ‖z i‖ = 1) {h : ℝ} (hh : 0 < h) :
    1 ≤ ‖rayValue S (fun _ => 1) h‖^3 * ‖rayValue S z h‖^4 *
      ‖rayValue S (fun i => (z i)^2) h‖ := by
  have h0 := (ray_value (S:=S) (b:=fun _ => 1) (fun _ => (norm_one : ‖(1:ℂ)‖ = 1).le) hh).1
  have h1 := (ray_value (fun i => (hz i).le) hh).1
  have h2 := (ray_value (S:=S) (b:=fun i => (z i)^2) (fun i => by simp [norm_pow,hz]) hh).1
  apply ge_of_tendsto (((h0.norm.pow 3).mul (h1.norm.pow 4)).mul h2.norm)
  refine Eventually.of_forall fun F => Finset.one_le_prod ?_
  intro i _
  have hw := weight_pos (size_gt_one S) hh.le i
  simpa only [rayFactor,one_mul] using local_three_four hw.1 hw.2.1 (hz i)

theorem scaled_three_four (hz : ∀ i, ‖z i‖ = 1) {h : ℝ} (hh : 0 < h) :
    1 ≤ ‖(h:ℂ) * rayValue S (fun _ => 1) h‖^3 * ‖rayValue S z h / (h:ℂ)‖^4 *
      ‖(h:ℂ) * rayValue S (fun i => (z i)^2) h‖ := by
  refine (three_four hz hh).trans_eq ?_
  simp only [norm_mul,norm_div,Complex.norm_of_nonneg hh.le]
  field_simp

/-- If the square is nontrivial, even division by the distance to the
boundary leaves a modulus tending to infinity. -/
theorem ray_lower {P : System K ℂ} (hz : ∀ i, ‖z i‖ = 1) (h : PowerLaw P S z)
    (hn : ¬∀ i, (z i)^2 = 1) :
    Tendsto (fun u : ℝ => ‖rayValue S z u / (u:ℂ)‖) (𝓝[>] 0) atTop := by
  have h2 : PowerLaw (P.times P) S (fun i => (z i)^2) := by
    intro i w j hj
    change P.atPlace i.val w * P.atPlace i.val w = ((z i)^2)^j
    rw [h i w j hj,sq,mul_zpow]
  have hsq := system_vanishing (fun i => by simp [norm_pow,hz]) h2 hn
  apply tendsto_atTop.mpr
  intro B
  have ht := (((positive_residue S).norm.pow 3).mul_const (B^4)).mul hsq.norm
  rw [norm_zero,mul_zero] at ht
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds zero_lt_one)] with u hu hlt
  by_contra! hbad
  apply (not_lt_of_ge (scaled_three_four hz hu))
  refine lt_of_le_of_lt ?_ hlt
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbad.le 4) (by positivity)) (norm_nonneg _)

/-- A bound for all phases, including signs. -/
theorem one_le_pair (hz : ∀ i, ‖z i‖ = 1) {h : ℝ} (hh : 0 < h) :
    1 ≤ ‖rayValue S (fun _ => 1) h‖ * ‖rayValue S z h‖ := by
  have hp := (ray_value (S:=S) (b:=fun _ => 1) (fun _ => (norm_one : ‖(1:ℂ)‖ = 1).le) hh).1
  have he (i) : ‖(z i)^2‖ = 1 := by rw [norm_pow,hz,one_pow]
  have h2 := (ray_value (b:=fun i => (z i)^2) (fun i => (he i).le) hh).1
  have hu := product_le (size_gt_one S) hh.le he hp h2
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [one_pow]
  refine (three_four hz hh).trans ?_
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
  ring

theorem scaled_derivative {F : ℂ → ℂ} {p : ℂ}
    (hf : DifferentiableAt ℂ F p) (he : F p = 0) :
    Tendsto (fun u : ℝ => F (p + u) / (u:ℂ)) (𝓝[>] 0) (𝓝 (deriv F p)) := by
  have hu : Tendsto (fun u : ℝ => (u:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with u hu'
    exact Complex.ofReal_ne_zero.mpr (show 0<u from hu').ne'
  simpa only [Function.comp_def,he,sub_zero,smul_eq_mul,div_eq_inv_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp hf.hasDerivAt).comp hu

/-- A local holomorphic continuation cannot vanish if the square of
the shifted coefficient system is nontrivial. -/
theorem nonzero_at_ray {P : System K ℂ} (hz : ∀ i, ‖z i‖ = 1) (h : PowerLaw P S z)
    (hn : ¬∀ i, (z i)^2 = 1) {F : ℂ → ℂ} {p : ℂ}
    (hf : DifferentiableAt ℂ F p)
    (hm : ∃ᶠ u : ℝ in 𝓝[>] 0, F (p + u) = rayValue S z u) :
    F p ≠ 0 := by
  intro he
  have hd := scaled_derivative hf he
  have hsmall := hd.norm.eventually_lt_const (lt_add_one _)
  have hlarge := (ray_lower hz h hn).eventually (eventually_ge_atTop (‖deriv F p‖+1))
  obtain ⟨u,heq,hs,hl⟩ := (hm.and_eventually (hsmall.and hlarge)).exists
  rw [heq] at hs
  exact hl.not_gt hs

/-- A zero, when allowed by the local data, must be simple. In fact
one gets an explicit lower bound for the derivative. -/
theorem derivative_lower (hz : ∀ i, ‖z i‖ = 1) {F : ℂ → ℂ} {p : ℂ}
    (hf : DifferentiableAt ℂ F p) (he : F p = 0)
    (hm : ∃ᶠ u : ℝ in 𝓝[>] 0, F (p + u) = rayValue S z u) :
    1 ≤ ‖partialResidue S‖ * ‖deriv F p‖ := by
  have ht := (positive_residue S).norm.mul (scaled_derivative hf he).norm
  refine ge_of_tendsto_of_frequently ht ?_
  refine (hm.and_eventually self_mem_nhdsWithin).mono ?_
  rintro u ⟨hu,hu'⟩
  have hne := (show 0<u from hu').ne'
  rw [hu,norm_mul,norm_div]
  refine (one_le_pair hz hu').trans_eq ?_
  rw [mul_comm ‖(u:ℂ)‖,mul_assoc,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr hne))]

/-- Without assuming continuation of the square or of the positive
product, a local zero forces sign coefficients and a simple zero. -/
theorem zero_constraints {P : System K ℂ} (hz : ∀ i, ‖z i‖ = 1) (h : PowerLaw P S z)
    {F : ℂ → ℂ} {p : ℂ} (hf : DifferentiableAt ℂ F p) (he : F p = 0)
    (hm : ∃ᶠ u : ℝ in 𝓝[>] 0, F (p + u) = rayValue S z u) :
    (∀ i, z i = 1 ∨ z i = -1) ∧ deriv F p ≠ 0 := by
  constructor
  · have h2 : ∀ i, (z i)^2 = 1 := by_contra fun hn => nonzero_at_ray hz h hn hf hm he
    exact fun i => sq_eq_one_iff.mp (h2 i)
  intro hn
  have hd := derivative_lower hz hf he hm
  norm_num [hn] at hd

end IdelicRigidity

end
end BoundaryZerosSource

section EulerComparisonSource

/-!
# Holomorphy and comparison in the region of convergence

Absolute convergence, a local majorant and the identity theorem
give agreement on Re(s)>1 from a set accumulating inside it.
-/

open Filter Topology NumberField Module IsDedekindDomain BoundaryPoles
open scoped Classical NumberField.AdeleRing

noncomputable section
namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K]

variable {S : Finset (Place K)} {b : Away S → ℂ}

/-- A summable majorant on each half-plane strictly inside the
absolute-convergence region. -/
theorem inverse_diff (hb : ∀ i, ‖b i‖ ≤ 1) {r : ℝ} (hr : 1 < r) :
    DifferentiableOn ℂ (fun s => (eulerValue S b s)⁻¹) (half r) := by
  let f (i : Away S) (s : ℂ) := -(b i * (residueSize S i:ℂ)^(-s))
  have hd (i : Away S) : Differentiable ℂ (f i) := by
    have hn : (residueSize S i:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (size_gt_one S i)).ne'
    exact ((differentiable_id.neg.const_cpow (Or.inl hn)).const_mul (b i)).neg
  have hmaj (i : Away S) (s : ℂ) (hs : s ∈ half r) : ‖f i s‖ ≤ (residueSize S i:ℝ)^(-r) := by
    unfold f
    rw [norm_neg,norm_mul,Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt (size_gt_one S i)),Complex.neg_re]
    refine (mul_le_of_le_one_left (by positivity) (hb i)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (size_gt_one S i).le) (neg_le_neg (le_of_lt hs))
  have hloc := Summable.hasProdLocallyUniformlyOn_one_add (f:=f) (half_open r) (prime_weights S hr) (Eventually.of_forall hmaj) (fun i => (hd i).continuous.continuousOn)
  have hlim := hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hloc
  refine (hlim.differentiableOn ?_ (half_open r)).congr ?_
  · refine Eventually.of_forall fun F => ?_
    exact (omitted_diff (size_gt_one S) b F).differentiableOn
  intro s hs
  obtain ⟨hp,hn⟩ := euler_value hb (hr.trans (show r < s.re from hs))
  have h := (hp.inv₀ hn).tprod_eq.symm
  simpa only [inv_inv, factor,sub_eq_add_neg, f] using h

/-- Holomorphy holds for arbitrary bounded coefficients. -/
theorem euler_diff (hb : ∀ i, ‖b i‖ ≤ 1) :
    DifferentiableOn ℂ (eulerValue S b) (half 1) := by
  intro s hs
  obtain ⟨r,hr,hrs⟩ := exists_between (show 1 < s.re from hs)
  have he := (inverse_diff hb hr).differentiableAt ((half_open r).mem_nhds hrs)
  have hi := he.inv (inv_ne_zero (euler_value hb hs).2)
  change DifferentiableAt ℂ ((eulerValue S b)⁻¹)⁻¹ s at hi
  rw [inv_inv] at hi
  exact hi.differentiableWithinAt

/-- Meromorphic identity theorem allowing arbitrary point values at
isolated singularities. The conclusion compares normalized functions. -/
theorem meromorphic_identity {U : Set ℂ} {F G : ℂ → ℂ}
    (hf : MeromorphicNFOn F U) (hg : MeromorphicNFOn G U) (hu : IsPreconnected U)
    {p : ℂ} (hp : p ∈ U) (he : ∃ᶠ z in 𝓝[≠] p, F z = G z) :
    Set.EqOn F G U := by
  have h := hf.meromorphicOn.sub hg.meromorphicOn
  have hU : IsConnected U := ⟨⟨p,hp⟩,hu⟩
  intro x hx
  have htop : meromorphicOrderAt (F-G) x = ⊤ := by
    by_contra hn
    have hp' := (h.exists_meromorphicOrderAt_ne_top_iff_forall hU).mp ⟨⟨x,hx⟩,hn⟩ ⟨p,hp⟩
    have hk := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (h p hp)).mp hp'
    obtain ⟨z,hz,hz'⟩ := (he.and_eventually hk).exists
    exact hz' (sub_eq_zero.mpr hz)
  have hfg : F =ᶠ[𝓝[≠] x] G := (meromorphicOrderAt_eq_top_iff.mp htop).mono fun _ hz => sub_eq_zero.mp hz
  exact (((hf hx).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg hx)).mp hfg).eq_of_nhds

/-- Agreement need only hold at samples accumulating in the open
region of convergence. -/
def Sampled (S : Finset (Place K)) (b : Away S → ℂ) (F : ℂ → ℂ) : Prop :=
  ∃ p ∈ half 1, ∃ᶠ s in 𝓝[≠] p,
    HasProd (fun i => (factor (residueSize S) b s i)⁻¹) (F s)

theorem normalized_agreement (hb : ∀ i, ‖b i‖ ≤ 1) {F : ℂ → ℂ}
    (hf : MeromorphicOn F (half 0)) (he : Sampled S b F) :
    Set.EqOn (toMeromorphicNFOn F (half 0)) (eulerValue S b) (half 1) := by
  obtain ⟨p,hp,h⟩ := he
  have hi : half 1 ⊆ half 0 := fun z hz => zero_lt_one.trans (show (1:ℝ) < z.re from hz)
  have hn : MeromorphicNFOn (toMeromorphicNFOn F (half 0)) (half 1) := fun _ hz => meromorphicNFOn_toMeromorphicNFOn F _ (hi hz)
  refine meromorphic_identity hn ((euler_diff hb).analyticOnNhd (half_open 1)).meromorphicNFOn (half_connected _) hp ?_
  refine (h.and_eventually (hf.toMeromorphicNFOn_eq_self_on_nhdsNE (hi hp))).mono ?_
  exact fun s hh => hh.2.trans hh.1.tprod_eq.symm

/-- Once normalized, the same representative works at every point
of the half-plane, including the original isolated exceptions. -/
theorem normalized_product (hb : ∀ i, ‖b i‖ ≤ 1) {F : ℂ → ℂ}
    (hf : MeromorphicOn F (half 0)) (he : Sampled S b F) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun i => (factor (residueSize S) b s i)⁻¹) (toMeromorphicNFOn F (half 0) s) := by
  rw [normalized_agreement hb hf he hs]
  exact (euler_value hb hs).1

end IdelicRigidity

end
end EulerComparisonSource

section LandauSignsSource

/-!
# Nonvanishing for local signs by Landau's method

Compare the paired product with the positive Euler product at twice
the argument. Use finite differences on the ray, where pointwise
limits suffice. Only after passing to the limit do we take derivatives
and use the Taylor expansion of the continued functions.
-/

open Filter Topology BoundaryPoles NumberField IsDedekindDomain
open scoped Classical ComplexOrder NumberField.AdeleRing

noncomputable section
namespace IdelicRigidity.Landau

/-- Backward differences in the variable minus the distance from the boundary. -/
def diff (h : ℝ) (f : ℝ → ℂ) (x : ℝ) := f x - f (x + h)

/-- Positivity of every mixed finite difference up to order n. -/
def Pos : ℕ → (ℝ → ℂ) → Prop
  | 0, f => ∀ x : ℝ, 0 < x → 0 ≤ f x
  | n+1, f => Pos n f ∧ ∀ h : ℝ, 0 < h → Pos n (diff h f)

variable {n : ℕ} {f g : ℝ → ℂ}

theorem Pos.limit {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℝ → ℂ}
    (hF : ∀ᶠ i in l, Pos n (F i))
    (ht : ∀ x : ℝ, 0 < x → Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Pos n f := by
  induction n generalizing f F
  · exact fun x hx => ge_of_tendsto (ht x hx) (hF.mono fun _ h => h x hx)
  rename_i n ih
  refine ⟨ih (hF.mono fun _ h => h.1) ht, fun a ha => ?_⟩
  exact ih (F := fun i => diff a (F i)) (hF.mono fun _ h => h.2 a ha)
    (fun x hx => (ht x hx).sub (ht (x+a) (add_pos hx ha)))

theorem Pos.scale {c : ℂ} (hf : Pos n f) (hc : 0 ≤ c) :
    Pos n (fun x => c * f x) := by
  induction n generalizing f
  · exact fun x hx => mul_nonneg hc (hf x hx)
  rename_i n ih
  refine ⟨ih hf.1, fun h hh => ?_⟩
  simpa only [diff, mul_sub] using! ih (hf.2 h hh)

def left : Set ℂ := {s | s.re < 0}

theorem left_open : IsOpen left := isOpen_lt Complex.continuous_re continuous_const

theorem mem_left {x : ℝ} (hx : 0 < x) : -(x:ℂ) ∈ left := by
  simpa [left] using hx

theorem Pos.deriv {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F left)
    (hp : Pos (n+1) (fun x => F (-(x:ℂ)))) :
    Pos n (fun x => deriv F (-(x:ℂ))) := by
  refine Pos.limit (l := 𝓝[>] (0:ℝ))
    (F := fun h x => (h:ℂ)⁻¹ * diff h (fun u => F (-(u:ℂ))) x) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (hp.2 h hh).scale (by exact_mod_cast inv_nonneg.mpr (show 0 ≤ h from le_of_lt hh))
  intro x hx
  have ht : Tendsto (fun h : ℝ => -(h:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).neg
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (show 0<h from hh).ne')
  have hd := (hF.differentiableAt (left_open.mem_nhds (mem_left hx))).hasDerivAt
  simpa only [Function.comp_def, smul_eq_mul, inv_neg, neg_mul, ← mul_neg, neg_sub,
    diff, Complex.ofReal_add, neg_add] using (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp ht

theorem Pos.iterated {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F left)
    (hp : Pos n (fun x => F (-(x:ℂ)))) {x : ℝ} (hx : 0 < x) :
    0 ≤ iteratedDeriv n F (-(x:ℂ)) := by
  induction n generalizing F
  · simpa only [iteratedDeriv_zero] using hp x hx
  rename_i n ih
  rw [iteratedDeriv_succ']
  exact ih (hF.deriv left_open) (Pos.deriv hF hp)

theorem Pos.congr (hf : Pos n f) (he : ∀ x : ℝ, 0 < x → f x = g x) :
    Pos n g := by
  refine Pos.limit (l := pure ()) (F := fun _ => f) (Eventually.of_forall fun _ => hf) ?_
  exact fun x hx => (he x hx) ▸ tendsto_const_nhds

theorem Pos.add (hf : Pos n f) (hg : Pos n g) :
    Pos n (fun x => f x + g x) := by
  induction n generalizing f g
  · exact fun x hx => add_nonneg (hf x hx) (hg x hx)
  rename_i n ih
  refine ⟨ih hf.1 hg.1, fun h hh => ?_⟩
  exact (ih (hf.2 h hh) (hg.2 h hh)).congr fun x _ => (sub_add_sub_comm _ _ _ _)

theorem Pos.shift (hf : Pos n f) {a : ℝ} (ha : 0 < a) :
    Pos n (fun x => f (x+a)) := by
  induction n generalizing f
  · exact fun x hx => hf (x+a) (add_pos hx ha)
  rename_i n ih
  refine ⟨ih hf.1, fun h hh => ?_⟩
  refine (ih (hf.2 h hh)).congr fun x _ => ?_
  simp only [diff,add_right_comm x a h]

theorem Pos.mul (hf : Pos n f) (hg : Pos n g) :
    Pos n (fun x => f x * g x) := by
  induction n generalizing f g
  · exact fun x hx => mul_nonneg (hf x hx) (hg x hx)
  rename_i n ih
  refine ⟨ih hf.1 hg.1, fun h hh => ?_⟩
  refine ((ih (hf.2 h hh) hg.1).add (ih (hf.1.shift hh) (hg.2 h hh))).congr fun x _ => ?_
  unfold diff
  ring

theorem Pos.const {c : ℂ} (hc : 0 ≤ c) : Pos n (fun _ => c) := by
  induction n generalizing c
  · exact fun _ _ => hc
  rename_i n ih
  refine ⟨ih hc, fun h _ => ?_⟩
  exact (ih (le_refl 0)).congr fun _ _ => (sub_self c).symm

theorem Pos.pow (hf : Pos n f) (j : ℕ) : Pos n (fun x => f x ^ j) := by
  induction j
  · simpa only [pow_zero] using (Pos.const (n := n) (zero_le_one : (0:ℂ) ≤ 1))
  rename_i j ih
  simpa only [pow_succ] using ih.mul hf

theorem Pos.geom (hf : Pos n f) (hn : ∀ x : ℝ, 0 < x → ‖f x‖ < 1) :
    Pos n (fun x => (1 - f x)⁻¹) := by
  refine Pos.limit (l := atTop) (F := fun N x => ∑ j ∈ Finset.range N, f x ^ j) ?_
    (fun x hx => (hasSum_geometric_of_norm_lt_one (hn x hx)).tendsto_sum_nat)
  refine Eventually.of_forall fun N => ?_
  induction N
  · simpa only [Finset.range_zero, Finset.sum_empty] using (Pos.const (n := n) (le_refl (0:ℂ)))
  rename_i N ih
  simpa only [Finset.sum_range_succ] using ih.add (hf.pow N)

/-- The smaller product and the difference both have nonnegative differences. -/
def Major (n : ℕ) (f g : ℝ → ℂ) : Prop :=
  Pos n g ∧ Pos n (fun x => f x - g x)

theorem Major.mul {a b : ℝ → ℂ} (h : Major n f g) (k : Major n a b) :
    Major n (fun x => f x * a x) (fun x => g x * b x) := by
  have ha : Pos n a := (k.2.add k.1).congr fun x _ => sub_add_cancel _ _
  refine ⟨h.1.mul k.1, ((h.2.mul ha).add (h.1.mul k.2)).congr fun x _ => ?_⟩
  ring

theorem Major.prod {ι : Type*} {A B : ι → ℝ → ℂ} (h : ∀ i, Major n (A i) (B i))
    (E : Finset ι) :
    Major n (fun x => ∏ i ∈ E, A i x) (fun x => ∏ i ∈ E, B i x) := by
  induction E using Finset.induction_on
  · simp only [Finset.prod_empty, Major, sub_self]
    exact ⟨Pos.const zero_le_one, Pos.const le_rfl⟩
  rename_i i E hi ih
  simpa only [Finset.prod_insert hi] using (h i).mul ih

variable {ι : Type*} {q : ι → ℕ}

theorem weight_pos_diff (hq : ∀ i, 1 < q i) (i : ι) (n : ℕ) :
    Pos n (fun x => (weight q x i : ℂ)) := by
  induction n
  · intro x hx
    exact Complex.nonneg_iff.mpr ⟨(weight_pos hq hx.le i).1.le, rfl⟩
  rename_i n ih
  refine ⟨ih, fun h hh => ?_⟩
  have hq' : 1 < (q i:ℝ) := by exact_mod_cast hq i
  have hsmall : (q i:ℝ) ^ (-h) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq' (neg_lt_zero.mpr hh)
  refine (ih.scale (c := ((1 - (q i:ℝ)^(-h) : ℝ):ℂ)) ?_).congr fun x _ => ?_
  · exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr hsmall.le, rfl⟩
  simp only [diff,weight,← add_assoc,neg_add,Real.rpow_add (zero_lt_one.trans hq')]
  push_cast
  ring

/-- A local sign gives either the even powers alone, or those powers
plus twice a geometric tail times the even powers. -/
theorem sign_factor {z : ℂ} (hz : z = 1 ∨ z = -1)
    (hf : Pos n f) (hn : ∀ x : ℝ, 0 < x → ‖f x‖ < 1) :
    Major n (fun x => (1 - f x)⁻¹ * (1 - z * f x)⁻¹)
      (fun x => (1 - f x ^ 2)⁻¹) := by
  have hn2 (x) (hx : 0 < x) : ‖f x ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (hn x hx) (by decide)
  have h2 := (hf.pow 2).geom hn2
  refine ⟨h2, ?_⟩
  rcases hz with rfl | rfl
  · refine ((((hf.mul (hf.geom hn)).mul h2).scale (c := 2) ?_).congr fun x hx => ?_)
    · exact zero_le_two
    have h1x := sub_ne_zero.mpr (ne_of_apply_ne norm (by simpa using (hn x hx).ne' : ‖(1:ℂ)‖ ≠ ‖f x‖))
    have h2x := sub_ne_zero.mpr (ne_of_apply_ne norm (by simpa using (hn2 x hx).ne' : ‖(1:ℂ)‖ ≠ ‖f x ^ 2‖))
    simp only [one_mul]
    field_simp
    ring
  refine (Pos.const (n := n) (le_refl (0:ℂ))).congr fun x _ => ?_
  simp only [← mul_inv, neg_one_mul, sub_neg_eq_add]
  rw [mul_comm (1 - f x), ← sq_sub_sq, one_pow, sub_self]

theorem even_weight (hq : ∀ i, 1 < q i) (x : ℝ) (i : ι) :
    (weight q x i : ℂ)^2 = (weight q (1 + 2*x) i : ℂ) := by
  have hp : (0:ℝ) < q i := by exact_mod_cast Nat.zero_lt_of_lt (hq i)
  rw [weight, weight, sq, ← Complex.ofReal_mul, ← Real.rpow_add hp]
  ring_nf

theorem sign_major (hq : ∀ i, 1 < q i) {z : ι → ℂ}
    (hz : ∀ i, z i = 1 ∨ z i = -1) (n : ℕ) (i : ι) :
    Major n (fun x => rayFactor q (fun _ => 1) x i * rayFactor q z x i)
      (fun x => rayFactor q (fun _ => 1) (1 + 2*x) i) := by
  have hn (x : ℝ) (hx : 0 < x) : ‖(weight q x i : ℂ)‖ < 1 := by
    rw [Complex.norm_of_nonneg (weight_pos hq hx.le i).1.le]
    exact (weight_pos hq hx.le i).2.1
  simpa only [rayFactor, one_mul, even_weight hq] using sign_factor (hz i) (weight_pos_diff hq i n) hn

variable {K : Type*} [Field K] [NumberField K]
variable {S : Finset (Place K)} {z : Away S → ℂ}

theorem signs_unit (hz : ∀ i, z i = 1 ∨ z i = -1) (i : Away S) : ‖z i‖ ≤ 1 :=
  (hz i).elim (fun h => h.symm ▸ (norm_one : ‖(1:ℂ)‖ = 1).le)
    (fun h => h.symm ▸ (by simp : ‖(-1:ℂ)‖ ≤ 1))

theorem ones_unit (S : Finset (Place K)) (_ : Away S) : ‖(1:ℂ)‖ ≤ 1 := norm_one.le

/-- Only pointwise convergence of the Euler products on the real ray is used. -/
theorem ray_major (hz : ∀ i, z i = 1 ∨ z i = -1) (n : ℕ) :
    Major n (fun x => rayValue S (fun _ => 1) x * rayValue S z x)
      (fun x => rayValue S (fun _ => 1) (1 + 2*x)) := by
  let A (i : Away S) (x : ℝ) :=
    rayFactor (residueSize S) (fun _ => 1) x i * rayFactor (residueSize S) z x i
  let B (i : Away S) (x : ℝ) := rayFactor (residueSize S) (fun _ => 1) (1 + 2*x) i
  have hm := Major.prod (A := A) (B := B) (sign_major (size_gt_one S) hz n)
  have hp (x : ℝ) (hx : 0 < x) := (ray_value (b := fun _ => 1) (ones_unit S) hx).1
  have ht (x : ℝ) (hx : 0 < x) := hp (1 + 2*x) (by positivity)
  refine ⟨Pos.limit (l := atTop) (F := fun E x => ∏ i ∈ E, B i x)
    (Eventually.of_forall fun E => (hm E).1) ht, ?_⟩
  refine Pos.limit (l := atTop) (F := fun E x => (∏ i ∈ E, A i x) - ∏ i ∈ E, B i x)
    (Eventually.of_forall fun E => (hm E).2) fun x hx => ?_
  exact Tendsto.sub ((hp x hx).mul (ray_value (signs_unit hz) hx).1) (ht x hx)

/-- Transfer a comparison from Re(s)>1 to the real interval (1/2,1).
We use w = 1-s and expand at w = -1. -/
theorem propagate {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F {w | w.re < 1 / 2})
    (hp : ∀ n : ℕ, Pos n (fun x => F (-(x:ℂ)))) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    0 ≤ F (((1-x)/2 : ℝ):ℂ) := by
  have hleft : DifferentiableOn ℂ F left :=
    hd.mono (fun w hw => lt_trans (show w.re < 0 from hw) (by norm_num : (0:ℝ) < 1/2))
  have hball : Metric.ball (-1:ℂ) (3/2) ⊆ {w | w.re < 1 / 2} := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have ht := (Complex.re_le_norm _).trans_lt hw
    simp only [Complex.sub_re,Complex.neg_re,Complex.one_re,Set.mem_ofPred] at ht ⊢
    linarith
  refine (hd.mono hball).nonneg_of_iteratedDeriv_nonneg ?_ ?_ ?_
  · intro n
    simpa only [Complex.ofReal_one] using Pos.iterated hleft (hp n) zero_lt_one
  · simp [Complex.le_def]
    linarith
  rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_of_nonneg (by linarith : 0 ≤ (1-x)/2 + 1)]
  linarith

theorem norm_mono {u v : ℂ} (hu : 0 ≤ u) (hv : 0 ≤ v-u) : ‖u‖ ≤ ‖v‖ := by
  have he : u = (u.re:ℂ) := Complex.eq_re_of_ofReal_le (by simpa using hu : (↑(0:ℝ):ℂ) ≤ u)
  calc
    ‖u‖ = u.re := (congrArg norm he).trans (Complex.norm_of_nonneg (Complex.nonneg_iff.mp hu).1)
    _ ≤ v.re := (Complex.le_def.mp (sub_nonneg.mp hv)).1
    _ ≤ ‖v‖ := Complex.re_le_norm v

theorem positive_ray (S : Finset (Place K)) (x : ℝ) :
    eulerValue S (fun _ => 1) (1 + x) = rayValue S (fun _ => 1) x := by
  have hm : moved (residueSize S) (fun _ => 1) 0 = fun _ => 1 := by
    funext i
    simp [moved]
  simpa only [line, Complex.ofReal_zero, zero_mul, add_zero, hm] using on_ray (S := S) (fun _ => 1) 0 x

/-- A signed Euler product times the positive one must dominate
the positive product at twice the argument all the way down to 1/2. -/
theorem continued_major (hz : ∀ i, z i = 1 ∨ z i = -1)
    {H : ℂ → ℂ} (hd : DifferentiableOn ℂ H (half (1 / 2)))
    (he : ∀ x : ℝ, 0 < x → H (1 + x) = rayValue S (fun _ => 1) x * rayValue S z x)
    {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    ‖rayValue S (fun _ => 1) x‖ ≤ ‖H ((1 + x) / 2)‖ := by
  let A (w : ℂ) := H (1-w)
  let B (w : ℂ) := eulerValue S (fun _ => 1) (2 * (1-w))
  have hA : DifferentiableOn ℂ A {w | w.re < 1 / 2} := by
    refine hd.fun_comp (differentiableOn_id.const_sub 1) ?_
    intro w hw
    simp only [Set.mem_ofPred, half, Complex.sub_re, Complex.one_re] at hw ⊢
    linarith
  have hB : DifferentiableOn ℂ B {w | w.re < 1 / 2} := by
    refine (euler_diff (b := fun _ => 1) (ones_unit S)).fun_comp
      ((differentiableOn_id.const_sub 1).const_mul 2) ?_
    intro w hw
    norm_num [half,Complex.mul_re] at hw ⊢
    linarith
  have hBe (u : ℝ) : B (-(u:ℂ)) = rayValue S (fun _ => 1) (1 + 2*u) := by
    simp only [B, ← positive_ray, sub_neg_eq_add]
    push_cast
    ring_nf
  have hcmp : ∀ n : ℕ, Major n (fun u => A (-(u:ℂ))) (fun u => B (-(u:ℂ))) := by
    intro n
    refine ⟨(ray_major hz n).1.congr fun u _ => (hBe u).symm,
      (ray_major hz n).2.congr fun u hu => ?_⟩
    simp only [A,sub_neg_eq_add, he u hu, hBe]
  have hpos := propagate hB (fun n => (hcmp n).1) hx hx'
  have hsub := propagate (hA.sub hB) (fun n => (hcmp n).2) hx hx'
  have hab := norm_mono (v := A _) hpos hsub
  have hw : (1:ℂ) - (((1-x)/2 : ℝ):ℂ) = (1 + x) / 2 := by
    push_cast
    ring
  simpa only [A, B, hw, mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0), positive_ray] using hab

/-- Landau obstruction for arbitrary local signs. No character law is required.
The paired Euler product has no holomorphic continuation past 1/2
that is holomorphic throughout the half-plane to its right. -/
theorem obstruction (hz : ∀ i, z i = 1 ∨ z i = -1)
    {H : ℂ → ℂ} (hd : DifferentiableOn ℂ H (half (1 / 2)))
    (hc : ContinuousAt H (1 / 2))
    (he : ∀ x : ℝ, 0 < x → H (1 + x) = rayValue S (fun _ => 1) x * rayValue S z x) :
    False := by
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hu : Tendsto (fun x : ℝ => ((1:ℂ) + x)/2) (𝓝[>] 0) (𝓝 (1/2)) := by
    simpa using (ht.const_add 1).div_const 2
  have hv := (ht.mul (hc.tendsto.comp hu)).norm
  rw [zero_mul, norm_zero] at hv
  apply (norm_pos_iff.mpr (residue_ne S)).not_ge
  refine le_of_tendsto_of_tendsto (positive_residue S).norm hv ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with x hx hx'
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (continued_major hz hd he hx hx') (norm_nonneg _)

/-- Landau nonvanishing for arbitrary signs with finitely many places omitted.
It is enough for the positive product after multiplication by s-1 and the
signed product to be holomorphic on Re(s)>1/2 and continuous at the real
point 1/2. Their agreement with the products is only needed on the ray. -/
theorem sign_nonzero (hz : ∀ i, z i = 1 ∨ z i = -1)
    {G F : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (half (1 / 2))) (cG : ContinuousAt G (1 / 2))
    (eG : ∀ x : ℝ, 0 < x → G (1+x) = (x:ℂ) * rayValue S (fun _ => 1) x)
    (hF : DifferentiableOn ℂ F (half (1 / 2))) (cF : ContinuousAt F (1 / 2))
    (eF : ∀ x : ℝ, 0 < x → F (1+x) = rayValue S z x) :
    F 1 ≠ 0 := by
  intro hzero
  have h1 : half (1 / 2) ∈ 𝓝 (1:ℂ) := (half_open _).mem_nhds (by norm_num [half])
  have hd := (Complex.differentiableOn_dslope (f := F) h1).mpr hF
  have hc := (continuousAt_dslope_of_ne (f := F) (by norm_num : (1:ℂ)/2 ≠ 1)).mpr cF
  refine obstruction hz (hG.mul hd) (cG.mul hc) ?_
  intro x hx
  have he := sub_smul_dslope_of_zero hzero (1 + x)
  rw [add_sub_cancel_left, smul_eq_mul, eF x hx] at he
  rw [Pi.mul_apply, eG x hx, mul_comm (x:ℂ), mul_assoc, he]

/-- For general unitary systems, only quadratic data require
a continuation of the positive product. -/
theorem system_nonzero {P : System K ℂ} (hz : ∀ i, ‖z i‖ = 1) (hp : PowerLaw P S z)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (half (1 / 2))) (cF : ContinuousAt F (1 / 2))
    (eF : ∀ x : ℝ, 0 < x → F (1+x) = rayValue S z x)
    (pos : (∀ i, z i = 1 ∨ z i = -1) → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (half (1 / 2)) ∧ ContinuousAt G (1 / 2) ∧
      ∀ x : ℝ, 0 < x → G (1+x) = (x:ℂ) * rayValue S (fun _ => 1) x) :
    F 1 ≠ 0 := by
  intro he
  have hf := hF.differentiableAt ((half_open _).mem_nhds (by norm_num [half] : (1:ℂ) ∈ half (1 / 2)))
  have hm : ∀ᶠ x : ℝ in 𝓝[>] 0, F (1+x) = rayValue S z x :=
    (eventually_mem_nhdsWithin).mono fun x hx => eF x hx
  have hs := (zero_constraints hz hp hf he hm.frequently).1
  obtain ⟨G, hG, cG, eG⟩ := pos hs
  exact sign_nonzero hs hG cG eG hF cF eF he

end IdelicRigidity.Landau

end
end LandauSignsSource

section MeromorphicGermSource

open Filter Topology NumberField Module IsDedekindDomain BoundaryPoles
open scoped Classical NumberField.AdeleRing

noncomputable section
namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K]

/-- A finite sequential or filtered limit of a meromorphic germ
determines its full limit on the punctured neighbourhood. -/
theorem germ_limit {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → ℂ}
    {p a : ℂ} {F : ℂ → ℂ} (h : MeromorphicAt F p)
    (hx : Tendsto x l (𝓝[≠] p)) (ha : Tendsto (fun i => F (x i)) l (𝓝 a)) :
    Tendsto F (𝓝[≠] p) (𝓝 a) := by
  rcases lt_or_ge (meromorphicOrderAt F p) 0 with hn | hp
  · have hi := (tendsto_cobounded_of_meromorphicOrderAt_neg hn).comp hx
    exact (not_tendsto_atTop_of_tendsto_nhds ha.norm (tendsto_norm_atTop_iff_cobounded.mpr hi)).elim
  obtain ⟨b,hb⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg h hp
  exact (tendsto_nhds_unique (hb.comp hx) ha) ▸ hb

/-- For an integral order, multiplying by z-p distinguishes a removable
singularity from a simple pole. -/
theorem classify_germ {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → ℂ}
    {p a : ℂ} {F : ℂ → ℂ} (h : MeromorphicAt F p)
    (hx : Tendsto x l (𝓝[≠] p))
    (ha : Tendsto (fun i => (x i - p) * F (x i)) l (𝓝 a)) :
    (a = 0 → 0 ≤ meromorphicOrderAt F p) ∧
    (a ≠ 0 → meromorphicOrderAt F p = (-1:ℤ)) := by
  have hid : MeromorphicAt (fun z => z-p) p := (MeromorphicAt.id p).sub (MeromorphicAt.const p p)
  have hlim := germ_limit (hid.mul h) hx ha
  constructor
  · rintro rfl
    have hm := (tendsto_zero_iff_meromorphicOrderAt_pos (hid.mul h)).mp hlim
    rw [meromorphicOrderAt_mul hid h,meromorphicOrderAt_id_sub_const] at hm
    generalize meromorphicOrderAt F p = n at hm ⊢
    cases n
    · exact le_top
    norm_cast at hm ⊢
    omega
  intro hn
  have hm := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hid.mul h)).mp ⟨_,hn,hlim⟩
  rw [meromorphicOrderAt_mul hid h,meromorphicOrderAt_id_sub_const] at hm
  generalize meromorphicOrderAt F p = n at hm ⊢
  cases n
  · simp at hm
  norm_cast at hm ⊢
  omega

/-- Horizontal agreement on a set accumulating from the right is enough.
It need not contain an interval. -/
theorem ray_germ {p : ℂ} {F : ℂ → ℂ} (h : MeromorphicAt F p)
    {A : ℝ → ℂ} (he : ∃ᶠ u : ℝ in 𝓝[>] (0:ℝ), F (p + u) = A u)
    {a : ℂ} (ha : Tendsto (fun u : ℝ => (u:ℂ) * A u) (𝓝[>] 0) (𝓝 a)) :
    (a = 0 → 0 ≤ meromorphicOrderAt F p) ∧
    (a ≠ 0 → meromorphicOrderAt F p = (-1:ℤ)) := by
  let L := 𝓝[>] (0:ℝ) ⊓ 𝓟 {u : ℝ | F (p+u) = A u}
  have : L.NeBot := frequently_iff_neBot.mp he
  have hu : L ≤ 𝓝[>] (0:ℝ) := inf_le_left
  have heq : ∀ᶠ u : ℝ in L, F (p+u) = A u := le_principal_iff.mp inf_le_right
  refine classify_germ (l:=L) (x:=fun u : ℝ => p+u) h ?_ ?_
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht := (Complex.continuous_ofReal.tendsto 0).mono_left (hu.trans nhdsWithin_le_nhds)
      simpa using ht.const_add p
    filter_upwards [hu self_mem_nhdsWithin] with u hu'
    have hn := Complex.ofReal_ne_zero.mpr (show 0<u from hu').ne'
    simpa only [Set.mem_compl_iff,Set.mem_singleton_iff,add_eq_left] using hn
  refine (ha.mono_left hu).congr' ?_
  filter_upwards [heq] with u hh
  rw [hh,add_sub_cancel_left]

variable {S : Finset (Place K)} {b : Place K → ℂ}

/-- For any meromorphic germ matching the Euler product at points
approaching from the right, a pole occurs exactly at the matching
norm twist, and then it is simple. -/
theorem hecke_germ_order (η : (𝔸[K])ˣ →* ℂ) (hc : Continuous η)
    (hd : ∀ x : Kˣ, η (principal K x) = 1)
    (hl : LocalValues η S b) (hb : ∀ v ∉ S, ‖b v‖ = 1) (t : ℝ)
    {F : ℂ → ℂ} (h : MeromorphicAt F (line t))
    (he : ∃ᶠ u : ℝ in 𝓝[>] 0,
      HasProd (fun i => (factor (residueSize S) (valuesAway S b) (line t + u) i)⁻¹)
        (F (line t + u))) :
    if ∀ v ∉ S, b v = (v.asIdeal.absNorm:ℂ)^((t:ℂ)*Complex.I)
    then meromorphicOrderAt F (line t) = (-1:ℤ)
    else 0 ≤ meromorphicOrderAt F (line t) := by
  have hp : ∃ᶠ u : ℝ in 𝓝[>] 0, F (line t + u) = eulerValue S (valuesAway S b) (line t + u) := he.mono (fun _ hh => hh.tprod_eq.symm)
  split
  · rename_i ht
    exact (ray_germ h hp (twist_residue t ht)).2 (residue_ne S)
  rename_i ht
  exact (ray_germ h hp (boundary_vanishing η hc hd hl hb t ht)).1 rfl

end IdelicRigidity

end
end MeromorphicGermSource

section LandauBoundarySource

open Filter Topology BoundaryPoles NumberField IsDedekindDomain
open scoped Classical NumberField.AdeleRing

noncomputable section
namespace IdelicRigidity

variable {K : Type*} [Field K] [NumberField K]
variable {S : Finset (Place K)} {b : Place K → ℂ}

/-- The order conditions concern germs, so isolated choices of point values
in a meromorphic representative are immaterial. No hypotheses at Re(s)=1. -/
structure StripContinuation (S : Finset (Place K)) (c : Away S → ℂ) (F : ℂ → ℂ) : Prop where
  mero : MeromorphicOn F (half 0)
  samples : Sampled S c F
  regular : ∀ s : ℂ, 0 < s.re → s.re < 1 → 0 ≤ meromorphicOrderAt F s

/-- Only the trivial character is used for this comparison.
There is no assumption about the locations of its zeros. -/
def PositiveContinuation (S : Finset (Place K)) : Prop :=
  ∃ Z : ℂ → ℂ, StripContinuation S (fun _ => 1) Z

namespace Landau

abbrev normal (F : ℂ → ℂ) := toMeromorphicNFOn F (half 0)

def MatchAt (S : Finset (Place K)) (b : Place K → ℂ) (t : ℝ) : Prop :=
  ∀ v ∉ S, b v = (v.asIdeal.absNorm:ℂ)^((t:ℂ) * Complex.I)

variable {F : ℂ → ℂ} {c : Away S → ℂ}

theorem line_mem (t : ℝ) : line t ∈ half 0 := by simp [half]

theorem eq_line {s : ℂ} (hs : s.re = 1) : s = line s.im :=
  Complex.ext (by rw [line_re, hs]) (line_im _).symm

theorem normal_mf (F : ℂ → ℂ) : MeromorphicNFOn (normal F) (half 0) :=
  meromorphicNFOn_toMeromorphicNFOn _ _

theorem normal_right (hc : ∀ i, ‖c i‖ ≤ 1) (h : StripContinuation S c F)
    {s : ℂ} (hs : 1 < s.re) : normal F s = eulerValue S c s :=
  normalized_agreement hc h.mero h.samples hs

theorem at_line (η : (𝔸[K])ˣ →* ℂ) (hc : Continuous η)
    (hd : ∀ x : Kˣ, η (principal K x) = 1)
    (hl : LocalValues η S b) (hb : ∀ v ∉ S, ‖b v‖ = 1)
    (h : StripContinuation S (valuesAway S b) F) (t : ℝ) :
    if MatchAt S b t then meromorphicOrderAt (normal F) (line t) = (-1:ℤ)
    else 0 ≤ meromorphicOrderAt (normal F) (line t) := by
  refine hecke_germ_order η hc hd hl hb t ((normal_mf F (line_mem t)).meromorphicAt) ?_
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with x hx
  refine normalized_product (fun i => (hb _ i.property).le) h.mero h.samples ?_
  simpa only [Complex.add_re, line_re, Complex.ofReal_re, lt_add_iff_pos_right] using (show 0 < x from hx)

theorem analytic_except (η : (𝔸[K])ˣ →* ℂ) (hc : Continuous η)
    (hd : ∀ x : Kˣ, η (principal K x) = 1)
    (hl : LocalValues η S b) (hb : ∀ v ∉ S, ‖b v‖ = 1)
    (h : StripContinuation S (valuesAway S b) F)
    {s : ℂ} (hs : s ∈ half 0) (hne : ∀ t, s = line t → ¬ MatchAt S b t) :
    AnalyticAt ℂ (normal F) s := by
  rcases lt_trichotomy s.re 1 with hlt | he | hgt
  · apply (normal_mf F hs).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [normal, meromorphicOrderAt_toMeromorphicNFOn h.mero hs]
    exact h.regular s hs hlt
  · have ho := at_line η hc hd hl hb h s.im
    rw [if_neg (hne s.im (eq_line he)), ← eq_line he] at ho
    exact (normal_mf F hs).meromorphicOrderAt_nonneg_iff_analyticAt.mp ho
  have hu (i : Away S) : ‖valuesAway S b i‖ ≤ 1 := (hb _ i.property).le
  refine ((euler_diff hu).analyticOnNhd (half_open 1) s hgt).congr ?_
  filter_upwards [(half_open 1).mem_nhds hgt] with w hw
  exact (normal_right hu h hw).symm

theorem match_one {t : ℝ} (h : MatchAt S (fun _ => 1) t) : line t = 1 := by
  have he : (t:ℂ) * Complex.I = 0 := by
    refine exponent_unique K S fun v hv => ?_
    rw [← h v hv, Complex.cpow_zero]
  rw [line, he, add_zero]

theorem one_local (S : Finset (Place K)) : LocalValues (1 : (𝔸[K])ˣ →* ℂ) S (fun _ => 1) := by
  intro v hv u j _
  simp

theorem positive_order (h : StripContinuation S (fun _ => 1) F) :
    meromorphicOrderAt (normal F) 1 = (-1:ℤ) := by
  have ho := at_line 1 continuous_const (fun _ => rfl) (one_local S) (fun _ _ => norm_one) h 0
  have ht : MatchAt S (fun _ => 1) 0 := by
    simp [MatchAt]
  rw [if_pos ht] at ho
  simpa [line] using ho

/-- The order at 1 is computed from the residue. All other boundary
points of the trivial product are regular by rigidity of norm powers. -/
theorem positive_regularization (hp : PositiveContinuation S) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (half 0) ∧
      ∀ x : ℝ, 0 < x → G (1+x) = (x:ℂ) * rayValue S (fun _ => 1) x := by
  obtain ⟨Z,hZ⟩ := hp
  let D : ℂ → ℂ := fun s => s-1
  let P := D * normal Z
  have hD (s : ℂ) : AnalyticAt ℂ D s := analyticAt_id.sub analyticAt_const
  have hm : MeromorphicOn P (half 0) :=
    fun s hs => (hD s).meromorphicAt.mul (normal_mf Z hs).meromorphicAt
  have ha (s : ℂ) (hs : s ∈ half 0) (hn : s ≠ 1) : AnalyticAt ℂ P s := by
    refine (hD s).mul (analytic_except 1 continuous_const (fun _ => rfl)
      (one_local S) (fun _ _ => norm_one) hZ hs ?_)
    exact fun _ ht hw => hn (ht.trans (match_one hw))
  refine ⟨normal P, ?_, ?_⟩
  · intro s hs
    suffices h : 0 ≤ meromorphicOrderAt P s by
      have ho := meromorphicOrderAt_toMeromorphicNFOn hm hs
      exact ((normal_mf P hs).meromorphicOrderAt_nonneg_iff_analyticAt.mp
        (ho.symm ▸ h)).differentiableAt.differentiableWithinAt
    by_cases hn : s = 1
    · subst s
      unfold P
      rw [meromorphicOrderAt_mul (hD 1).meromorphicAt (normal_mf Z hs).meromorphicAt,
        positive_order hZ]
      change 0 ≤ meromorphicOrderAt (fun s : ℂ => s - 1) 1 + ((-1:ℤ) : WithTop ℤ)
      rw [meromorphicOrderAt_id_sub_const]
      norm_num
    exact (ha s hs hn).meromorphicOrderAt_nonneg
  intro x hx
  have h1 : 1 < (1 + (x:ℂ)).re := by simpa using hx
  have hs : 1 + (x:ℂ) ∈ half 0 := zero_lt_one.trans h1
  have hn : 1 + (x:ℂ) ≠ 1 := by simpa using hx.ne'
  rw [normal, toMeromorphicNFOn_eq_toMeromorphicNFAt hm hs,
    toMeromorphicNFAt_eq_self.mpr (ha _ hs hn).meromorphicNFAt]
  simp only [P, D, Pi.mul_apply, add_sub_cancel_left, normal_right (ones_unit S) hZ h1, positive_ray]

def size (v : Place K) := v.asIdeal.absNorm

theorem size_gt (v : Place K) : 1 < size v :=
  NumberField.HeightOneSpectrum.one_lt_absNorm v

theorem delete_positive (S : Finset (Place K)) {s : ℂ} (hs : 1 < s.re) :
    eulerValue (K := K) ∅ (fun _ => 1) s * omitted size (fun _ => 1) S s =
      eulerValue S (fun _ => 1) s := by
  let g := factor (size (K := K)) (fun _ => 1) s
  have hh (T : Finset (Place K)) := insert_finite T g
    (euler_value (b := fun _ => 1) (ones_unit T) hs).1
  have he := (hh ∅).unique (hh S)
  rw [Finset.prod_empty, div_one] at he
  have hn := omitted_ne size_gt (b := fun _ => 1) (fun _ => norm_one.le) S (zero_lt_one.trans hs)
  exact (eq_div_iff hn).mp he

/-- One positive continuation per field suffices for all finite deletions. -/
theorem positive_for_all (hp : PositiveContinuation (K := K) ∅) (S : Finset (Place K)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (half (1 / 2)) ∧ ContinuousAt G (1 / 2) ∧
      ∀ x : ℝ, 0 < x → G (1+x) = (x:ℂ) * rayValue S (fun _ => 1) x := by
  obtain ⟨G, hG, eG⟩ := positive_regularization hp
  have hh := hG.mul (omitted_diff size_gt (fun _ => 1) S).differentiableOn
  have hi : half (1 / 2) ⊆ half 0 := fun _ h => lt_trans (by norm_num : (0:ℝ) < 1 / 2) h
  refine ⟨_, hh.mono hi, hh.continuousOn.continuousAt ((half_open _).mem_nhds ?_), ?_⟩
  · norm_num [half]
  intro x hx
  rw [Pi.mul_apply, eG x hx, ← positive_ray, ← positive_ray, mul_assoc,
    delete_positive S (by simpa using hx)]

theorem regular_diff (η : (𝔸[K])ˣ →* ℂ) (hc : Continuous η)
    (hd : ∀ x : Kˣ, η (principal K x) = 1)
    (hl : LocalValues η S b) (hb : ∀ v ∉ S, ‖b v‖ = 1)
    (h : StripContinuation S (valuesAway S b) F) (hr : ¬ Twist S b) :
    DifferentiableOn ℂ (normal F) (half 0) :=
  fun _ hs => (analytic_except η hc hd hl hb h hs (fun t _ ht => hr ⟨t,ht⟩)).differentiableAt.differentiableWithinAt

/-- Shift the given height to 1. The exceptional sign case is the only
step at which a continuation of the positive product is used. -/
theorem regular_nonzero (η : (𝔸[K])ˣ →* ℂ) (hc : Continuous η)
    (hd : ∀ x : Kˣ, η (principal K x) = 1)
    (hl : LocalValues η S b) (hb : ∀ v ∉ S, ‖b v‖ = 1)
    (h : StripContinuation S (valuesAway S b) F) (hr : ¬ Twist S b)
    (hp : PositiveContinuation (K := K) ∅) (t : ℝ) :
    normal F (line t) ≠ 0 := by
  let L (s : ℂ) := normal F (s + (t:ℂ) * Complex.I)
  have hL : DifferentiableOn ℂ L (half 0) := by
    refine (regular_diff η hc hd hl hb h hr).fun_comp
      (differentiableOn_id.add_const ((t:ℂ) * Complex.I)) ?_
    intro s hs
    simpa [half] using hs
  have hu (i : Away S) : ‖valuesAway S b i‖ = 1 := hb _ i.property
  have hi : half (1 / 2) ⊆ half 0 := fun _ h => lt_trans (by norm_num : (0:ℝ) < 1 / 2) h
  refine system_nonzero (moved_norm (size_gt_one S) hu t) (power_moved η hc hd hl t)
    (hL.mono hi) (hL.continuousOn.continuousAt ((half_open _).mem_nhds ?_)) ?_
    (fun _ => positive_for_all hp S)
  · norm_num [half]
  intro x hx
  have ht : 1 < (line t + x).re := by simpa using hx
  unfold L
  rw [add_right_comm, ← line, normal_right (fun i => (hu i).le) h ht, on_ray]

end Landau

end IdelicRigidity

end
end LandauBoundarySource

namespace IdelicRigidity

open BoundaryPoles NumberField IsDedekindDomain Landau
open scoped Classical NumberField.AdeleRing

/-- Normalize a given witness. The proof at equality uses Landau's argument.
Strictly to the right, it uses the nonvanishing of the convergent product. -/
theorem regularize_matrix {K : Type} [Field K] [NumberField K]
    (hp : PositiveContinuation (K := K) ∅)
    (χ : G1 K → ℂ) (hc : Continuous χ)
    (hm : ∀ x y, χ (x * y) = χ x * χ y) (hn : ∀ x, ‖χ x‖ = 1)
    (hd : ∀ g : Matrix.GeneralLinearGroup (Fin 1) K,
      χ (Matrix.GeneralLinearGroup.map (algebraMap K 𝔸[K]) g) = 1)
    (S : Finset (Place K)) (b : Place K → ℂ)
    (hs : ∀ v ∉ S, ∀ R, representatives v 1 R → R.sum χ = b v)
    (hr : ¬ Twist S b) (F : ℂ → ℂ) (h : StripContinuation S (valuesAway S b) F) :
    DifferentiableOn ℂ (normal F) (half 0) ∧
    (∀ s : ℂ, 1 ≤ s.re → normal F s ≠ 0) ∧
    FullOn (residueSize S) (valuesAway S b) 1 (normal F) :=
  let η := scalarCharacter χ hm hn
  have hη : Continuous η := hc.comp scalar_continuous
  have hdiag : ∀ x : Kˣ, η (principal K x) = 1 := scalar_principal χ hm hn hd
  have hl : LocalValues η S b := (hecke_iff_local χ hm hn S b).mp hs
  have hb : ∀ v ∉ S, ‖b v‖ = 1 := fun v hv => (hecke_consequences χ hm hn S b hs v hv).2
  have hu : ∀ i, ‖valuesAway S b i‖ ≤ 1 := fun i => (hb _ i.property).le
  have right (s : ℂ) (hs : 1 < s.re) : normal F s ≠ 0 :=
    fun he => (euler_value hu hs).2 ((normal_right hu h hs).symm.trans he)
  have boundary (s : ℂ) (hs : 1 = s.re) : normal F s ≠ 0 :=
    fun he => regular_nonzero η hη hdiag hl hb h hr hp s.im
      ((congrArg (normal F) (eq_line hs.symm)).symm.trans he)
  ⟨regular_diff η hη hdiag hl hb h hr,
    fun s hs => (lt_or_eq_of_le hs).elim (right s) (boundary s),
    fun _ hs => normalized_product hu h.mero h.samples hs⟩

end IdelicRigidity

theorem OMA.solution : OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H2_R1.H1 :=
  fun K _ _ hp χ hc hm hn hd S b hs hr F h =>
    IdelicRigidity.regularize_matrix (K := K)
      (hp.elim fun Z hZ => ⟨Z, hZ.1, hZ.2.1, hZ.2.2⟩)
      χ hc hm hn hd S b hs hr F ⟨h.1, h.2.1, h.2.2⟩
