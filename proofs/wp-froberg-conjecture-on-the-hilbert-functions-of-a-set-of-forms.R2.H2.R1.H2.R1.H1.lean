import OMAReductions.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R2_H2_R1_H2_R1
import Mathlib

/-!
# Froberg's conjecture for one more form than variables

For every n at least 1 and all positive degrees d 0, ..., d n there are n + 1 forms of these degrees
in n variables over the complex numbers whose quotient has the Hilbert series that Froberg's
conjecture predicts. This is a known theorem of R. P. Stanley (Weyl groups, the hard Lefschetz
theorem, and the Sperner property, 1980); an algebraic proof is due to J. Watanabe (1987). No
priority is claimed. Froberg's conjecture for more forms is not touched.

The forms are the powers x_i ^ (d i) of the variables and one power of their sum. The main step is the
strong Lefschetz property of the quotient by the powers of the variables. It is proved here by the
representation theory of sl2, written out in the polynomial ring: multiplication by the sum of the
variables raises the degree, and the operator p -> sum of (d i - 1) p_i - x_i p_ii, where p_i and p_ii
are partial derivatives, lowers it.

Credit: the count of monomials, its inclusion-exclusion formula and the last case split are adapted from the merged
proof of step R2.H1 of the same problem by bigdegenenergy. The rest was written by GPT-6.3 Astra;
plan and assembly by Claude Opus 5.6.
-/

section
namespace Frob
open MvPolynomial OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms

/-- Number of exponent vectors of degree `j` with every coordinate below its bound. -/
def box (n : ℕ) (a : Fin n → ℕ) (j : ℕ) : ℕ :=
  ((Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) j).filter (fun b => ∀ i, b i < a i)).card

/-- The top degree of the box. -/
def top (n : ℕ) (a : Fin n → ℕ) : ℕ := ∑ i, (a i - 1)

/-- The ideal of the powers `x_i ^ a_i`. -/
noncomputable def powIdeal (n : ℕ) (a : Fin n → ℕ) : Ideal (MvPolynomial (Fin n) ℂ) :=
  Ideal.span (Set.range fun i => (X i : MvPolynomial (Fin n) ℂ) ^ a i)

/-- The sum of the variables. -/
noncomputable def ell (n : ℕ) : MvPolynomial (Fin n) ℂ := ∑ i, X i

/-- The powers of the variables, followed by a power of their sum. -/
noncomputable def forms (n : ℕ) (d : Fin (n + 1) → ℕ) : Fin (n + 1) → MvPolynomial (Fin n) ℂ :=
  Fin.lastCases (ell n ^ d (Fin.last n)) (fun i => X i ^ d i.castSucc)

/-- Strong Lefschetz property, the injective half, stated in the polynomial ring. -/
def LefschetzLaw : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℕ), (∀ i, 1 ≤ a i) → ∀ (j k : ℕ) (p : MvPolynomial (Fin n) ℂ),
    p.IsHomogeneous j → 2 * j + k ≤ top n a → ell n ^ k * p ∈ powIdeal n a → p ∈ powIdeal n a

/-- The box numbers are symmetric and vanish above the top degree. -/
def SymmLaw : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℕ), (∀ i, 1 ≤ a i) →
    (∀ j ≤ top n a, box n a j = box n a (top n a - j)) ∧ ∀ j, top n a < j → box n a j = 0

/-- The box numbers are the Hilbert function of the quotient by the powers of the variables. -/
def PowLaw : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℕ) (j : ℕ),
    Module.finrank ℂ (homogeneousSubmodule (Fin n) ℂ j) =
      Module.finrank ℂ ↥((powIdeal n a).restrictScalars ℂ ⊓ homogeneousSubmodule (Fin n) ℂ j)
        + box n a j

/-- The expected coefficient with one more form than variables. -/
def CoeffLaw : Prop :=
  ∀ (n : ℕ) (d : Fin (n + 1) → ℕ), 1 ≤ n → ∀ j : ℕ,
    coeffE n d j = (box n (fun i => d i.castSucc) j : ℤ) -
      if d (Fin.last n) ≤ j then (box n (fun i => d i.castSucc) (j - d (Fin.last n)) : ℤ) else 0

/-- The Hilbert function of the quotient by `forms`. -/
def DimLaw : Prop :=
  ∀ (n : ℕ) (d : Fin (n + 1) → ℕ), (∀ i, 1 ≤ d i) → ∀ j : ℕ,
    hilbertFn (forms n d) j = max 0 ((box n (fun i => d i.castSucc) j : ℤ) -
      if d (Fin.last n) ≤ j then (box n (fun i => d i.castSucc) (j - d (Fin.last n)) : ℤ) else 0)

/-- Froberg's conjecture with one more form than variables (Stanley). -/
def StanleyLaw : Prop :=
  ∀ (n : ℕ) (d : Fin (n + 1) → ℕ), 1 ≤ n → (∀ i, 1 ≤ d i) →
    ∃ f : Fin (n + 1) → MvPolynomial (Fin n) ℂ, (∀ i, (f i).IsHomogeneous (d i)) ∧
      ∀ j : ℕ, hilbertFn f j = expected n d j

end Frob
end

section
namespace Frob.Lef

open Function

section Abstract

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (L : V →ₗ[ℂ] V) (Y : V → V) (W : ℕ → V → Prop) (D : ℕ)
  (raiseDeg : ∀ j v, W j v → W (j + 1) (L v))
  (comm : ∀ j v, W j v → Y (L v) = L (Y v) + ((D : ℂ) - ↑(2 * j)) • v)

include raiseDeg comm in
private theorem commuteIter {j : ℕ} {v : V} (hv : W j v) (k : ℕ) :
    Y (L^[k + 1] v) = L^[k + 1] (Y v) +
      (((k : ℂ) + 1) * ((D : ℂ) - ↑(2 * j + k))) • L^[k] v := by
  have deg (i : ℕ) : W (j + i) (L^[i] v) := by
    induction i with
    | zero => exact hv
    | succ i ih =>
      rw [iterate_succ_apply']
      exact raiseDeg _ _ ih
  induction k with
  | zero =>
    simpa only [Nat.cast_zero, zero_add, one_mul, Nat.add_zero, iterate_zero_apply,
      iterate_succ_apply'] using comm j v hv
  | succ k ih =>
    rw [iterate_succ_apply' _ (k + 1), comm _ _ (deg (k + 1)), ih, map_add, map_smul,
      ← iterate_succ_apply' L k v, ← iterate_succ_apply' L (k + 1) (Y v),
      add_assoc, ← add_smul]
    congr 2
    push_cast
    ring

include raiseDeg comm in
private theorem descend (N : Submodule ℂ V)
    (hL : ∀ v ∈ N, L v ∈ N) (hY : ∀ v ∈ N, Y v ∈ N)
    (lowerDeg : ∀ j v, W (j + 1) v → W j (Y v))
    (base : ∀ v, W 0 v → Y v = 0)
    (j k : ℕ) (v : V) (hv : W j v) (bound : 2 * j + k ≤ D)
    (h : L^[k] v ∈ N) : v ∈ N := by
  have stable (w : V) (hw : w ∈ N) (i : ℕ) : L^[i] w ∈ N := by
    induction i with
    | zero => exact hw
    | succ i ih =>
      rw [iterate_succ_apply']
      exact hL _ ih
  -- One more application of L puts the lowered vector within reach of induction.
  induction j generalizing k v with
  | zero | succ j ih =>
    have hy : Y v ∈ N := by
      first
      | rw [base v hv]
        exact N.zero_mem
      | apply ih (k + 1) (Y v) (lowerDeg j v hv) (by omega)
        have ht := hY _ (hL _ h)
        rw [← iterate_succ_apply' L k v, commuteIter L Y W D raiseDeg comm hv k] at ht
        exact (N.add_mem_iff_left (N.smul_mem _ h)).mp ht
    -- Cancel the nonzero scalar at each step back down the string.
    induction k with
    | zero => exact h
    | succ k hk =>
      apply hk (by omega)
      have ht := hY _ h
      rw [commuteIter L Y W D raiseDeg comm hv k] at ht
      have hs := (N.add_mem_iff_right (stable _ hy (k + 1))).mp ht
      apply (N.smul_mem_iff (s := _) ?_).mp hs
      apply mul_ne_zero
      · rw [← Nat.cast_succ]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      · apply sub_ne_zero.mpr
        intro he
        have := Nat.cast_injective (R := ℂ) he
        omega

end Abstract

open MvPolynomial

noncomputable section

variable {n : ℕ} (a : Fin n → ℕ)

-- Taking the derivative last exposes the cancellation on multiples of X i ^ a i.
private def term (i : Fin n) (p : MvPolynomial (Fin n) ℂ) :=
  pderiv i (a i • p - X i * pderiv i p)

private def lower (p : MvPolynomial (Fin n) ℂ) :=
  ∑ i, term a i p

private theorem lowerDegree (j : ℕ) (p : MvPolynomial (Fin n) ℂ)
    (hp : p.IsHomogeneous (j + 1)) : (lower a p).IsHomogeneous j := by
  apply IsHomogeneous.sum
  intro i _
  have h₁ : (a i • p).IsHomogeneous (j + 1) :=
    (homogeneousSubmodule (Fin n) ℂ (j + 1)).nsmul_mem hp _
  have h₂ : (X i * pderiv i p).IsHomogeneous (j + 1) := by
    rw [Nat.add_comm j 1]
    exact (isHomogeneous_X ℂ i).mul (hp.pderiv (i := i))
  exact (h₁.sub h₂).pderiv (i := i)

private theorem lowerZero (p : MvPolynomial (Fin n) ℂ)
    (hp : p.IsHomogeneous 0) : lower a p = 0 := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
  rw [hp]
  simp only [lower, term, pderiv_C, mul_zero, sub_zero, map_nsmul, smul_zero,
    Finset.sum_const_zero]

private theorem derivEll (i : Fin n) : pderiv i (ell n) = 1 := by
  rw [ell, map_sum, Finset.sum_eq_single i]
  · exact pderiv_X_self i
  · intro l _ h
    exact pderiv_X_of_ne h
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem termComm (ha : ∀ i, 1 ≤ a i) (i : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    term a i (ell n * p) = ell n * term a i p +
      ((a i - 1) • p - 2 • (X i * pderiv i p)) := by
  simp only [term, map_sub, map_nsmul, pderiv_mul, derivEll, pderiv_X_self,
    one_mul, map_add]
  simp only [nsmul_eq_mul, Nat.cast_sub (ha i), Nat.cast_one]
  ring

private theorem lowerComm (ha : ∀ i, 1 ≤ a i) (j : ℕ) (p : MvPolynomial (Fin n) ℂ)
    (hp : p.IsHomogeneous j) :
    lower a (ell n * p) = ell n * lower a p + ((top n a : ℂ) - ↑(2 * j)) • p := by
  simp only [lower, termComm a ha, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_smul, ← Finset.smul_sum, hp.sum_X_mul_pderiv,
    top, sub_smul, Nat.cast_smul_eq_nsmul, mul_smul]

private theorem powerDeriv (i : Fin n) (b : ℕ) :
    X i * pderiv i ((X i : MvPolynomial (Fin n) ℂ) ^ b) = b • X i ^ b := by
  cases b with
  | zero => rw [pow_zero, pderiv_one, mul_zero, zero_smul]
  | succ b =>
    rw [pderiv_pow, pderiv_X_self, Nat.succ_sub_one, nsmul_eq_mul, pow_succ]
    ring

private theorem termMultiple (i l : Fin n) (q : MvPolynomial (Fin n) ℂ) :
    term a i (q * X l ^ a l) ∈ powIdeal n a := by
  have hm : (X l : MvPolynomial (Fin n) ℂ) ^ a l ∈ powIdeal n a :=
    Ideal.subset_span ⟨l, rfl⟩
  by_cases h : l = i
  · subst l
    have he : a i • (q * X i ^ a i) - X i * pderiv i (q * X i ^ a i) =
        - (pderiv i q * X i) * X i ^ a i := by
      rw [pderiv_mul, mul_add, mul_left_comm (X i) q, powerDeriv]
      simp only [nsmul_eq_mul]
      ring
    rw [term, he, pderiv_mul]
    apply (powIdeal n a).add_mem ((powIdeal n a).mul_mem_left _ hm)
    rw [neg_mul, mul_assoc, powerDeriv, nsmul_eq_mul, ← mul_assoc]
    exact (powIdeal n a).neg_mem ((powIdeal n a).mul_mem_left _ hm)
  · have hd : pderiv i ((X l : MvPolynomial (Fin n) ℂ) ^ a l) = 0 := by
      rw [pderiv_pow, pderiv_X_of_ne h, mul_zero]
    have he : a i • (q * X l ^ a l) - X i * pderiv i (q * X l ^ a l) =
        (a i • q - X i * pderiv i q) * X l ^ a l := by
      rw [pderiv_mul, hd, mul_zero, add_zero, sub_mul, mul_assoc, smul_mul_assoc]
    rw [term, he, pderiv_mul, hd, mul_zero, add_zero]
    exact (powIdeal n a).mul_mem_left _ hm

private theorem lowerStable (p : MvPolynomial (Fin n) ℂ) (hp : p ∈ powIdeal n a) :
    lower a p ∈ powIdeal n a := by
  change p ∈ Submodule.span (MvPolynomial (Fin n) ℂ)
    (Set.range fun i => (X i : MvPolynomial (Fin n) ℂ) ^ a i) at hp
  obtain ⟨q, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hp
  apply (powIdeal n a).sum_mem
  intro i _
  simp only [term, smul_eq_mul, map_sum, Finset.smul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact (powIdeal n a).sum_mem fun l _ => termMultiple a i l (q l)

theorem lefschetzLaw : LefschetzLaw := by
  intro n a ha j k p hp bound h
  have hell : (ell n).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X ℂ i
  refine descend (LinearMap.mulLeft ℂ (ell n)) (lower a)
    (fun d q => q.IsHomogeneous d) (top n a) ?_ (lowerComm a ha)
    ((powIdeal n a).restrictScalars ℂ) ?_ (lowerStable a)
    (lowerDegree a) (lowerZero a) j k p hp bound ?_
  · intro d q hq
    rw [Nat.add_comm d 1]
    exact hell.mul hq
  · intro q hq
    exact (powIdeal n a).mul_mem_left _ hq
  · change (ell n * ·)^[k] p ∈ powIdeal n a
    rwa [mul_left_iterate_apply]

end

end Frob.Lef
end

section
namespace Frob.Count

open MvPolynomial Finset
open OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms

-- The monomial and inclusion-exclusion counts specialize SITE-R2H1 by bigdegenenergy.
def Dfin (n j : ℕ) : Finset (Fin n →₀ ℕ) := Finset.finsuppAntidiag Finset.univ j

lemma mem_Dfin {n j : ℕ} {a : Fin n →₀ ℕ} : a ∈ Dfin n j ↔ a.degree = j := by
  simp only [Dfin, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true, Finsupp.degree_eq_sum]

lemma card_Dfin {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (Dfin n m).card = (m + n - 1).choose (n - 1) := by
  unfold Dfin
  rw [Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [Nat.add_comm n m]
  apply Nat.choose_symm_of_eq_add
  omega

noncomputable def corner {n : ℕ} (a : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => a i - 1)

lemma degree_corner {n : ℕ} (a : Fin n → ℕ) : (corner a).degree = top n a := by
  rw [Finsupp.degree_eq_sum]
  rfl

theorem symmLaw : SymmLaw := by
  intro n a ha
  have below (b : Fin n →₀ ℕ) : (∀ i, b i < a i) ↔ b ≤ corner a := by
    rw [Finsupp.le_def]
    apply forall_congr'
    intro i
    change b i < a i ↔ b i ≤ a i - 1
    specialize ha i
    omega
  have reflect (b : Fin n →₀ ℕ) (hb : b ≤ corner a) :
      (corner a - b).degree = top n a - b.degree := by
    have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hb)
    rw [map_add, degree_corner] at h
    omega
  unfold box
  simp only [← show ∀ j, Dfin n j = Finset.finsuppAntidiag Finset.univ j from fun j => rfl]
  constructor
  · intro j hj
    apply Finset.card_nbij' (fun b => corner a - b) (fun b => corner a - b)
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, mem_Dfin, below] at hb ⊢
      exact ⟨by rw [reflect b hb.2, hb.1], tsub_le_self⟩
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, mem_Dfin, below] at hb ⊢
      exact ⟨by rw [reflect b hb.2, hb.1, tsub_tsub_cancel_of_le hj], tsub_le_self⟩
    · intro b hb
      exact tsub_tsub_cancel_of_le ((below b).mp (Finset.mem_filter.mp hb).2)
    · intro b hb
      exact tsub_tsub_cancel_of_le ((below b).mp (Finset.mem_filter.mp hb).2)
  · intro j hj
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb hlt
    have h := Finsupp.degree_mono ((below b).mp hlt)
    rw [degree_corner, mem_Dfin.mp hb] at h
    exact hj.not_ge h

lemma finrank_restrictSupport {n : ℕ} (s : Finset (Fin n →₀ ℕ)) :
    Module.finrank ℂ (MvPolynomial.restrictSupport ℂ (↑s : Set (Fin n →₀ ℕ))) = s.card := by
  calc Module.finrank ℂ (MvPolynomial.restrictSupport ℂ (↑s : Set (Fin n →₀ ℕ)))
      = Nat.card (↑s : Set (Fin n →₀ ℕ)) :=
        Module.finrank_eq_nat_card_basis
          (MvPolynomial.basisRestrictSupport ℂ (↑s : Set (Fin n →₀ ℕ)))
    _ = s.card := by simp [Nat.card_eq_fintype_card]

noncomputable def gen {n : ℕ} (d : Fin n → ℕ) : Fin n → MvPolynomial (Fin n) ℂ :=
  fun i => X i ^ d i

lemma range_gen {n : ℕ} (d : Fin n → ℕ) :
    Set.range (gen d) = (fun s => monomial s (1 : ℂ)) ''
      Set.range (fun i => Finsupp.single i (d i)) := by
  rw [← Set.range_comp]
  apply congrArg
  funext i
  exact X_pow_eq_monomial

lemma mem_span_gen {n : ℕ} (d : Fin n → ℕ) (p : MvPolynomial (Fin n) ℂ) :
    p ∈ Ideal.span (Set.range (gen d)) ↔
      ∀ a ∈ p.support, ∃ i : Fin n, d i ≤ a i := by
  rw [range_gen, mem_ideal_span_monomial_image]
  constructor
  · intro H a ha
    obtain ⟨s, ⟨i, rfl⟩, hs⟩ := H a ha
    exact ⟨i, Finsupp.single_le_iff.mp hs⟩
  · intro H a ha
    obtain ⟨i, hi⟩ := H a ha
    exact ⟨_, ⟨i, rfl⟩, Finsupp.single_le_iff.mpr hi⟩

lemma hom_eq {n : ℕ} (j : ℕ) :
    homogeneousSubmodule (Fin n) ℂ j = restrictSupport ℂ (↑(Dfin n j) : Set (Fin n →₀ ℕ)) := by
  rw [homogeneousSubmodule_eq_finsupp_supported]
  have : {d : Fin n →₀ ℕ | d.degree = j} = ↑(Dfin n j) := by
    ext a
    exact mem_Dfin.symm
  rw [this]
  rfl

lemma inf_eq {n : ℕ} (d : Fin n → ℕ) (j : ℕ) :
    (Ideal.span (Set.range (gen d))).restrictScalars ℂ ⊓ homogeneousSubmodule (Fin n) ℂ j =
      restrictSupport ℂ (↑((Dfin n j).filter
        (fun a => ∃ i : Fin n, d i ≤ a i)) : Set (Fin n →₀ ℕ)) := by
  classical
  ext p
  rw [Submodule.mem_inf, Submodule.restrictScalars_mem, hom_eq, mem_restrictSupport_iff,
    mem_restrictSupport_iff, mem_span_gen, Finset.coe_subset, Finset.coe_subset]
  constructor
  · rintro ⟨h1, h2⟩ a ha
    rw [Finset.mem_filter]
    exact ⟨h2 ha, h1 a ha⟩
  · intro H
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · exact (Finset.mem_filter.mp (H ha)).2
    · exact (Finset.mem_filter.mp (H ha)).1

theorem powLaw : PowLaw := by
  intro n d j
  change Module.finrank ℂ (homogeneousSubmodule (Fin n) ℂ j) =
    Module.finrank ℂ ↥((Ideal.span (Set.range (gen d))).restrictScalars ℂ ⊓
      homogeneousSubmodule (Fin n) ℂ j) +
    ((Dfin n j).filter (fun a => ∀ i, a i < d i)).card
  rw [inf_eq, hom_eq, finrank_restrictSupport, finrank_restrictSupport]
  have h1 := Finset.card_filter_add_card_filter_not (s := Dfin n j)
    (fun a => ∃ i : Fin n, d i ≤ a i)
  have e : (Dfin n j).filter (fun a => ¬ ∃ i : Fin n, d i ≤ a i) =
      (Dfin n j).filter (fun a => ∀ i : Fin n, a i < d i) := by
    apply Finset.filter_congr
    intro a _
    simp only [not_exists, not_le]
  rw [e] at h1
  exact h1.symm

noncomputable def ev {n : ℕ} (d : Fin n → ℕ) (S : Finset (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if i ∈ S then d i else 0)

lemma degree_ev {n : ℕ} (d : Fin n → ℕ) (S : Finset (Fin n)) :
    (ev d S).degree = ∑ i ∈ S, d i := by
  rw [Finsupp.degree_eq_sum]
  change (∑ i, if i ∈ S then d i else 0) = _
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma ev_le_iff {n : ℕ} (d : Fin n → ℕ) (S : Finset (Fin n)) (a : Fin n →₀ ℕ) :
    ev d S ≤ a ↔ ∀ i ∈ S, d i ≤ a i := by
  rw [Finsupp.le_def]
  change (∀ i, (if i ∈ S then d i else 0) ≤ a i) ↔ _
  constructor
  · intro h i hi
    simpa only [if_pos hi] using h i
  · intro h i
    split
    · exact h i ‹i ∈ S›
    · exact Nat.zero_le _

lemma card_ge (n j : ℕ) (e : Fin n →₀ ℕ) :
    ((Dfin n j).filter (fun a => e ≤ a)).card =
      if e.degree ≤ j then (Dfin n (j - e.degree)).card else 0 := by
  split_ifs with hej
  · apply Finset.card_nbij' (fun a => a - e) (fun b => b + e)
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, mem_Dfin] at ha ⊢
      obtain ⟨hd, he⟩ := ha
      have h1 : (a - e + e) = a := tsub_add_cancel_of_le he
      have h2 : (a - e).degree + e.degree = a.degree := by rw [← map_add, h1]
      omega
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, mem_Dfin] at hb ⊢
      refine ⟨?_, le_add_self⟩
      rw [map_add]
      omega
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, mem_Dfin] at ha
      exact tsub_add_cancel_of_le ha.2
    · intro b hb
      exact add_tsub_cancel_right b e
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha hea
    rw [mem_Dfin] at ha
    have := Finsupp.degree_mono hea
    omega

lemma card_F {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ) (j : ℕ)
    (S : Finset (Fin n)) :
    (((Dfin n j).filter (fun a => ∀ i ∈ S, d i ≤ a i)).card : ℤ) =
      if ∑ i ∈ S, d i ≤ j then ((j - ∑ i ∈ S, d i + n - 1).choose (n - 1) : ℤ) else 0 := by
  have : (Dfin n j).filter (fun a => ∀ i ∈ S, d i ≤ a i) =
      (Dfin n j).filter (fun a => ev d S ≤ a) := by
    apply Finset.filter_congr
    intro a _
    rw [ev_le_iff]
  rw [this, card_ge, degree_ev]
  by_cases hS : ∑ i ∈ S, d i ≤ j
  · rw [if_pos hS, if_pos hS, card_Dfin hn]
  · rw [if_neg hS, if_neg hS]
    exact Nat.cast_zero

lemma inner {n : ℕ} (d : Fin n → ℕ) (a : Fin n →₀ ℕ) :
    ∑ S : Finset (Fin n), ((-1 : ℤ) ^ S.card *
        (if (∀ i ∈ S, d i ≤ a i) then (1 : ℤ) else 0))
      = if (∀ i : Fin n, a i < d i) then 1 else 0 := by
  classical
  set B : Finset (Fin n) := Finset.univ.filter (fun i => d i ≤ a i) with hB
  have key : ∀ S : Finset (Fin n), ((-1 : ℤ) ^ S.card *
      (if (∀ i ∈ S, d i ≤ a i) then (1 : ℤ) else 0)) =
        if S ∈ B.powerset then (-1 : ℤ) ^ S.card else 0 := by
    intro S
    have hiff : (∀ i ∈ S, d i ≤ a i) ↔ S ∈ B.powerset := by
      simp [hB, Finset.subset_iff]
    by_cases hS : S ∈ B.powerset
    · rw [if_pos (hiff.2 hS), if_pos hS, mul_one]
    · have : ¬ (∀ i ∈ S, d i ≤ a i) := fun H => hS (hiff.1 H)
      rw [if_neg this, if_neg hS, mul_zero]
  simp only [key]
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter (fun S => S ∈ B.powerset) = B.powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hf, Finset.sum_powerset_neg_one_pow_card]
  have hB0 : B = ∅ ↔ ∀ i : Fin n, a i < d i := by
    rw [hB, Finset.filter_eq_empty_iff]
    simp only [Finset.mem_univ, forall_true_left, not_le]
  by_cases hh : B = ∅
  · rw [if_pos hh, if_pos (hB0.1 hh)]
  · rw [if_neg hh, if_neg (fun H => hh (hB0.2 H))]

lemma sum_card_F {n : ℕ} (d : Fin n → ℕ) (j : ℕ) :
    ∑ S : Finset (Fin n), ((-1 : ℤ) ^ S.card *
      (((Dfin n j).filter (fun a => ∀ i ∈ S, d i ≤ a i)).card : ℤ)) =
    (((Dfin n j).filter (fun a => ∀ i : Fin n, a i < d i)).card : ℤ) := by
  classical
  have c : ∀ (p : (Fin n →₀ ℕ) → Prop) [DecidablePred p],
      (((Dfin n j).filter p).card : ℤ) = ∑ a ∈ Dfin n j, if p a then (1 : ℤ) else 0 := by
    intro p _
    rw [Finset.sum_boole]
  simp only [c, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact inner d a

lemma coeffE_eq {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ) (j : ℕ) :
    coeffE n d j = (box n d j : ℤ) := by
  change coeffE n d j = (((Dfin n j).filter (fun a => ∀ i, a i < d i)).card : ℤ)
  unfold coeffE
  rw [← sum_card_F d j]
  apply Finset.sum_congr rfl
  intro S _
  rw [card_F hn d j S]

lemma last_out {n : ℕ} (T : Finset (Fin n)) : Fin.last n ∉ T.map Fin.castSuccEmb := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  exact (Fin.castSucc_lt_last i).ne hi

lemma sum_last {n : ℕ} (f : Finset (Fin (n + 1)) → ℤ) :
    ∑ S, f S = (∑ T : Finset (Fin n), f (T.map Fin.castSuccEmb)) +
      ∑ T : Finset (Fin n), f (insert (Fin.last n) (T.map Fin.castSuccEmb)) := by
  let e : Finset (Fin n) ↪ Finset (Fin (n + 1)) :=
    ⟨Finset.map Fin.castSuccEmb, Finset.map_injective _⟩
  have h : ((univ : Finset (Fin n)).map Fin.castSuccEmb).powerset = univ.map e := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro S hS
      obtain ⟨T, _, rfl⟩ := Finset.mem_map.mp hS
      exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.subset_univ T))
    · rw [Finset.card_powerset, Finset.card_map, Finset.card_map,
        ← Finset.card_powerset, Finset.powerset_univ]
  rw [← Finset.powerset_univ, Fin.univ_castSuccEmb, Finset.cons_eq_insert,
    Finset.sum_powerset_insert (last_out _), h, Finset.sum_map, Finset.sum_map]
  rfl

theorem coeffLaw : CoeffLaw := by
  intro n d hn j
  rw [← coeffE_eq hn, ← coeffE_eq hn, sub_eq_add_neg]
  unfold coeffE
  rw [sum_last]
  simp only [Finset.card_insert_of_notMem (last_out _), Finset.sum_insert (last_out _),
    Finset.card_map, Finset.sum_map, Fin.castSuccEmb_apply]
  refine congrArg₂ (· + ·) rfl ?_
  by_cases h : d (Fin.last n) ≤ j
  · rw [if_pos h, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro T _
    rw [pow_succ, mul_neg_one, neg_mul, Nat.sub_add_eq]
    have he : d (Fin.last n) + (∑ i ∈ T, d i.castSucc) ≤ j ↔
        (∑ i ∈ T, d i.castSucc) ≤ j - d (Fin.last n) := by omega
    simp only [he]
  · rw [if_neg h, neg_zero]
    apply Finset.sum_eq_zero
    intro T _
    rw [if_neg (show ¬d (Fin.last n) + (∑ i ∈ T, d i.castSucc) ≤ j by omega), mul_zero]

end Frob.Count
end

section
namespace Frob.Dim

open MvPolynomial Module
open OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms

noncomputable section

variable {n : ℕ}

private abbrev H (n j : ℕ) := homogeneousSubmodule (Fin n) ℂ j
private abbrev P (a : Fin n → ℕ) := (powIdeal n a).restrictScalars ℂ
private abbrev first (d : Fin (n + 1) → ℕ) (i : Fin n) := d i.castSucc
private abbrev e (d : Fin (n + 1) → ℕ) := d (Fin.last n)
private abbrev slice (d : Fin (n + 1) → ℕ) (j : ℕ) :=
  (Ideal.span (Set.range (forms n d))).restrictScalars ℂ ⊓ H n j
private abbrev extra (d : Fin (n + 1) → ℕ) (j : ℕ) :=
  (slice d j).map (P (first d)).mkQ
private abbrev mult (a : Fin n → ℕ) (k : ℕ) :=
  (P a).mkQ.comp (LinearMap.mulLeft ℂ (ell n ^ k))

private lemma finiteH (n j : ℕ) : FiniteDimensional ℂ (H n j) :=
  Module.Finite.of_fg (homogeneousSubmodule_fg (Fin n) ℂ j)

private lemma pow_rank (hP : PowLaw) (a : Fin n → ℕ) (j : ℕ) :
    finrank ℂ (H n j) = finrank ℂ ↥(P a ⊓ H n j) + box n a j :=
  hP n a j

private lemma ell_hom (n k : ℕ) : (ell n ^ k).IsHomogeneous k := by
  have h : (ell n).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X ℂ i
  simpa only [one_mul] using h.pow k

-- Extract the coefficient multiplying a homogeneous generator in degree j.
private lemma component_mul {f : MvPolynomial (Fin n) ℂ} {b : ℕ}
    (hf : f.IsHomogeneous b) (j : ℕ) (r : MvPolynomial (Fin n) ℂ) :
    ∃ q, q.IsHomogeneous (j - b) ∧ (j < b → q = 0) ∧
      homogeneousComponent j (r * f) = f * q := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    have hu := isHomogeneous_monomial c (rfl : u.degree = u.degree)
    rw [homogeneousComponent_of_mem (hu.mul hf)]
    by_cases h : j = u.degree + b
    · refine ⟨monomial u c, ?_, fun hj => by omega, ?_⟩
      · rwa [show j - b = u.degree by omega]
      · rw [if_pos h, mul_comm]
    · exact ⟨0, (H n (j - b)).zero_mem, fun _ => rfl, by rw [if_neg h, mul_zero]⟩
  | add r s hr hs =>
    obtain ⟨q, hq, hq0, hqr⟩ := hr
    obtain ⟨p, hp, hp0, hps⟩ := hs
    refine ⟨q + p, hq.add hp, fun hj => by rw [hq0 hj, hp0 hj, zero_add], ?_⟩
    rw [add_mul, map_add, hqr, hps, mul_add]

private lemma decompose {d : Fin (n + 1) → ℕ} {j : ℕ}
    {p : MvPolynomial (Fin n) ℂ} (hp : p ∈ slice d j) :
    ∃ q ∈ H n (j - e d), (j < e d → q = 0) ∧
      p - ell n ^ e d * q ∈ powIdeal n (first d) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show p ∈ Ideal.span (Set.range (forms n d)) from hp.1)
  have h := congrArg (homogeneousComponent j) hc
  rw [Fin.sum_univ_castSucc, map_add, map_sum, homogeneousComponent_eq_self hp.2] at h
  simp only [forms, Fin.lastCases_castSucc, Fin.lastCases_last] at h
  obtain ⟨q, hq, hq0, hq'⟩ := component_mul (ell_hom n (e d)) j (c (Fin.last n))
  refine ⟨q, hq, hq0, ?_⟩
  rw [hq'] at h
  rw [← h, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨r, _, _, hr⟩ :=
    component_mul (isHomogeneous_X_pow i (d i.castSucc)) j (c i.castSucc)
  rw [hr]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

-- Rank-nullity for an ambient map restricted to a finite subspace.
private lemma rank_nullity {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (S : Submodule ℂ V) [FiniteDimensional ℂ S]
    (f : V →ₗ[ℂ] W) :
    finrank ℂ (S.map f) + finrank ℂ ↥(f.ker ⊓ S) = finrank ℂ S := by
  have h := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_eq,
    Submodule.range_subtype, inf_comm] at h
  exact h

private lemma hilbert_extra (hP : PowLaw) (d : Fin (n + 1) → ℕ) (j : ℕ) :
    hilbertFn (forms n d) j = (box n (first d) j : ℤ) - finrank ℂ (extra d j) ∧
      finrank ℂ (extra d j) ≤ box n (first d) j := by
  let _ := finiteH n j
  have hle : P (first d) ≤ (Ideal.span (Set.range (forms n d))).restrictScalars ℂ := by
    suffices powIdeal n (first d) ≤ Ideal.span (Set.range (forms n d)) from
      fun _ hx => this hx
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨i.castSucc, by rw [forms, Fin.lastCases_castSucc]⟩
  have h := rank_nullity (slice d j) (P (first d)).mkQ
  rw [Submodule.ker_mkQ, show P (first d) ⊓ slice d j = P (first d) ⊓ H n j from
    (inf_assoc _ _ _).symm.trans (congrArg (· ⊓ H n j) (inf_eq_left.mpr hle))] at h
  have hu : finrank ℂ (slice d j) ≤ finrank ℂ (H n j) := Submodule.finrank_mono inf_le_right
  have hb := pow_rank hP (first d) j
  change (finrank ℂ (H n j) : ℤ) - finrank ℂ (slice d j) = _ ∧ _
  unfold extra
  omega

private lemma mult_rank (hL : LefschetzLaw) (hP : PowLaw)
    (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) (i k : ℕ) :
    finrank ℂ ((H n i).map (mult a k)) ≤ box n a i ∧
    (2 * i + k ≤ top n a → finrank ℂ ((H n i).map (mult a k)) = box n a i) := by
  let _ := finiteH n i
  have h := rank_nullity (H n i) (mult a k)
  have hb := pow_rank hP a i
  have hm (p : MvPolynomial (Fin n) ℂ) :
      p ∈ (mult a k).ker ↔ ell n ^ k * p ∈ powIdeal n a := by
    rw [LinearMap.mem_ker, mult, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  have hle : P a ⊓ H n i ≤ (mult a k).ker ⊓ H n i :=
    fun p hp => ⟨(hm p).mpr (Ideal.mul_mem_left _ _ hp.1), hp.2⟩
  constructor
  · have hl := Submodule.finrank_mono hle
    omega
  · intro hi
    have he : (mult a k).ker ⊓ H n i = P a ⊓ H n i :=
      le_antisymm (fun p hp => ⟨hL n a ha i k p hp.2 hi ((hm p).mp hp.1), hp.2⟩) hle
    rw [he] at h
    omega

private lemma extra_le (d : Fin (n + 1) → ℕ) (j : ℕ) :
    extra d j ≤ (H n (j - e d)).map (mult (first d) (e d)) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, _, h⟩ := decompose hp
  refine ⟨q, hq, ?_⟩
  symm
  exact (Submodule.Quotient.eq (P (first d))).mpr h

private lemma extra_zero (d : Fin (n + 1) → ℕ) (j : ℕ) (hj : j < e d) :
    extra d j = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, _, hq, h⟩ := decompose hp
  rw [hq hj, mul_zero, sub_zero] at h
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact h

-- Each higher power contributes its whole image to the same degree of the ideal.
private lemma mult_le_extra (d : Fin (n + 1) → ℕ) (i k j : ℕ)
    (hij : k + i = j) (hk : e d ≤ k) :
    (H n i).map (mult (first d) k) ≤ extra d j := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨ell n ^ k * p, ⟨?_, ?_⟩, rfl⟩
  · have he : ell n ^ e d ∈ Ideal.span (Set.range (forms n d)) :=
      Ideal.subset_span ⟨Fin.last n, by rw [forms, Fin.lastCases_last]⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ he)
  · rw [← hij]
    exact (ell_hom n k).mul hp

theorem dimLaw (hL : LefschetzLaw) (hS : SymmLaw) (hP : PowLaw) : DimLaw := by
  intro n d hd j
  have ha : ∀ i, 1 ≤ first d i := fun i => hd i.castSucc
  obtain ⟨hf, hu⟩ := hilbert_extra hP d j
  rw [hf]
  change _ = max 0 ((box n (first d) j : ℤ) -
    if e d ≤ j then (box n (first d) (j - e d) : ℤ) else 0)
  by_cases he : e d ≤ j
  · rw [if_pos he]
    let _ := finiteH n j
    let _ := finiteH n (j - e d)
    obtain ⟨hb, hl⟩ := mult_rank hL hP (first d) ha (j - e d) (e d)
    have hbound := (Submodule.finrank_mono (extra_le d j)).trans hb
    by_cases hlow : 2 * (j - e d) + e d ≤ top n (first d)
    · have hge := Submodule.finrank_mono
        (mult_le_extra d (j - e d) (e d) j (by omega) le_rfl)
      rw [hl hlow] at hge
      omega
    · obtain ⟨hs, hz⟩ := hS n (first d) ha
      by_cases hj : j ≤ top n (first d)
      · let i := top n (first d) - j
        have hi : 2 * i + (j - i) ≤ top n (first d) := by unfold i; omega
        have hge := Submodule.finrank_mono
          (mult_le_extra d i (j - i) j (by unfold i; omega) (by unfold i; omega))
        rw [(mult_rank hL hP (first d) ha i (j - i)).2 hi, ← hs j hj] at hge
        omega
      · have := hz j (by omega)
        omega
  · rw [if_neg he, extra_zero d j (by omega), finrank_bot]
    omega

end

end Frob.Dim
end

section
namespace Frob.Final

open MvPolynomial OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms

lemma forms_homogeneous (n : ℕ) (d : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    (forms n d i).IsHomogeneous (d i) := by
  cases i using Fin.lastCases
  · rw [forms, Fin.lastCases_last]
    have h : (ell n).IsHomogeneous 1 :=
      IsHomogeneous.sum Finset.univ X 1 (fun k _ => isHomogeneous_X ℂ k)
    simpa only [one_mul] using h.pow (d (Fin.last n))
  · rw [forms, Fin.lastCases_castSucc]
    exact isHomogeneous_X_pow _ _

lemma hilbert_zero_iff {n r : ℕ} (f : Fin r → MvPolynomial (Fin n) ℂ) (i : ℕ) :
    hilbertFn f i = 0 ↔
      homogeneousSubmodule (Fin n) ℂ i ≤ (Ideal.span (Set.range f)).restrictScalars ℂ := by
  let _ : Module.Finite ℂ (homogeneousSubmodule (Fin n) ℂ i) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin n) ℂ i)
  unfold hilbertFn
  rw [sub_eq_zero, Int.ofNat_inj]
  constructor
  · intro he
    exact inf_eq_right.mp (Submodule.eq_of_le_of_finrank_eq inf_le_right he.symm)
  · intro h
    rw [inf_eq_right.mpr h]

lemma hilbert_zero_of_le {n r i j : ℕ} (f : Fin r → MvPolynomial (Fin n) ℂ)
    (hij : i ≤ j) (hi : hilbertFn f i = 0) : hilbertFn f j = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have h := (hilbert_zero_iff f i).mp hi
  apply (hilbert_zero_iff f _).mpr
  rw [Nat.add_comm i k, ← homogeneousSubmodule_one_pow, pow_add,
    homogeneousSubmodule_one_pow ℂ i]
  apply Submodule.mul_le.mpr
  intro p _ q hq
  exact (Ideal.span (Set.range f)).mul_mem_left p (h hq)

theorem stanleyLaw (hC : CoeffLaw) (hD : DimLaw) : StanleyLaw := by
  intro n d hn hd
  refine ⟨forms n d, forms_homogeneous n d, ?_⟩
  have hh (i : ℕ) : hilbertFn (forms n d) i = max 0 (coeffE n d i) := by
    rw [hC n d hn i]
    exact hD n d hd i
  intro j
  unfold expected
  by_cases hall : ∀ i ≤ j, 0 < coeffE n d i
  · rw [if_pos hall, hh, max_eq_right (hall j le_rfl).le]
  · rw [if_neg hall]
    obtain ⟨i, hi⟩ := not_forall.mp hall
    obtain ⟨hij, hnp⟩ := not_forall.mp hi
    apply hilbert_zero_of_le _ hij
    rw [hh, max_eq_left (le_of_not_gt hnp)]

end Frob.Final
end

/-- Froberg's conjecture for one more form than variables. -/
theorem OMA.solution : OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R2_H2_R1_H2_R1.H1 :=
  Frob.Final.stanleyLaw Frob.Count.coeffLaw
    (Frob.Dim.dimLaw Frob.Lef.lefschetzLaw Frob.Count.symmLaw Frob.Count.powLaw)
