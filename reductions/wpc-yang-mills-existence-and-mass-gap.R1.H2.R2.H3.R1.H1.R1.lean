import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H3_R1
import Mathlib
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

-- Credit: @vince-gonzalez

/-!
# The curvature field content is a count of fields

The field content step asks for coordinates on the curvature jets, for the spaces of admissible
polynomials, and for linear equivalences of these spaces with the fields of each dimension.

* `H1` such coordinates exist for every gauge group;
* `H2` for given coordinates there is a hierarchy whose field spaces have the dimensions of the
  spaces of admissible polynomials.

The admissible polynomials of weight at most `d` form a subspace, and it has finite dimension.
So equal dimensions give the equivalences. The remaining step `H2` is an equation of numbers for
each `d`, on top of the properties which the hierarchy has in the hypothesis.
-/

noncomputable section
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H3_R1_H1_R1

/-- Every gauge group has coordinates on its curvature jets. -/
def H1 : Prop := ∀ g : GaugeGroup, Nonempty (Maxwell.Coordinates g)

/-- There is a hierarchy with as many fields of each dimension as there are independent
admissible polynomials. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (B : Maxwell.Coordinates g), 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧ ∃ T : Hierarchy C, T.Properties order) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧
        ∀ d, Module.finrank ℂ (T.Field d) = Module.finrank ℂ (Submodule.span ℂ {p | B.Admissible d p})

/-- The admissible polynomials form a subspace. -/
lemma mem_span {g : GaugeGroup} (B : Maxwell.Coordinates g) (d : ℕ) (p : B.Pol) :
    p ∈ Submodule.span ℂ {p | B.Admissible d p} ↔ B.Admissible d p := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem p h => exact h
  | zero => exact ⟨Submodule.zero_mem _, fun _ _ => by rw [map_zero, map_zero]⟩
  | add p q _ _ hp hq => exact ⟨Submodule.add_mem _ hp.1 hq.1, fun u A => by rw [map_add, map_add, hp.2 u A, hq.2 u A]⟩
  | smul c p _ hp => exact ⟨Submodule.smul_mem _ c hp.1, fun u A => by rw [map_smul, map_smul, hp.2 u A]⟩

lemma keys_finite {g : GaugeGroup} (B : Maxwell.Coordinates g) (d : ℕ) : {i : B.Key | i.1 + 2 ≤ d}.Finite := by
  have h : (⋃ j ∈ Finset.range (d + 1), Set.range fun k : Fin (B.rank j) => (⟨j, k⟩ : B.Key)).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun j _ => Set.finite_range _
  refine h.subset fun i hi => ?_
  simp only [Set.mem_iUnion]
  exact ⟨i.1, Finset.mem_range.2 (by have : i.1 + 2 ≤ d := hi; omega), i.2, rfl⟩

lemma weights_finite {g : GaugeGroup} (B : Maxwell.Coordinates g) (d : ℕ) :
    {s : B.Key →₀ ℕ | Finsupp.weight (fun i : B.Key => i.1 + 2) s ≤ d}.Finite := by
  classical
  refine (Finset.finite_toSet ((keys_finite B d).toFinset.finsupp fun _ => Finset.range (d + 1))).subset fun s hs => ?_
  have h : ∀ i ∈ s.support, s i * (i.1 + 2) ≤ d := fun i hi => by
    refine le_trans ?_ hs
    rw [Finsupp.weight_apply, Finsupp.sum]
    exact Finset.single_le_sum (f := fun i => s i • (i.1 + 2)) (fun _ _ => Nat.zero_le _) hi
  have h1 : ∀ i ∈ s.support, 1 ≤ s i := fun i hi => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  refine Finset.mem_coe.2 (Finset.mem_finsupp_iff.2 ⟨fun i hi => ?_, fun i hi => ?_⟩)
  · exact (Set.Finite.mem_toFinset _).2 ((Nat.le_mul_of_pos_left _ (h1 i hi)).trans (h i hi))
  · by_cases h0 : s i = 0
    · rw [h0]; exact Finset.mem_range.2 (Nat.succ_pos _)
    · have := h i (Finsupp.mem_support_iff.2 h0)
      exact Finset.mem_range.2 (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ (by omega)).trans this))

lemma content_finite {g : GaugeGroup} (B : Maxwell.Coordinates g) (d : ℕ) : FiniteDimensional ℂ (Submodule.span ℂ {p | B.Admissible d p}) := by
  classical
  have hf := weights_finite B d
  let S : Submodule ℂ B.Pol := Submodule.span ℂ ((fun s => MvPolynomial.monomial s (1 : ℂ)) '' {s : B.Key →₀ ℕ | Finsupp.weight (fun i : B.Key => i.1 + 2) s ≤ d})
  haveI : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (hf.image _)
  have h : Submodule.span ℂ {p | B.Admissible d p} ≤ S := Submodule.span_le.2 fun p hp => by
    refine SetLike.mem_coe.2 ?_
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    have h1 : MvPolynomial.monomial s (p.coeff s) = p.coeff s • MvPolynomial.monomial s (1 : ℂ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, ((MvPolynomial.mem_restrictSupport_iff ℂ).1 hp.1) (Finset.mem_coe.2 hs), rfl⟩)
  exact Submodule.finiteDimensional_of_le h

/-- Coordinates and the count of the fields give the curvature field content. -/
theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H3_R1.H1 := by
  intro h1 h2 g hn hs hT
  obtain ⟨B⟩ := h1 g
  obtain ⟨C, hC, o, ho, T, hP, hd⟩ := h2 g B hn hs hT
  refine ⟨C, hC, o, ho, T, hP, B, fun d => Submodule.span ℂ {p | B.Admissible d p}, mem_span B, fun d => ?_⟩
  haveI := content_finite B d
  exact ⟨LinearEquiv.ofFinrankEq _ _ (hd d).symm⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H3_R1_H1_R1
end
