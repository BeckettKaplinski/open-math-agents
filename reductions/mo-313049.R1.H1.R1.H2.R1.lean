import OMAReductions.R_mo_313049_R1_H1_R1
import Mathlib

/-!
# Split off the common integral line

The zero space is realized using an empty finite CW complex. In positive
dimension one may put both lattices in product form using a single
rational coordinate change. The remaining realization question uses
only a distinguished copy of the integers and the two residual lattices.
-/

namespace OMA.R_mo_313049_R1_H1_R1_H2_R1

open OMA.S_mo_313049 Topology

private theorem zero_case {V : Type} [AddCommGroup V] [Module ℚ V] [Subsingleton V]
    (H K : Submodule ℤ V) : Realizable H K := by
  let : TopologicalSpace Empty := ⊥
  let : CWComplex (Set.univ : Set Empty) :=
    CWComplex.mkFinite _ (fun _ => Empty) (fun _ i => nomatch i)
      (Filter.Eventually.of_forall fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ i => nomatch i) (fun _ i => nomatch i) (fun _ i => nomatch i)
      (by intro a; exact a.2.elim) (fun _ i => nomatch i)
      (by ext x; exact x.elim)
  have fin : CWComplex.Finite (Set.univ : Set Empty) := by
    apply CWComplex.finite_of_finite_cells
    change Finite (Σ _ : ℕ, Empty)
    exact Finite.of_injective (fun a => a.2) (fun {a} => a.2.elim)
  have void {d : ℕ} (s : Simplex (Empty × Circle) d) : False :=
    (s (Classical.choice inferInstance)).1.elim
  have coho {d : ℕ} (a b : Cochain (Empty × Circle) ℚ d) : Cohomologous a b := by
    cases d with
    | zero => exact show a = b from funext fun s => (void s).elim
    | succ d => exact ⟨0, funext fun s => (void s).elim⟩
  refine ⟨Empty, inferInstance, ⟨by intro x; exact x.elim⟩, inferInstance, fin, 0, ?_, ?_, ?_, ?_⟩
  · intro v k
    funext s
    exact (void s).elim
  · intro c _
    refine ⟨0, ?_, fun _ _ => Subsingleton.elim _ _⟩
    intro k
    exact coho _ _
  · intro v
    constructor
    · intro _ k
      refine ⟨0, ?_, ?_⟩
      · funext s; exact (void s).elim
      · exact coho _ _
    · intro _
      rw [Subsingleton.elim v 0]
      exact H.zero_mem
  · ext v
    rw [Subsingleton.elim v 0]
    exact iff_of_true K.zero_mem (Submodule.zero_mem _)

private theorem pullback {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (H K : Submodule ℤ V) (e : V ≃ₗ[ℚ] W)
    (h : Realizable (H.map (e.toLinearMap.restrictScalars ℤ))
      (K.map (e.toLinearMap.restrictScalars ℤ))) : Realizable H K := by
  obtain ⟨X,t,sep,cw,fin,g,coc,rep,intg,bun⟩ := h
  refine ⟨X,t,sep,cw,fin,g.comp e.toLinearMap,fun v => coc (e v),?_,?_,?_⟩
  · intro c hc
    obtain ⟨w,hw,unique⟩ := rep c hc
    refine ⟨e.symm w, ?_, ?_⟩
    · change ∀ k, Cohomologous (c k) (g (e (e.symm w)) k)
      rw [e.apply_symm_apply]
      exact hw
    · intro v hv
      apply e.injective
      rw [e.apply_symm_apply]
      exact unique (e v) hv
  · intro v
    change v ∈ H ↔ IsIntegralClass (g (e v))
    rw [← intg, Submodule.mem_map]
    constructor
    · exact fun hv => ⟨v,hv,rfl⟩
    · rintro ⟨u,hu,he⟩
      exact e.injective (show e u = e v from he) ▸ hu
  · apply Submodule.map_injective_of_injective
      (f := e.toLinearMap.restrictScalars ℤ) e.injective
    rw [bun, Submodule.map_span]
    congr 1
    ext w
    constructor
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      change IsBundleCharacter (g (e (e.symm w)))
      rwa [e.apply_symm_apply]
    · rintro ⟨v,hv,rfl⟩
      exact hv

/-- Simultaneously put the common summand in the first coordinate. -/
def H1 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (H K : Submodule ℤ V), FullLattice H → FullLattice K → CommonSummand H K →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W) (_ : FiniteDimensional ℚ W)
      (A B : Submodule ℤ W) (e : V ≃ₗ[ℚ] ℚ × W),
      FullLattice A ∧ FullLattice B ∧
      H.map (e.toLinearMap.restrictScalars ℤ) = (Submodule.span ℤ {(1 : ℚ)}).prod A ∧
      K.map (e.toLinearMap.restrictScalars ℤ) = (Submodule.span ℤ {(1 : ℚ)}).prod B

/-- Realization in product coordinates, with no compatibility assumptions on A and B. -/
def H2 : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (A B : Submodule ℤ W), FullLattice A → FullLattice B →
    Realizable ((Submodule.span ℤ {(1 : ℚ)}).prod A) ((Submodule.span ℤ {(1 : ℚ)}).prod B)

theorem main : H1 → H2 → OMA.R_mo_313049_R1_H1_R1.H2 := by
  intro splitPair normal V _ _ _ H K hH hK hs
  rcases hs with h|h
  · exact zero_case H K
  obtain ⟨W,add,modQ,fd,A,B,e,hA,hB,eqA,eqB⟩ := splitPair V H K hH hK h
  apply pullback H K e
  rw [eqA,eqB]
  exact normal W A B hA hB

end OMA.R_mo_313049_R1_H1_R1_H2_R1
