import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# Finite extraction and a linear system with base locus
Credit: @Zihanbubu. The hypotheses separate finite-dimensional homology,
replacement of supported generators, and a Bertini problem with base locus.
H2 is motivated by smoothing below the middle dimension (Kollár and
Voisin, arXiv:2311.04714) and the conormal equations of a smooth
subvariety. The rank certificate is an extra requirement here.
H3 only concerns the linear system and does not mention homology.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
open OMA.S_wp_hodge_conjecture Set Module Submodule

def H1 : Prop :=
  let B := fun n (T : Set (HSpace n)) j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let C := fun n X j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ Z ⊆ X, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  ∀ n d X, SmoothProj n d X → ∀ k, FiniteDimensional ℚ ↥((C n X k).map (B n X k).mkQ)

def H2 : Prop :=
  let B := fun n (T : Set (HSpace n)) j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let C := fun n X j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ Z ⊆ X, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let good := fun n d (X W : Set (HSpace n)) =>
    ∃ (r m : ℕ) (F : Fin (r+1) → MvPolynomial (Fin (n+1)) ℂ),
    (∀ i, (F i).IsHomogeneous (m+1)) ∧
    (∀ x ∈ W, ∃ z, z ≠ 0 ∧ projPt z = x ∧ ∀ i, MvPolynomial.eval z (F i) = 0) ∧
    (∀ (U : Set (HChartSpace (d+2))) (g : HChartSpace (d+2) → HChartSpace (n+1)),
      HolLiftInto X U g → ∀ u ∈ U, Function.Injective (fderiv ℝ (projPt ∘ g) u) →
      let p := fun t i => MvPolynomial.eval (g t) (F i)
      let D := fderiv ℂ p u
      (p u ≠ 0 → Function.Injective (fun w : ℂ × HChartSpace (d+2) => w.1 • p u + D w.2)) ∧
      (p u = 0 → ∃ c : ℕ, d+2 < 2*c ∧ ∃ L : HChartSpace (r+1) →L[ℂ] HChartSpace c,
        Function.Surjective (L.comp D)))
  ∀ n d X, SmoothProj n (d+2) X → ∀ k, 2*(k+1) ≤ d →
    C n X (k+1) ≤ B n X (k+1) ⊔ span ℚ {c : Chain (2*(k+1)) (HSpace n) |
      ∃ W ⊆ X, SmallSupport n (k+1) W ∧ ChainIn W c ∧ IsCycle c ∧ good n d X W}

def H3 : Prop :=
  ∀ n d X, SmoothProj n (d+2) X →
  ∀ W ⊆ X, ∀ (r m : ℕ) (F : Fin (r+1) → MvPolynomial (Fin (n+1)) ℂ),
  (∀ i, (F i).IsHomogeneous (m+1)) →
  (∀ x ∈ W, ∃ z, z ≠ 0 ∧ projPt z = x ∧ ∀ i, MvPolynomial.eval z (F i) = 0) →
  (∀ (U : Set (HChartSpace (d+2))) (g : HChartSpace (d+2) → HChartSpace (n+1)),
    HolLiftInto X U g → ∀ u ∈ U, Function.Injective (fderiv ℝ (projPt ∘ g) u) →
    let p := fun t i => MvPolynomial.eval (g t) (F i)
    let D := fderiv ℂ p u
    (p u ≠ 0 → Function.Injective (fun w : ℂ × HChartSpace (d+2) => w.1 • p u + D w.2)) ∧
    (p u = 0 → ∃ c : ℕ, d+2 < 2*c ∧ ∃ L : HChartSpace (r+1) →L[ℂ] HChartSpace c,
      Function.Surjective (L.comp D))) →
  ∃ Z ⊆ X, SmoothProj n (d+1) Z ∧ W ⊆ Z


lemma finite_extract {E : Type} [AddCommGroup E] [Module ℚ E]
    (A B : Submodule ℚ E) (T : Set E)
    (fin : FiniteDimensional ℚ ↥(A.map B.mkQ))
    (inside : T ⊆ A) (gen : A ≤ B ⊔ span ℚ T) :
    ∃ (m : ℕ) (u : Fin m → E), (∀ i, u i ∈ T) ∧ A ≤ B ⊔ span ℚ (Set.range u) := by
  classical
  have eq : A.map B.mkQ = span ℚ (B.mkQ '' T) := by
    apply le_antisymm
    · have h := Submodule.map_mono (f:=B.mkQ) gen
      rwa [Submodule.map_sup,Submodule.mkQ_map_self,bot_sup_eq,Submodule.map_span] at h
    · rw [← Submodule.map_span]
      exact Submodule.map_mono (Submodule.span_le.mpr inside)
  have fg := Module.Finite.iff_fg.mp fin
  rw [eq] at fg
  obtain ⟨s,sub,hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp fg
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (by simp)).symm
  choose u hu eu using fun i => sub (e i).property
  refine ⟨s.card,u,hu,?_⟩
  have sub' : (s : Set (E ⧸ B)) ⊆ B.mkQ '' Set.range u := by
    intro z hz
    obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
    exact ⟨u i,⟨i,rfl⟩,(eu i).trans (congrArg Subtype.val hi)⟩
  have bound : A.map B.mkQ ≤ (span ℚ (Set.range u)).map B.mkQ := by
    rw [eq,hs,Submodule.map_span]
    exact Submodule.span_mono sub'
  intro x hx
  obtain ⟨y,hy,he⟩ := bound (show B.mkQ x ∈ A.map B.mkQ from ⟨x,hx,rfl⟩)
  have b : x-y ∈ B := (Submodule.Quotient.eq _).mp he.symm
  exact Submodule.mem_sup.mpr ⟨_,b,y,hy,sub_add_cancel _ _⟩



set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro fin smooth_gen contain
  unfold OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1
  intro B C n d X sm k h
  let good := fun n d (X W : Set (HSpace n)) =>
    ∃ (r m : ℕ) (F : Fin (r+1) → MvPolynomial (Fin (n+1)) ℂ),
    (∀ i, (F i).IsHomogeneous (m+1)) ∧
    (∀ x ∈ W, ∃ z, z ≠ 0 ∧ projPt z = x ∧ ∀ i, MvPolynomial.eval z (F i) = 0) ∧
    (∀ (U : Set (HChartSpace (d+2))) (g : HChartSpace (d+2) → HChartSpace (n+1)),
      HolLiftInto X U g → ∀ u ∈ U, Function.Injective (fderiv ℝ (projPt ∘ g) u) →
      let p := fun t i => MvPolynomial.eval (g t) (F i)
      let D := fderiv ℂ p u
      (p u ≠ 0 → Function.Injective (fun w : ℂ × HChartSpace (d+2) => w.1 • p u + D w.2)) ∧
      (p u = 0 → ∃ c : ℕ, d+2 < 2*c ∧ ∃ L : HChartSpace (r+1) →L[ℂ] HChartSpace c,
        Function.Surjective (L.comp D)))
  let T := {c : Chain (2*(k+1)) (HSpace n) |
    ∃ W ⊆ X, SmallSupport n (k+1) W ∧ ChainIn W c ∧ IsCycle c ∧ good n d X W}
  have sub : T ⊆ C n X (k+1) := by
    rintro a ⟨W,i,s,c,z,_⟩
    exact Submodule.subset_span ⟨W,i,s,c,z⟩
  obtain ⟨m,u,hu,gen⟩ := finite_extract _ _ T (fin n _ X sm (k+1)) sub (smooth_gen n d X sm k h)
  have each (i : Fin m) :
      ∃ Z ⊆ X, SmoothProj n (d+1) Z ∧ ∃ W ⊆ Z,
        SmallSupport n (k+1) W ∧ ChainIn W (u i) ∧ IsCycle (u i) := by
    obtain ⟨W,inc,s,c,z,r,p,F,hf,van,reg⟩ := hu i
    obtain ⟨Z,iZ,sZ,jZ⟩ := contain n d X sm W inc r p F hf van reg
    exact ⟨Z,iZ,sZ,W,jZ,s,c,z⟩
  choose Z subZ smoothU using each
  choose U subU mem using fun i => (smoothU i).2
  refine ⟨m,Z,U,fun i => ⟨subZ i,(smoothU i).1,subU i,(mem i).1⟩,le_trans gen ?_⟩
  refine sup_le_sup le_rfl ?_
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i,(mem i).2⟩



end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
