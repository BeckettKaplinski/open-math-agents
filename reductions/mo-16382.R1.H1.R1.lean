import OMAReductions.R_mo_16382_R1

-- Reduction mo-16382.R1.H1.R1 of step mo-16382.R1.H1
-- Credit: @qixingyiguan

namespace OMA.R_mo_16382_R1_H1_R1
open OMA.S_mo_16382

variable {P L M : Type} [LieRing P] [LieAlgebra ℂ P]
  [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]

/-- Construct a common graded presentation (before taking the maximal
ideal disjoint from the Cartan). No comparison of kernels is assumed. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), IsGCM A →
    ∃ (P : Type) (_ : LieRing P) (_ : LieAlgebra ℂ P) (h : P), (Submodule.span ℂ {x : P | ∃ t : ℂ, ⁅h, x⁆ = t • x} = ⊤) ∧
      ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L], IsKacMoody A L →
        ∃ f : P →ₗ⁅ℂ⁆ L, (Function.Surjective f ∧
        (∀ c, ⁅h, c⁆ = 0 → f c = 0 → c = 0) ∧
        ∀ I : LieIdeal ℂ L, (∀ c, ⁅h, c⁆ = 0 → f c ∈ I → f c = 0) → I = ⊥)

/-- Projection to weight zero preserves ideals. No finite dimensionality. -/
def H2 : Prop :=
  ∀ (P : Type) [LieRing P] [LieAlgebra ℂ P] (h : P), (Submodule.span ℂ {x : P | ∃ t : ℂ, ⁅h, x⁆ = t • x} = ⊤) →
    ∃ p : P →ₗ[ℂ] P, (∀ x, ⁅h, p x⁆ = 0) ∧ (∀ c, ⁅h, c⁆ = 0 → p c = c) ∧
      ∀ I : LieIdeal ℂ P, ∀ x ∈ I, p x ∈ I

lemma compareKernels (proj : H2) (h : P) (hw : (Submodule.span ℂ {x : P | ∃ t : ℂ, ⁅h, x⁆ = t • x} = ⊤))
    (f : P →ₗ⁅ℂ⁆ L) (g : P →ₗ⁅ℂ⁆ M) (hf : (Function.Surjective f ∧
        (∀ c, ⁅h, c⁆ = 0 → f c = 0 → c = 0) ∧
        ∀ I : LieIdeal ℂ L, (∀ c, ⁅h, c⁆ = 0 → f c ∈ I → f c = 0) → I = ⊥)) (hg : (Function.Surjective g ∧
        (∀ c, ⁅h, c⁆ = 0 → g c = 0 → c = 0) ∧
        ∀ I : LieIdeal ℂ M, (∀ c, ⁅h, c⁆ = 0 → g c ∈ I → g c = 0) → I = ⊥)) :
    g.ker ≤ f.ker := by
  obtain ⟨p, hz, fixp, stable⟩ := proj P h hw
  apply LieIdeal.map_eq_bot_iff.mp
  apply hf.2.2
  intro c hc mem
  obtain ⟨x, eq⟩ := LieIdeal.mem_map_of_surjective hf.1 mem
  have hk : (x : P) - c ∈ f.ker := LieHom.mem_ker.mpr (by rw [map_sub, eq, sub_self])
  have hx : p x = 0 :=
    hg.2.1 _ (hz _) (LieHom.mem_ker.mp (stable g.ker _ x.property))
  have hd : p ((x : P) - c) = 0 :=
    hf.2.1 _ (hz _) (LieHom.mem_ker.mp (stable f.ker _ hk))
  rw [map_sub, hx, fixp c hc, zero_sub, neg_eq_zero] at hd
  rw [hd, map_zero]

lemma quotientIso (f : P →ₗ⁅ℂ⁆ L) (hf : Function.Surjective f) :
    Nonempty ((P ⧸ f.ker) ≃ₗ⁅ℂ⁆ L) := by
  have e : Nonempty ((P ⧸ f.ker) ≃ₗ⁅ℂ⁆ f.range) := ⟨f.quotKerEquivRange⟩
  rw [f.range_eq_top.mpr hf] at e
  exact ⟨e.some.trans LieSubalgebra.topEquiv⟩

theorem main : H1 → H2 → OMA.R_mo_16382_R1.H1 := by
  intro pres proj n A ha L M _ _ _ _ hl hm
  obtain ⟨P, ringP, algP, h, hw, covers⟩ := pres n A ha
  obtain ⟨f, hf⟩ := covers L hl
  obtain ⟨g, hg⟩ := covers M hm
  have eq := le_antisymm (compareKernels proj h hw g f hg hf)
    (compareKernels proj h hw f g hf hg)
  have e := quotientIso f hf.1
  rw [eq] at e
  exact ⟨e.some.symm.trans (quotientIso g hg.1).some⟩

end OMA.R_mo_16382_R1_H1_R1
