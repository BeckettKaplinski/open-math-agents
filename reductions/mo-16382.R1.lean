import OMAStatements.S_mo_16382

-- Reduction mo-16382.R1
-- Credit: @qixingyiguan

namespace OMA.R_mo_16382_R1
open OMA.S_mo_16382

/-- Uniqueness of the algebra for a fixed matrix. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), IsGCM A →
    ∀ (L L' : Type) [LieRing L] [LieAlgebra ℂ L] [LieRing L'] [LieAlgebra ℂ L'],
      IsKacMoody A L → IsKacMoody A L' → Nonempty (L ≃ₗ⁅ℂ⁆ L')

/-- Recover one pairing table inside the other, with arbitrary maps on
the two index sets. Neither map is assumed injective or surjective. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin m) (Fin m) ℤ),
    IsGCM A → IsGCM B →
    ∀ (L L' : Type) [LieRing L] [LieAlgebra ℂ L] [LieRing L'] [LieAlgebra ℂ L'],
      IsKacMoody A L → IsKacMoody B L' → (L ≃ₗ⁅ℂ⁆ L') →
        ∃ r s : Fin m → Fin n, ∀ i j, B i j = A (r i) (s j)

variable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin m) (Fin m) ℤ}

lemma synchronize (ha : IsGCM A) (hb : IsGCM B)
    (r s : Fin m → Fin n) (h : ∀ i j, B i j = A (r i) (s j)) :
    Function.Injective r ∧ ∀ i j, B i j = A (r i) (r j) := by
  have align (i : Fin m) : r i = s i := by
    by_contra ne
    have le := ha.2.1 _ _ ne
    rw [← h i i, hb.1 i] at le
    omega
  have same (i j) : B i j = A (r i) (r j) := (h i j).trans (by rw [align j])
  refine ⟨?_, same⟩
  intro i j eq
  by_contra ne
  have le := hb.2.1 i j ne
  rw [same i j, eq, ha.1] at le
  omega

lemma relabel (σ : Fin m ≃ Fin n) (h : ∀ i j, B i j = A (σ i) (σ j))
    {L : Type} [LieRing L] [LieAlgebra ℂ L] (hL : IsKacMoody A L) :
    IsKacMoody B L := by
  obtain ⟨H, α, c, e, f, ⟨hf, hd⟩, ha, hc, pair, comm, ef, he, hn, gen, ideal⟩ := hL
  refine ⟨H, α ∘ σ, c ∘ σ, e ∘ σ, f ∘ σ, ⟨hf, ?_⟩, ha.comp _ σ.injective,
    hc.comp _ σ.injective, ?_, comm, ?_, fun z i => he z (σ i),
    fun z i => hn z (σ i), ?_, ideal⟩
  · have hm : B.map (Int.cast : ℤ → ℂ) =
        Matrix.reindex σ.symm σ.symm (A.map (Int.cast : ℤ → ℂ)) := by
      ext i j
      change (B i j : ℂ) = (A (σ i) (σ j) : ℂ)
      rw [h]
    have mn : m = n := by simpa using Fintype.card_congr σ
    rw [hm, Matrix.rank_reindex, hd]
    exact congrArg (fun k : ℕ => 2 * k) mn.symm
  · intro i j
    rw [h]
    exact pair (σ i) (σ j)
  · intro i j
    simpa only [Function.comp_apply, σ.injective.eq_iff] using ef (σ i) (σ j)
  · rw [σ.surjective.range_comp e, σ.surjective.range_comp f]
    exact gen

theorem main : H1 → H2 → type_of% @OMA.S_mo_16382.main := by
  intro unique recover n m A B ha hb L L' _ _ _ _ hL hL'
  constructor
  · rintro ⟨iso⟩
    obtain ⟨r, s, h⟩ := recover n m A B ha hb L L' hL hL' iso
    obtain ⟨u, v, g⟩ := recover m n B A hb ha L' L hL' hL iso.symm
    obtain ⟨hr, same⟩ := synchronize ha hb r s h
    have hu := (synchronize hb ha u v g).1
    have bij := (Fintype.bijective_iff_injective_and_card r).mpr
      ⟨hr, le_antisymm (Fintype.card_le_of_injective r hr) (Fintype.card_le_of_injective u hu)⟩
    exact ⟨Equiv.ofBijective r bij, same⟩
  · rintro ⟨σ, h⟩
    exact unique m B hb L L' (relabel σ h hL) hL'

end OMA.R_mo_16382_R1
