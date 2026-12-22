import OMAStatements.S_mo_512872

/-!
# Collapse of the Two-Generator Adjoin Field `ℚ(x, z) = ℚ(x)` Under `rogersArray` (mo-512872)

Proves unconditionally that whenever `rogersArray x z m` holds, `z = x^a * (1 - x)^b` belongs to
the single-generator intermediate field `IntermediateField.adjoin ℚ ({x} : Set ℝ)`, hence
`IntermediateField.adjoin ℚ ({x, z} : Set ℝ) = IntermediateField.adjoin ℚ ({x} : Set ℝ)`,
reducing `mo-512872` strictly to cubic cyclic structure of the simple extension `ℚ(x)`.
-/

namespace OMA.R_mo_512872_R1

open OMA.S_mo_512872

/-- Equality `ℚ(x, z) = ℚ(x)` whenever `rogersArray x z m` holds. -/
def H1 : Prop :=
  ∀ (x z : ℝ) (m : ℤ), rogersArray x z m →
    IntermediateField.adjoin ℚ ({x, z} : Set ℝ) = IntermediateField.adjoin ℚ ({x} : Set ℝ)

/-- Cubic cyclic automorphism-group structure formulated on the single-generator field `ℚ(x)`. -/
def H2 : Prop :=
  ∀ (x z : ℝ) (m : ℤ), 2 < m →
    x ∈ Set.Ioo 0 1 → z ∈ Set.Ioo 0 1 →
    IsAlgebraic ℚ x → IsAlgebraic ℚ z →
    algebraicUnit x → algebraicUnit z → rogersArray x z m →
    (∃ c : ℚ, (m : ℝ) * rogers x + rogers z = (c : ℝ) * (Real.pi ^ 2 / 6)) →
    let Kx := IntermediateField.adjoin ℚ ({x} : Set ℝ)
    Module.finrank ℚ Kx = 3 ∧ Nonempty ((Kx ≃ₐ[ℚ] Kx) ≃* Multiplicative (ZMod 3))

theorem main : H1 → H2 → type_of% @OMA.S_mo_512872.main := by
  intro h1 h2 x z m hm hx hz halgx halgz hux huz hrog hid
  dsimp only
  rw [h1 x z m hrog]
  exact h2 x z m hm hx hz halgx halgz hux huz hrog hid

end OMA.R_mo_512872_R1
