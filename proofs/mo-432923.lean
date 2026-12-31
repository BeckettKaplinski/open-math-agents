import OMAStatements.S_mo_432923

/-!
Source: https://mathoverflow.net/questions/432923
Credit: @Kay0k1

Spherical K-type comparison in rank one. For SL2(C) viewed as real,
the complexified compact algebra is diagonal sl2. Compute its fixed
vectors in Hom of a Verma module and a contragredient Verma module
using the E,F,H intertwining equations in PBW and dual PBW bases.
The matrix entry x i j is the coefficient of dual vector j in the
image of vector i. The answer, including singular parameters, is a
line exactly for equal highest weights and zero otherwise. This tests
the spherical condition (zero compact character difference), not an
identification of entire principal series or Langlands modules.
-/

-- Induction on the row index both ways; either the weights agree or every diagonal coefficient vanishes.

open OMA.S_mo_432923

theorem OMA.solution : type_of% @OMA.S_mo_432923.main := fun l m x =>
  ⟨fun ⟨a, b, f, _⟩ => ⟨x 0 0, by grind, fun i => by
    induction i <;> rintro (_ | _) <;> simp [*, coeff]; grind⟩, fun ⟨c, _⟩ => by
    have z i : l = m ∨ coeff m c i = 0 := by induction i <;> grind [coeff]
    grind [Fixed, coeff]⟩
