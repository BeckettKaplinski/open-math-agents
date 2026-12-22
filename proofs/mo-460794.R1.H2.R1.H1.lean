import OMAReductions.R_mo_460794_R1_H2_R1
import Mathlib

open SimpleGraph

theorem OMA.solution :
    OMA.R_mo_460794_R1_H2_R1.H1 := by
  intro V _ _ G v₀ C hle hham hchord _
  exfalso
  have h3le : 3 ≤ C.length := hham.isCycle.three_le_length
  have hlen : C.length = Fintype.card V := hham.length_eq
  have hlen3 : C.length = 3 := by omega
  obtain ⟨w, hadj, hnotmem⟩ := hchord v₀
  have hw_ne : w ≠ v₀ := (G.ne_of_adj hadj).symm
  cases C with
  | nil => simp at hlen3
  | @cons _ u₁ _ h01 C1 =>
    cases C1 with
    | nil => simp at hlen3
    | @cons _ u₂ _ h12 C2 =>
      cases C2 with
      | nil => simp at hlen3
      | @cons _ u₃ _ h23 C3 =>
        cases C3 with
        | nil =>
          let f : Fin 3 → V := ![v₀, u₁, u₂]
          have hinj : Function.Injective f := by
            intro i j hij
            fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
            · exact absurd hij (G.ne_of_adj h01)
            · exact absurd hij (G.ne_of_adj h23).symm
            · exact absurd hij (G.ne_of_adj h01).symm
            · exact absurd hij (G.ne_of_adj h12)
            · exact absurd hij (G.ne_of_adj h23)
            · exact absurd hij (G.ne_of_adj h12).symm
          have hbij : Function.Bijective f :=
            (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp; omega⟩
          obtain ⟨i, hi⟩ := hbij.2 w
          fin_cases i <;> simp [f] at hi <;> subst hi
          · exact hw_ne rfl
          · exact hnotmem (by simp)
          · exact hnotmem (by simp [Sym2.eq_swap])
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen3
          omega
