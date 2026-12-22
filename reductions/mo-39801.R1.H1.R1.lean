import OMAReductions.R_mo_39801_R1

namespace OMA.R_mo_39801_R1_H1_R1

open OMA.S_mo_39801

def H1 : Prop :=
  ∀ (D : ℤ), D < 0 → Squarefree D → D % 4 ≠ 1 →
    ∀ (I J : Ideal (Zsqrtd D)) (u v : Zsqrtd D), u ≠ 0 → v ≠ 0 →
      (u.im = 0 ∨ v.im = 0 ∨ u.re = 0 ∨ v.re = 0) →
      I ^ 3 = Ideal.span {u} → J ^ 3 = Ideal.span {v} →
      IndependentModThree I J →
      let f (z : Zsqrtd D) (r s : ℚ) : ℚ :=
        z.im * r ^ 3 + 3 * z.re * r ^ 2 * s + 3 * D * z.im * r * s ^ 2 + D * z.re * s ^ 3
      ∃ A : Matrix (Fin 2) (Fin 2) ℚ, A ≠ 0 ∧
        f u (A 0 0) (A 0 1) = f v (A 1 0) (A 1 1)

def H2 : Prop :=
  ∀ (D : ℤ), D < 0 → Squarefree D → D % 4 ≠ 1 →
    ∀ (I J : Ideal (Zsqrtd D)) (u v : Zsqrtd D), u ≠ 0 → v ≠ 0 →
      u.im ≠ 0 → v.im ≠ 0 → u.re ≠ 0 → v.re ≠ 0 →
      I ^ 3 = Ideal.span {u} → J ^ 3 = Ideal.span {v} →
      IndependentModThree I J →
      let f (z : Zsqrtd D) (r s : ℚ) : ℚ :=
        z.im * r ^ 3 + 3 * z.re * r ^ 2 * s + 3 * D * z.im * r * s ^ 2 + D * z.re * s ^ 3
      ∃ A : Matrix (Fin 2) (Fin 2) ℚ, A ≠ 0 ∧
        f u (A 0 0) (A 0 1) = f v (A 1 0) (A 1 1)

theorem main : H1 → H2 → OMA.R_mo_39801_R1.H1 := by
  intro h1 h2 D hD hsq hmod I J u v hu hv hI hJ hind
  by_cases hzero : u.im = 0 ∨ v.im = 0 ∨ u.re = 0 ∨ v.re = 0
  · exact h1 D hD hsq hmod I J u v hu hv hzero hI hJ hind
  · push_neg at hzero
    exact h2 D hD hsq hmod I J u v hu hv hzero.1 hzero.2.1 hzero.2.2.1 hzero.2.2.2 hI hJ hind

end OMA.R_mo_39801_R1_H1_R1
