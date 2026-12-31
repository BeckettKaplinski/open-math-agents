-- Credit: @zhibuzhibu
import OMAStatements.S_mo_430763

namespace OMA.Work

open OMA.S_mo_430763

def A : AddSubmonoid (ℕ × ZMod 6) where
  carrier := {x | x.1 = 0 → x.2 = 0}
  zero_mem' := by
    intro h
    rfl
  add_mem' := by
    intro a b ha hb hab
    change a.1 + b.1 = 0 at hab
    obtain ⟨ha0, hb0⟩ := Nat.add_eq_zero_iff.mp hab
    change a.2 + b.2 = 0
    rw [ha ha0, hb hb0, add_zero]

abbrev M := Multiplicative A

def length (x : M) : ℕ :=
  (Multiplicative.toAdd x).val.1

theorem length_one : length (1 : M) = 0 := rfl

theorem length_mul (x y : M) :
    length (x * y) = length x + length y := rfl

theorem length_zero (x : M) (hx : length x = 0) : x = 1 := by
  change Multiplicative.toAdd x = (0 : A)
  apply Subtype.ext
  apply Prod.ext
  · exact hx
  · exact (Multiplicative.toAdd x).property hx

def u : M :=
  Multiplicative.ofAdd
    (⟨(1, 1), by
      change (1 : ℕ) = 0 → (1 : ZMod 6) = 0
      simp⟩ : A)

def v : M :=
  Multiplicative.ofAdd
    (⟨(1, 0), by
      change (1 : ℕ) = 0 → (0 : ZMod 6) = 0
      simp⟩ : A)

theorem power_six : u ^ 6 = v ^ 6 := by
  decide

noncomputable def basis : M →* MonoidAlgebra ℤ M :=
  MonoidAlgebra.of ℤ M

noncomputable def p : MonoidAlgebra ℤ M :=
  basis (u ^ 4) + basis (u ^ 3 * v) -
    basis (u * v ^ 3) - basis (v ^ 4)

noncomputable def q : MonoidAlgebra ℤ M :=
  basis (u ^ 2) - basis (u * v) + basis (v ^ 2)

theorem p_ne_zero : p ≠ 0 := by
  intro hp
  have h₁ : u ^ 3 * v ≠ u ^ 4 := by decide
  have h₂ : u * v ^ 3 ≠ u ^ 4 := by decide
  have h₃ : v ^ 4 ≠ u ^ 4 := by decide
  let coefficient : MonoidAlgebra ℤ M → ℤ := fun r => by
    first
    | exact r.toFinsupp (u ^ 4)
    | exact r.coeff (u ^ 4)
    | rcases r with ⟨f⟩
      exact f (u ^ 4)
  have hc := congrArg coefficient hp
  first
  | change
      (Finsupp.single (u ^ 4) (1 : ℤ) +
        Finsupp.single (u ^ 3 * v) 1 -
        Finsupp.single (u * v ^ 3) 1 -
        Finsupp.single (v ^ 4) 1 : M →₀ ℤ) (u ^ 4) = 0 at hc
    simpa [Finsupp.single_apply, h₁, h₂, h₃,
      Ne.symm h₁, Ne.symm h₂, Ne.symm h₃] using hc
  | simpa [coefficient, p, basis, MonoidAlgebra.of,
      Finsupp.single_apply, h₁, h₂, h₃,
      Ne.symm h₁, Ne.symm h₂, Ne.symm h₃] using hc

theorem q_mul_p : q * p = 0 := by
  calc
    q * p = basis (u ^ 6) - basis (v ^ 6) := by
      simp only [q, p, map_mul, map_pow]
      ring
    _ = 0 := by
      rw [power_six, sub_self]

theorem aug_q :
    MonoidAlgebra.lift ℤ ℤ M (1 : M →* ℤ) q = 1 := by
  simp [q, basis, MonoidAlgebra.of]

theorem one_sub_q_mem : (1 - q) ∈ augIdeal M := by
  change MonoidAlgebra.lift ℤ ℤ M (1 : M →* ℤ) (1 - q) = 0
  rw [map_sub, map_one, aug_q, sub_self]

theorem p_mem (n : ℕ) :
    p ∈ idealPow (augIdeal M) n := by
  induction n with
  | zero =>
      simp [idealPow]
  | succ n ih =>
      change p ∈ AddSubgroup.closure
        {z : MonoidAlgebra ℤ M |
          ∃ x ∈ augIdeal M,
            ∃ y ∈ idealPow (augIdeal M) n, z = x * y}
      apply AddSubgroup.subset_closure
      refine ⟨1 - q, one_sub_q_mem, p, ih, ?_⟩
      rw [sub_mul, one_mul, q_mul_p, sub_zero]

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430763.main) := by
  intro h
  exact OMA.Work.p_ne_zero
    (h OMA.Work.M OMA.Work.length
      OMA.Work.length_one
      OMA.Work.length_mul
      OMA.Work.length_zero
      OMA.Work.p
      (by
        intro n _
        exact OMA.Work.p_mem n))
