-- corrects: mo-300271
import Mathlib

/-!
# Representatives for `S(n,d)` as orbits of a modular subgroup on a set of matrices

Source: https://mathoverflow.net/questions/300271

`Γ = SL(2,ℤ)` acts from the left on `M_n`, the set of primitive integer matrices of determinant
`n ≥ 1`.  The matrices
`S(n) = {(r s; 0 t) : r > 0, rt = n, (r,s,t) = 1, 0 ≤ s < t}` are representatives of `Γ \ M_n`.
The generalisation is
`S(n,d) = {(r s; 0 t) : r > 0, rt = n, (r,t,s) = 1, d ∣ s, 0 ≤ s < d t}`.

The question asks for a set of matrices `M_{n,d}` and a subgroup `Γ_{n,d} ⊂ Γ` such that `S(n,d)`
is a set of representatives for the orbits of the left action of `Γ_{n,d}` on `M_{n,d}`.
(The action cannot be on all of `M_n`: for `n = d = p` prime the matrices `(1 pk; 0 p)` with
`0 ≤ k < p` all lie in one `Γ`-orbit, so `M_{n,d}` has to be a proper subset of `M_n`.)

The parent `mo-300271` left the subgroup `H` and the set `X` completely unconstrained, so it was
witnessed by `H = ⊥` and `X = S(n,d)` without using any property of `S(n,d)`.  Here the pair is
pinned down arithmetically, independently of `S(n,d)`:

* `Γ_{n,d} = Γ^0(d) = {g ∈ SL(2,ℤ) : d ∣ g₀₁}`, a congruence subgroup of finite index;
* `M_{n,d}` is the set of primitive matrices `A` of determinant `n` with `d ∣ A₀₁` whose first
  column is `r (α, β)ᵀ` with `r > 0`, `gcd(α, β) = 1` and `gcd(α, d) = 1`.

The theorem asserts that `M_{n,d} ⊆ M_n`, that `M_{n,d}` contains `S(n,d)` and is stable under
`Γ^0(d)`, and that every `Γ^0(d)`-orbit in `M_{n,d}` contains exactly one element of `S(n,d)`.
-/

namespace OMA.S_mo_300271_c2

open Matrix
open scoped MatrixGroups

/-- Integer `2 × 2` matrices. -/
abbrev M := Matrix (Fin 2) (Fin 2) ℤ

/-- A matrix is primitive when its entries are relatively prime. -/
def primitive (A : M) : Prop := ∀ a : ℤ, (∀ i j, a ∣ A i j) → IsUnit a

/-- `S(n,d) = {(r s; 0 t) : r > 0, rt = n, (r,t,s) = 1, d ∣ s, 0 ≤ s < d t}`. -/
def representatives (n d : ℤ) : Set M :=
  {A | ∃ r s t : ℤ, A = !![r, s; 0, t] ∧ 0 < r ∧ r * t = n ∧
    Int.gcd ((Int.gcd r t : ℕ) : ℤ) s = 1 ∧ d ∣ s ∧ 0 ≤ s ∧ s < d * t}

theorem main : ∀ n d : ℤ, 0 < n → 0 < d →
    ∃ (H : Subgroup SL(2, ℤ)) (X : Set M),
      (∀ g : SL(2, ℤ), g ∈ H ↔ d ∣ (g : M) 0 1) ∧
      (∀ A : M, A ∈ X ↔
        (primitive A ∧ A.det = n ∧ d ∣ A 0 1 ∧
          ∃ r α β : ℤ, 0 < r ∧ A 0 0 = r * α ∧ A 1 0 = r * β ∧
            IsCoprime α β ∧ IsCoprime α d)) ∧
      representatives n d ⊆ X ∧
      (∀ A ∈ X, ∀ g ∈ H, (g : M) * A ∈ X) ∧
      (∀ A ∈ X, ∃! R, R ∈ representatives n d ∧ ∃ g ∈ H, (g : M) * A = R) := by sorry

end OMA.S_mo_300271_c2
