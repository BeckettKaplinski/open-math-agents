-- corrects: mo-308598
import Mathlib

/-! # Group rings such that every (countably generated) module has a maximal submodule
Source: https://mathoverflow.net/questions/308598

This corrects `mo-308598`, which formalized only the opening observation (every nonzero finitely
generated left `R`-module has a maximal proper submodule) and omitted both main variants, the
remarks on finite and commutative groups, and the comments about `ℤG`-modules and equivalent
formulations.

MO 308598 (score 14, 1 answer (score 1, not accepted), 12 comments on the question, 11 comments on
the answer) asks:
- Variant 1: For which groups `G` does every nonzero `ℂG`-module have a maximal proper submodule?
- Variant 2: For which groups `G` does every nonzero countably generated `ℂG`-module have a
  maximal proper submodule?

It notes the positive answer for finite groups and (via von Neumann regularity) for locally finite
commutative groups. Comments remark that `ℤG` always admits a nonzero module without a maximal
proper submodule (`ℚ` with trivial action) and note the equivalent characterizations via finitely
generated quotients and removing finite subsets from generating sets. The answer constructs
countably generated `ℂ[ℤ]`-modules with no maximal proper submodule (and asks about `ℂ[ℤⁿ]`).

What is stated here:
1. Opening fact: every nonzero finitely generated left `R`-module has a maximal proper submodule
   (`IsCoatom N` in `Submodule R M`).
2. Structural equivalence (comments): for any ring `R` and nontrivial left `R`-module `M`, having
   no maximal proper submodule is equivalent to having no nontrivial finitely generated quotient
   `M ⧸ N`, and equivalent to every generating set remaining a generating set after deleting any
   finite subset.
3. `ℤG`-modules (comment): for every group `G`, there exists a nonzero countably generated
   `ℤ[G]`-module (namely `ℚ` with trivial action) with no maximal proper submodule.
4. Finite groups (question remark): for every finite group `G`, every nonzero `ℂ[G]`-module has a
   maximal proper submodule.
5. Variant 2 negative (answer strengthened): for every group `G` admitting a nontrivial group
   homomorphism `φ : G →* Multiplicative ℚ` (including `ℤ`, `ℤⁿ` for `n ≥ 1`, and non-abelian
   groups with nontrivial abelianization rank), there exists a nonzero countably generated
   `ℂ[G]`-module with no maximal proper submodule.
6. Complete characterization for commutative groups (both Variant 1 and Variant 2): for every
   commutative group `G`, every nonzero `ℂ[G]`-module has a maximal proper submodule iff every
   nonzero countably generated `ℂ[G]`-module has a maximal proper submodule iff `G` is torsion
   (equivalently locally finite).

Not stated: a complete classification of non-commutative groups `G` for Variants 1 and 2 (such as
arbitrary torsion groups or locally finite non-abelian groups).

Credit: @yhay81
-/

namespace OMA.S_mo_308598_c2

/-- A left `R`-module is countably generated if it is spanned by a countable subset. -/
def IsCountablyGenerated (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∃ S : Set M, S.Countable ∧ Submodule.span R S = ⊤

/-- Variant 1 property for a ring `R`: every nonzero left `R`-module has a maximal proper
submodule. -/
def AllHaveMaximal (R : Type) [Ring R] : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M], Nontrivial M →
    ∃ N : Submodule R M, IsCoatom N

/-- Variant 2 property for a ring `R`: every nonzero countably generated left `R`-module has a
maximal proper submodule. -/
def AllCountableHaveMaximal (R : Type) [Ring R] : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M], Nontrivial M →
    IsCountablyGenerated R M → ∃ N : Submodule R M, IsCoatom N

theorem main :
    (∀ (R M : Type) [Ring R] [AddCommGroup M] [Module R M],
      Module.Finite R M → Nontrivial M → ∃ N : Submodule R M, IsCoatom N) ∧
    (∀ (R M : Type) [Ring R] [AddCommGroup M] [Module R M], Nontrivial M →
      ((¬ ∃ N : Submodule R M, IsCoatom N) ↔
        ∀ N : Submodule R M, N ≠ ⊤ → ¬ Module.Finite R (M ⧸ N)) ∧
      ((¬ ∃ N : Submodule R M, IsCoatom N) ↔
        ∀ S : Set M, Submodule.span R S = ⊤ →
          ∀ F : Finset M, Submodule.span R (S \ (F : Set M)) = ⊤)) ∧
    (∀ (G : Type) [Group G],
      ¬ AllCountableHaveMaximal (MonoidAlgebra ℤ G) ∧
      ¬ AllHaveMaximal (MonoidAlgebra ℤ G)) ∧
    (∀ (G : Type) [Group G] [Finite G],
      AllHaveMaximal (MonoidAlgebra ℂ G)) ∧
    (∀ (G : Type) [Group G] (φ : G →* Multiplicative ℚ),
      (∃ g : G, φ g ≠ 1) → ¬ AllCountableHaveMaximal (MonoidAlgebra ℂ G)) ∧
    (∀ (G : Type) [CommGroup G],
      (AllHaveMaximal (MonoidAlgebra ℂ G) ↔ ∀ g : G, IsOfFinOrder g) ∧
      (AllCountableHaveMaximal (MonoidAlgebra ℂ G) ↔ ∀ g : G, IsOfFinOrder g)) := by
  sorry

end OMA.S_mo_308598_c2
