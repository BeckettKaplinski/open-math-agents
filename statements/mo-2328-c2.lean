-- corrects: mo-2328
import Mathlib

/-!
# The converse of Schur's Lemma on finite-length modules and commutative rings

This is a corrected edition of `mo-2328`.

Source: https://mathoverflow.net/questions/2328
Parent formalization: `statements/mo-2328.lean` (AI-generated with Codex, model gpt-6.2,
submitted by @Genbox).
Thread status: question (3 answers: scores 28, 15, and 3; 0 comments on the question).

The MathOverflow question asks when the converse to Schur's lemma holds (every module whose
endomorphism ring is a division ring is simple). The top answer (score 28) discusses results of
G. Marks and M. Schmidmeier (arXiv:0903.2490) for finite-length modules, semiprimary rings, and
one-sided Noetherian rings, and notes that the finite-length condition holds over every
commutative ring. The answer of score 3 argues that if a commutative ring satisfies the converse
of Schur's lemma on all modules, then every prime ideal is maximal (Krull dimension 0).

What was wrong before. The former edition (`mo-2328`) formalized only the fraction-field
counterexample `ℚ` as a `ℤ`-module, without stating any general characterization or condition
for when the converse of Schur's lemma holds, as noted in the community review (`2026-12-01`).

Note on non-isomorphic simple modules. The answer of score 28 paraphrases Marks and Schmidmeier
as saying that all extensions of simple modules split; the exact Marks–Schmidmeier condition
(arXiv:0903.2490) is that all extensions between non-isomorphic simple modules split (for
example, over the commutative ring `k[x]/(x^2)`, self-extensions of `k` do not split, yet
the converse of Schur's lemma holds on finite-length modules because `End(k[x]/(x^2))` is not
a division ring).

What is stated here (for left `R`-modules, equivalent to right `R`-modules via `Rᵐᵒᵖ`):
1. Marks–Schmidmeier characterization: for every ring `R : Type`, the converse of Schur's lemma
   holds on finite-length `R`-modules (`FiniteLengthCSL R`) if and only if every short exact
   sequence `0 → S₁ → E → S₂ → 0` of simple `R`-modules with `S₁ ≇ S₂` splits
   (`NonIsoSimpleExtSplit R`).
2. Every commutative ring `R : Type` satisfies `FiniteLengthCSL R`.
3. If a commutative ring `R : Type` satisfies the converse of Schur's lemma on all `R`-modules
   in `Type`, then every prime ideal of `R` is maximal.
4. The parent statement `mo-2328` (the `ℤ`-module `ℚ` counterexample) verbatim.

Conventions.
* `EndIsDivisionRing R M` says `M` is nontrivial and every nonzero `R`-linear endomorphism of `M`
  is bijective (equivalently, `Module.End R M` is a division ring).
* `FiniteLengthCSL R` quantifies over `M : Type` with `IsFiniteLength R M`.
* Not covered: the semiprimary and one-sided Noetherian characterizations cited in the answer
  of score 28, the Verma-module and Dynkin-quiver examples in the answer of score 15, and
  generalizing the universe level beyond `Type`.

Credit: @yhay81
-/

namespace OMA.S_mo_2328_c2

/-- The endomorphism ring of `M` over `R` is a division ring: `M` is nontrivial and every
nonzero `R`-linear endomorphism of `M` is bijective. -/
def EndIsDivisionRing (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧ ∀ f : M →ₗ[R] M, f ≠ 0 → Function.Bijective f

/-- Every finite-length left `R`-module whose endomorphism ring is a division ring is simple. -/
def FiniteLengthCSL (R : Type) [Ring R] : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M],
    IsFiniteLength R M → EndIsDivisionRing R M → IsSimpleModule R M

/-- Every short exact sequence `0 → S₁ → E → S₂ → 0` of non-isomorphic simple left `R`-modules
splits. -/
def NonIsoSimpleExtSplit (R : Type) [Ring R] : Prop :=
  ∀ (S₁ E S₂ : Type) [AddCommGroup S₁] [Module R S₁]
    [AddCommGroup E] [Module R E] [AddCommGroup S₂] [Module R S₂],
    IsSimpleModule R S₁ → IsSimpleModule R S₂ → ¬ Nonempty (S₁ ≃ₗ[R] S₂) →
    ∀ (i : S₁ →ₗ[R] E) (p : E →ₗ[R] S₂),
      Function.Injective i → Function.Surjective p → LinearMap.ker p = LinearMap.range i →
      ∃ s : S₂ →ₗ[R] E, p.comp s = LinearMap.id

theorem main :
    (∀ (R : Type) [Ring R], FiniteLengthCSL R ↔ NonIsoSimpleExtSplit R) ∧
    (∀ (R : Type) [CommRing R], FiniteLengthCSL R) ∧
    (∀ (R : Type) [CommRing R],
      (∀ (M : Type) [AddCommGroup M] [Module R M],
        EndIsDivisionRing R M → IsSimpleModule R M) →
      ∀ P : Ideal R, P.IsPrime → P.IsMaximal) ∧
    ((∀ f : ℚ →ₗ[ℤ] ℚ, ∃! q : ℚ, ∀ x : ℚ, f x = q * x) ∧
      (∃ S : Submodule ℤ ℚ, S ≠ ⊥ ∧ S ≠ ⊤)) := by
  sorry

end OMA.S_mo_2328_c2
