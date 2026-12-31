-- corrects: mo-357453
import Mathlib

/-!
# Groups in which non-central commuting elements have the same centralizer

Source: https://mathoverflow.net/questions/357453
(unanswered question, score 7, 0 answers, 13 comments)

A group `G` has property `(P)` if for any two non-central elements `x, y` with `y * x = x * y`,
the centralizers of `x` and `y` coincide (`C_G(y) = C_G(x)`). This corrects `mo-357453` (which
stated only the examples `D_8`, `Q_8`, and `S_n` for `n ≥ 5`) by also stating the structural
characterization, the complete small-order answer (sharp at order `24`), and the infinite
families and examples raised in the question and comments:

1. **Parent `mo-357453` verbatim:** `DihedralGroup 4` (`D_8`) and `QuaternionGroup 2` (`Q_8`)
   are non-abelian and satisfy `(P)`, and `Equiv.Perm (Fin n)` (`S_n`) fails `(P)` for all `n ≥ 5`.
2. **Characterization (commutative-transitive mod center / ZCA):** `G` satisfies `(P)` iff the
   centralizer of every non-central element is abelian.
3. **Subgroup heredity:** property `(P)` passes to every subgroup.
4. **Small-order classification (sharp at `|G| = 24` and `[G : Z(G)] = 16`):**
   - If `[G : Z(G)] = p * q` for primes `p, q` (not necessarily distinct), then `G` satisfies `(P)`.
   - Every finite group of order `p ^ 3` (`p` prime) satisfies `(P)`.
   - Every finite group with `[G : Z(G)] < 24` and `[G : Z(G)] ≠ 16` satisfies `(P)`.
   - Every finite group of order `< 24` satisfies `(P)`.
   - `Equiv.Perm (Fin 4)` (`S_4`, order `24`) fails `(P)`, so `24` is the least order of a finite
     group failing `(P)`.
5. **Families and examples from the comments:**
   - `DihedralGroup n` (`D_{2n}`) satisfies `(P)` for all `n ≥ 3`.
   - `QuaternionGroup n` (`Q_{4n}`) satisfies `(P)` for all `n ≥ 2`.
   - `Matrix.GeneralLinearGroup (Fin 2) K` (`GL_2(K)`) and `Matrix.SpecialLinearGroup (Fin 2) K`
     (`SL_2(K)`) satisfy `(P)` for every field `K`.
   - `alternatingGroup (Fin 4)` and `alternatingGroup (Fin 5)` satisfy `(P)`, while
     `alternatingGroup (Fin 6)` fails `(P)`.

Not covered: literature references and a complete classification of all finite groups of order
`≥ 24` satisfying property `(P)`.

Conventions: `PropP` and `NonAbelian` match `mo-357453` verbatim.
Parent formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
Credit: @yhay81
-/

namespace OMA.S_mo_357453_c2

/-- Property (P): non-central commuting elements have the same centralizer. -/
def PropP (G : Type) [Group G] : Prop :=
  ∀ x y : G, (∃ z : G, z * x ≠ x * z) → (∃ z : G, z * y ≠ y * z) → y * x = x * y →
    ∀ z : G, (z * y = y * z ↔ z * x = x * z)

/-- The group is non-abelian. -/
def NonAbelian (G : Type) [Group G] : Prop := ∃ a b : G, a * b ≠ b * a

theorem main :
    ((NonAbelian (DihedralGroup 4) ∧ PropP (DihedralGroup 4)) ∧
     (NonAbelian (QuaternionGroup 2) ∧ PropP (QuaternionGroup 2)) ∧
     (∀ n : ℕ, 5 ≤ n → ¬ PropP (Equiv.Perm (Fin n)))) ∧
    (∀ (G : Type) [Group G], PropP G ↔
      ∀ x : G, x ∉ Subgroup.center G →
        ∀ a ∈ Subgroup.centralizer {x}, ∀ b ∈ Subgroup.centralizer {x}, a * b = b * a) ∧
    (∀ (G : Type) [Group G], PropP G → ∀ H : Subgroup G, PropP H) ∧
    (∀ (G : Type) [Group G] [Fintype G] (p q : ℕ), p.Prime → q.Prime →
      Nat.card (G ⧸ Subgroup.center G) = p * q → PropP G) ∧
    (∀ (G : Type) [Group G] [Fintype G] (p : ℕ), p.Prime →
      Fintype.card G = p ^ 3 → PropP G) ∧
    (∀ (G : Type) [Group G] [Fintype G],
      Nat.card (G ⧸ Subgroup.center G) < 24 → Nat.card (G ⧸ Subgroup.center G) ≠ 16 → PropP G) ∧
    (∀ (G : Type) [Group G] [Fintype G], Fintype.card G < 24 → PropP G) ∧
    (¬ PropP (Equiv.Perm (Fin 4))) ∧
    (∀ n : ℕ, 3 ≤ n → PropP (DihedralGroup n)) ∧
    (∀ n : ℕ, 2 ≤ n → PropP (QuaternionGroup n)) ∧
    (∀ (K : Type) [Field K], PropP (Matrix.GeneralLinearGroup (Fin 2) K)) ∧
    (∀ (K : Type) [Field K], PropP (Matrix.SpecialLinearGroup (Fin 2) K)) ∧
    (PropP (alternatingGroup (Fin 4)) ∧ PropP (alternatingGroup (Fin 5)) ∧
      ¬ PropP (alternatingGroup (Fin 6))) := by
  sorry

end OMA.S_mo_357453_c2
