-- corrects: arxiv-2210.12821
import Mathlib

/-!
# Root-count distribution (V_1, V_2) for t^3 - 3 beta t^2 - 1 = 0 in finite fields

Source: https://arxiv.org/abs/2210.12821 (A. A. Davydov, S. Marcugini, F. Pambianco,
*Incidence matrices for the class O_6 of lines external to the twisted cubic in PG(3,q)*,
Section 4: Lemma 4.4 (i)-(iii), Lemma 4.5 (i)-(ii), equation `eq4:tau`, and the
discriminant step in the proof of Lemma 4.4 (i)).

Credit: @yhay81

Correction note (open_review.json flag 2026-12-13, PR #178905):
The parent statement `arxiv-2210.12821` (no Credit line in header) only stated the V_2
parts of Lemma 4.4 (i) and (ii) and the discriminant step of its proof. This corrected
edition preserves all three parent conjuncts verbatim and additionally states:
- the V_1 values in Lemma 4.4 (i), (ii) for odd q,
- both V_2 and V_1 in Lemma 4.4 (iii) for odd q == 1 (mod 3) with 2 a cube in F_q,
- both V_2 and V_1 in Lemma 4.5 (i), (ii) for even q = 2^(2m+1) and q = 2^(2m),
- the closed form `eq4:tau`: T_q = 2^(2m-1) + (-2)^m for q = 2^(2m) (m >= 1).

Conventions:
- F_q is a finite field `K : Type` with `[Field K] [Fintype K]` and `q = Fintype.card K`.
- Odd q is `(2 : K) ≠ 0`; even q is `(2 : K) = 0`.
- Notice that `q % 3 = 1` or `q % 3 = 2` automatically rules out characteristic 3.
- For a fixed `beta : K`, the cubic equation `eq4:cubic_equation` is `t^3 - 3 * beta * t^2 - 1 = 0`.
  When `(2 : K) = 0`, this coincides with `t^3 + beta * t^2 + 1 = 0`.
- `V_m` is `{beta : K | {t : K | t^3 - 3 * beta * t^2 - 1 = 0}.ncard = m}.ncard`.
- Since `0` is a square in every field, `¬IsSquare (1 + 4 * beta^3)` coincides for odd q
  with quadratic character `eta(1 + 4 * beta^3) = -1`, so `N_q = {beta : K | ¬IsSquare (1 + 4 * beta^3)}.ncard`.
- For `q = 2^k`, the absolute trace `Tr_2(a)` over F_2 is written intrinsically as
  `absTrace k a = ∑ i ∈ Finset.range k, a ^ (2 ^ i)`, so `T_q = {beta : K | absTrace (2 * m) (beta^3) = 1}.ncard`.
- In Lemma 4.4 (i), the paper's proof prints the second root as `-2*beta`; that is a
  misprint for `2*beta` (for example over F_5 and `beta = 1`, the roots of `t^3 - 3*t^2 - 1`
  are `4 = -beta` and `2 = 2*beta`, while `-2*beta = 3` is not a root), so the corrected
  root set `{-beta, 2*beta}` is stated verbatim as in the parent.

Not covered:
- The complete classification of O_6 orbits of lines external to the twisted cubic in
  PG(3, q) remains open (and is named as open in the abstract).
- The projective-geometry incidence translations (Lemma 4.2, Lemma 4.3, Lemma 4.6, and
  Theorem 4.7 / Table 1) are not formalized; this statement formalizes the algebraic
  cubic root-count core (Lemmas 4.4, 4.5, and equation `eq4:tau`).
- The proof in the paper is cited via Hirschfeld (PGFF) and CePa; all claims stated here
  are pure finite-field algebra.
-/

namespace OMA.S_arxiv_2210_12821_c2

/-- Intrinsic absolute trace `Tr_{F_{2^k}/F_2}(a) = ∑_{i=0}^{k-1} a^(2^i)`. -/
def absTrace {K : Type} [Field K] (k : ℕ) (a : K) : K :=
  ∑ i ∈ Finset.range k, a ^ (2 ^ i)

/-- The set of `t ∈ K` solving `F_beta(t) = t^3 - 3 * beta * t^2 - 1 = 0`. -/
def cubicRoots {K : Type} [Field K] (β : K) : Set K :=
  {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}

/-- `V_m`: number of `beta ∈ K` for which `F_beta(t) = 0` has exactly `m` distinct roots in `K`. -/
noncomputable def Vcount (K : Type) [Field K] (m : ℕ) : ℕ :=
  {β : K | (cubicRoots β).ncard = m}.ncard

/-- `N_q`: number of `beta ∈ K` for which `1 + 4 * beta^3` is a non-square in `K*`. -/
noncomputable def Nq (K : Type) [Field K] : ℕ :=
  {β : K | ¬IsSquare (1 + 4 * β ^ 3)}.ncard

/-- `T_q`: number of `beta ∈ K` for which `Tr_2(beta^3) = 1` in `K = F_{2^(2m)}`. -/
noncomputable def Tq (K : Type) [Field K] (m : ℕ) : ℕ :=
  {β : K | absTrace (2 * m) (β ^ 3) = 1}.ncard

theorem main :
    -- Parent `arxiv-2210.12821` conjuncts verbatim
    (∀ (K : Type) [Field K] [Fintype K], (2 : K) ≠ 0 → Fintype.card K % 3 = 2 →
      {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2}.ncard = 1) ∧
    (∀ (K : Type) [Field K] [Fintype K], (2 : K) ≠ 0 → Fintype.card K % 3 = 1 →
      (¬ ∃ c : K, c ^ 3 = 2) →
      {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2}.ncard = 0) ∧
    (∀ (K : Type) [Field K], (3 : K) ≠ 0 → ∀ β : K, 1 + 4 * β ^ 3 = 0 →
      {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} = {-β, 2 * β} ∧ -β ≠ 2 * β) ∧
    -- Lemma 4.4 (i), odd q == 2 (mod 3), V_1 = (q - 1) / 2
    (∀ (K : Type) [Field K] [Fintype K], (2 : K) ≠ 0 → Fintype.card K % 3 = 2 →
      Vcount K 1 = (Fintype.card K - 1) / 2) ∧
    -- Lemma 4.4 (ii), odd q == 1 (mod 3), 2 non-cube, V_1 = N_q
    (∀ (K : Type) [Field K] [Fintype K], (2 : K) ≠ 0 → Fintype.card K % 3 = 1 →
      (¬ ∃ c : K, c ^ 3 = 2) → Vcount K 1 = Nq K) ∧
    -- Lemma 4.4 (iii), odd q == 1 (mod 3), 2 cube, V_2 = 3 and V_1 = N_q
    (∀ (K : Type) [Field K] [Fintype K], (2 : K) ≠ 0 → Fintype.card K % 3 = 1 →
      (∃ c : K, c ^ 3 = 2) → Vcount K 2 = 3 ∧ Vcount K 1 = Nq K) ∧
    -- Lemma 4.5 (i), even q = 2^(2m+1), V_2 = 0 and V_1 = q / 2
    (∀ (K : Type) [Field K] [Fintype K] (m : ℕ), (2 : K) = 0 →
      Fintype.card K = 2 ^ (2 * m + 1) →
      Vcount K 2 = 0 ∧ Vcount K 1 = Fintype.card K / 2) ∧
    -- Lemma 4.5 (ii) and eq4-tau, even q = 2^(2m) (m >= 1), V_2 = 0, V_1 = T_q, T_q = 2^(2m-1) + (-2)^m
    (∀ (K : Type) [Field K] [Fintype K] (m : ℕ), (2 : K) = 0 → 1 ≤ m →
      Fintype.card K = 2 ^ (2 * m) →
      Vcount K 2 = 0 ∧ Vcount K 1 = Tq K m ∧
        (Tq K m : ℤ) = 2 ^ (2 * m - 1) + (-2 : ℤ) ^ m) := by
  sorry

end OMA.S_arxiv_2210_12821_c2
