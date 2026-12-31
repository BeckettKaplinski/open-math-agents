-- corrects: mo-158836
import Mathlib

/-!
# Intersection of two trace equations over finite fields

This is a corrected edition of `mo-158836`.

Source: https://mathoverflow.net/questions/158836
Parent formalization: `statements/mo-158836.lean` (AI-generated with Codex, submitted by
`@Genbox`).
Thread status: question (score 3, 0 answers, 4 comments).

For a finite field extension `E / F` of degree `n = [E : F]` with `q = |F|` and
`p = ringChar F`, MathOverflow question 158836 asks for which integers `k` the intersection
`S(k) = {x ∈ E | Tr_{E/F}(x) = 0 ∧ Tr_{E/F}(x^k) = 0}` equals `{0}`, and for results on the
cardinality `|S(k)|` for arbitrary `k`. The parent statement (flagged on 2026-11-30) states
only the trivial degree-one case `F = E = ZMod p`, where `Tr = id`.

This corrected edition defines `traceInter F E k` as the finset `S(k)` and states:
1. The parent degree-one (`ZMod p`) statement verbatim.
2. Chevalley–Warning general non-triviality: for every finite field extension `E / F` of
   degree `n ≥ 3` and every `1 ≤ k < n - 1`, `p ∣ |S(k)|` and `S(k)` contains a nonzero
   element.
3. The `p ∣ n` case (noted in the comments): for every `k ≥ 1`, `1 ∈ S(k)` and `S(k)`
   contains a nonzero element.
4. Frobenius invariance: for every `j : ℕ`, `S(q ^ j) = ker Tr_{E/F}` and
   `|S(q ^ j)| = q ^ (n - 1)` (assuming `n ≥ 1`).
5. The exponent-divisibility case (noted in the comments): if `¬ (p ∣ n)`, `1 ≤ k`, and
   `(q ^ n - 1) / (q - 1) ∣ k`, then `S(k) = {0}` and `|S(k)| = 1`.
6. Complete classification for degree `n = 2` and odd `q` (`p ≠ 2`), for all `k ≥ 1`:
   `S(k) = {0} ↔ Even k`, and `|S(k)| = if Even k then 1 else q` (extending the comment's
   `q ≡ 3 (mod 4)` prime observation to all odd prime powers).
7. Exact count for `k = 2` in characteristic `2` (`p = 2`): `S(2) = ker Tr_{E/F}` and
   `|S(2)| = q ^ (n - 1)`.
8. Complete classification for degree `n = 3`, `k = 2`, and odd `q` (`p ≠ 2`):
   - if `p = 3`, then `S(2)` is the image of `algebraMap F E` and `|S(2)| = q`;
   - if `q % 3 = 2`, then `S(2) = {0}` and `|S(2)| = 1`;
   - if `q % 3 = 1`, then `|S(2)| = 2 * q - 1`.

Not covered: a complete classification of all `(q, n, k)` with `S(k) = {0}` for `n ≥ 3` and
general `k ≥ n - 1` (in particular the Hasse–Weil curve approach suggested in the comments).

Credit: @yhay81
-/

namespace OMA.S_mo_158836_c2

open scoped Classical in
/-- The finite set `{x ∈ E | Tr_{E/F}(x) = 0 ∧ Tr_{E/F}(x ^ k) = 0}`. -/
noncomputable def traceInter (F E : Type*) [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (k : ℕ) : Finset E :=
  Finset.univ.filter fun x : E => Algebra.trace F E x = 0 ∧ Algebra.trace F E (x ^ k) = 0

open scoped Classical in
theorem main :
    (∀ p k : ℕ, p.Prime → 0 < k → ∀ x : ZMod p,
      (Algebra.trace (ZMod p) (ZMod p) x = 0 ∧
        Algebra.trace (ZMod p) (ZMod p) (x ^ k) = 0) ↔ x = 0) ∧
    (∀ (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] (k : ℕ),
      3 ≤ Module.finrank F E → 1 ≤ k → k < Module.finrank F E - 1 →
      ringChar F ∣ (traceInter F E k).card ∧
      ∃ x ∈ traceInter F E k, x ≠ 0) ∧
    (∀ (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] (k : ℕ),
      ringChar F ∣ Module.finrank F E → 1 ≤ k →
      (1 : E) ∈ traceInter F E k ∧
      ∃ x ∈ traceInter F E k, x ≠ 0) ∧
    (∀ (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] (j : ℕ),
      1 ≤ Module.finrank F E →
      traceInter F E (Fintype.card F ^ j) =
        Finset.univ.filter (fun x : E => Algebra.trace F E x = 0) ∧
      (traceInter F E (Fintype.card F ^ j)).card =
        Fintype.card F ^ (Module.finrank F E - 1)) ∧
    (∀ (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] (k : ℕ),
      ¬ (ringChar F ∣ Module.finrank F E) → 1 ≤ k →
      ((Fintype.card F ^ Module.finrank F E - 1) / (Fintype.card F - 1)) ∣ k →
      traceInter F E k = {0} ∧ (traceInter F E k).card = 1) ∧
    (∀ (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] (k : ℕ),
      Module.finrank F E = 2 → ringChar F ≠ 2 → 1 ≤ k →
      (traceInter F E k = {0} ↔ Even k) ∧
      (traceInter F E k).card = if Even k then 1 else Fintype.card F) ∧
    (∀ (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E],
      ringChar F = 2 → 1 ≤ Module.finrank F E →
      traceInter F E 2 = Finset.univ.filter (fun x : E => Algebra.trace F E x = 0) ∧
      (traceInter F E 2).card = Fintype.card F ^ (Module.finrank F E - 1)) ∧
    (∀ (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E],
      Module.finrank F E = 3 → ringChar F ≠ 2 →
      (ringChar F = 3 →
        (∀ x : E, x ∈ traceInter F E 2 ↔ x ∈ Set.range (algebraMap F E)) ∧
        (traceInter F E 2).card = Fintype.card F) ∧
      (Fintype.card F % 3 = 2 →
        traceInter F E 2 = {0} ∧ (traceInter F E 2).card = 1) ∧
      (Fintype.card F % 3 = 1 →
        (traceInter F E 2).card = 2 * Fintype.card F - 1)) := by
  sorry

end OMA.S_mo_158836_c2
