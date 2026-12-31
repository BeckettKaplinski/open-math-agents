-- corrects: mo-390297
import Mathlib

/-!
# Pairing `{2, ..., k + 1}` with prescribed modular differences (Preissmann–Mischler theorem)

For even `k = 2m >= 2`, the MathOverflow question takes the `k` consecutive integers
`{2, 3, ..., k + 1}` (which represent all residues in `ZMod (k + 1)` except `1`) and a list
of `m` differences `d_1, ..., d_m` in `{1, ..., k}`, and asks whether the `k` integers can
always be partitioned into `m` disjoint pairs `(a_i, b_i)` with `a_i - b_i ≡ d_i (mod k + 1)`.
The asker also states the illustrative claim that for `k = 6` the differences `4, 4, 4` admit
no pairing, and remarks that `6, 6, 6` does admit `(2, 3), (4, 5), (6, 7)`.

The parent statement `mo-390297` formalized only the negated `k = 6`, `4, 4, 4` claim, which
was disproved by the pairing `(2, 5), (3, 6), (4, 7)`.

This corrected statement retains that explicit counterexample to the parent assertion and
states the general Preissmann–Mischler (2009) characterization for arbitrary `m >= 1`
(odd modulus `2m + 1`), together with the distinct-differences corollary for prime `k + 1`,
the coprime constant-difference theorem, and the Dyson constant-term identity used in the
proof (via Alon's Combinatorial Nullstellensatz):
1. Explicit pairing for `k = 6`, `d = (4, 4, 4)` refuting the parent claim verbatim.
2. For every `m >= 1`, `2m + 1` is prime if and only if every `m`-tuple of nonzero residues
   `d : Fin m → ZMod (2m + 1)` admits a partition of `Finset.Icc 2 (2m + 1)` into `m` ordered
   pairs `(a_i, b_i)` with `(a_i : ZMod (2m + 1)) - (b_i : ZMod (2m + 1)) = d_i` (in
   particular, when `2m + 1` is prime, every `m`-tuple of distinct nonzero differences works).
   For composite odd `2m + 1`, choosing a proper divisor `g` and `d_i = g` fails by parity.
3. For every `m >= 1` and `d : ZMod (2m + 1)` coprime to `2m + 1` (i.e., `IsUnit d`), the
   constant difference tuple `(d, ..., d)` always admits a pairing of `Finset.Icc 2 (2m + 1)`
   (generalizing the asker's `6, 6, 6` example).
4. Good's Dyson constant-term identity in `MvPolynomial (Fin m) ℤ` for all `m` and `a : Fin m → ℕ`.

Source: https://mathoverflow.net/questions/390297 (question body; related to
https://mathoverflow.net/questions/24108 cited in a comment by @domotorp) and
Emanuel Preissmann and Maurice Mischler, Seating Couples Around the King's Table and a New
Characterization of Prime Numbers, Amer. Math. Monthly 116 (2009), 268–272.
Parent statement mo-390297 submitted by @jaredwilder (disproof by @bigdegenenergy).
Credit: @yhay81

Not covered: whether `m` pairwise distinct nonzero differences modulo `2m + 1` always admit
a pairing when `2m + 1` is composite (left open here), and the absolute-difference
(non-modular) variant discussed in comments by @Yaakov Baruch and @Will Sawin.
-/

namespace OMA.S_mo_390297_c2

/-- A partition of `Finset.Icc 2 (2 * m + 1)` into `m` disjoint ordered pairs `(a i, b i)`
realizing the modular differences `d i` modulo `2 * m + 1`. -/
def HasIccPairing (m : ℕ) (d : Fin m → ZMod (2 * m + 1)) : Prop :=
  ∃ a b : Fin m → ℕ,
    (∀ i, a i ∈ Finset.Icc 2 (2 * m + 1) ∧ b i ∈ Finset.Icc 2 (2 * m + 1)) ∧
    Function.Injective (Sum.elim a b) ∧
    ∀ i, (a i : ZMod (2 * m + 1)) - (b i : ZMod (2 * m + 1)) = d i

/-- The homogenized Dyson polynomial `∏_{i ≠ j} (X_j - X_i)^{a_i}` over `ℤ`. -/
noncomputable def dysonPoly (m : ℕ) (a : Fin m → ℕ) : MvPolynomial (Fin m) ℤ :=
  ∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X j - MvPolynomial.X i) ^ a i

/-- Target exponent vector `e_j(a) = ∑_{i ≠ j} a_i` corresponding to the constant term of
`∏_{i ≠ j} (1 - X_i / X_j)^{a_i}`. -/
noncomputable def dysonExp (m : ℕ) (a : Fin m → ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => ∑ i ∈ Finset.univ.erase j, a i)

theorem main :
    (∃ a b c d e f : ℕ,
      ({a, b, c, d, e, f} : Finset ℕ) = Finset.Icc 2 7 ∧
      ((a : ZMod 7) - (b : ZMod 7) = 4) ∧
      ((c : ZMod 7) - (d : ZMod 7) = 4) ∧
      ((e : ZMod 7) - (f : ZMod 7) = 4)) ∧
    (∀ m : ℕ, 1 ≤ m →
      ((2 * m + 1).Prime ↔
        ∀ d : Fin m → ZMod (2 * m + 1), (∀ i, d i ≠ 0) → HasIccPairing m d)) ∧
    (∀ m : ℕ, 1 ≤ m → (2 * m + 1).Prime →
      ∀ d : Fin m → ZMod (2 * m + 1),
        (∀ i, d i ≠ 0) → Function.Injective d → HasIccPairing m d) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ d : ZMod (2 * m + 1), IsUnit d →
      HasIccPairing m (fun _ => d)) ∧
    (∀ (m : ℕ) (a : Fin m → ℕ),
      MvPolynomial.coeff (dysonExp m a) (dysonPoly m a) =
        (Nat.multinomial Finset.univ a : ℤ)) := by
  sorry

end OMA.S_mo_390297_c2
