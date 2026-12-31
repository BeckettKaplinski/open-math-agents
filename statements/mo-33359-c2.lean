-- corrects: mo-33359
import Mathlib

/-!
# Combinatorial proof of K^{-1} K = I for the Kostka matrix via sign-reversing involutions

MathOverflow 33359 (score 3, 1 unaccepted answer of score 2, 9 question comments,
0 answer comments) asks how to prove `K^{-1} K = I` for the Kostka matrix `K`
using a more general sign-reversing involution. The answer discusses
Egecioglu and Remmel's bijective proof of `K K^{-1} = I`, Sagan and Lee's proof
of `K^{-1} K = I`, and Loehr and Mendes's method converting a bijective proof of
`A B = I` into one for `B A = I`.

The parent statement `mo-33359` (by @jaredwilder) was flagged on 2026-12-13
(PR #174259) because it only stated the geometric-series matrix identity
`(sum_{j < n} (1 - K)^j) K = 1` for arbitrary matrices with `1 - K` nilpotent,
with no Kostka matrix, tableaux, special rim-hook tableaux, or sign-reversing
involution.

This corrected edition states:
1. Canonical integer partitions `Part n` and the dominance partial order
   `Dominates`.
2. Semistandard Young tableaux `IsSSYT` and the Kostka matrix `kostka n`
   counting SSYTs of shape `lam` and weight `mu`.
3. Special rim-hook tableaux `IsSRHT` (encoded bottom-to-top by the top row
   `target r <= r` of the border strip peeled from each nonempty row `r`), with
   height `srhtHt` and sorted hook-length content `srhtContent`, defining the
   Egecioglu-Remmel inverse Kostka matrix
   `kostkaInv n mu lam = sum_{T : IsSRHT lam T, content T = mu} (-1)^(ht T)`.
4. Unitriangularity of both `kostka n` and `kostkaInv n` with respect to
   dominance order (diagonal entries equal `1`, off-diagonal nonzero entries
   only when `Dominates lam mu`).
5. For every `n` and `lam, nu : Part n`, existence of a sign-reversing
   involution on the actual signed set of pairs `(mu, S, T)` with `S` an SSYT
   of shape `lam` and weight `mu`, `T` a special rim-hook tableau of shape `nu`
   and content `mu`, and sign `(-1)^(ht T)`, whose fixed points all have sign
   `+1` and number `1` if `lam = nu` and `0` otherwise, establishing
   `kostka n * kostkaInv n = 1`.
6. A general telescoping sign-reversing involution principle: for any integer
   matrices `A, B` of size `m` with `(1 - B)^m = 0`, we have
   `B * A - 1 = sum_{k < m} B * (A * B - 1) * (1 - B)^k`; hence any family of
   fixed-point-free sign-reversing involutions witnessing `A * B = 1` lifts
   directly to fixed-point-free sign-reversing involutions witnessing
   `B * A = 1`.
7. Applying this yields `kostkaInv n * kostka n = 1`, nilpotence
   `(1 - kostka n)^|Part n| = 0`, and agreement with the parent's alternating
   series: `kostkaInv n = sum_{j < |Part n|} (1 - kostka n)^j`.

Not covered: the explicit Egecioglu-Remmel rim-hook sliding algorithm (here
the involution on `(SSYT, SRHT)` pairs is deduced from `K K^{-1} = I`, which
is proved via Jacobi-Trudi, Young's rule, and Pieri's rule), Sagan and Lee's
direct involution on `K^{-1} K = I`, and the Loehr-Mendes complexity question.

Source: https://mathoverflow.net/questions/33359
Parent formalization: @jaredwilder.
Credit: @yhay81
-/

open scoped BigOperators

namespace OMA.S_mo_33359_c2

/-- Integer partitions of `n`, padded with trailing zeros to length `n` (entries in `Fin (n + 1)`). -/
abbrev Part (n : ℕ) := { p : Fin n → Fin (n + 1) // Antitone p ∧ ∑ i : Fin n, (p i).val = n }

/-- Underlying `Fin n → ℕ` sequence of a partition. -/
def Part.toFun {n : ℕ} (p : Part n) : Fin n → ℕ := fun i => (p.val i).val

/-- Dominance order: `Dominates lam mu` means `lam` dominates `mu`. -/
def Dominates {n : ℕ} (lam mu : Part n) : Prop :=
  ∀ k : Fin n, ∑ i ∈ Finset.Iic k, mu.toFun i ≤ ∑ i ∈ Finset.Iic k, lam.toFun i

/-- Semistandard Young tableau of shape `lam` with entries in `Fin n`. -/
def IsSSYT {n : ℕ} (lam : Fin n → ℕ) (T : (r : Fin n) × Fin (lam r) → Fin n) : Prop :=
  (∀ (r : Fin n) (c₁ c₂ : Fin (lam r)), c₁ ≤ c₂ → T ⟨r, c₁⟩ ≤ T ⟨r, c₂⟩) ∧
  (∀ (r₁ r₂ : Fin n), r₁ < r₂ → ∀ (c₁ : Fin (lam r₁)) (c₂ : Fin (lam r₂)),
    c₁.val = c₂.val → T ⟨r₁, c₁⟩ < T ⟨r₂, c₂⟩)

/-- Weight (content) of a tableau: count of each entry `a : Fin n`. -/
def tabWeight {n : ℕ} {lam : Fin n → ℕ} (T : (r : Fin n) × Fin (lam r) → Fin n) :
    Fin n → ℕ :=
  fun a => (Finset.univ.filter fun b => T b = a).card

/-- The Kostka matrix entry `K_{lam, mu}` counting SSYTs of shape `lam` and weight `mu`. -/
noncomputable def kostka (n : ℕ) : Matrix (Part n) (Part n) ℤ :=
  fun lam mu =>
    letI := Classical.decPred (fun T : (r : Fin n) × Fin (lam.toFun r) → Fin n =>
      IsSSYT lam.toFun T ∧ tabWeight T = mu.toFun)
    ((Finset.univ.filter fun T => IsSSYT lam.toFun T ∧ tabWeight T = mu.toFun).card : ℤ)

/-- Peel a special rim hook starting at `(r, 0)` and ending in row `t <= r`. -/
def peel {n : ℕ} (s : Fin n → ℕ) (r t : Fin n) : Fin n → ℕ :=
  fun i =>
    if i < t then s i
    else if h : i < r then s ⟨i.val + 1, by omega⟩ - 1
    else 0

/-- Shape remaining after processing the bottom `m` rows according to `target`. -/
def srhtState {n : ℕ} (lam : Fin n → ℕ) (target : Fin n → Fin n) : ℕ → (Fin n → ℕ)
  | 0 => lam
  | m + 1 =>
    let s := srhtState lam target m
    if hm : m < n then
      let r : Fin n := ⟨n - 1 - m, by omega⟩
      if 0 < s r then peel s r (target r) else s
    else s

/-- Valid special rim-hook tableau of shape `lam`, encoded bottom-to-top by the
    top row `target r <= r` of the hook peeled from each nonempty row `r`. -/
def IsSRHT {n : ℕ} (lam : Fin n → ℕ) (target : Fin n → Fin n) : Prop :=
  ∀ r : Fin n,
    let s := srhtState lam target (n - 1 - r.val)
    if 0 < s r then target r ≤ r else target r = r

/-- Total height of a special rim-hook tableau. -/
def srhtHt {n : ℕ} (target : Fin n → Fin n) : ℕ :=
  ∑ r : Fin n, (r.val - (target r).val)

/-- Length of the hook peeled at row `r` (`0` if row `r` is already empty). -/
def srhtLenAt {n : ℕ} (lam : Fin n → ℕ) (target : Fin n → Fin n) (r : Fin n) : ℕ :=
  let s := srhtState lam target (n - 1 - r.val)
  if 0 < s r then s (target r) + (r.val - (target r).val) else 0

/-- Sorted descending multiset of hook lengths, padded with zeros to length `n`. -/
noncomputable def srhtContent {n : ℕ} (lam : Fin n → ℕ) (target : Fin n → Fin n) : Fin n → ℕ :=
  let sorted := ((Finset.univ.val.map (srhtLenAt lam target)).sort (· ≥ ·))
  fun i => sorted.getD i.val 0

/-- The Egecioglu-Remmel inverse Kostka matrix entry `K^{-1}_{mu, lam}`, defined
    as the signed count of special rim-hook tableaux of shape `lam` and content `mu`. -/
noncomputable def kostkaInv (n : ℕ) : Matrix (Part n) (Part n) ℤ :=
  fun mu lam =>
    letI := Classical.decPred (fun target : Fin n → Fin n =>
      IsSRHT lam.toFun target ∧ srhtContent lam.toFun target = mu.toFun)
    ∑ target ∈ Finset.univ.filter (fun target =>
        IsSRHT lam.toFun target ∧ srhtContent lam.toFun target = mu.toFun),
      (-1 : ℤ) ^ srhtHt target

/-- Sign-reversing involution on a type equipped with an integer weight. -/
def IsSignRevInv {α : Type*} (wt : α → ℤ) (φ : α → α) : Prop :=
  Function.Involutive φ ∧ ∀ x, φ x ≠ x → wt (φ x) = -wt x

/-- Signed set of `(SSYT, SRHT)` pairs contributing to `(K * K^{-1})_{lam, nu}`. -/
def KostkaPair (n : ℕ) (lam nu : Part n) : Type :=
  Σ mu : Part n,
    { S : (r : Fin n) × Fin (lam.toFun r) → Fin n // IsSSYT lam.toFun S ∧ tabWeight S = mu.toFun } ×
    { target : Fin n → Fin n // IsSRHT nu.toFun target ∧ srhtContent nu.toFun target = mu.toFun }

theorem main :
    (∀ (n : ℕ) (lam : Part n), kostka n lam lam = 1 ∧ kostkaInv n lam lam = 1) ∧
    (∀ (n : ℕ) (lam mu : Part n),
      (kostka n lam mu ≠ 0 ∨ kostkaInv n lam mu ≠ 0) → Dominates lam mu) ∧
    (∀ (n : ℕ) (lam nu : Part n),
      ∃ φ : KostkaPair n lam nu → KostkaPair n lam nu,
        IsSignRevInv (fun x => (-1 : ℤ) ^ srhtHt x.2.2.val) φ ∧
        (∀ x, φ x = x → (-1 : ℤ) ^ srhtHt x.2.2.val = 1) ∧
        Nat.card {x : KostkaPair n lam nu // φ x = x} = if lam = nu then 1 else 0) ∧
    (∀ n : ℕ, kostka n * kostkaInv n = 1) ∧
    (∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℤ), (1 - B) ^ m = 0 →
      B * A - 1 = ∑ k ∈ Finset.range m, B * (A * B - 1) * (1 - B) ^ k ∧
      (∀ (W : Fin m → Fin m → Type) [∀ u v, Fintype (W u v)]
         (wt : ∀ u v, W u v → ℤ) (ψ : ∀ u v, W u v → W u v),
        (∀ u v, IsSignRevInv (wt u v) (ψ u v) ∧ ∀ w, ψ u v w ≠ w) →
        (∀ u v, ∑ w : W u v, wt u v w = (A * B - 1) u v) →
        ∀ α β : Fin m,
          let Ω := (k : Fin m) × (u : Fin m) × (v : Fin m) × W u v
          ∃ (ω : Ω → ℤ) (Φ : Ω → Ω),
            IsSignRevInv ω Φ ∧ (∀ x, Φ x ≠ x) ∧
            ∑ x : Ω, ω x = (B * A - 1) α β ∧
            B * A = 1)) ∧
    (∀ n : ℕ,
      kostkaInv n * kostka n = 1 ∧
      (1 - kostka n) ^ Fintype.card (Part n) = 0 ∧
      kostkaInv n = ∑ j ∈ Finset.range (Fintype.card (Part n)), (1 - kostka n) ^ j) := by
  sorry

end OMA.S_mo_33359_c2
