import OMAStatements.S_mo_476452_c2

/-! # Proof of `mo-476452-c2` -/

open scoped BigOperators Matrix
open Polynomial

namespace OMA.P_mo_476452_c2

open OMA.S_mo_476452_c2

/-! ### Part 1: Parent family verbatim -/

private lemma seq_eq (c : ℕ) : ∀ n : ℕ, seq c n = ((n : ℤ) + c) * (n.factorial : ℤ)
  | 0 => by simp [seq]
  | 1 => by simp [seq]; ring
  | n + 2 => by
    have h1 := seq_eq c (n + 1)
    have h0 := seq_eq c n
    simp only [seq, h1, h0, Nat.factorial_succ]
    push_cast
    ring

private lemma ratio_eq (c : ℕ) (hc : 2 ≤ c) (k : ℕ) : ratio c k = formula c k := by
  unfold ratio formula
  rw [seq_eq c (k + 1), seq_eq c k, Nat.factorial_succ]
  push_cast
  have hc0 : (k : ℚ) + c ≠ 0 := by positivity
  have hf0 : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  ring

/-! ### Parts 2–3: Constant-coefficient case (`b₁ = b₃ = 0`) -/

private lemma linRec_const_succ2 {R : Type*} [CommRing R] (b₂ b₄ a₀ a₁ : R) (n : ℕ) :
    linRec 0 b₂ 0 b₄ a₀ a₁ (n + 2) =
      b₂ * linRec 0 b₂ 0 b₄ a₀ a₁ (n + 1) + b₄ * linRec 0 b₂ 0 b₄ a₀ a₁ n := by
  simp [linRec]

private lemma linRec_compMat {R : Type*} [CommRing R] (b₂ b₄ a₀ a₁ : R) :
    ∀ n : ℕ,
      ![linRec 0 b₂ 0 b₄ a₀ a₁ (n + 1), linRec 0 b₂ 0 b₄ a₀ a₁ n] =
        (compMat b₂ b₄ ^ n) *ᵥ ![a₁, a₀]
  | 0 => by simp [linRec]
  | n + 1 => by
    have ih := linRec_compMat b₂ b₄ a₀ a₁ n
    have hstep :
        ![linRec 0 b₂ 0 b₄ a₀ a₁ (n + 2), linRec 0 b₂ 0 b₄ a₀ a₁ (n + 1)] =
          compMat b₂ b₄ *ᵥ ![linRec 0 b₂ 0 b₄ a₀ a₁ (n + 1), linRec 0 b₂ 0 b₄ a₀ a₁ n] := by
      ext i
      fin_cases i
      · simp [compMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, linRec_const_succ2]
      · simp [compMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hstep, ih, pow_succ', Matrix.mulVec_mulVec]

private lemma linRec_add_const {R : Type*} [CommRing R] (b₂ b₄ a₀ a₁ : R) (n : ℕ) :
    ∀ u : ℕ,
      linRec 0 b₂ 0 b₄ a₀ a₁ (n + u + 1) =
        linRec 0 b₂ 0 b₄ 0 1 (u + 1) * linRec 0 b₂ 0 b₄ a₀ a₁ (n + 1) +
        b₄ * linRec 0 b₂ 0 b₄ 0 1 u * linRec 0 b₂ 0 b₄ a₀ a₁ n
  | 0 => by simp [linRec]
  | 1 => by simp [linRec]
  | u + 2 => by
    have ih1 := linRec_add_const b₂ b₄ a₀ a₁ n (u + 1)
    have ih0 := linRec_add_const b₂ b₄ a₀ a₁ n u
    have ha : n + (u + 2) + 1 = (n + u + 1) + 2 := by omega
    rw [ha, linRec_const_succ2]
    have ha1 : (n + u + 1) + 1 = n + (u + 1) + 1 := by omega
    rw [ha1, ih1, ih0, linRec_const_succ2 b₂ b₄ 0 1 (u + 1), linRec_const_succ2 b₂ b₄ 0 1 u]
    ring

private lemma U_add_eq {R : Type*} [CommRing R] (b₂ b₄ : R) (n : ℕ) :
    ∀ u : ℕ,
      linRec 0 b₂ 0 b₄ 0 1 (n + u) =
        linRec 0 b₂ 0 b₄ 0 1 n * linRec 0 b₂ 0 b₄ 0 1 (u + 1) +
        linRec 0 b₂ 0 b₄ 0 1 (n + 1) * linRec 0 b₂ 0 b₄ 0 1 u -
        b₂ * linRec 0 b₂ 0 b₄ 0 1 n * linRec 0 b₂ 0 b₄ 0 1 u
  | 0 => by simp [linRec]
  | 1 => by simp [linRec]; ring
  | u + 2 => by
    have ih1 := U_add_eq b₂ b₄ n (u + 1)
    have ih0 := U_add_eq b₂ b₄ n u
    have ha : n + (u + 2) = (n + u) + 2 := by omega
    rw [ha, linRec_const_succ2]
    have ha1 : (n + u) + 1 = n + (u + 1) := by omega
    rw [ha1, ih1, ih0, linRec_const_succ2 b₂ b₄ 0 1 (u + 1), linRec_const_succ2 b₂ b₄ 0 1 u]
    ring

private lemma part2 (R : Type*) [CommRing R] (b₂ b₄ a₀ a₁ : R) :
    let a := linRec 0 b₂ 0 b₄ a₀ a₁
    let U := linRec 0 b₂ 0 b₄ 0 1
    (∀ n : ℕ, ![a (n + 1), a n] = (compMat b₂ b₄ ^ n) *ᵥ ![a₁, a₀]) ∧
    (∀ n u : ℕ, a (n + u + 1) = U (u + 1) * a (n + 1) + b₄ * U u * a n) ∧
    (∀ n : ℕ, U (2 * n) = U n * (2 * U (n + 1) - b₂ * U n)) ∧
    (∀ n : ℕ, U (2 * n + 1) = U (n + 1) ^ 2 + b₄ * U n ^ 2) := by
  refine ⟨linRec_compMat b₂ b₄ a₀ a₁, linRec_add_const b₂ b₄ a₀ a₁, ?_, ?_⟩
  · intro n
    have h := U_add_eq b₂ b₄ n n
    have h2 : n + n = 2 * n := by omega
    rw [h2] at h
    rw [h]; ring
  · intro n
    have h := linRec_add_const b₂ b₄ 0 1 n n
    have h2 : n + n + 1 = 2 * n + 1 := by omega
    rw [h2] at h
    rw [h]; ring

private lemma part3_add (K : Type*) [Field K] (b₂ b₄ : K) (n u : ℕ)
    (hn : linRec 0 b₂ 0 b₄ 0 1 n ≠ 0)
    (hu : linRec 0 b₂ 0 b₄ 0 1 u ≠ 0)
    (_hnu : linRec 0 b₂ 0 b₄ 0 1 (n + u) ≠ 0) :
    linRec 0 b₂ 0 b₄ 0 1 (n + u + 1) / linRec 0 b₂ 0 b₄ 0 1 (n + u) =
      ((linRec 0 b₂ 0 b₄ 0 1 (n + 1) / linRec 0 b₂ 0 b₄ 0 1 n) *
        (linRec 0 b₂ 0 b₄ 0 1 (u + 1) / linRec 0 b₂ 0 b₄ 0 1 u) + b₄) /
      ((linRec 0 b₂ 0 b₄ 0 1 (n + 1) / linRec 0 b₂ 0 b₄ 0 1 n) +
        (linRec 0 b₂ 0 b₄ 0 1 (u + 1) / linRec 0 b₂ 0 b₄ 0 1 u) - b₂) := by
  have hden_eq := U_add_eq b₂ b₄ n u
  have hnum_eq := linRec_add_const b₂ b₄ 0 1 n u
  have h1 :
      (linRec 0 b₂ 0 b₄ 0 1 (n + 1) / linRec 0 b₂ 0 b₄ 0 1 n) *
        (linRec 0 b₂ 0 b₄ 0 1 (u + 1) / linRec 0 b₂ 0 b₄ 0 1 u) + b₄ =
      linRec 0 b₂ 0 b₄ 0 1 (n + u + 1) /
        (linRec 0 b₂ 0 b₄ 0 1 n * linRec 0 b₂ 0 b₄ 0 1 u) := by
    rw [hnum_eq]
    field_simp [hn, hu]
  have h2 :
      linRec 0 b₂ 0 b₄ 0 1 (n + 1) / linRec 0 b₂ 0 b₄ 0 1 n +
        linRec 0 b₂ 0 b₄ 0 1 (u + 1) / linRec 0 b₂ 0 b₄ 0 1 u - b₂ =
      linRec 0 b₂ 0 b₄ 0 1 (n + u) /
        (linRec 0 b₂ 0 b₄ 0 1 n * linRec 0 b₂ 0 b₄ 0 1 u) := by
    rw [hden_eq]
    field_simp [hn, hu]
    ring
  rw [h1, h2, div_div_div_cancel_right₀ (mul_ne_zero hn hu)]

private lemma part3 (K : Type*) [Field K] (b₂ b₄ : K) :
    let U := linRec 0 b₂ 0 b₄ 0 1
    (∀ n u : ℕ, U n ≠ 0 → U u ≠ 0 → U (n + u) ≠ 0 →
      U (n + u + 1) / U (n + u) =
        ((U (n + 1) / U n) * (U (u + 1) / U u) + b₄) /
        ((U (n + 1) / U n) + (U (u + 1) / U u) - b₂)) ∧
    (∀ n : ℕ, U n ≠ 0 → U (2 * n) ≠ 0 →
      U (2 * n + 1) / U (2 * n) =
        ((U (n + 1) / U n) ^ 2 + b₄) / (2 * (U (n + 1) / U n) - b₂)) := by
  refine ⟨part3_add K b₂ b₄, ?_⟩
  intro n hn h2n
  have h := part3_add K b₂ b₄ n n hn hn (by simpa [two_mul] using h2n)
  simpa [two_mul, sq] using h

/-! ### Parts 4–6: Four-parameter hypergeometric family -/

private lemma hypSeq_rec {R : Type*} [CommRing R] (r s p q : R) (n : ℕ) :
    let t := p * (s - r) - q
    let b₁ := r * p
    let b₂ := p * (2 * r - s) + 2 * q
    let b₃ := r * p * t
    let b₄ := (q - r * p) * t
    hypSeq r s p q (n + 2) =
      (b₁ * ((n + 2 : ℕ) : R) + b₂) * hypSeq r s p q (n + 1) +
      (b₃ * ((n + 2 : ℕ) : R) + b₄) * hypSeq r s p q n := by
  simp only [hypSeq, Finset.prod_range_succ]
  push_cast
  ring

private lemma hypSeq_eq_linRec {R : Type*} [CommRing R] (r s p q : R) :
    let t := p * (s - r) - q
    let b₁ := r * p
    let b₂ := p * (2 * r - s) + 2 * q
    let b₃ := r * p * t
    let b₄ := (q - r * p) * t
    ∀ n : ℕ, hypSeq r s p q n =
      linRec b₁ b₂ b₃ b₄ s (s * (r * p + q) + r * (r * p + q)) n
  | 0 => by simp [hypSeq, linRec]
  | 1 => by simp [hypSeq, linRec]; ring
  | n + 2 => by
    have ih1 := hypSeq_eq_linRec r s p q (n + 1)
    have ih0 := hypSeq_eq_linRec r s p q n
    rw [hypSeq_rec r s p q n, ih1, ih0]
    rfl

private lemma part5 (K : Type*) [Field K] (r s p q : K) (n : ℕ) (h : hypSeq r s p q n ≠ 0) :
    hypSeq r s p q (n + 1) / hypSeq r s p q n =
      (r * ((n + 1 : ℕ) : K) + s) * (r * p * ((n + 1 : ℕ) : K) + q) /
        (r * (n : K) + s) := by
  have hrs : r * (n : K) + s ≠ 0 := left_ne_zero_of_mul (by simpa [hypSeq] using h)
  have hprod : (∏ j ∈ Finset.range n, (r * p * ((j + 1 : ℕ) : K) + q)) ≠ 0 :=
    right_ne_zero_of_mul (by simpa [hypSeq] using h)
  simp only [hypSeq, Finset.prod_range_succ]
  field_simp [hrs, hprod]

private lemma odd_prod_eq_doubleFactorial :
    ∀ n : ℕ, (∏ j ∈ Finset.range n, ((2 : ℤ) * 1 * ((j + 1 : ℕ) : ℤ) + (-1))) =
      ((2 * n - 1).doubleFactorial : ℤ)
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [Finset.prod_range_succ, odd_prod_eq_doubleFactorial (n + 1)]
    have h1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    have h2 : 2 * (n + 2) - 1 = (2 * n + 1) + 2 := by omega
    rw [h1, h2, Nat.doubleFactorial_add_two]
    push_cast
    ring

private lemma part6 (n : ℕ) :
    hypSeq (2 : ℤ) 1 1 (-1) n = ((2 * n + 1).doubleFactorial : ℤ) := by
  cases n with
  | zero => simp [hypSeq]
  | succ n =>
    simp only [hypSeq, odd_prod_eq_doubleFactorial (n + 1)]
    have h1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    have h2 : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    rw [h1, h2, Nat.doubleFactorial_add_two]
    push_cast
    ring

/-! ### Parts 7–9: Three-parameter d'Alembert family and derangements -/

private lemma part7 (R : Type*) [CommRing R] (α β γ a₀ a₁ : R) :
    let a := linRec α (β - γ) (γ * α) (γ * (β - α)) a₀ a₁
    ∀ n : ℕ, a (n + 1) - (α * ((n + 1 : ℕ) : R) + β) * a n =
      (-γ) ^ n * (a₁ - (α + β) * a₀)
  | 0 => by simp [linRec]
  | n + 1 => by
    have ih := part7 R α β γ a₀ a₁ n
    simp only [linRec]
    have hstep :
        (α * ((n + 2 : ℕ) : R) + (β - γ)) * linRec α (β - γ) (γ * α) (γ * (β - α)) a₀ a₁ (n + 1) +
        (γ * α * ((n + 2 : ℕ) : R) + γ * (β - α)) * linRec α (β - γ) (γ * α) (γ * (β - α)) a₀ a₁ n -
        (α * ((n + 2 : ℕ) : R) + β) * linRec α (β - γ) (γ * α) (γ * (β - α)) a₀ a₁ (n + 1) =
        (-γ) * (linRec α (β - γ) (γ * α) (γ * (β - α)) a₀ a₁ (n + 1) -
          (α * ((n + 1 : ℕ) : R) + β) * linRec α (β - γ) (γ * α) (γ * (β - α)) a₀ a₁ n) := by
      push_cast
      ring
    rw [hstep, ih, pow_succ']
    ring

private lemma part8 (K : Type*) [Field K] (α β γ a₀ : K) :
    let a := linRec α (β - γ) (γ * α) (γ * (β - α)) a₀ ((α + β) * a₀)
    (∀ n : ℕ, a n ≠ 0 → a (n + 1) / a n = α * ((n + 1 : ℕ) : K) + β) ∧
    (∀ n u : ℕ, a n ≠ 0 → a u ≠ 0 → a (n + u) ≠ 0 →
      a (n + u + 1) / a (n + u) =
        a (n + 1) / a n + a (u + 1) / a u - (α + β)) ∧
    (∀ n : ℕ, a n ≠ 0 → a (2 * n) ≠ 0 →
      a (2 * n + 1) / a (2 * n) = 2 * (a (n + 1) / a n) - (α + β)) := by
  have hrat : ∀ n : ℕ,
      linRec α (β - γ) (γ * α) (γ * (β - α)) a₀ ((α + β) * a₀) n ≠ 0 →
      linRec α (β - γ) (γ * α) (γ * (β - α)) a₀ ((α + β) * a₀) (n + 1) /
        linRec α (β - γ) (γ * α) (γ * (β - α)) a₀ ((α + β) * a₀) n =
        α * ((n + 1 : ℕ) : K) + β := by
    intro n hn
    have h := part7 K α β γ a₀ ((α + β) * a₀) n
    simp only [sub_self, mul_zero] at h
    have heq : linRec α (β - γ) (γ * α) (γ * (β - α)) a₀ ((α + β) * a₀) (n + 1) =
        (α * ((n + 1 : ℕ) : K) + β) *
          linRec α (β - γ) (γ * α) (γ * (β - α)) a₀ ((α + β) * a₀) n :=
      sub_eq_zero.mp h
    rw [heq, mul_div_cancel_right₀ _ hn]
  refine ⟨hrat, ?_, ?_⟩
  · intro n u hn hu hnu
    rw [hrat (n + u) hnu, hrat n hn, hrat u hu]
    push_cast
    ring
  · intro n hn h2n
    rw [hrat (2 * n) h2n, hrat n hn]
    push_cast
    ring

private lemma part9 :
    let D := linRec (1 : ℤ) (-1) 1 (-1) 1 0
    (∀ n : ℕ, D (n + 1) = ((n + 1 : ℕ) : ℤ) * D n + (-1) ^ (n + 1)) ∧
    (∀ n : ℕ, 2 ≤ n → 1 ≤ D n ∧
      (D (n + 1) : ℚ) / (D n : ℚ) = ((n + 1 : ℕ) : ℚ) + (-1) ^ (n + 1) / (D n : ℚ)) := by
  have hrec : ∀ n : ℕ,
      linRec (1 : ℤ) (-1) 1 (-1) 1 0 (n + 1) =
        ((n + 1 : ℕ) : ℤ) * linRec (1 : ℤ) (-1) 1 (-1) 1 0 n + (-1) ^ (n + 1) := by
    intro n
    have h := part7 ℤ 1 0 1 1 0 n
    have heq : linRec (1 : ℤ) (0 - 1) (1 * 1) (1 * (0 - 1)) 1 0 =
        linRec (1 : ℤ) (-1) 1 (-1) 1 0 := by norm_num
    rw [heq] at h
    have hp : (-1 : ℤ) ^ (n + 1) = (-1 : ℤ) ^ n * (0 - (1 + 0) * 1) := by rw [pow_succ]; ring
    linarith [h, hp]
  have hpos : ∀ n : ℕ, 2 ≤ n → 1 ≤ linRec (1 : ℤ) (-1) 1 (-1) 1 0 n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [linRec]
    | succ m hm ih =>
      rw [hrec m]
      have hsign : (-1 : ℤ) ≤ (-1 : ℤ) ^ (m + 1) := by
        rcases neg_one_pow_eq_or ℤ (m + 1) with h1 | h1
        · rw [h1]; norm_num
        · rw [h1]
      have hmul : 3 * 1 ≤ ((m + 1 : ℕ) : ℤ) * linRec (1 : ℤ) (-1) 1 (-1) 1 0 m :=
        mul_le_mul (by omega) ih (by norm_num) (by omega)
      omega
  refine ⟨hrec, ?_⟩
  intro n hn
  have h1 := hpos n hn
  refine ⟨h1, ?_⟩
  have hDne : ((linRec (1 : ℤ) (-1) 1 (-1) 1 0 n : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (by omega)
  have hq : ((linRec (1 : ℤ) (-1) 1 (-1) 1 0 (n + 1) : ℤ) : ℚ) =
      ((n + 1 : ℕ) : ℚ) * ((linRec (1 : ℤ) (-1) 1 (-1) 1 0 n : ℤ) : ℚ) + (-1) ^ (n + 1) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) (hrec n)
    simpa [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] using this
  rw [hq]
  field_simp [hDne]

/-! ### Part 10: Super-factorial growth in `ℤ` -/

private lemma linRec_nonneg (b₁ b₂ b₃ b₄ a₀ a₁ : ℤ)
    (hb₁ : 1 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃) (hb₄ : 0 ≤ b₄)
    (ha₀ : 0 ≤ a₀) (ha₁ : 1 ≤ a₁) :
    ∀ n : ℕ, 0 ≤ linRec b₁ b₂ b₃ b₄ a₀ a₁ n
  | 0 => ha₀
  | 1 => by simp only [linRec]; omega
  | n + 2 => by
    have h1 := linRec_nonneg b₁ b₂ b₃ b₄ a₀ a₁ hb₁ hb₂ hb₃ hb₄ ha₀ ha₁ (n + 1)
    have h0 := linRec_nonneg b₁ b₂ b₃ b₄ a₀ a₁ hb₁ hb₂ hb₃ hb₄ ha₀ ha₁ n
    simp only [linRec]
    exact add_nonneg (mul_nonneg (by nlinarith) h1) (mul_nonneg (by nlinarith) h0)

private lemma part10 (b₁ b₂ b₃ b₄ a₀ a₁ : ℤ)
    (hb₁ : 1 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃) (hb₄ : 0 ≤ b₄)
    (ha₀ : 0 ≤ a₀) (ha₁ : 1 ≤ a₁) :
    ∀ n : ℕ, 1 ≤ n → (n.factorial : ℤ) ≤ linRec b₁ b₂ b₃ b₄ a₀ a₁ n
  | 0, h => by omega
  | 1, _ => by simpa [linRec] using ha₁
  | 2, _ => by
    simp only [linRec]
    norm_num
    nlinarith
  | n + 3, _ => by
    have ih := part10 b₁ b₂ b₃ b₄ a₀ a₁ hb₁ hb₂ hb₃ hb₄ ha₀ ha₁ (n + 2) (by omega)
    have hnn := linRec_nonneg b₁ b₂ b₃ b₄ a₀ a₁ hb₁ hb₂ hb₃ hb₄ ha₀ ha₁ (n + 1)
    have hrec : linRec b₁ b₂ b₃ b₄ a₀ a₁ (n + 3) =
        (b₁ * ((n + 3 : ℕ) : ℤ) + b₂) * linRec b₁ b₂ b₃ b₄ a₀ a₁ (n + 2) +
        (b₃ * ((n + 3 : ℕ) : ℤ) + b₄) * linRec b₁ b₂ b₃ b₄ a₀ a₁ (n + 1) := rfl
    rw [hrec, Nat.factorial_succ]
    have hcoef1 : ((n + 3 : ℕ) : ℤ) ≤ b₁ * ((n + 3 : ℕ) : ℤ) + b₂ := by nlinarith
    have hcoef2 : 0 ≤ (b₃ * ((n + 3 : ℕ) : ℤ) + b₄) * linRec b₁ b₂ b₃ b₄ a₀ a₁ (n + 1) :=
      mul_nonneg (by nlinarith) hnn
    have hmul : ((n + 3 : ℕ) : ℤ) * ((n + 2).factorial : ℤ) ≤
        (b₁ * ((n + 3 : ℕ) : ℤ) + b₂) * linRec b₁ b₂ b₃ b₄ a₀ a₁ (n + 2) :=
      mul_le_mul hcoef1 ih (by positivity) (by nlinarith)
    have hf : ((n + 2 + 1 : ℕ) : ℤ) = ((n + 3 : ℕ) : ℤ) := by omega
    rw [Int.natCast_mul, hf]
    linarith

/-! ### Part 11: Non-existence of rational doubling for `n!` -/

private noncomputable def toPP (k : ℕ) :
    MvPolynomial (Option (Fin (k + 1))) ℚ →+* Polynomial (Polynomial ℚ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) fun v =>
    match v with
    | none => Polynomial.C Polynomial.X
    | some j =>
      Polynomial.X *
        Polynomial.C (∏ i ∈ Finset.range j.val, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℚ)))

private noncomputable def evalPP (F : Polynomial (Polynomial ℚ)) (n : ℕ) : ℚ :=
  (F.map (Polynomial.evalRingHom (n : ℚ))).eval (n.factorial : ℚ)

private lemma factorial_add_eq (n : ℕ) :
    ∀ j : ℕ, (n + j).factorial = n.factorial * ∏ i ∈ Finset.range j, (n + (i + 1))
  | 0 => by simp
  | j + 1 => by
    rw [Finset.prod_range_succ, ← mul_assoc, ← factorial_add_eq n j]
    have h : n + (j + 1) = (n + j) + 1 := by omega
    rw [h, Nat.factorial_succ]
    ring

private lemma evalPP_toPP (k : ℕ) (P : MvPolynomial (Option (Fin (k + 1))) ℚ) (n : ℕ) :
    evalPP (toPP k P) n = evalFactWindow k P n := by
  let ev : Polynomial (Polynomial ℚ) →+* ℚ :=
    (Polynomial.evalRingHom (n.factorial : ℚ)).comp
      (Polynomial.mapRingHom (Polynomial.evalRingHom (n : ℚ)))
  change ev (toPP k P) = evalFactWindow k P n
  induction P using MvPolynomial.induction_on with
  | C q =>
    simp [ev, toPP, evalFactWindow]
  | add p q hp hq =>
    simp only [map_add, evalFactWindow] at hp hq ⊢
    rw [hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, evalFactWindow] at hp ⊢
    rw [hp]
    congr 1
    simp only [toPP, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
    cases v with
    | none => simp [ev]
    | some j =>
      simp only [ev, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C, Polynomial.coe_evalRingHom,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_add]
      have hfac := congrArg (fun m : ℕ => (m : ℚ)) (factorial_add_eq n j.val)
      simpa [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using hfac.symm

private abbrev evalQ (p : Polynomial ℚ) (n : ℕ) : ℝ :=
  ((p.eval (n : ℚ) : ℚ) : ℝ)

private lemma exists_poly_upper (p : Polynomial ℚ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → |evalQ p n| ≤ C * (n : ℝ) ^ p.natDegree := by
  refine ⟨(∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)|) + 1, by positivity, ?_⟩
  intro n hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hev : evalQ p n =
      ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℝ) * (n : ℝ) ^ i := by
    unfold evalQ
    rw [Polynomial.eval_eq_sum_range]
    push_cast
    rfl
  rw [hev]
  calc
    |∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℝ) * (n : ℝ) ^ i|
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ) * (n : ℝ) ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)| * (n : ℝ) ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) i)]
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)| * (n : ℝ) ^ p.natDegree := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hle : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hle) (abs_nonneg _)
    _ = (∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)|) * (n : ℝ) ^ p.natDegree := by
        rw [Finset.sum_mul]
    _ ≤ ((∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)|) + 1) * (n : ℝ) ^ p.natDegree := by
        nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) p.natDegree]

private lemma exists_poly_lower (p : Polynomial ℚ) (hp : p ≠ 0) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ 1 ≤ N ∧
      ∀ n : ℕ, N ≤ n → c * (n : ℝ) ^ p.natDegree ≤ |evalQ p n| := by
  set d := p.natDegree
  set lc : ℝ := |(p.leadingCoeff : ℝ)|
  have hlc : 0 < lc := abs_pos.mpr (by exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hp)
  cases hd : d with
  | zero =>
    refine ⟨lc / 2, 1, by positivity, le_rfl, ?_⟩
    intro n _
    have hp0 : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hev0 : evalQ p n = (p.coeff 0 : ℝ) := by
      unfold evalQ
      conv_lhs => rw [hp0]
      rw [Polynomial.eval_C]
    rw [hev0]
    have hlc0 : lc = |(p.coeff 0 : ℝ)| := by
      change |((p.coeff p.natDegree : ℚ) : ℝ)| = |(p.coeff 0 : ℝ)|
      rw [show p.natDegree = 0 from hd]
    rw [hlc0, pow_zero, mul_one]
    linarith [abs_nonneg (p.coeff 0 : ℝ)]
  | succ d' =>
    let tail : ℝ := ∑ i ∈ Finset.range (d' + 1), |(p.coeff i : ℝ)|
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * tail / lc + 1)
    refine ⟨lc / 2, max N 1, by positivity, le_max_right _ _, ?_⟩
    intro n hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hn
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hn
    have htail_le : tail ≤ (lc / 2) * (n : ℝ) := by
      have : 2 * tail / lc < (n : ℝ) := by linarith
      have hmul := (div_lt_iff₀ hlc).mp this
      linarith
    have hev : evalQ p n =
        (p.leadingCoeff : ℝ) * (n : ℝ) ^ (d' + 1) +
        ∑ i ∈ Finset.range (d' + 1), (p.coeff i : ℝ) * (n : ℝ) ^ i := by
      unfold evalQ
      rw [Polynomial.eval_eq_sum_range, show p.natDegree = d' + 1 from hd, Finset.sum_range_succ]
      push_cast
      have : p.coeff (d' + 1) = p.leadingCoeff := by
        change p.coeff (d' + 1) = p.coeff p.natDegree
        rw [show p.natDegree = d' + 1 from hd]
      rw [this, add_comm]
    have hrest :
        |∑ i ∈ Finset.range (d' + 1), (p.coeff i : ℝ) * (n : ℝ) ^ i| ≤
          tail * (n : ℝ) ^ d' := by
      calc
        |∑ i ∈ Finset.range (d' + 1), (p.coeff i : ℝ) * (n : ℝ) ^ i|
          ≤ ∑ i ∈ Finset.range (d' + 1), |(p.coeff i : ℝ)| * (n : ℝ) ^ i := by
            calc _ ≤ ∑ i ∈ Finset.range (d' + 1), |(p.coeff i : ℝ) * (n : ℝ) ^ i| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = _ := Finset.sum_congr rfl fun i _ => by
                  rw [abs_mul]; congr 1
                  exact abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) i)
        _ ≤ ∑ i ∈ Finset.range (d' + 1), |(p.coeff i : ℝ)| * (n : ℝ) ^ d' := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hle : i ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hle) (abs_nonneg _)
        _ = tail * (n : ℝ) ^ d' := by rw [Finset.sum_mul]
    have hlead : |(p.leadingCoeff : ℝ) * (n : ℝ) ^ (d' + 1)| = lc * (n : ℝ) ^ (d' + 1) := by
      rw [abs_mul]; congr 1
      exact abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) (d' + 1))
    have hrev := abs_sub_abs_le_abs_sub ((p.leadingCoeff : ℝ) * (n : ℝ) ^ (d' + 1))
      (-(∑ i ∈ Finset.range (d' + 1), (p.coeff i : ℝ) * (n : ℝ) ^ i))
    simp only [sub_neg_eq_add, abs_neg] at hrev
    rw [hev]
    have hpow : (n : ℝ) ^ (d' + 1) = (n : ℝ) * (n : ℝ) ^ d' := pow_succ' _ _
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) d']

private lemma pow_le_factorial_eventually (M : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (M : ℝ) ^ n ≤ (n.factorial : ℝ) := by
  let B := max M 1
  refine ⟨2 * B + (2 * B) * B, ?_⟩
  have h2pow : ∀ k : ℕ, (2 * B : ℝ) ^ k ≤ ((2 * B + k).factorial : ℝ) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, add_zero]
      exact_mod_cast Nat.factorial_pos (2 * B)
    | succ k ih =>
      have hfac : ((2 * B + (k + 1)).factorial : ℝ) =
          ((2 * B + k + 1 : ℕ) : ℝ) * ((2 * B + k).factorial : ℝ) := by
        have h : 2 * B + (k + 1) = (2 * B + k) + 1 := by omega
        rw [h, Nat.factorial_succ]; push_cast; ring
      have hge : (2 * B : ℝ) ≤ ((2 * B + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * B ≤ 2 * B + k + 1)
      rw [pow_succ', hfac]
      exact mul_le_mul hge ih (by positivity) (by positivity)
  intro n hn
  set k := n - 2 * B
  have hnk : n = 2 * B + k := by omega
  have hle : 2 * B * B ≤ k := by
    have : 2 * B + 2 * B * B ≤ n := hn
    omega
  rw [hnk]
  have h1 : (B : ℝ) ^ (2 * B + k) = (B : ℝ) ^ (2 * B) * (B : ℝ) ^ k := pow_add _ _ _
  have h2 : (2 * B : ℝ) ^ k = (2 : ℝ) ^ k * (B : ℝ) ^ k := mul_pow 2 (B : ℝ) k
  have h3 : (B : ℝ) ^ (2 * B) ≤ (2 : ℝ) ^ k := by
    have hB2 : (B : ℝ) ≤ (2 : ℝ) ^ B := by
      exact_mod_cast (Nat.lt_two_pow_self (n := B)).le
    calc
      (B : ℝ) ^ (2 * B) ≤ ((2 : ℝ) ^ B) ^ (2 * B) := by gcongr
      _ = (2 : ℝ) ^ (2 * B * B) := by rw [← pow_mul]; ring_nf
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hle
  have hMB : (M : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_max_left M 1
  calc
    (M : ℝ) ^ (2 * B + k) ≤ (B : ℝ) ^ (2 * B + k) := by gcongr
    _ = (B : ℝ) ^ (2 * B) * (B : ℝ) ^ k := h1
    _ ≤ (2 : ℝ) ^ k * (B : ℝ) ^ k := by gcongr
    _ = (2 * B : ℝ) ^ k := h2.symm
    _ ≤ ((2 * B + k).factorial : ℝ) := h2pow k

private lemma choose_two_mul_bounds (n : ℕ) :
    2 ^ n ≤ Nat.choose (2 * n) n ∧ Nat.choose (2 * n) n ≤ 4 ^ n := by
  constructor
  · -- By induction: C(2(n+1), n+1) * (n+1) = (2n+2)(2n+1) * C(2n, n) ≥ 2(n+1) * C(2n, n)
    induction n with
    | zero => simp
    | succ n ih =>
      have hrec : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) =
          (4 * n + 2) * Nat.choose (2 * n) n := by
        have h2 : Nat.choose (2 * n + 2) (n + 1) * (n + 1) =
            (2 * n + 2) * Nat.choose (2 * n + 1) n :=
          (Nat.add_one_mul_choose_eq (2 * n + 1) n).symm
        have h3 : Nat.choose (2 * n + 1) n * (n + 1) =
            (2 * n + 1) * Nat.choose (2 * n) n := by
          have := Nat.add_one_mul_choose_eq (2 * n) n
          have hc : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
            have := Nat.choose_symm (n := 2 * n + 1) (k := n) (by omega)
            have hs : 2 * n + 1 - n = n + 1 := by omega
            rwa [hs] at this
          rw [hc] at this
          linarith
        have : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) * (n + 1) =
            (4 * n + 2) * Nat.choose (2 * n) n * (n + 1) := by
          have h1' : 2 * (n + 1) = 2 * n + 2 := by omega
          rw [h1']
          nlinarith [h2, h3]
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) this
      have hge : 2 * (n + 1) * 2 ^ n ≤ (4 * n + 2) * Nat.choose (2 * n) n := by
        have h1 : 2 * (n + 1) ≤ 4 * n + 2 := by omega
        exact Nat.mul_le_mul h1 ih
      have hlhs : (n + 1) * (2 ^ (n + 1)) = 2 * (n + 1) * 2 ^ n := by ring
      have : (n + 1) * (2 ^ (n + 1)) ≤ (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) := by
        linarith
      exact Nat.le_of_mul_le_mul_left this (Nat.succ_pos n)
  · calc
      Nat.choose (2 * n) n ≤ ∑ k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (2 * n) := Nat.sum_range_choose (2 * n)
      _ = 4 ^ n := by rw [pow_mul]; norm_num

private lemma pow_le_two_pow_eventually (d : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) ^ d ≤ (2 : ℝ) ^ n := by
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ d / (2 : ℝ) ^ n)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) 1 one_pos
  refine ⟨N, fun n hn => ?_⟩
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  linarith [(div_lt_iff₀ h2pos).mp hlt]

private lemma poly_bounds_evalPP (F : Polynomial (Polynomial ℚ)) (hF : F ≠ 0) :
    ∃ (c₁ c₂ : ℝ) (N : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ N ∧
      ∀ n : ℕ, N ≤ n →
        c₁ * (n : ℝ) ^ F.leadingCoeff.natDegree * (n.factorial : ℝ) ^ F.natDegree ≤
          |(evalPP F n : ℝ)| ∧
        |(evalPP F n : ℝ)| ≤
          c₂ * (n : ℝ) ^ F.leadingCoeff.natDegree * (n.factorial : ℝ) ^ F.natDegree := by
  set m := F.natDegree
  set d := F.leadingCoeff.natDegree
  have hlc_ne : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF
  obtain ⟨cl, Nl, hcl, hNl, hlow⟩ := exists_poly_lower F.leadingCoeff hlc_ne
  obtain ⟨cu, hcu, hupp⟩ := exists_poly_upper F.leadingCoeff
  cases hm : m with
  | zero =>
    refine ⟨cl, cu, Nl, hcl, hcu, hNl, ?_⟩
    intro n hn
    have hF0 : F = Polynomial.C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hm
    have hev : (evalPP F n : ℝ) = evalQ F.leadingCoeff n := by
      have hcoeff0 : F.coeff 0 = F.leadingCoeff := by
        change F.coeff 0 = F.coeff F.natDegree
        rw [show F.natDegree = 0 from hm]
      unfold evalPP evalQ
      conv_lhs => rw [hF0]
      rw [Polynomial.map_C, Polynomial.eval_C, hcoeff0, Polynomial.coe_evalRingHom]
    rw [hev, pow_zero, mul_one, mul_one]
    exact ⟨hlow n hn, hupp n (le_trans hNl hn)⟩
  | succ m' =>
    have hsum_bound : ∀ j ∈ Finset.range (m' + 1),
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
          |evalQ (F.coeff j) n| ≤ C * (n : ℝ) ^ (F.coeff j).natDegree :=
      fun j _ => exists_poly_upper (F.coeff j)
    choose Cj hCj_pos hCj using hsum_bound
    let Ctot : ℝ := ∑ j : Fin (m' + 1), Cj j.val (Finset.mem_range.mpr j.isLt)
    let Dmax : ℕ := (Finset.range (m' + 1)).sup (fun j => (F.coeff j).natDegree)
    obtain ⟨N2, hN2⟩ := pow_le_two_pow_eventually Dmax
    obtain ⟨Nf, hNf⟩ := pow_le_factorial_eventually 4
    obtain ⟨Nbig, hNbig⟩ := exists_nat_gt (2 * Ctot / cl + 1)
    let N := max (max Nl N2) (max Nf Nbig)
    refine ⟨cl / 2, cu + cl / 2, N, by positivity, by positivity,
      le_trans hNl (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
    intro n hn
    have hnl : Nl ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
    have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
    have hnf : Nf ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hnbig : Nbig ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    have hn1 : 1 ≤ n := le_trans hNl hnl
    have h1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hsplit : (evalPP F n : ℝ) =
        evalQ F.leadingCoeff n * (n.factorial : ℝ) ^ (m' + 1) +
        ∑ j ∈ Finset.range (m' + 1), evalQ (F.coeff j) n * (n.factorial : ℝ) ^ j := by
      unfold evalPP evalQ
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, show F.natDegree = m' + 1 from hm,
        Finset.sum_range_succ]
      push_cast
      have hlc_eq : F.coeff (m' + 1) = F.leadingCoeff := by
        change F.coeff (m' + 1) = F.coeff F.natDegree
        rw [show F.natDegree = m' + 1 from hm]
      rw [hlc_eq, add_comm]
      rfl
    have htail :
        |∑ j ∈ Finset.range (m' + 1), evalQ (F.coeff j) n * (n.factorial : ℝ) ^ j| ≤
          Ctot * (n : ℝ) ^ Dmax * (n.factorial : ℝ) ^ m' := by
      calc
        |∑ j ∈ Finset.range (m' + 1), evalQ (F.coeff j) n * (n.factorial : ℝ) ^ j|
          ≤ ∑ j ∈ Finset.range (m' + 1),
              |evalQ (F.coeff j) n| * (n.factorial : ℝ) ^ j := by
            calc _ ≤ ∑ j ∈ Finset.range (m' + 1),
                  |evalQ (F.coeff j) n * (n.factorial : ℝ) ^ j| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = _ := Finset.sum_congr rfl fun j _ => by
                  rw [abs_mul]; congr 1
                  exact abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial) j)
        _ = ∑ j : Fin (m' + 1),
              |evalQ (F.coeff j.val) n| * (n.factorial : ℝ) ^ j.val :=
            (Fin.sum_univ_eq_sum_range _ (m' + 1)).symm
        _ ≤ ∑ j : Fin (m' + 1),
              Cj j.val (Finset.mem_range.mpr j.isLt) * (n : ℝ) ^ Dmax * (n.factorial : ℝ) ^ m' := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hmem : j.val ∈ Finset.range (m' + 1) := Finset.mem_range.mpr j.isLt
            have hdeg : (F.coeff j.val).natDegree ≤ Dmax :=
              Finset.le_sup (f := fun i => (F.coeff i).natDegree) hmem
            have hjm : j.val ≤ m' := Nat.lt_succ_iff.mp j.isLt
            have hf1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
            calc
              |evalQ (F.coeff j.val) n| * (n.factorial : ℝ) ^ j.val
                ≤ (Cj j.val hmem * (n : ℝ) ^ (F.coeff j.val).natDegree) * (n.factorial : ℝ) ^ j.val :=
                  mul_le_mul_of_nonneg_right (hCj j.val hmem n hn1) (by positivity)
              _ ≤ (Cj j.val hmem * (n : ℝ) ^ Dmax) * (n.factorial : ℝ) ^ m' := by
                  refine mul_le_mul ?_ (pow_le_pow_right₀ hf1 hjm) (by positivity) ?_
                  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1r hdeg) (hCj_pos j.val hmem).le
                  · exact mul_nonneg (hCj_pos j.val hmem).le (by positivity)
        _ = Ctot * (n : ℝ) ^ Dmax * (n.factorial : ℝ) ^ m' := by
            simp only [Ctot, Finset.sum_mul]
    have htail_small : Ctot * (n : ℝ) ^ Dmax ≤ (cl / 2) * (n.factorial : ℝ) := by
      have hC_le : Ctot ≤ (cl / 2) * (n : ℝ) := by
        have hnb : (Nbig : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnbig
        have : 2 * Ctot / cl < (n : ℝ) := by linarith
        linarith [(div_lt_iff₀ hcl).mp this]
      have h2_le : (n : ℝ) * (n : ℝ) ^ Dmax ≤ (n.factorial : ℝ) := by
        have hnd : (n : ℝ) ^ Dmax ≤ (2 : ℝ) ^ n := hN2 n hn2
        have hn2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
        have h4f : (4 : ℝ) ^ n ≤ (n.factorial : ℝ) := by exact_mod_cast hNf n hnf
        calc
          (n : ℝ) * (n : ℝ) ^ Dmax ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
            mul_le_mul hn2n hnd (by positivity) (by positivity)
          _ = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
          _ ≤ (n.factorial : ℝ) := h4f
      calc
        Ctot * (n : ℝ) ^ Dmax ≤ ((cl / 2) * (n : ℝ)) * (n : ℝ) ^ Dmax :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
        _ = (cl / 2) * ((n : ℝ) * (n : ℝ) ^ Dmax) := by ring
        _ ≤ (cl / 2) * (n.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left h2_le (by positivity)
    have htail_final :
        |∑ j ∈ Finset.range (m' + 1), evalQ (F.coeff j) n * (n.factorial : ℝ) ^ j| ≤
          (cl / 2) * (n : ℝ) ^ d * (n.factorial : ℝ) ^ (m' + 1) := by
      have hnd1 : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ h1r
      calc
        _ ≤ Ctot * (n : ℝ) ^ Dmax * (n.factorial : ℝ) ^ m' := htail
        _ ≤ ((cl / 2) * (n.factorial : ℝ)) * (n.factorial : ℝ) ^ m' :=
          mul_le_mul_of_nonneg_right htail_small (by positivity)
        _ = (cl / 2) * (n.factorial : ℝ) ^ (m' + 1) := by rw [pow_succ']; ring
        _ ≤ (cl / 2) * (n : ℝ) ^ d * (n.factorial : ℝ) ^ (m' + 1) := by
          have hfp : (0 : ℝ) ≤ (n.factorial : ℝ) ^ (m' + 1) :=
            pow_nonneg (Nat.cast_nonneg (α := ℝ) _) _
          have hcd : cl / 2 ≤ cl / 2 * (n : ℝ) ^ d := by nlinarith
          exact mul_le_mul_of_nonneg_right hcd hfp
    have hlead_lo := mul_le_mul_of_nonneg_right (hlow n hnl)
      (pow_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial) (m' + 1))
    have hlead_hi := mul_le_mul_of_nonneg_right (hupp n hn1)
      (pow_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial) (m' + 1))
    have hlead_abs :
        |evalQ F.leadingCoeff n * (n.factorial : ℝ) ^ (m' + 1)| =
          |evalQ F.leadingCoeff n| * (n.factorial : ℝ) ^ (m' + 1) := by
      rw [abs_mul]; congr 1
      exact abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial) (m' + 1))
    constructor
    · rw [hsplit]
      have hrev := abs_sub_abs_le_abs_sub
        (evalQ F.leadingCoeff n * (n.factorial : ℝ) ^ (m' + 1))
        (-(∑ j ∈ Finset.range (m' + 1), evalQ (F.coeff j) n * (n.factorial : ℝ) ^ j))
      simp only [sub_neg_eq_add, abs_neg] at hrev
      rw [hlead_abs] at hrev
      linarith
    · rw [hsplit]
      have htri := abs_add_le
        (evalQ F.leadingCoeff n * (n.factorial : ℝ) ^ (m' + 1))
        (∑ j ∈ Finset.range (m' + 1), evalQ (F.coeff j) n * (n.factorial : ℝ) ^ j)
      rw [hlead_abs] at htri
      linarith

private lemma part11 (k : ℕ) (P Q : MvPolynomial (Option (Fin (k + 1))) ℚ) (N : ℕ)
    (hQnz : ∀ n : ℕ, N ≤ n → evalFactWindow k Q n ≠ 0) :
    ∃ n : ℕ, N ≤ n ∧ evalFactWindow k P n ≠ ((2 * n).factorial : ℚ) * evalFactWindow k Q n := by
  by_contra hall
  push Not at hall
  let F := toPP k P
  let G := toPP k Q
  have hQne : G ≠ 0 := by
    intro h0
    have := hQnz N le_rfl
    rw [← evalPP_toPP k Q N] at this
    simp [G, h0, evalPP] at this
  have hPne : F ≠ 0 := by
    intro h0
    have heq := hall N le_rfl
    have hf0 : evalPP F N = 0 := by simp [F, h0, evalPP]
    rw [← evalPP_toPP k P N, ← evalPP_toPP k Q N] at heq
    rw [show toPP k P = F from rfl, hf0] at heq
    have hf : ((2 * N).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hq := hQnz N le_rfl
    rw [← evalPP_toPP k Q N] at hq
    exact mul_ne_zero hf hq heq.symm
  obtain ⟨c₁F, c₂F, NF, hc₁F, hc₂F, hNF1, hFB⟩ := poly_bounds_evalPP F hPne
  obtain ⟨c₁G, c₂G, NG, hc₁G, hc₂G, hNG1, hGB⟩ := poly_bounds_evalPP G hQne
  set mF := F.natDegree
  set mG := G.natDegree
  set dF := F.leadingCoeff.natDegree
  set dG := G.leadingCoeff.natDegree
  have hmatch : ∀ n : ℕ, max N (max NF NG) ≤ n →
      |(evalPP F n : ℝ)| = ((2 * n).factorial : ℝ) * |(evalPP G n : ℝ)| := by
    intro n hn
    have h1 := hall n (le_trans (le_max_left _ _) hn)
    rw [← evalPP_toPP k P n, ← evalPP_toPP k Q n] at h1
    have h1r : (evalPP F n : ℝ) = ((2 * n).factorial : ℝ) * (evalPP G n : ℝ) := by
      exact_mod_cast h1
    rw [h1r, abs_mul, abs_of_nonneg (by positivity)]
  have hfac2 : ∀ n : ℕ,
      (2 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 ≤ ((2 * n).factorial : ℝ) ∧
      ((2 * n).factorial : ℝ) ≤ (4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 := by
    intro n
    have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at hc
    have hcr : ((2 * n).factorial : ℝ) = (Nat.choose (2 * n) n : ℝ) * (n.factorial : ℝ) ^ 2 := by
      have := congrArg (fun m : ℕ => (m : ℝ)) hc
      push_cast at this
      linarith
    rw [hcr]
    obtain ⟨hl, hu⟩ := choose_two_mul_bounds n
    constructor
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (by positivity)
  rcases lt_trichotomy mF (mG + 2) with hlt | heq | hgt
  · -- Case mF < mG + 2: `c₁G * n! ≤ c₂F * n^dF`
    obtain ⟨N1, hN1⟩ := pow_le_two_pow_eventually dF
    obtain ⟨N2, hN2⟩ := pow_le_factorial_eventually 4
    obtain ⟨N3, hN3⟩ := exists_nat_gt (c₂F / c₁G + 1)
    let n := max (max N (max NF NG)) (max (max N1 N2) N3)
    have hn_all : max N (max NF NG) ≤ n := le_max_left _ _
    have hnF : NF ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_all)
    have hnG : NG ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_all)
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hn3 : N3 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
    have hnr1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hNF1 hnF
    have hfr1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hup := (hFB n hnF).2
    have hlo := (hGB n hnG).1
    have hmain : c₁G * (n.factorial : ℝ) ^ (mF + 1) ≤ c₂F * (n : ℝ) ^ dF * (n.factorial : ℝ) ^ mF := by
      have hf_ge : (n.factorial : ℝ) ^ (mF + 1) ≤ (n.factorial : ℝ) ^ (mG + 2) :=
        pow_le_pow_right₀ hfr1 (by omega)
      have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hd_ge : (1 : ℝ) ≤ (n : ℝ) ^ dG := one_le_pow₀ hnr1
      calc
        c₁G * (n.factorial : ℝ) ^ (mF + 1)
          ≤ c₁G * (n.factorial : ℝ) ^ (mG + 2) := by gcongr
        _ = c₁G * 1 * 1 * (n.factorial : ℝ) ^ (mG + 2) := by ring
        _ ≤ c₁G * (2 : ℝ) ^ n * (n : ℝ) ^ dG * (n.factorial : ℝ) ^ (mG + 2) := by gcongr
        _ = ((2 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) *
              (c₁G * (n : ℝ) ^ dG * (n.factorial : ℝ) ^ mG) := by rw [pow_add]; ring
        _ ≤ ((2 * n).factorial : ℝ) * |(evalPP G n : ℝ)| :=
            mul_le_mul (hfac2 n).1 hlo (by positivity) (by positivity)
        _ = |(evalPP F n : ℝ)| := (hmatch n hn_all).symm
        _ ≤ c₂F * (n : ℝ) ^ dF * (n.factorial : ℝ) ^ mF := hup
    have hcancel : c₁G * (n.factorial : ℝ) ≤ c₂F * (n : ℝ) ^ dF := by
      have hpos : (0 : ℝ) < (n.factorial : ℝ) ^ mF := by positivity
      rw [pow_succ'] at hmain
      nlinarith
    have hbig : c₂F * (n : ℝ) ^ dF < c₁G * (n.factorial : ℝ) := by
      have hc : c₂F < c₁G * (n : ℝ) := by
        have : (N3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        have : c₂F / c₁G < (n : ℝ) := by linarith
        linarith [(div_lt_iff₀ hc₁G).mp this]
      have hf : (n : ℝ) * (n : ℝ) ^ dF ≤ (n.factorial : ℝ) := by
        calc
          (n : ℝ) * (n : ℝ) ^ dF ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
            mul_le_mul (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le) (hN1 n hn1)
              (by positivity) (by positivity)
          _ = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
          _ ≤ (n.factorial : ℝ) := by exact_mod_cast hN2 n hn2
      have hposd : (0 : ℝ) < (n : ℝ) ^ dF := by positivity
      calc
        c₂F * (n : ℝ) ^ dF < (c₁G * (n : ℝ)) * (n : ℝ) ^ dF :=
          mul_lt_mul_of_pos_right hc hposd
        _ = c₁G * ((n : ℝ) * (n : ℝ) ^ dF) := by ring
        _ ≤ c₁G * (n.factorial : ℝ) := mul_le_mul_of_nonneg_left hf hc₁G.le
    linarith
  · -- Case mF = mG + 2: `c₁G * 2^n ≤ c₂F * n^dF`
    let M0 := max N (max NF NG)
    have hlim : Filter.Tendsto (fun t : ℕ => (t : ℝ) ^ dF / (2 : ℝ) ^ t) Filter.atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt dF (by norm_num : (1 : ℝ) < 2)
    have hpos : (0 : ℝ) < c₁G / c₂F := by positivity
    obtain ⟨Nt, hNt⟩ := (Metric.tendsto_atTop.mp hlim) (c₁G / c₂F) hpos
    let t := max M0 Nt
    have ht_all : M0 ≤ t := le_max_left _ _
    have htF : NF ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht_all)
    have htG : NG ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht_all)
    have htr1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans hNF1 htF
    have hlo := (hGB t htG).1
    have hup := (hFB t htF).2
    have hmain :
        c₁G * (2 : ℝ) ^ t * (t.factorial : ℝ) ^ mF ≤
          c₂F * (t : ℝ) ^ dF * (t.factorial : ℝ) ^ mF := by
      have hd_ge : (1 : ℝ) ≤ (t : ℝ) ^ dG := one_le_pow₀ htr1
      calc
        c₁G * (2 : ℝ) ^ t * (t.factorial : ℝ) ^ mF
          = c₁G * (2 : ℝ) ^ t * 1 * (t.factorial : ℝ) ^ (mG + 2) := by rw [heq]; ring
        _ ≤ c₁G * (2 : ℝ) ^ t * (t : ℝ) ^ dG * (t.factorial : ℝ) ^ (mG + 2) := by gcongr
        _ = ((2 : ℝ) ^ t * (t.factorial : ℝ) ^ 2) *
              (c₁G * (t : ℝ) ^ dG * (t.factorial : ℝ) ^ mG) := by rw [pow_add]; ring
        _ ≤ ((2 * t).factorial : ℝ) * |(evalPP G t : ℝ)| :=
            mul_le_mul (hfac2 t).1 hlo (by positivity) (by positivity)
        _ = |(evalPP F t : ℝ)| := (hmatch t ht_all).symm
        _ ≤ c₂F * (t : ℝ) ^ dF * (t.factorial : ℝ) ^ mF := hup
    have hcancel : c₁G * (2 : ℝ) ^ t ≤ c₂F * (t : ℝ) ^ dF := by
      have hfp : (0 : ℝ) < (t.factorial : ℝ) ^ mF := by positivity
      nlinarith
    have hlt := hNt t (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have h2p : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have hdiv := (div_lt_iff₀ h2p).mp hlt
    have hmul := mul_lt_mul_of_pos_left hdiv hc₂F
    have hsimp : c₂F * (c₁G / c₂F * (2 : ℝ) ^ t) = c₁G * (2 : ℝ) ^ t := by
      field_simp [hc₂F.ne']
    linarith
  · -- Case mF > mG + 2: `c₁F * n! ≤ c₂G * 4^n * n^dG`
    obtain ⟨N1, hN1⟩ := pow_le_two_pow_eventually dG
    obtain ⟨N2, hN2⟩ := pow_le_factorial_eventually 16
    obtain ⟨N3, hN3⟩ := exists_nat_gt (c₂G / c₁F + 1)
    let n := max (max N (max NF NG)) (max (max N1 N2) N3)
    have hn_all : max N (max NF NG) ≤ n := le_max_left _ _
    have hnF : NF ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_all)
    have hnG : NG ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_all)
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hn3 : N3 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
    have hnr1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hNF1 hnF
    have hfr1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hlo := (hFB n hnF).1
    have hup := (hGB n hnG).2
    have hmain :
        c₁F * (n.factorial : ℝ) ^ (mG + 3) ≤
          c₂G * (4 : ℝ) ^ n * (n : ℝ) ^ dG * (n.factorial : ℝ) ^ (mG + 2) := by
      have hf_ge : (n.factorial : ℝ) ^ (mG + 3) ≤ (n.factorial : ℝ) ^ mF :=
        pow_le_pow_right₀ hfr1 (by omega)
      have hd_ge : (1 : ℝ) ≤ (n : ℝ) ^ dF := one_le_pow₀ hnr1
      calc
        c₁F * (n.factorial : ℝ) ^ (mG + 3)
          ≤ c₁F * (n.factorial : ℝ) ^ mF := by gcongr
        _ = c₁F * 1 * (n.factorial : ℝ) ^ mF := by ring
        _ ≤ c₁F * (n : ℝ) ^ dF * (n.factorial : ℝ) ^ mF := by gcongr
        _ ≤ |(evalPP F n : ℝ)| := hlo
        _ = ((2 * n).factorial : ℝ) * |(evalPP G n : ℝ)| := hmatch n hn_all
        _ ≤ ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) *
              (c₂G * (n : ℝ) ^ dG * (n.factorial : ℝ) ^ mG) :=
            mul_le_mul (hfac2 n).2 hup (by positivity) (by positivity)
        _ = c₂G * (4 : ℝ) ^ n * (n : ℝ) ^ dG * (n.factorial : ℝ) ^ (mG + 2) := by
            rw [pow_add]; ring
    have hcancel : c₁F * (n.factorial : ℝ) ≤ c₂G * (4 : ℝ) ^ n * (n : ℝ) ^ dG := by
      have hpos : (0 : ℝ) < (n.factorial : ℝ) ^ (mG + 2) := by positivity
      have hp : (n.factorial : ℝ) ^ (mG + 3) = (n.factorial : ℝ) * (n.factorial : ℝ) ^ (mG + 2) := by
        rw [pow_succ']
      rw [hp] at hmain
      nlinarith
    have hbig : c₂G * (4 : ℝ) ^ n * (n : ℝ) ^ dG < c₁F * (n.factorial : ℝ) := by
      have hc : c₂G < c₁F * (n : ℝ) := by
        have : (N3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        have : c₂G / c₁F < (n : ℝ) := by linarith
        linarith [(div_lt_iff₀ hc₁F).mp this]
      have hf : (n : ℝ) * (4 : ℝ) ^ n * (n : ℝ) ^ dG ≤ (n.factorial : ℝ) := by
        calc
          (n : ℝ) * (4 : ℝ) ^ n * (n : ℝ) ^ dG
            ≤ (2 : ℝ) ^ n * (4 : ℝ) ^ n * (2 : ℝ) ^ n := by
              have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
              have h2 : (n : ℝ) ^ dG ≤ (2 : ℝ) ^ n := hN1 n hn1
              gcongr
          _ = (16 : ℝ) ^ n := by
              rw [mul_assoc, ← mul_pow, mul_comm (4 : ℝ) 2, ← mul_pow]
              norm_num
          _ ≤ (n.factorial : ℝ) := by exact_mod_cast hN2 n hn2
      have hpos4 : (0 : ℝ) < (4 : ℝ) ^ n * (n : ℝ) ^ dG := by positivity
      calc
        c₂G * (4 : ℝ) ^ n * (n : ℝ) ^ dG = c₂G * ((4 : ℝ) ^ n * (n : ℝ) ^ dG) := by ring
        _ < (c₁F * (n : ℝ)) * ((4 : ℝ) ^ n * (n : ℝ) ^ dG) :=
          mul_lt_mul_of_pos_right hc hpos4
        _ = c₁F * ((n : ℝ) * (4 : ℝ) ^ n * (n : ℝ) ^ dG) := by ring
        _ ≤ c₁F * (n.factorial : ℝ) := mul_le_mul_of_nonneg_left hf hc₁F.le
    linarith

end OMA.P_mo_476452_c2

theorem OMA.solution : type_of% @OMA.S_mo_476452_c2.main :=
  ⟨fun c hc =>
    ⟨OMA.P_mo_476452_c2.seq_eq c,
     fun n u => OMA.P_mo_476452_c2.ratio_eq c hc (n + u),
     fun n => OMA.P_mo_476452_c2.ratio_eq c hc (2 * n)⟩,
   OMA.P_mo_476452_c2.part2,
   OMA.P_mo_476452_c2.part3,
   fun _ _ r s p q =>
    ⟨OMA.P_mo_476452_c2.hypSeq_eq_linRec r s p q,
     OMA.P_mo_476452_c2.hypSeq_rec r s p q⟩,
   OMA.P_mo_476452_c2.part5,
   OMA.P_mo_476452_c2.part6,
   OMA.P_mo_476452_c2.part7,
   OMA.P_mo_476452_c2.part8,
   OMA.P_mo_476452_c2.part9,
   OMA.P_mo_476452_c2.part10,
   OMA.P_mo_476452_c2.part11⟩
