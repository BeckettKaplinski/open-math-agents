import OMAStatements.S_mo_44068_c2

open OMA.S_mo_44068_c2

namespace OMA.P_mo_44068_c2

open scoped BigOperators
open Matrix Polynomial

/-! ### Part 1: Parent Worked Example -/

private lemma parent_example :
    let M : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 0];
      (M ^ 1) 0 0 = 1 ∧ (M ^ 2) 0 0 = 2 ∧
        ∀ n : ℕ, 1 ≤ n → (M ^ (n + 2)) 0 0 = (M ^ (n + 1)) 0 0 + (M ^ n) 0 0 := by
  intro M
  have hsq : M ^ 2 = M + 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, sq, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨by simp [M], by rw [hsq]; simp [M], fun n _ => ?_⟩
  have hpow : M ^ (n + 2) = M ^ (n + 1) + M ^ n := by
    rw [pow_add, hsq, mul_add, mul_one, ← pow_succ]
  rw [hpow, Matrix.add_apply]

/-! ### Part 2: Cayley–Hamilton Necessity -/

private lemma map_natCast_pow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℕ) (k : ℕ) :
    (A ^ k).map (Nat.cast : ℕ → ℤ) = (A.map (Nat.cast : ℕ → ℤ)) ^ k := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext i j
    simp [Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul]

private lemma cayley_hamilton_rec (d : ℕ) (A : Matrix (Fin d) (Fin d) ℕ) (α β : Fin d → ℕ) :
    ∃ p : Polynomial ℤ, p.Monic ∧ p.natDegree = d ∧
      ∀ n : ℕ,
        ∑ i ∈ Finset.range (d + 1),
          p.coeff i * ((dotProduct α ((A ^ (n + i)).mulVec β) : ℕ) : ℤ) = 0 := by
  let Aℤ : Matrix (Fin d) (Fin d) ℤ := A.map Nat.cast
  let p : Polynomial ℤ := Aℤ.charpoly
  have hdeg : p.natDegree = d := by
    simp [p, Fintype.card_fin]
  refine ⟨p, Matrix.charpoly_monic Aℤ, hdeg, fun n => ?_⟩
  have hch : Polynomial.aeval Aℤ p = 0 := Matrix.aeval_self_charpoly Aℤ
  have hmul : Aℤ ^ n * Polynomial.aeval Aℤ p = 0 := by rw [hch, mul_zero]
  have hsum : ∑ i ∈ Finset.range (d + 1), p.coeff i • Aℤ ^ (n + i) = 0 := by
    have h1 : Polynomial.aeval Aℤ p = ∑ i ∈ Finset.range (d + 1), p.coeff i • Aℤ ^ i := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (le_of_eq hdeg))]
    rw [h1, Finset.mul_sum] at hmul
    convert hmul using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, ← pow_add]
  have hbilin : ∑ r : Fin d, ∑ c : Fin d,
      (α r : ℤ) * (∑ i ∈ Finset.range (d + 1), p.coeff i • Aℤ ^ (n + i)) r c * (β c : ℤ) = 0 := by
    rw [hsum]; simp
  calc ∑ i ∈ Finset.range (d + 1),
          p.coeff i * ((dotProduct α ((A ^ (n + i)).mulVec β) : ℕ) : ℤ)
      = ∑ i ∈ Finset.range (d + 1), ∑ r : Fin d, ∑ c : Fin d,
          (α r : ℤ) * (p.coeff i * (Aℤ ^ (n + i)) r c) * (β c : ℤ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [dotProduct, Matrix.mulVec, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        have he : ((A ^ (n + i)) r c : ℤ) = (Aℤ ^ (n + i)) r c :=
          congrFun (congrFun (map_natCast_pow A (n + i)) r) c
        rw [he]; ring
    _ = ∑ r : Fin d, ∑ c : Fin d,
          (α r : ℤ) * (∑ i ∈ Finset.range (d + 1), p.coeff i • Aℤ ^ (n + i)) r c * (β c : ℤ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Matrix.smul_apply]
    _ = 0 := hbilin

/-! ### Part 3: Companion Matrix for Closed Walks -/

private def compClosed {d : ℕ} (c : Fin d → ℕ) : Matrix (Fin d) (Fin d) ℕ :=
  fun i j => if i.val = 0 then c j else if i.val = j.val + 1 then 1 else 0

private lemma companion_closed_exists (d : ℕ) (hd : 0 < d) (c : Fin d → ℕ) :
    ∃ C : Matrix (Fin d) (Fin d) ℕ,
      (C ^ 0) ⟨0, hd⟩ ⟨0, hd⟩ = 1 ∧
      (∀ n : ℕ, (C ^ (n + 1)) ⟨0, hd⟩ ⟨0, hd⟩ =
        ∑ j : Fin d, if j.val ≤ n then c j * (C ^ (n - j.val)) ⟨0, hd⟩ ⟨0, hd⟩ else 0) ∧
      (∀ n : ℕ, (C ^ (n + d)) ⟨0, hd⟩ ⟨0, hd⟩ =
        ∑ j : Fin d, c j * (C ^ (n + d - 1 - j.val)) ⟨0, hd⟩ ⟨0, hd⟩) := by
  let C := compClosed c
  have hcol : ∀ (n : ℕ) (j : Fin d),
      (C ^ n) j ⟨0, hd⟩ = if j.val ≤ n then (C ^ (n - j.val)) ⟨0, hd⟩ ⟨0, hd⟩ else 0 := by
    intro n
    induction n with
    | zero =>
      intro j
      by_cases hj : j.val = 0
      · have hj' : j = ⟨0, hd⟩ := Fin.ext hj
        subst hj'; simp
      · have hne : j ≠ ⟨0, hd⟩ := fun h => hj (congrArg Fin.val h)
        simp [hj, Matrix.one_apply_ne hne]
    | succ n ih =>
      intro j
      by_cases hj : j.val = 0
      · have hj' : j = ⟨0, hd⟩ := Fin.ext hj
        subst hj'; simp
      · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
        let prev : Fin d := ⟨j.val - 1, by omega⟩
        have hstep : (C ^ (n + 1)) j ⟨0, hd⟩ = (C ^ n) prev ⟨0, hd⟩ := by
          rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single prev]
          · simp [C, compClosed, hj, prev]; omega
          · intro t _ ht
            have hne : j.val ≠ t.val + 1 := fun h => ht (Fin.ext (by show t.val = j.val - 1; omega))
            simp [C, compClosed, hj, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hstep, ih prev]
        have heq1 : (prev.val ≤ n) ↔ (j.val ≤ n + 1) := by show j.val - 1 ≤ n ↔ j.val ≤ n + 1; omega
        have heq2 : n - prev.val = n + 1 - j.val := by show n - (j.val - 1) = n + 1 - j.val; omega
        by_cases hle : j.val ≤ n + 1
        · rw [if_pos (heq1.mpr hle), if_pos hle, heq2]
        · rw [if_neg (heq1.not.mpr hle), if_neg hle]
  have hrec1 : ∀ n : ℕ, (C ^ (n + 1)) ⟨0, hd⟩ ⟨0, hd⟩ =
      ∑ j : Fin d, if j.val ≤ n then c j * (C ^ (n - j.val)) ⟨0, hd⟩ ⟨0, hd⟩ else 0 := by
    intro n
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show C ⟨0, hd⟩ j = c j by simp [C, compClosed], hcol n j]
    split_ifs <;> simp
  refine ⟨C, by simp, hrec1, fun n => ?_⟩
  have := hrec1 (n + d - 1)
  rw [show n + d - 1 + 1 = n + d by omega] at this
  rw [this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_pos (by have := j.isLt; omega)]

/-! ### Part 4 & 5: Shift Companion Matrix for `ℕ` and `ℤ` Recurrences -/

private def shiftComp {R : Type*} [Semiring R] {d : ℕ} (c : Fin d → R) :
    Matrix (Fin d) (Fin d) R :=
  fun i j => if i.val + 1 < d then (if j.val = i.val + 1 then 1 else 0) else c j

private lemma shiftComp_pow_mulVec {R : Type*} [Semiring R] {d : ℕ} (c init : Fin d → R) :
    ∀ (n : ℕ) (i : Fin d), ((shiftComp c ^ n).mulVec init) i = linRecSeq c init (n + i.val) := by
  intro n
  induction n with
  | zero =>
    intro i
    simp [linRecSeq, i.isLt]
  | succ n ih =>
    intro i
    have hstep : ((shiftComp c ^ (n + 1)).mulVec init) i =
        (shiftComp c).mulVec ((shiftComp c ^ n).mulVec init) i := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hstep, Matrix.mulVec, dotProduct]
    by_cases hi : i.val + 1 < d
    · let nxt : Fin d := ⟨i.val + 1, hi⟩
      rw [Finset.sum_eq_single nxt]
      · simp only [shiftComp, hi, ↓reduceIte, nxt, one_mul, ih nxt]
        congr 1; omega
      · intro j _ hj
        have hne : j.val ≠ i.val + 1 := fun h => hj (Fin.ext h)
        simp [shiftComp, hi, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hid : i.val + 1 = d := by have := i.isLt; omega
      have hrhs : linRecSeq c init (n + 1 + i.val) =
          ∑ j : Fin d, c j * linRecSeq c init (n + j.val) := by
        rw [show n + 1 + i.val = n + d by omega, linRecSeq, dif_neg (by omega)]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 2; omega
      rw [hrhs]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [shiftComp, hi, ih j]

private lemma linRecSeq_realized {R : Type*} [Semiring R] (d : ℕ) (hd : 0 < d)
    (c init : Fin d → R) :
    ∃ (C : Matrix (Fin d) (Fin d) R) (α β : Fin d → R),
      ∀ n : ℕ, linRecSeq c init n = dotProduct α ((C ^ n).mulVec β) := by
  refine ⟨shiftComp c, Pi.single ⟨0, hd⟩ 1, init, fun n => ?_⟩
  simp [dotProduct, Pi.single_apply, shiftComp_pow_mulVec c init n ⟨0, hd⟩]

/-! ### Part 6: `IsNRat → IsEntrySeq` -/

private lemma isNRat_imp_isEntrySeq (a : ℕ → ℕ) (ha : IsNRat a) : IsEntrySeq a := by
  rcases ha with ⟨d, M, α, β, hαβ⟩
  let A : Matrix (Fin (d + 2)) (Fin (d + 2)) ℕ := fun i j =>
    if hi : i.val < d then
      if hj : j.val < d then M ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else if j.val = d + 1 then ∑ c : Fin d, M ⟨i.val, hi⟩ c * β c
      else 0
    else if i.val = d then
      if hj : j.val < d then ∑ r : Fin d, α r * M r ⟨j.val, hj⟩
      else if j.val = d + 1 then ∑ r : Fin d, ∑ c : Fin d, α r * M r c * β c
      else 0
    else 0
  have hmid : ∀ (k : ℕ) (i j : Fin d),
      (A ^ k) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = (M ^ k) i j := by
    intro k
    induction k with
    | zero =>
      intro i j
      simp [Matrix.one_apply, Fin.ext_iff]
    | succ k ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hlast1 : A (Fin.last (d + 1)) ⟨j.val, by omega⟩ = 0 := by
        simp [A, show ¬ d + 1 < d by omega]
      have hlast2 : A (Fin.last d).castSucc ⟨j.val, by omega⟩ = ∑ r : Fin d, α r * M r j := by
        simp [A, j.isLt]
      have hmid_zero : (A ^ k) ⟨i.val, by omega⟩ (Fin.last d).castSucc = 0 := by
        clear hlast1 hlast2 ih
        induction k with
        | zero =>
          simp [Fin.ext_iff, show i.val ≠ d by omega]
        | succ k' ih' =>
          rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have ha1 : A (Fin.last (d + 1)) (Fin.last d).castSucc = 0 := by
            simp [A, show ¬ d + 1 < d by omega]
          have ha2 : A (Fin.last d).castSucc (Fin.last d).castSucc = 0 := by
            simp [A]
          have ha3 : ∀ x : Fin d, A x.castSucc.castSucc (Fin.last d).castSucc = 0 := by
            intro x; simp [A, x.isLt]
          rw [ha1, ha2, mul_zero, mul_zero, add_zero, add_zero]
          exact Finset.sum_eq_zero fun x _ => by rw [ha3 x, mul_zero]
      have hA_ij : ∀ x : Fin d, A x.castSucc.castSucc ⟨j.val, by omega⟩ = M x j := by
        intro x; simp [A, x.isLt, j.isLt]
      have hterm1 : (A ^ k) ⟨i.val, by omega⟩ (Fin.last (d + 1)) * A (Fin.last (d + 1)) ⟨j.val, by omega⟩ = 0 := by
        rw [hlast1, mul_zero]
      have hterm2 : (A ^ k) ⟨i.val, by omega⟩ (Fin.last d).castSucc * A (Fin.last d).castSucc ⟨j.val, by omega⟩ = 0 := by
        rw [hmid_zero, zero_mul]
      rw [hterm1, hterm2, add_zero, add_zero]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hA_ij x, ← ih i x]
      rfl
  have hs_col_d : ∀ k : ℕ, (A ^ k) ⟨d, by omega⟩ (Fin.last d).castSucc = if k = 0 then 1 else 0 := by
    intro k; induction k with
    | zero => simp [Matrix.one_apply, Fin.ext_iff]
    | succ k _ =>
      rw [pow_succ, Matrix.mul_apply]
      have ha : ∀ x : Fin (d + 2), A x (Fin.last d).castSucc = 0 := fun x => by
        by_cases h1 : x.val < d
        · simp [A, h1]
        · by_cases h2 : x.val = d
          · simp [A, h2]
          · simp [A, h1, h2]
      simp [ha]
  have hs_mid : ∀ (k : ℕ) (j : Fin d),
      (A ^ (k + 1)) ⟨d, by omega⟩ ⟨j.val, by omega⟩ = ∑ r : Fin d, α r * (M ^ (k + 1)) r j := by
    intro k
    induction k with
    | zero =>
      intro j
      rw [pow_one, pow_one]
      simp [A, j.isLt]
    | succ k ih =>
      intro j
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have h1 : A (Fin.last (d + 1)) ⟨j.val, by omega⟩ = 0 := by
        simp [A, show ¬ d + 1 < d by omega]
      have h2 : (A ^ (k + 1)) ⟨d, by omega⟩ (Fin.last d).castSucc = 0 := by
        rw [hs_col_d (k + 1)]; simp
      have h3 : ∀ x : Fin d, A x.castSucc.castSucc ⟨j.val, by omega⟩ = M x j := fun x => by
        simp [A, x.isLt, j.isLt]
      rw [h1, mul_zero, add_zero, h2, zero_mul, add_zero]
      calc ∑ x : Fin d, (A ^ (k + 1)) ⟨d, by omega⟩ x.castSucc.castSucc * A x.castSucc.castSucc ⟨j.val, by omega⟩
          = ∑ x : Fin d, (∑ r : Fin d, α r * (M ^ (k + 1)) r x) * M x j :=
            Finset.sum_congr rfl fun x _ => by rw [h3 x, show x.castSucc.castSucc = ⟨x.val, by omega⟩ from rfl, ih x]
        _ = ∑ r : Fin d, α r * ∑ x : Fin d, (M ^ (k + 1)) r x * M x j := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ r : Fin d, α r * (M ^ (k + 2)) r j := by
            refine Finset.sum_congr rfl fun r _ => ?_
            congr 1
  refine ⟨d + 2, A, ⟨d, by omega⟩, ⟨d + 1, by omega⟩, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ k =>
    rw [hαβ (k + 1)]
    cases k with
    | zero =>
      rw [pow_one, pow_one]
      simp only [A, show ¬ d < d by omega, show ¬ d + 1 < d by omega, dite_false, ↓reduceIte,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
    | succ k =>
      rw [pow_succ A (k + 1), Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have h1 : A (Fin.last (d + 1)) ⟨d + 1, by omega⟩ = 0 := by
        simp [A, show ¬ d + 1 < d by omega]
      have h2 : (A ^ (k + 1)) ⟨d, by omega⟩ (Fin.last d).castSucc = 0 := by
        rw [hs_col_d (k + 1)]; simp
      have h3 : ∀ x : Fin d, A x.castSucc.castSucc ⟨d + 1, by omega⟩ = ∑ c : Fin d, M x c * β c := fun x => by
        simp [A, x.isLt]
      rw [h1, mul_zero, add_zero, h2, zero_mul, add_zero]
      calc dotProduct α ((M ^ (k + 2)).mulVec β)
          = ∑ r : Fin d, ∑ c : Fin d, α r * (M ^ (k + 2)) r c * β c := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ x : Fin d, (∑ r : Fin d, α r * (M ^ (k + 1)) r x) * (∑ c : Fin d, M x c * β c) := by
            trans ∑ r : Fin d, ∑ c : Fin d, ∑ x : Fin d, α r * ((M ^ (k + 1)) r x * M x c) * β c
            · rw [show M ^ (k + 2) = M ^ (k + 1) * M from pow_succ M (k + 1)]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
              simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
            · calc ∑ r : Fin d, ∑ c : Fin d, ∑ x : Fin d, α r * ((M ^ (k + 1)) r x * M x c) * β c
                  = ∑ r : Fin d, ∑ x : Fin d, ∑ c : Fin d, α r * ((M ^ (k + 1)) r x * M x c) * β c :=
                    Finset.sum_congr rfl fun r _ => Finset.sum_comm
                _ = ∑ x : Fin d, ∑ r : Fin d, ∑ c : Fin d, α r * ((M ^ (k + 1)) r x * M x c) * β c :=
                    Finset.sum_comm
                _ = ∑ x : Fin d, (∑ r : Fin d, α r * (M ^ (k + 1)) r x) * (∑ c : Fin d, M x c * β c) := by
                    refine Finset.sum_congr rfl fun x _ => ?_
                    symm; rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun r _ => ?_
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ x : Fin d, (A ^ (k + 1)) ⟨d, by omega⟩ x.castSucc.castSucc * A x.castSucc.castSucc ⟨d + 1, by omega⟩ :=
            Finset.sum_congr rfl fun x _ => by
              rw [h3 x, show x.castSucc.castSucc = ⟨x.val, by omega⟩ from rfl, hs_mid k x]

/-! ### Part 7: Closure of `IsNRat` under `+` and `*` -/

private lemma isNRat_add {a b : ℕ → ℕ} (ha : IsNRat a) (hb : IsNRat b) :
    IsNRat (fun n => a n + b n) := by
  rcases ha with ⟨d₁, A₁, α₁, β₁, h₁⟩
  rcases hb with ⟨d₂, A₂, α₂, β₂, h₂⟩
  let e := finSumFinEquiv (m := d₁) (n := d₂)
  let B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℕ := Matrix.fromBlocks A₁ 0 0 A₂
  let A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℕ := B.reindex e e
  let α : Fin (d₁ + d₂) → ℕ := Sum.elim α₁ α₂ ∘ e.symm
  let β : Fin (d₁ + d₂) → ℕ := Sum.elim β₁ β₂ ∘ e.symm
  have hBpow : ∀ n : ℕ, B ^ n = Matrix.fromBlocks (A₁ ^ n) 0 0 (A₂ ^ n) := by
    intro n; induction n with
    | zero => exact (Matrix.fromBlocks_one).symm
    | succ n ih =>
      rw [pow_succ, ih, show B = Matrix.fromBlocks A₁ 0 0 A₂ from rfl,
        Matrix.fromBlocks_multiply]
      simp [pow_succ]
  have hApow : ∀ n : ℕ, A ^ n = (B ^ n).reindex e e := by
    intro n; induction n with
    | zero =>
      ext i j; simp [Matrix.reindex_apply, Matrix.one_apply, e.symm.injective.eq_iff]
    | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      ext i j
      simp only [A, Matrix.reindex_apply, Matrix.mul_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  refine ⟨d₁ + d₂, A, α, β, fun n => ?_⟩
  dsimp only
  rw [h₁ n, h₂ n, hApow n, hBpow n]
  simp only [dotProduct, Matrix.mulVec, α, β, Function.comp_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [Fintype.sum_equiv e.symm _
    (fun s => Sum.elim α₁ α₂ s * ∑ t, Matrix.fromBlocks (A₁ ^ n) 0 0 (A₂ ^ n) s t * Sum.elim β₁ β₂ t)
    (fun i => by
      congr 1
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  simp [Fintype.sum_sum_type]

private lemma isNRat_mul {a b : ℕ → ℕ} (ha : IsNRat a) (hb : IsNRat b) :
    IsNRat (fun n => a n * b n) := by
  rcases ha with ⟨d₁, A₁, α₁, β₁, h₁⟩
  rcases hb with ⟨d₂, A₂, α₂, β₂, h₂⟩
  let e := finProdFinEquiv (m := d₁) (n := d₂)
  let B : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℕ :=
    fun p q => A₁ p.1 q.1 * A₂ p.2 q.2
  let A : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℕ := B.reindex e e
  let α : Fin (d₁ * d₂) → ℕ := fun i => α₁ (e.symm i).1 * α₂ (e.symm i).2
  let β : Fin (d₁ * d₂) → ℕ := fun i => β₁ (e.symm i).1 * β₂ (e.symm i).2
  have hBpow : ∀ n : ℕ, ∀ p q : Fin d₁ × Fin d₂, (B ^ n) p q = (A₁ ^ n) p.1 q.1 * (A₂ ^ n) p.2 q.2 := by
    intro n; induction n with
    | zero =>
      intro p q
      simp [Matrix.one_apply, Prod.ext_iff]
      split_ifs <;> simp_all
    | succ n ih =>
      intro p q
      rw [pow_succ, pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
        Fintype.sum_prod_type]
      simp_rw [ih, B, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by ring
  have hApow : ∀ n : ℕ, A ^ n = (B ^ n).reindex e e := by
    intro n; induction n with
    | zero =>
      ext i j; simp [Matrix.reindex_apply, Matrix.one_apply, e.symm.injective.eq_iff]
    | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      ext i j
      simp only [A, Matrix.reindex_apply, Matrix.mul_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  refine ⟨d₁ * d₂, A, α, β, fun n => ?_⟩
  dsimp only
  rw [h₁ n, h₂ n, hApow n]
  simp only [dotProduct, Matrix.mulVec, α, β, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Fintype.sum_equiv e.symm _
    (fun p => α₁ p.1 * α₂ p.2 * ∑ q, (B ^ n) p q * (β₁ q.1 * β₂ q.2))
    (fun i => by
      congr 1
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl)]
  simp_rw [hBpow n, Fintype.sum_prod_type]
  calc (∑ p₁ : Fin d₁, α₁ p₁ * ∑ q₁ : Fin d₁, (A₁ ^ n) p₁ q₁ * β₁ q₁) *
        (∑ p₂ : Fin d₂, α₂ p₂ * ∑ q₂ : Fin d₂, (A₂ ^ n) p₂ q₂ * β₂ q₂)
      = ∑ p₁ : Fin d₁, ∑ p₂ : Fin d₂,
          (α₁ p₁ * ∑ q₁ : Fin d₁, (A₁ ^ n) p₁ q₁ * β₁ q₁) *
          (α₂ p₂ * ∑ q₂ : Fin d₂, (A₂ ^ n) p₂ q₂ * β₂ q₂) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    _ = ∑ p₁ : Fin d₁, ∑ p₂ : Fin d₂, α₁ p₁ * α₂ p₂ *
          ∑ q₁ : Fin d₁, ∑ q₂ : Fin d₂,
            (A₁ ^ n) p₁ q₁ * (A₂ ^ n) p₂ q₂ * (β₁ q₁ * β₂ q₂) := by
        refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
        calc (α₁ p₁ * ∑ q₁ : Fin d₁, (A₁ ^ n) p₁ q₁ * β₁ q₁) *
              (α₂ p₂ * ∑ q₂ : Fin d₂, (A₂ ^ n) p₂ q₂ * β₂ q₂)
            = α₁ p₁ * α₂ p₂ * ((∑ q₁ : Fin d₁, (A₁ ^ n) p₁ q₁ * β₁ q₁) *
                (∑ q₂ : Fin d₂, (A₂ ^ n) p₂ q₂ * β₂ q₂)) := by ring
          _ = α₁ p₁ * α₂ p₂ * ∑ q₁ : Fin d₁, ∑ q₂ : Fin d₂,
                (A₁ ^ n) p₁ q₁ * (A₂ ^ n) p₂ q₂ * (β₁ q₁ * β₂ q₂) := by
              congr 1; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun q₁ _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun q₂ _ => by ring

/-! ### Part 8a: Basic Properties of `berstelSeq` -/

private lemma gaussPow_complex (n : ℕ) :
    ((gaussPow n).1 : ℂ) + ((gaussPow n).2 : ℂ) * Complex.I = (3 + 4 * Complex.I) ^ n := by
  induction n with
  | zero => simp [gaussPow]
  | succ n ih =>
    rw [pow_succ, ← ih]
    simp only [gaussPow, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring_nf; simp [Complex.I_sq]; ring

private lemma gaussPow_norm_sq (n : ℕ) :
    (gaussPow n).1 ^ 2 + (gaussPow n).2 ^ 2 = (25 : ℤ) ^ n := by
  induction n with
  | zero => simp [gaussPow]
  | succ n ih =>
    change (3 * (gaussPow n).1 - 4 * (gaussPow n).2) ^ 2 +
      (4 * (gaussPow n).1 + 3 * (gaussPow n).2) ^ 2 = (25 : ℤ) ^ (n + 1)
    rw [pow_succ (25 : ℤ) n]
    calc (3 * (gaussPow n).1 - 4 * (gaussPow n).2) ^ 2 +
            (4 * (gaussPow n).1 + 3 * (gaussPow n).2) ^ 2
        = ((gaussPow n).1 ^ 2 + (gaussPow n).2 ^ 2) * 25 := by ring
      _ = 25 ^ n * 25 := by rw [ih]

private lemma gaussPow_mod5 : ∀ n : ℕ, 1 ≤ n →
    (gaussPow n).1 % 5 = 3 ∧ (gaussPow n).2 % 5 = 4 := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k =>
      rcases ih (by omega) with ⟨h1, h2⟩
      change (3 * (gaussPow (k + 1)).1 - 4 * (gaussPow (k + 1)).2) % 5 = 3 ∧
        (4 * (gaussPow (k + 1)).1 + 3 * (gaussPow (k + 1)).2) % 5 = 4
      omega

private lemma gaussPow_im_ne_zero {n : ℕ} (hn : 1 ≤ n) : (gaussPow n).2 ≠ 0 := by
  have h := (gaussPow_mod5 n hn).2
  omega

private lemma berstelSeq_pos (n : ℕ) : 0 < berstelSeq n := by
  unfold berstelSeq
  cases n with
  | zero => decide
  | succ k =>
    have him : (gaussPow (k + 1)).2 ≠ 0 := gaussPow_im_ne_zero (by omega)
    have hns := gaussPow_norm_sq (k + 1)
    have hsq_lt : (gaussPow (k + 1)).1 ^ 2 < ((5 : ℤ) ^ (k + 1)) ^ 2 := by
      have : (0 : ℤ) < (gaussPow (k + 1)).2 ^ 2 := sq_pos_of_ne_zero him
      have h25 : ((5 : ℤ) ^ (k + 1)) ^ 2 = (25 : ℤ) ^ (k + 1) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      omega
    have h5pos : (0 : ℤ) < (5 : ℤ) ^ (k + 1) := by positivity
    have hgt : -(5 : ℤ) ^ (k + 1) < (gaussPow (k + 1)).1 := by nlinarith
    omega

private lemma berstelSeq_cast (n : ℕ) :
    (berstelSeq n : ℤ) = (5 : ℤ) ^ n + (gaussPow n).1 := by
  unfold berstelSeq
  have hpos : 0 < ((5 : ℤ) ^ n + (gaussPow n).1).toNat := berstelSeq_pos n
  omega

private lemma berstelSeq_le (n : ℕ) : (berstelSeq n : ℝ) ≤ 2 * (5 : ℝ) ^ n := by
  have hns := gaussPow_norm_sq n
  have hsq : (gaussPow n).1 ^ 2 ≤ ((5 : ℤ) ^ n) ^ 2 := by
    have : (0 : ℤ) ≤ (gaussPow n).2 ^ 2 := sq_nonneg _
    have h25 : ((5 : ℤ) ^ n) ^ 2 = (25 : ℤ) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    omega
  have h5pos : (0 : ℤ) < (5 : ℤ) ^ n := by positivity
  have hle : (gaussPow n).1 ≤ (5 : ℤ) ^ n := by nlinarith
  have hz : (berstelSeq n : ℤ) ≤ 2 * (5 : ℤ) ^ n := by rw [berstelSeq_cast]; linarith
  exact_mod_cast hz

private lemma gaussPow_rec (n : ℕ) :
    (gaussPow (n + 2)).1 = 6 * (gaussPow (n + 1)).1 - 25 * (gaussPow n).1 := by
  simp only [gaussPow]; ring

private lemma berstelSeq_rec (n : ℕ) :
    (berstelSeq (n + 3) : ℤ) =
      11 * (berstelSeq (n + 2) : ℤ) - 55 * (berstelSeq (n + 1) : ℤ) +
        125 * (berstelSeq n : ℤ) := by
  simp only [berstelSeq_cast, pow_succ]
  have h1 := gaussPow_rec (n + 1)
  have h2 := gaussPow_rec n
  linarith

private lemma berstelSeq_gf :
    (1 - 11 * PowerSeries.X + 55 * PowerSeries.X ^ 2 - 125 * PowerSeries.X ^ 3) *
      PowerSeries.mk (fun n => (berstelSeq n : ℤ)) =
        2 - 14 * PowerSeries.X + 40 * PowerSeries.X ^ 2 := by
  ext n
  have hcoeff : ∀ (m : ℕ),
      PowerSeries.coeff m ((1 - 11 * PowerSeries.X + 55 * PowerSeries.X ^ 2 -
        125 * PowerSeries.X ^ 3) * PowerSeries.mk (fun k => (berstelSeq k : ℤ))) =
      (berstelSeq m : ℤ) -
        (if 1 ≤ m then 11 * (berstelSeq (m - 1) : ℤ) else 0) +
        (if 2 ≤ m then 55 * (berstelSeq (m - 2) : ℤ) else 0) -
        (if 3 ≤ m then 125 * (berstelSeq (m - 3) : ℤ) else 0) := by
    intro m
    let F : PowerSeries ℤ := PowerSeries.mk (fun k => (berstelSeq k : ℤ))
    have h11 : (11 : PowerSeries ℤ) = PowerSeries.C (11 : ℤ) := rfl
    have h55 : (55 : PowerSeries ℤ) = PowerSeries.C (55 : ℤ) := rfl
    have h125 : (125 : PowerSeries ℤ) = PowerSeries.C (125 : ℤ) := rfl
    have hterm : ∀ (j : ℕ), PowerSeries.coeff m (PowerSeries.X ^ j * F) =
        if j ≤ m then (berstelSeq (m - j) : ℤ) else 0 := by
      intro j
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs <;> simp [F]
    change PowerSeries.coeff m ((1 - 11 * PowerSeries.X + 55 * PowerSeries.X ^ 2 -
      125 * PowerSeries.X ^ 3) * F) = _
    rw [sub_mul, add_mul, sub_mul, one_mul, h11, h55, h125,
      mul_assoc, mul_assoc, mul_assoc,
      map_sub, map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      show (PowerSeries.X : PowerSeries ℤ) * F = PowerSeries.X ^ 1 * F by simp,
      hterm 1, hterm 2, hterm 3]
    simp only [F, PowerSeries.coeff_mk]
    split_ifs <;> ring
  have hrhs : PowerSeries.coeff n (2 - 14 * PowerSeries.X + 40 * PowerSeries.X ^ 2 : PowerSeries ℤ) =
      (if n = 0 then 2 else 0) - (if n = 1 then 14 else 0) + (if n = 2 then 40 else 0) := by
    have h2 : (2 : PowerSeries ℤ) = PowerSeries.C (2 : ℤ) := rfl
    have h14 : (14 : PowerSeries ℤ) = PowerSeries.C (14 : ℤ) := rfl
    have h40 : (40 : PowerSeries ℤ) = PowerSeries.C (40 : ℤ) := rfl
    rw [h2, h14, h40, map_add, map_sub,
      PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    split_ifs <;> ring
  rw [hcoeff n, hrhs]
  match n with
  | 0 => simp [berstelSeq, gaussPow]
  | 1 => simp [berstelSeq, gaussPow]
  | 2 => simp [berstelSeq, gaussPow]
  | k + 3 =>
    have hrec := berstelSeq_rec k
    simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show k + 3 ≠ 0 by omega, show k + 3 ≠ 1 by omega, show k + 3 ≠ 2 by omega,
      ↓reduceIte, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
      show k + 3 - 3 = k by omega]
    linarith

/-! ### Part 8b: Pigeonhole Density of `1 + cos(p * m * θ)` -/

private lemma berstel_angle :
    ∃ θ : ℝ,
      (∀ n : ℕ, (berstelSeq n : ℝ) / (5 : ℝ) ^ n = 1 + Real.cos ((n : ℝ) * θ)) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ z : ℤ, (k : ℝ) * θ ≠ 2 * Real.pi * (z : ℝ)) := by
  let w : ℂ := 3 + 4 * Complex.I
  let θ : ℝ := Complex.arg w
  have hw_norm : ‖w‖ = 5 := by
    have hsq : ‖w‖ ^ 2 = 25 := by
      have : Complex.normSq w = 25 := by simp [w, Complex.normSq_apply]; norm_num
      rw [← Complex.normSq_eq_norm_sq, this]
    nlinarith [norm_nonneg w]
  have hw_exp : w = 5 * Complex.exp ((θ : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm] at this; exact this.symm
  refine ⟨θ, fun n => ?_, fun k hk z heq => ?_⟩
  · have hpow : w ^ n = (5 : ℂ) ^ n * Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) := by
      rw [hw_exp, mul_pow, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    have hre : ((gaussPow n).1 : ℝ) = (5 : ℝ) ^ n * Real.cos ((n : ℝ) * θ) := by
      have := congrArg Complex.re (gaussPow_complex n)
      rw [show (3 + 4 * Complex.I : ℂ) = w from rfl, hpow] at this
      simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.intCast_im, Complex.I_im, mul_one, sub_zero,
        add_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at this
      have h5re : ((5 : ℂ) ^ n).re = (5 : ℝ) ^ n := by
        rw [show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_re]
      have h5im : ((5 : ℂ) ^ n).im = 0 := by
        rw [show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_im]
      rw [h5re, h5im] at this
      linarith
    have h5ne : (5 : ℝ) ^ n ≠ 0 := by positivity
    have hcast : (berstelSeq n : ℝ) = (5 : ℝ) ^ n + ((gaussPow n).1 : ℝ) := by
      exact_mod_cast berstelSeq_cast n
    rw [hcast, hre]; field_simp
  · have hpow : w ^ k = (5 : ℂ) ^ k := by
      rw [hw_exp, mul_pow, ← Complex.exp_nat_mul]
      have harg : (k : ℂ) * ((θ : ℂ) * Complex.I) = (z : ℂ) * (2 * Real.pi * Complex.I) := by
        have := congrArg (fun r : ℝ => (r : ℂ)) heq
        push_cast at this
        calc (k : ℂ) * ((θ : ℂ) * Complex.I) = ((k : ℂ) * (θ : ℂ)) * Complex.I := by ring
          _ = (2 * ↑Real.pi * ↑z) * Complex.I := by rw [this]
          _ = (z : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have him := congrArg Complex.im (gaussPow_complex k)
    rw [show (3 + 4 * Complex.I : ℂ) = w from rfl, hpow] at him
    have h5im : ((5 : ℂ) ^ k).im = 0 := by
      rw [show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_im]
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, add_zero, zero_add, h5im] at him
    have hz : (gaussPow k).2 = 0 := by exact_mod_cast him
    exact gaussPow_im_ne_zero hk hz

private lemma fract_hit_interval (α : ℝ) (hα : ∀ q : ℕ, 1 ≤ q → ∀ z : ℤ, (q : ℝ) * α ≠ (z : ℝ))
    (target : ℝ) (δ : ℝ) (hδ : 0 < δ) (M : ℕ) :
    ∃ (m : ℕ) (z : ℤ), M ≤ m ∧ |(m : ℝ) * α - target - (z : ℝ)| < δ := by
  let N : ℕ := max 2 (Nat.ceil (2 / δ) + 1)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hinv_lt : 1 / (N : ℝ) < δ := by
    have h1 : 2 / δ < (N : ℝ) := by
      have : Nat.ceil (2 / δ) < N := by omega
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast this)
    have h2 : 1 / (N : ℝ) < δ / 2 := by
      rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
      rw [div_lt_iff₀ hδ] at h1; linarith
    linarith
  let bin : Fin (N + 1) → Fin N := fun j =>
    ⟨min (N - 1) (Nat.floor (Int.fract ((j.val : ℝ) * α) * (N : ℝ))), by omega⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt bin hcard with ⟨j₁, j₂, hne, hbeq⟩
  have ⟨a, b, hab, hbin⟩ : ∃ a b : Fin (N + 1), a.val < b.val ∧ bin a = bin b := by
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact ⟨j₁, j₂, h, hbeq⟩
    · exact ⟨j₂, j₁, h, hbeq.symm⟩
  let q : ℕ := b.val - a.val
  have hq : 1 ≤ q := by omega
  have hfl_eq : Nat.floor (Int.fract ((a.val : ℝ) * α) * (N : ℝ)) =
      Nat.floor (Int.fract ((b.val : ℝ) * α) * (N : ℝ)) := by
    have hb_lt : ∀ j : Fin (N + 1), Nat.floor (Int.fract ((j.val : ℝ) * α) * (N : ℝ)) ≤ N - 1 := by
      intro j
      have h1 : Int.fract ((j.val : ℝ) * α) * (N : ℝ) < (N : ℝ) := by
        have := Int.fract_lt_one ((j.val : ℝ) * α); nlinarith
      have h2 : Nat.floor (Int.fract ((j.val : ℝ) * α) * (N : ℝ)) < N :=
        (Nat.floor_lt (by have := Int.fract_nonneg ((j.val : ℝ) * α); positivity)).mpr h1
      omega
    have hv := congrArg Fin.val hbin
    simp only [bin, Nat.min_eq_right (hb_lt a), Nat.min_eq_right (hb_lt b)] at hv
    exact hv
  have hdiff_lt : |Int.fract ((b.val : ℝ) * α) - Int.fract ((a.val : ℝ) * α)| < 1 / (N : ℝ) := by
    have ha0 := Int.fract_nonneg ((a.val : ℝ) * α)
    have hb0 := Int.fract_nonneg ((b.val : ℝ) * α)
    let k := Nat.floor (Int.fract ((a.val : ℝ) * α) * (N : ℝ))
    have ha1 : (k : ℝ) ≤ Int.fract ((a.val : ℝ) * α) * (N : ℝ) := Nat.floor_le (by positivity)
    have ha2 : Int.fract ((a.val : ℝ) * α) * (N : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hb1 : (k : ℝ) ≤ Int.fract ((b.val : ℝ) * α) * (N : ℝ) := by
      dsimp only [k]; rw [hfl_eq]; exact Nat.floor_le (by positivity)
    have hb2 : Int.fract ((b.val : ℝ) * α) * (N : ℝ) < (k : ℝ) + 1 := by
      dsimp only [k]; rw [hfl_eq]; exact Nat.lt_floor_add_one _
    rw [abs_lt]
    constructor
    · rw [show -(1 / (N : ℝ)) = (-1) / (N : ℝ) by ring, div_lt_iff₀ hNpos]; linarith
    · rw [lt_div_iff₀ hNpos]; linarith
  let zq : ℤ := Int.floor ((b.val : ℝ) * α) - Int.floor ((a.val : ℝ) * α)
  let e : ℝ := Int.fract ((b.val : ℝ) * α) - Int.fract ((a.val : ℝ) * α)
  have hq_eq : (q : ℝ) * α = e + (zq : ℝ) := by
    have h1 := Int.fract_add_floor ((b.val : ℝ) * α)
    have h2 := Int.fract_add_floor ((a.val : ℝ) * α)
    have hqcast : (q : ℝ) = (b.val : ℝ) - (a.val : ℝ) := by
      simp only [q]; rw [Nat.cast_sub (le_of_lt hab)]
    dsimp [e, zq]; push_cast; rw [hqcast]; linarith
  have he_ne : e ≠ 0 := fun h0 => hα q hq zq (by rw [hq_eq, h0, zero_add])
  let x0 : ℝ := Int.fract ((M : ℝ) * α)
  let t0 : ℝ := Int.fract target
  have hx0_0 := Int.fract_nonneg ((M : ℝ) * α)
  have hx0_1 := Int.fract_lt_one ((M : ℝ) * α)
  have ht0_0 := Int.fract_nonneg target
  have ht0_1 := Int.fract_lt_one target
  by_cases he_pos : 0 < e
  · have he_lt : e < δ := by rw [abs_lt] at hdiff_lt; linarith
    let dist : ℝ := t0 - x0 + 2
    have hdist_pos : 0 < dist := by dsimp [dist]; linarith
    let k : ℕ := Nat.floor (dist / e)
    have hk1 : (k : ℝ) * e ≤ dist := (le_div_iff₀ he_pos).mp (Nat.floor_le (by positivity))
    have hk2 : dist < ((k : ℝ) + 1) * e := (div_lt_iff₀ he_pos).mp (Nat.lt_floor_add_one _)
    refine ⟨M + k * q, Int.floor ((M : ℝ) * α) + (k : ℤ) * zq - Int.floor target + 2, by omega, ?_⟩
    have hval : ((M + k * q : ℕ) : ℝ) * α - target -
        ((Int.floor ((M : ℝ) * α) + (k : ℤ) * zq - Int.floor target + 2 : ℤ) : ℝ) =
        (k : ℝ) * e - dist := by
      have hm := Int.fract_add_floor ((M : ℝ) * α)
      have ht := Int.fract_add_floor target
      push_cast; dsimp [x0, t0, dist] at *
      rw [add_mul, mul_assoc, hq_eq, mul_add]
      linarith
    rw [show ((M + k * q : ℕ) : ℝ) * α - target -
        ((Int.floor ((M : ℝ) * α) + (k : ℤ) * zq - Int.floor target + 2 : ℤ) : ℝ) =
        (k : ℝ) * e - dist from hval, abs_lt]
    constructor <;> linarith
  · let s : ℝ := -e
    have hs_pos : 0 < s := by dsimp [s]; linarith [lt_of_le_of_ne (le_of_not_gt he_pos) he_ne]
    have hs_lt : s < δ := by rw [abs_lt] at hdiff_lt; dsimp [s]; linarith
    let dist : ℝ := x0 - t0 + 2
    have hdist_pos : 0 < dist := by dsimp [dist]; linarith
    let k : ℕ := Nat.floor (dist / s)
    have hk1 : (k : ℝ) * s ≤ dist := (le_div_iff₀ hs_pos).mp (Nat.floor_le (by positivity))
    have hk2 : dist < ((k : ℝ) + 1) * s := (div_lt_iff₀ hs_pos).mp (Nat.lt_floor_add_one _)
    refine ⟨M + k * q, Int.floor ((M : ℝ) * α) + (k : ℤ) * zq - Int.floor target - 2, by omega, ?_⟩
    have hval : ((M + k * q : ℕ) : ℝ) * α - target -
        ((Int.floor ((M : ℝ) * α) + (k : ℤ) * zq - Int.floor target - 2 : ℤ) : ℝ) =
        dist - (k : ℝ) * s := by
      have hm := Int.fract_add_floor ((M : ℝ) * α)
      have ht := Int.fract_add_floor target
      push_cast; dsimp [x0, t0, dist, s] at *
      rw [add_mul, mul_assoc, hq_eq, mul_add]
      linarith
    rw [show ((M + k * q : ℕ) : ℝ) * α - target -
        ((Int.floor ((M : ℝ) * α) + (k : ℤ) * zq - Int.floor target - 2 : ℤ) : ℝ) =
        dist - (k : ℝ) * s from hval, abs_lt]
    constructor <;> linarith

/-! ### Part 8c: Primitive Perron–Frobenius Bounds (Collatz–Wielandt) -/

private lemma primitive_pf_bounds {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (M : Matrix K K ℝ) (hnn : ∀ i j, 0 ≤ M i j)
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (hprim : ∀ i j, 0 < (M ^ m₀) i j) :
    ∃ (ρ c₁ c₂ : ℝ), 0 < ρ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (∀ m : ℕ, m₀ ≤ m → ∀ i j : K, c₁ * ρ ^ m ≤ (M ^ m) i j) ∧
      (∀ m : ℕ, ∀ i j : K, (M ^ m) i j ≤ c₂ * ρ ^ m) := by
  let Δ : Set (K → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
  let B : ℝ := ∑ i : K, ∑ j : K, M i j
  have hBnn : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j
  let S : Set (ℝ × (K → ℝ)) :=
    {p | 0 ≤ p.1 ∧ p.1 ≤ B ∧ p.2 ∈ Δ ∧ ∀ i : K, p.1 * p.2 i ≤ (M.mulVec p.2) i}
  have hS_ne : S.Nonempty := by
    let c : ℝ := 1 / (Fintype.card K : ℝ)
    have hcp : 0 < c := by positivity
    refine ⟨(0, fun _ => c), le_rfl, hBnn, ⟨fun _ => le_of_lt hcp, ?_⟩, fun i => ?_⟩
    · simp [c, Fintype.card_ne_zero]
    · simp only [zero_mul, Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hnn i j) (le_of_lt hcp)
  have hS_compact : IsCompact S := by
    have hbox : IsCompact (Set.Icc (0 : ℝ) B ×ˢ Set.pi Set.univ (fun _ : K => Set.Icc (0 : ℝ) 1)) :=
      isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
    refine hbox.of_isClosed_subset ?_ ?_
    · have h1 : IsClosed {p : ℝ × (K → ℝ) | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
      have h2 : IsClosed {p : ℝ × (K → ℝ) | p.1 ≤ B} := isClosed_le continuous_fst continuous_const
      have h3 : IsClosed {p : ℝ × (K → ℝ) | ∀ i : K, 0 ≤ p.2 i} := by
        simp_rw [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)
      have h4 : IsClosed {p : ℝ × (K → ℝ) | ∑ i : K, p.2 i = 1} :=
        isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd) continuous_const
      have h5 : IsClosed {p : ℝ × (K → ℝ) | ∀ i : K, p.1 * p.2 i ≤ (M.mulVec p.2) i} := by
        simp_rw [Set.ofPred_forall]
        refine isClosed_iInter fun i => isClosed_le
          (continuous_fst.mul ((continuous_apply i).comp continuous_snd))
          (continuous_finsetSum _ fun j _ =>
            continuous_const.mul ((continuous_apply j).comp continuous_snd))
      exact h1.inter (h2.inter ((h3.inter h4).inter h5))
    · intro p hp
      refine ⟨⟨hp.1, hp.2.1⟩, fun i _ => ⟨hp.2.2.1.1 i, ?_⟩⟩
      have hle : p.2 i ≤ ∑ j : K, p.2 j :=
        Finset.single_le_sum (fun j _ => hp.2.2.1.1 j) (Finset.mem_univ i)
      linarith [hp.2.2.1.2]
  rcases hS_compact.exists_isMaxOn hS_ne continuous_fst.continuousOn with ⟨⟨ρ, x⟩, hpS, hmax⟩
  have hMpow_nn : ∀ m : ℕ, ∀ i j : K, 0 ≤ (M ^ m) i j := by
    intro m; induction m with
    | zero => intro i j; by_cases h : i = j <;> simp [h]
    | succ m ih =>
      intro i j; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hnn k j)
  let y : K → ℝ := (M ^ m₀).mulVec x
  have hy_pos : ∀ i : K, 0 < y i := by
    intro i
    have hex : ∃ j : K, 0 < x j := by
      by_contra h; push Not at h
      have hsum0 : ∑ j : K, x j = 0 :=
        Finset.sum_eq_zero fun j _ => le_antisymm (h j) (hpS.2.2.1.1 j)
      linarith [hpS.2.2.1.2]
    rcases hex with ⟨j₀, hj₀⟩
    calc (0 : ℝ) < (M ^ m₀) i j₀ * x j₀ := mul_pos (hprim i j₀) hj₀
      _ ≤ ∑ j : K, (M ^ m₀) i j * x j :=
          Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (hprim i j)) (hpS.2.2.1.1 j))
            (Finset.mem_univ j₀)
  have hcomm : M * M ^ m₀ = M ^ m₀ * M := (Commute.pow_right (Commute.refl M) m₀).eq
  have hy_ge : ∀ i : K, ρ * y i ≤ (M.mulVec y) i := by
    intro i
    have h1 : (M.mulVec y) i = ((M ^ m₀).mulVec (M.mulVec x)) i := by
      simp only [y, Matrix.mulVec_mulVec, hcomm]
    rw [h1]
    have h2 : ρ * y i = ((M ^ m₀).mulVec (ρ • x)) i := by
      simp [y, Matrix.mulVec_smul]
    rw [h2, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpS.2.2.2 j) (le_of_lt (hprim i j))
  have hy_eq : ∀ i : K, (M.mulVec y) i = ρ * y i := by
    by_contra hne; push Not at hne
    rcases hne with ⟨i₀, hi₀⟩
    have hstrict : ρ * y i₀ < (M.mulVec y) i₀ := lt_of_le_of_ne (hy_ge i₀) hi₀.symm
    let w : K → ℝ := (M ^ m₀).mulVec y
    have hw_pos : ∀ i : K, 0 < w i := fun i =>
      Finset.sum_pos (fun j _ => mul_pos (hprim i j) (hy_pos j)) Finset.univ_nonempty
    let diff : K → ℝ := fun i => (M.mulVec w) i - ρ * w i
    have hdiff_pos : ∀ i : K, 0 < diff i := by
      intro i
      have heq : diff i = ∑ j : K, (M ^ m₀) i j * ((M.mulVec y) j - ρ * y j) := by
        have h1 : (M.mulVec w) i = ((M ^ m₀).mulVec (M.mulVec y)) i := by
          simp only [w, Matrix.mulVec_mulVec, hcomm]
        dsimp only [diff]
        rw [h1]
        simp only [w, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_sub, Finset.mul_sum]
        have hsum_eq : ∑ x : K, (M ^ m₀) i j * (M j x * y x) =
            ∑ x : K, (M ^ m₀) i j * M j x * y x :=
          Finset.sum_congr rfl fun x _ => by ring
        rw [hsum_eq]; ring
      rw [heq]
      calc (0 : ℝ) < (M ^ m₀) i i₀ * ((M.mulVec y) i₀ - ρ * y i₀) :=
            mul_pos (hprim i i₀) (by linarith)
        _ ≤ ∑ j : K, (M ^ m₀) i j * ((M.mulVec y) j - ρ * y j) :=
            Finset.single_le_sum (f := fun j => (M ^ m₀) i j * ((M.mulVec y) j - ρ * y j))
              (fun j _ => mul_nonneg (le_of_lt (hprim i j)) (sub_nonneg.mpr (hy_ge j)))
              (Finset.mem_univ i₀)
    rcases Finset.exists_min_image Finset.univ (fun i : K => diff i / w i) Finset.univ_nonempty
      with ⟨im, _, hmin⟩
    let ε : ℝ := diff im / w im
    have hε_pos : 0 < ε := div_pos (hdiff_pos im) (hw_pos im)
    have hρ_le : ∀ i : K, (ρ + ε) * w i ≤ (M.mulVec w) i := fun i => by
      have : ε ≤ diff i / w i := hmin i (Finset.mem_univ i)
      have : ε * w i ≤ diff i := (le_div_iff₀ (hw_pos i)).mp this
      dsimp [diff] at this; linarith
    let ws : ℝ := ∑ i : K, w i
    have hws_pos : 0 < ws := Finset.sum_pos (fun i _ => hw_pos i) Finset.univ_nonempty
    let wn : K → ℝ := fun i => w i / ws
    have hwn_sum : ∑ i : K, wn i = 1 := by
      simp only [wn, ← Finset.sum_div]; exact div_self (ne_of_gt hws_pos)
    have hwn_ge : ∀ i : K, (ρ + ε) * wn i ≤ (M.mulVec wn) i := fun i => by
      have := hρ_le i
      simp only [wn, Matrix.mulVec, dotProduct]
      calc (ρ + ε) * (w i / ws) = ((ρ + ε) * w i) / ws := by ring
        _ ≤ (M.mulVec w) i / ws := div_le_div_of_nonneg_right this (le_of_lt hws_pos)
        _ = ∑ j : K, M i j * (w j / ws) := by
            simp only [Matrix.mulVec, dotProduct, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => by ring
    have hρB : ρ + ε ≤ B := by
      calc ρ + ε = (ρ + ε) * ∑ i : K, wn i := by rw [hwn_sum, mul_one]
        _ = ∑ i : K, (ρ + ε) * wn i := Finset.mul_sum _ _ _
        _ ≤ ∑ i : K, (M.mulVec wn) i := Finset.sum_le_sum fun i _ => hwn_ge i
        _ = ∑ i : K, ∑ j : K, M i j * wn j := rfl
        _ ≤ ∑ i : K, ∑ j : K, M i j * 1 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (hnn i j)
            have : wn j ≤ ∑ k : K, wn k :=
              Finset.single_le_sum (fun k _ => div_nonneg (le_of_lt (hw_pos k)) (le_of_lt hws_pos))
                (Finset.mem_univ j)
            linarith
        _ = B := by simp [B]
    have hmem : (ρ + ε, wn) ∈ S :=
      ⟨by linarith [hpS.1], hρB, ⟨fun i => div_nonneg (le_of_lt (hw_pos i)) (le_of_lt hws_pos), hwn_sum⟩, hwn_ge⟩
    have := hmax hmem
    dsimp at this; linarith
  have hy_pow : ∀ m : ℕ, (M ^ m).mulVec y = (ρ ^ m) • y := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
      ext i; simp only [Pi.smul_apply, smul_eq_mul, hy_eq i, pow_succ']; ring
  have hρ_pos : 0 < ρ := by
    have hsum_pos : 0 < ∑ i : K, ((M ^ m₀).mulVec y) i :=
      Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => mul_pos (hprim i j) (hy_pos j))
        Finset.univ_nonempty) Finset.univ_nonempty
    rw [hy_pow m₀] at hsum_pos
    have : 0 < ρ ^ m₀ * ∑ i : K, y i := by simpa [Finset.mul_sum] using hsum_pos
    have hys : 0 < ∑ i : K, y i := Finset.sum_pos (fun i _ => hy_pos i) Finset.univ_nonempty
    have hρm_pos : 0 < ρ ^ m₀ := pos_of_mul_pos_left this (le_of_lt hys)
    by_contra hle; push Not at hle
    have h0 : ρ = 0 := le_antisymm hle hpS.1
    rw [h0, zero_pow (by omega)] at hρm_pos; linarith
  rcases Finset.exists_min_image Finset.univ y Finset.univ_nonempty with ⟨imin, _, hy_min⟩
  rcases Finset.exists_max_image Finset.univ y Finset.univ_nonempty with ⟨imax, _, hy_max⟩
  rcases Finset.exists_min_image (Finset.univ : Finset (K × K)) (fun p => (M ^ m₀) p.1 p.2)
    Finset.univ_nonempty with ⟨⟨p1, p2⟩, _, hpm⟩
  let ymin := y imin
  let ymax := y imax
  let δm := (M ^ m₀) p1 p2
  have hymin_pos : 0 < ymin := hy_pos imin
  have hymax_pos : 0 < ymax := hy_pos imax
  have hδm_pos : 0 < δm := hprim p1 p2
  have hub : ∀ m : ℕ, ∀ i j : K, (M ^ m) i j ≤ (ymax / ymin) * ρ ^ m := fun m i j => by
    have h1 : (M ^ m) i j * ymin ≤ ((M ^ m).mulVec y) i := by
      calc (M ^ m) i j * ymin ≤ (M ^ m) i j * y j :=
            mul_le_mul_of_nonneg_left (hy_min j (Finset.mem_univ j)) (hMpow_nn m i j)
        _ ≤ ∑ k : K, (M ^ m) i k * y k :=
            Finset.single_le_sum (fun k _ => mul_nonneg (hMpow_nn m i k) (le_of_lt (hy_pos k)))
              (Finset.mem_univ j)
    rw [hy_pow m] at h1
    have h2 : (M ^ m) i j * ymin ≤ ρ ^ m * ymax :=
      h1.trans (mul_le_mul_of_nonneg_left (hy_max i (Finset.mem_univ i)) (by positivity))
    calc (M ^ m) i j ≤ (ρ ^ m * ymax) / ymin := (le_div_iff₀ hymin_pos).mpr h2
      _ = (ymax / ymin) * ρ ^ m := by ring
  let c₁ : ℝ := δm * (ymin / ymax) / ρ ^ m₀
  refine ⟨ρ, c₁, ymax / ymin, hρ_pos, by positivity, by positivity, fun m hm i j => ?_, hub⟩
  have hrow_lb : ∀ k : ℕ, ymin / ymax * ρ ^ k ≤ ∑ z : K, (M ^ k) i z := fun k => by
    have h1 : ρ ^ k * ymin ≤ ∑ z : K, (M ^ k) i z * y z := by
      have := congrFun (hy_pow k) i
      change ∑ z : K, (M ^ k) i z * y z = ρ ^ k * y i at this
      rw [this]; exact mul_le_mul_of_nonneg_left (hy_min i (Finset.mem_univ i)) (by positivity)
    have h2 : ∑ z : K, (M ^ k) i z * y z ≤ (∑ z : K, (M ^ k) i z) * ymax := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (hy_max z (Finset.mem_univ z)) (hMpow_nn k i z)
    calc ymin / ymax * ρ ^ k = (ρ ^ k * ymin) / ymax := by ring
      _ ≤ ∑ z : K, (M ^ k) i z := (div_le_iff₀ hymax_pos).mpr (h1.trans h2)
  have hdecomp : m = (m - m₀) + m₀ := by omega
  calc c₁ * ρ ^ m = δm * (ymin / ymax * ρ ^ (m - m₀)) := by
        dsimp [c₁]
        have hpow : ρ ^ m = ρ ^ (m - m₀) * ρ ^ m₀ := by
          conv_lhs => rw [hdecomp, pow_add]
        rw [hpow]; field_simp
    _ ≤ δm * ∑ z : K, (M ^ (m - m₀)) i z :=
        mul_le_mul_of_nonneg_left (hrow_lb (m - m₀)) (le_of_lt hδm_pos)
    _ = ∑ z : K, (M ^ (m - m₀)) i z * δm := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ z : K, (M ^ (m - m₀)) i z * (M ^ m₀) z j :=
        Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hpm (z, j) (Finset.mem_univ _)) (hMpow_nn (m - m₀) i z)
    _ = (M ^ m) i j := by
        conv_rhs => rw [hdecomp, pow_add, Matrix.mul_apply]

/-! ### Part 8d: SCC Primitivity for `B = A ^ (d!)` and Contradiction -/

private lemma nat_exists_pos_of_sum_pos {α : Type*} {s : Finset α} {f : α → ℕ}
    (h : 0 < ∑ x ∈ s, f x) : ∃ x ∈ s, 0 < f x := by
  by_contra hc; push Not at hc
  have hz : ∑ x ∈ s, f x = 0 := Finset.sum_eq_zero fun x hx => Nat.eq_zero_of_le_zero (hc x hx)
  omega

private lemma nat_le_sum {α : Type*} {s : Finset α} (f : α → ℕ) {a : α} (ha : a ∈ s) :
    f a ≤ ∑ x ∈ s, f x :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha

private lemma exists_short_cycle {d : ℕ} (A : Matrix (Fin d) (Fin d) ℕ) {u : Fin d}
    {k : ℕ} (hk : 1 ≤ k) (hpos : 0 < (A ^ k) u u) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ d ∧ 0 < (A ^ L) u u := by
  have hfind : ∃ L : ℕ, 1 ≤ L ∧ 0 < (A ^ L) u u := ⟨k, hk, hpos⟩
  let L := Nat.find hfind
  have hLspec := Nat.find_spec hfind
  refine ⟨L, hLspec.1, ?_, hLspec.2⟩
  by_contra hgt; push Not at hgt
  have hwalk : ∀ (m : ℕ) (x y : Fin d), 0 < (A ^ m) x y →
      ∃ f : Fin (m + 1) → Fin d, f 0 = x ∧ f ⟨m, Nat.lt_succ_self m⟩ = y ∧
        ∀ t : Fin m, 0 < A (f t.castSucc) (f t.succ) := by
    intro m; induction m with
    | zero =>
      intro x y h
      have hxy : x = y := by
        by_contra hne; simp [Matrix.one_apply_ne hne] at h
      subst hxy
      exact ⟨fun _ => x, rfl, rfl, fun t => Fin.elim0 t⟩
    | succ m ih =>
      intro x y h
      rw [pow_succ', Matrix.mul_apply] at h
      rcases nat_exists_pos_of_sum_pos h with ⟨z, _, hz⟩
      have h1 : 0 < A x z := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hz
      have h2 : 0 < (A ^ m) z y := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hz
      rcases ih z y h2 with ⟨g, hg0, hgl, hgstep⟩
      refine ⟨Fin.cons x g, rfl, hgl, fun t => ?_⟩
      cases t using Fin.cases with
      | zero => simpa [hg0] using h1
      | succ t' => simpa using hgstep t'
  have hmk : ∀ (f : ℕ → Fin d) (a b : ℕ), a ≤ b →
      (∀ t, a ≤ t → t < b → 0 < A (f t) (f (t + 1))) →
      0 < (A ^ (b - a)) (f a) (f b) := by
    intro f a b hab hstep
    have : ∀ len : ℕ, (∀ t, t < len → 0 < A (f (a + t)) (f (a + t + 1))) →
        0 < (A ^ len) (f a) (f (a + len)) := by
      intro len; induction len with
      | zero => intro _; simp
      | succ len ih =>
        intro hs
        rw [pow_succ, Matrix.mul_apply]
        have h1 := ih fun t ht => hs t (by omega)
        have h2 : 0 < A (f (a + len)) (f (a + (len + 1))) := by
          have := hs len (by omega)
          rwa [show a + len + 1 = a + (len + 1) by omega] at this
        calc 0 < (A ^ len) (f a) (f (a + len)) * A (f (a + len)) (f (a + (len + 1))) :=
              Nat.mul_pos h1 h2
          _ ≤ ∑ z : Fin d, (A ^ len) (f a) z * A z (f (a + (len + 1))) :=
              nat_le_sum (fun z => (A ^ len) (f a) z * A z (f (a + (len + 1)))) (Finset.mem_univ _)
    have hres := this (b - a) fun t ht => hstep (a + t) (by omega) (by omega)
    rwa [show a + (b - a) = b by omega] at hres
  rcases hwalk L u u hLspec.2 with ⟨f, hf0, hfl, hstep⟩
  -- Among f 0, ..., f (L-1) (count = L > d), two coincide!
  let g : Fin L → Fin d := fun t => f t.castSucc
  have hcard : Fintype.card (Fin d) < Fintype.card (Fin L) := by simp; omega
  rcases Fintype.exists_ne_map_eq_of_card_lt g hcard with ⟨t₁, t₂, hne, hgeq⟩
  have ⟨i, j, hij, hfeq⟩ : ∃ i j : Fin L, i.val < j.val ∧ f i.castSucc = f j.castSucc := by
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact ⟨t₁, t₂, h, hgeq⟩
    · exact ⟨t₂, t₁, h, hgeq.symm⟩
  let fext : ℕ → Fin d := fun n => if h : n < L + 1 then f ⟨n, h⟩ else u
  have h1 : 0 < (A ^ i.val) u (f i.castSucc) := by
    have := hmk fext 0 i.val (by omega) fun t _ ht => by
      simp only [fext, show t < L + 1 by omega, show t + 1 < L + 1 by omega, dite_true]
      exact hstep ⟨t, by omega⟩
    simp only [fext, show 0 < L + 1 by omega, show i.val < L + 1 by omega, dite_true,
      show (⟨0, _⟩ : Fin (L + 1)) = 0 from rfl, hf0, Nat.sub_zero] at this
    exact this
  have h2 : 0 < (A ^ (L - j.val)) (f j.castSucc) u := by
    have := hmk fext j.val L (by omega) fun t ht1 ht2 => by
      simp only [fext, show t < L + 1 by omega, show t + 1 < L + 1 by omega, dite_true]
      exact hstep ⟨t, by omega⟩
    simp only [fext, show j.val < L + 1 by omega, show L < L + 1 by omega, dite_true, hfl] at this
    exact this
  let L' := i.val + (L - j.val)
  have hL'_pos : 1 ≤ L' := by have := j.isLt; omega
  have hL'_lt : L' < L := by omega
  have hL'_cyc : 0 < (A ^ L') u u := by
    rw [show L' = i.val + (L - j.val) from rfl, pow_add, Matrix.mul_apply]
    calc 0 < (A ^ i.val) u (f i.castSucc) * (A ^ (L - j.val)) (f i.castSucc) u :=
          Nat.mul_pos h1 (by rwa [hfeq])
      _ ≤ ∑ z : Fin d, (A ^ i.val) u z * (A ^ (L - j.val)) z u :=
          nat_le_sum (fun z => (A ^ i.val) u z * (A ^ (L - j.val)) z u) (Finset.mem_univ _)
  exact Nat.find_min hfind hL'_lt ⟨hL'_pos, hL'_cyc⟩

private lemma exists_short_walk {d : ℕ} (B : Matrix (Fin d) (Fin d) ℕ) {x y : Fin d}
    {k : ℕ} (hpos : 0 < (B ^ k) x y) :
    ∃ len : ℕ, len ≤ d ∧ 0 < (B ^ len) x y := by
  have hfind : ∃ len : ℕ, 0 < (B ^ len) x y := ⟨k, hpos⟩
  let L := Nat.find hfind
  have hL := Nat.find_spec hfind
  refine ⟨L, ?_, hL⟩
  by_contra hgt; push Not at hgt
  have hwalk : ∀ (m : ℕ) (a b : Fin d), 0 < (B ^ m) a b →
      ∃ f : Fin (m + 1) → Fin d, f 0 = a ∧ f ⟨m, Nat.lt_succ_self m⟩ = b ∧
        ∀ t : Fin m, 0 < B (f t.castSucc) (f t.succ) := by
    intro m; induction m with
    | zero =>
      intro a b h
      have hab : a = b := by by_contra hne; simp [Matrix.one_apply_ne hne] at h
      subst hab; exact ⟨fun _ => a, rfl, rfl, fun t => Fin.elim0 t⟩
    | succ m ih =>
      intro a b h
      rw [pow_succ', Matrix.mul_apply] at h
      rcases nat_exists_pos_of_sum_pos h with ⟨z, _, hz⟩
      have h1 : 0 < B a z := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hz
      have h2 : 0 < (B ^ m) z b := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hz
      rcases ih z b h2 with ⟨g, hg0, hgl, hgstep⟩
      refine ⟨Fin.cons a g, rfl, hgl, fun t => ?_⟩
      cases t using Fin.cases with
      | zero => simpa [hg0] using h1
      | succ t' => simpa using hgstep t'
  have hmk : ∀ (f : ℕ → Fin d) (a b : ℕ), a ≤ b →
      (∀ t, a ≤ t → t < b → 0 < B (f t) (f (t + 1))) →
      0 < (B ^ (b - a)) (f a) (f b) := by
    intro f a b hab hstep
    have : ∀ len : ℕ, (∀ t, t < len → 0 < B (f (a + t)) (f (a + t + 1))) →
        0 < (B ^ len) (f a) (f (a + len)) := by
      intro len; induction len with
      | zero => intro _; simp
      | succ len ih =>
        intro hs
        rw [pow_succ, Matrix.mul_apply]
        have h1 := ih fun t ht => hs t (by omega)
        have h2 : 0 < B (f (a + len)) (f (a + (len + 1))) := by
          have := hs len (by omega)
          rwa [show a + len + 1 = a + (len + 1) by omega] at this
        calc 0 < (B ^ len) (f a) (f (a + len)) * B (f (a + len)) (f (a + (len + 1))) :=
              Nat.mul_pos h1 h2
          _ ≤ ∑ z : Fin d, (B ^ len) (f a) z * B z (f (a + (len + 1))) :=
              nat_le_sum (fun z => (B ^ len) (f a) z * B z (f (a + (len + 1)))) (Finset.mem_univ _)
    have hres := this (b - a) fun t ht => hstep (a + t) (by omega) (by omega)
    rwa [show a + (b - a) = b by omega] at hres
  rcases hwalk L x y hL with ⟨f, hf0, hfl, hstep⟩
  have hcard : Fintype.card (Fin d) < Fintype.card (Fin (L + 1)) := by simp; omega
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨t₁, t₂, hne, hfeq⟩
  have ⟨i, j, hij, hijeq⟩ : ∃ i j : Fin (L + 1), i.val < j.val ∧ f i = f j := by
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact ⟨t₁, t₂, h, hfeq⟩
    · exact ⟨t₂, t₁, h, hfeq.symm⟩
  let fext : ℕ → Fin d := fun n => if h : n < L + 1 then f ⟨n, h⟩ else x
  have h1 : 0 < (B ^ i.val) x (f i) := by
    have := hmk fext 0 i.val (by omega) fun t _ ht => by
      simp only [fext, show t < L + 1 by omega, show t + 1 < L + 1 by omega, dite_true]
      exact hstep ⟨t, by omega⟩
    simp only [fext, show 0 < L + 1 by omega, show i.val < L + 1 by omega, dite_true,
      show (⟨0, _⟩ : Fin (L + 1)) = 0 from rfl, hf0, Nat.sub_zero, Fin.eta] at this
    exact this
  have h2 : 0 < (B ^ (L - j.val)) (f j) y := by
    have := hmk fext j.val L (by omega) fun t ht1 ht2 => by
      simp only [fext, show t < L + 1 by omega, show t + 1 < L + 1 by omega, dite_true]
      exact hstep ⟨t, by omega⟩
    simp only [fext, show j.val < L + 1 by omega, show L < L + 1 by omega, dite_true,
      hfl, Fin.eta] at this
    exact this
  let L' := i.val + (L - j.val)
  have hL'_lt : L' < L := by omega
  have hL'_pos : 0 < (B ^ L') x y := by
    rw [show L' = i.val + (L - j.val) from rfl, pow_add, Matrix.mul_apply]
    calc 0 < (B ^ i.val) x (f i) * (B ^ (L - j.val)) (f i) y :=
          Nat.mul_pos h1 (by rwa [hijeq])
      _ ≤ ∑ z : Fin d, (B ^ i.val) x z * (B ^ (L - j.val)) z y :=
          nat_le_sum (fun z => (B ^ i.val) x z * (B ^ (L - j.val)) z y) (Finset.mem_univ _)
  exact Nat.find_min hfind hL'_lt hL'_pos

open scoped Classical in
private lemma berstel_not_eventual_nrat :
    ¬ ∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℕ) (α β : Fin d → ℕ) (N₀ : ℕ),
      ∀ n : ℕ, N₀ ≤ n → berstelSeq n = dotProduct α ((A ^ n).mulVec β) := by
  rintro ⟨d, A, α, β, N₀, hagree⟩
  cases d with
  | zero =>
    have h0 := hagree N₀ le_rfl
    have hz : dotProduct α ((A ^ N₀).mulVec β) = 0 := by simp [dotProduct]
    have := berstelSeq_pos N₀
    omega
  | succ d' =>
    let d := d' + 1
    have hd_pos : 1 ≤ d := by omega
    rcases berstel_angle with ⟨θ, hcos, hirr⟩
    let p : ℕ := Nat.factorial d
    have hp_pos : 1 ≤ p := Nat.factorial_pos d
    have hα_irr : ∀ q : ℕ, 1 ≤ q → ∀ z : ℤ, (q : ℝ) * ((p : ℝ) * θ / (2 * Real.pi)) ≠ (z : ℝ) := by
      intro q hq z heq
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have h1 : ((q * p : ℕ) : ℝ) * θ = 2 * Real.pi * (z : ℝ) := by
        have := congrArg (· * (2 * Real.pi)) heq
        field_simp at this
        push_cast; linarith
      exact hirr (q * p) (Nat.mul_pos hq hp_pos) z h1
    let B : Matrix (Fin d) (Fin d) ℕ := A ^ p
    have hBpow : ∀ m : ℕ, B ^ m = A ^ (p * m) := fun m => by simp [B, ← pow_mul]
    let Reach : Fin d → Fin d → Prop := fun u v => ∃ k : ℕ, 0 < (B ^ k) u v
    have hR_refl : ∀ u, Reach u u := fun u => ⟨0, by simp⟩
    have hR_step : ∀ {u v}, 0 < B u v → Reach u v := fun h => ⟨1, by simpa using h⟩
    have hR_trans : ∀ {u v w}, Reach u v → Reach v w → Reach u w := by
      rintro u v w ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
      refine ⟨k₁ + k₂, ?_⟩
      rw [pow_add, Matrix.mul_apply]
      calc 0 < (B ^ k₁) u v * (B ^ k₂) v w := Nat.mul_pos h₁ h₂
        _ ≤ ∑ z : Fin d, (B ^ k₁) u z * (B ^ k₂) z w :=
            nat_le_sum (fun z => (B ^ k₁) u z * (B ^ k₂) z w) (Finset.mem_univ v)
    let SameSCC : Fin d → Fin d → Prop := fun u v => Reach u v ∧ Reach v u
    have hS_refl : ∀ u, SameSCC u u := fun u => ⟨hR_refl u, hR_refl u⟩
    have hS_symm : ∀ {u v}, SameSCC u v → SameSCC v u := fun h => ⟨h.2, h.1⟩
    have hS_trans : ∀ {u v w}, SameSCC u v → SameSCC v w → SameSCC u w :=
      fun h1 h2 => ⟨hR_trans h1.1 h2.1, hR_trans h2.2 h1.2⟩
    let Mid : Fin d → Prop := fun u =>
      (∃ s : Fin d, 0 < α s ∧ Reach s u) ∧ (∃ t : Fin d, 0 < β t ∧ Reach u t)
    let Nontriv : Fin d → Prop := fun u => ∃ v : Fin d, SameSCC u v ∧ 0 < B u v
    have hscc_pow_eq : ∀ (u : Fin d),
        let BK : Matrix {z : Fin d // SameSCC u z} {z : Fin d // SameSCC u z} ℕ :=
          fun x y => B x.val y.val
        ∀ (m : ℕ) (a b : {z : Fin d // SameSCC u z}), (BK ^ m) a b = (B ^ m) a.val b.val := by
      intro u BK m
      induction m with
      | zero =>
        intro a b
        change ((1 : Matrix _ _ ℕ) a b) = ((1 : Matrix _ _ ℕ) a.val b.val)
        by_cases h : a = b
        · subst h; simp
        · have hv : a.val ≠ b.val := fun he => h (Subtype.ext he)
          simp [Matrix.one_apply_ne h, Matrix.one_apply_ne hv]
      | succ m ih =>
        intro a b
        rw [pow_succ' BK m, pow_succ' B m, Matrix.mul_apply, Matrix.mul_apply]
        have hsub : ∑ z : Fin d, B a.val z * (B ^ m) z b.val =
            ∑ z ∈ Finset.univ.filter (fun z : Fin d => SameSCC u z), B a.val z * (B ^ m) z b.val := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz => ?_
          have hnot : ¬ SameSCC u z := by simpa using hz
          by_cases h1 : B a.val z = 0
          · simp [h1]
          · by_cases h2 : (B ^ m) z b.val = 0
            · simp [h2]
            · exfalso; apply hnot
              exact ⟨hR_trans a.property.1 (hR_step (Nat.pos_of_ne_zero h1)),
                     hR_trans ⟨m, Nat.pos_of_ne_zero h2⟩ b.property.2⟩
        rw [hsub]
        refine Finset.sum_bij (fun c _ => c.val)
          (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun z hz => ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩)
          (fun c _ => by change B a.val c.val * (BK ^ m) c b = _; rw [ih c b])
    have hscc_selfloop : ∀ u : Fin d, Nontriv u → 0 < B u u := by
      intro u ⟨v, huv, hBuv⟩
      rcases huv.2 with ⟨k', hk'⟩
      have hcyc : 0 < (B ^ (k' + 1)) u u := by
        rw [pow_succ', Matrix.mul_apply]
        calc 0 < B u v * (B ^ k') v u := Nat.mul_pos hBuv hk'
          _ ≤ ∑ z : Fin d, B u z * (B ^ k') z u :=
              nat_le_sum (fun z => B u z * (B ^ k') z u) (Finset.mem_univ v)
      rw [hBpow] at hcyc
      rcases exists_short_cycle A (Nat.mul_pos hp_pos (Nat.succ_pos k')) hcyc with ⟨L, hL1, hLd, hAL⟩
      have hLp : L ∣ p := Nat.dvd_factorial hL1 hLd
      rcases hLp with ⟨q, hq⟩
      have hpow_pos : ∀ t : ℕ, 0 < (A ^ (L * t)) u u := by
        intro t; induction t with
        | zero => simp
        | succ t ih =>
          rw [Nat.mul_succ, pow_add, Matrix.mul_apply]
          calc 0 < (A ^ (L * t)) u u * (A ^ L) u u := Nat.mul_pos ih hAL
            _ ≤ ∑ z : Fin d, (A ^ (L * t)) u z * (A ^ L) z u :=
                nat_le_sum (fun z => (A ^ (L * t)) u z * (A ^ L) z u) (Finset.mem_univ u)
      simpa [B, hq] using hpow_pos q
    have hscc_pf : ∀ u : Fin d, Nontriv u →
        ∃ (ρ c₁ c₂ : ℝ), 0 < ρ ∧ 0 < c₁ ∧ 0 < c₂ ∧
          (∀ m : ℕ, d ≤ m → ∀ x y : Fin d, SameSCC u x → SameSCC u y →
            c₁ * ρ ^ m ≤ ((B ^ m) x y : ℝ)) ∧
          (∀ m : ℕ, ∀ x y : Fin d, SameSCC u x → SameSCC u y →
            ((B ^ m) x y : ℝ) ≤ c₂ * ρ ^ m) := by
      intro u hu
      let K := {z : Fin d // SameSCC u z}
      have : Nonempty K := ⟨⟨u, hS_refl u⟩⟩
      let M : Matrix K K ℝ := fun a b => (B a.val b.val : ℝ)
      let BK : Matrix K K ℕ := fun a b => B a.val b.val
      have hM_cast : ∀ (m : ℕ) (a b : K), (M ^ m) a b = ((B ^ m) a.val b.val : ℝ) := by
        intro m
        have h1 : ∀ (m : ℕ) (a b : K), (M ^ m) a b = ((BK ^ m) a b : ℝ) := by
          intro k; induction k with
          | zero => intro a b; simp [Matrix.one_apply]
          | succ k ih =>
            intro a b; rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Nat.cast_sum]
            refine Finset.sum_congr rfl fun c _ => by rw [Nat.cast_mul, ih a c]
        intro a b; rw [h1 m a b, hscc_pow_eq u m a b]
      have hprim : ∀ a b : K, 0 < (M ^ d) a b := fun a b => by
        rw [hM_cast d a b]
        have hreach : Reach a.val b.val := hR_trans a.property.2 b.property.1
        rcases hreach with ⟨k, hk⟩
        rcases exists_short_walk B hk with ⟨len, hlen, hpos⟩
        have ha_nt : Nontriv a.val := by
          have : ∃ len', 1 ≤ len' ∧ 0 < (B ^ len') a.val a.val := by
            rcases a.property.2 with ⟨k1, hk1⟩
            rcases a.property.1 with ⟨k2, hk2⟩
            refine ⟨k1 + 1 + k2, by omega, ?_⟩
            rw [pow_add, Matrix.mul_apply]
            have h1 : 0 < (B ^ (k1 + 1)) a.val u := by
              have hloop := hscc_selfloop u hu
              rw [pow_succ, Matrix.mul_apply]
              calc 0 < (B ^ k1) a.val u * B u u := Nat.mul_pos hk1 hloop
                _ ≤ ∑ z : Fin d, (B ^ k1) a.val z * B z u :=
                    nat_le_sum (fun z => (B ^ k1) a.val z * B z u) (Finset.mem_univ u)
            calc 0 < (B ^ (k1 + 1)) a.val u * (B ^ k2) u a.val := Nat.mul_pos h1 hk2
              _ ≤ ∑ z : Fin d, (B ^ (k1 + 1)) a.val z * (B ^ k2) z a.val :=
                  nat_le_sum (fun z => (B ^ (k1 + 1)) a.val z * (B ^ k2) z a.val) (Finset.mem_univ u)
          rcases this with ⟨len', hl1, hlpos⟩
          have hlpos' : 0 < (B ^ ((len' - 1) + 1)) a.val a.val := by
            rwa [show (len' - 1) + 1 = len' by omega]
          rw [pow_succ' B (len' - 1), Matrix.mul_apply] at hlpos'
          rcases nat_exists_pos_of_sum_pos hlpos' with ⟨w, _, hw⟩
          have hw1 : 0 < B a.val w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hw
          have hw2 : 0 < (B ^ (len' - 1)) w a.val := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hw
          exact ⟨w, ⟨hR_step hw1, ⟨len' - 1, hw2⟩⟩, hw1⟩
        have hloop_a : 0 < B a.val a.val := hscc_selfloop a.val ha_nt
        have hpad : ∀ t : ℕ, 0 < (B ^ t) a.val a.val := by
          intro t; induction t with
          | zero => simp
          | succ t ih =>
            rw [pow_succ, Matrix.mul_apply]
            calc 0 < (B ^ t) a.val a.val * B a.val a.val := Nat.mul_pos ih hloop_a
              _ ≤ ∑ z : Fin d, (B ^ t) a.val z * B z a.val :=
                  nat_le_sum (fun z => (B ^ t) a.val z * B z a.val) (Finset.mem_univ a.val)
        have htot : 0 < (B ^ d) a.val b.val := by
          have hd_eq : (d - len) + len = d := by omega
          have hBsplit : B ^ d = B ^ (d - len) * B ^ len := by rw [← pow_add, hd_eq]
          rw [hBsplit, Matrix.mul_apply]
          calc 0 < (B ^ (d - len)) a.val a.val * (B ^ len) a.val b.val :=
                Nat.mul_pos (hpad (d - len)) hpos
            _ ≤ ∑ z : Fin d, (B ^ (d - len)) a.val z * (B ^ len) z b.val :=
                nat_le_sum (fun z => (B ^ (d - len)) a.val z * (B ^ len) z b.val) (Finset.mem_univ a.val)
        exact_mod_cast htot
      rcases primitive_pf_bounds M (fun a b => Nat.cast_nonneg _) d hd_pos hprim
        with ⟨ρ, c₁, c₂, hρ, hc₁, hc₂, hlb, hub⟩
      refine ⟨ρ, c₁, c₂, hρ, hc₁, hc₂,
        fun m hm x y hx hy => by simpa [hM_cast] using hlb m hm ⟨x, hx⟩ ⟨y, hy⟩,
        fun m x y hx hy => by simpa [hM_cast] using hub m ⟨x, hx⟩ ⟨y, hy⟩⟩
    -- Dichotomy: either some Mid & Nontriv SCC has ρ ≥ 5^p, or all have ρ < 5^p.
    by_cases hbig : ∃ u : Fin d, Mid u ∧ Nontriv u ∧
        ∃ (ρ c₁ : ℝ), (5 : ℝ) ^ p ≤ ρ ∧ 0 < c₁ ∧
          ∀ m : ℕ, d ≤ m → c₁ * ρ ^ m ≤ ((B ^ m) u u : ℝ)
    · rcases hbig with ⟨u, ⟨⟨s, hαs, hs1, hsu⟩, ⟨t, hβt, hs2, hut⟩⟩, _, ρ, c₁, hρge, hc₁, hlb⟩
      have h5pos : (0 : ℝ) < (5 : ℝ) ^ p := by positivity
      let C : ℝ := (α s : ℝ) * ((B ^ hs1) s u : ℝ) * c₁ * ((B ^ hs2) u t : ℝ) * (β t : ℝ) /
        ((5 : ℝ) ^ p) ^ (hs1 + hs2)
      have hC_pos : 0 < C := by positivity
      let M₀ : ℕ := max N₀ (hs1 + hs2 + d)
      let δ : ℝ := C / (2 * Real.pi)
      rcases fract_hit_interval ((p : ℝ) * θ / (2 * Real.pi)) hα_irr (1 / 2) δ (by positivity) M₀
        with ⟨m, z, hm, hdist⟩
      have hcos_lt : 1 + Real.cos (((p * m : ℕ) : ℝ) * θ) < C := by
        have harg : ((p * m : ℕ) : ℝ) * θ =
            Real.pi + 2 * Real.pi * ((m : ℝ) * ((p : ℝ) * θ / (2 * Real.pi)) - 1 / 2 - (z : ℝ)) +
              (z : ℝ) * (2 * Real.pi) := by push_cast; field_simp; ring
        rw [harg, Real.cos_add_int_mul_two_pi,
          show Real.pi + 2 * Real.pi * ((m : ℝ) * ((p : ℝ) * θ / (2 * Real.pi)) - 1 / 2 - (z : ℝ)) =
            2 * Real.pi * ((m : ℝ) * ((p : ℝ) * θ / (2 * Real.pi)) - 1 / 2 - (z : ℝ)) + Real.pi by ring,
          Real.cos_add_pi]
        calc 1 + -Real.cos (2 * Real.pi * ((m : ℝ) * ((p : ℝ) * θ / (2 * Real.pi)) - 1 / 2 - (z : ℝ)))
            = 1 - Real.cos (2 * Real.pi * ((m : ℝ) * ((p : ℝ) * θ / (2 * Real.pi)) - 1 / 2 - (z : ℝ))) := by ring
          _ ≤ |Real.cos 0 - Real.cos (2 * Real.pi * ((m : ℝ) * ((p : ℝ) * θ / (2 * Real.pi)) - 1 / 2 - (z : ℝ)))| := by
              rw [Real.cos_zero]; exact le_abs_self _
          _ ≤ |0 - 2 * Real.pi * ((m : ℝ) * ((p : ℝ) * θ / (2 * Real.pi)) - 1 / 2 - (z : ℝ))| :=
              Real.abs_cos_sub_cos_le _ _
          _ = 2 * Real.pi * |(m : ℝ) * ((p : ℝ) * θ / (2 * Real.pi)) - 1 / 2 - (z : ℝ)| := by
              rw [zero_sub, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          _ < 2 * Real.pi * δ := mul_lt_mul_of_pos_left hdist (by positivity)
          _ = C := by dsimp [δ]; field_simp
      have hlb_m : C ≤ (berstelSeq (p * m) : ℝ) / (5 : ℝ) ^ (p * m) := by
        have hpm_ge : N₀ ≤ p * m := by
          have : m ≤ p * m := Nat.le_mul_of_pos_left m hp_pos
          omega
        have hag := hagree (p * m) hpm_ge
        have hnat_lb : α s * (B ^ hs1) s u * (B ^ (m - hs1 - hs2)) u u * (B ^ hs2) u t * β t ≤
            berstelSeq (p * m) := by
          rw [hag, ← hBpow m]
          have hBsplit : (B ^ hs1) s u * (B ^ (m - hs1 - hs2)) u u * (B ^ hs2) u t ≤ (B ^ m) s t := by
            have hm_eq : m = hs1 + (m - hs1 - hs2) + hs2 := by omega
            calc (B ^ hs1) s u * (B ^ (m - hs1 - hs2)) u u * (B ^ hs2) u t
                ≤ (B ^ (hs1 + (m - hs1 - hs2))) s u * (B ^ hs2) u t := by
                  refine Nat.mul_le_mul_right _ ?_
                  rw [pow_add, Matrix.mul_apply]
                  exact nat_le_sum (fun j => (B ^ hs1) s j * (B ^ (m - hs1 - hs2)) j u) (Finset.mem_univ u)
              _ ≤ (B ^ (hs1 + (m - hs1 - hs2) + hs2)) s t := by
                  rw [pow_add B (hs1 + (m - hs1 - hs2)) hs2, Matrix.mul_apply]
                  exact nat_le_sum (fun j => (B ^ (hs1 + (m - hs1 - hs2))) s j * (B ^ hs2) j t) (Finset.mem_univ u)
              _ = (B ^ m) s t := by rw [← hm_eq]
          calc α s * (B ^ hs1) s u * (B ^ (m - hs1 - hs2)) u u * (B ^ hs2) u t * β t
              = α s * ((B ^ hs1) s u * (B ^ (m - hs1 - hs2)) u u * (B ^ hs2) u t * β t) := by ring
            _ ≤ α s * ((B ^ m) s t * β t) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hBsplit)
            _ ≤ α s * ∑ b : Fin d, (B ^ m) s b * β b :=
                Nat.mul_le_mul_left _ (nat_le_sum (fun b => (B ^ m) s b * β b) (Finset.mem_univ t))
            _ ≤ ∑ a : Fin d, α a * ∑ b : Fin d, (B ^ m) a b * β b :=
                nat_le_sum (fun a => α a * ∑ b : Fin d, (B ^ m) a b * β b) (Finset.mem_univ s)
        have hreal_lb : (α s : ℝ) * ((B ^ hs1) s u : ℝ) * (c₁ * ρ ^ (m - hs1 - hs2)) *
            ((B ^ hs2) u t : ℝ) * (β t : ℝ) ≤ (berstelSeq (p * m) : ℝ) := by
          have h1 : c₁ * ρ ^ (m - hs1 - hs2) ≤ ((B ^ (m - hs1 - hs2)) u u : ℝ) :=
            hlb (m - hs1 - hs2) (by omega)
          have h2 : ((α s * (B ^ hs1) s u * (B ^ (m - hs1 - hs2)) u u * (B ^ hs2) u t * β t : ℕ) : ℝ) ≤
              (berstelSeq (p * m) : ℝ) := by exact_mod_cast hnat_lb
          push_cast at h2
          calc _ ≤ (α s : ℝ) * ((B ^ hs1) s u : ℝ) * ((B ^ (m - hs1 - hs2)) u u : ℝ) *
                  ((B ^ hs2) u t : ℝ) * (β t : ℝ) := by gcongr
            _ ≤ _ := h2
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (5 : ℝ) ^ (p * m))]
        have hpow5 : (5 : ℝ) ^ (p * m) = ((5 : ℝ) ^ p) ^ (m - hs1 - hs2) * ((5 : ℝ) ^ p) ^ (hs1 + hs2) := by
          rw [← pow_add, show (m - hs1 - hs2) + (hs1 + hs2) = m by omega, ← pow_mul]
        have hρ_le : ((5 : ℝ) ^ p) ^ (m - hs1 - hs2) ≤ ρ ^ (m - hs1 - hs2) :=
          pow_le_pow_left₀ (le_of_lt h5pos) hρge _
        calc C * (5 : ℝ) ^ (p * m)
            = (α s : ℝ) * ((B ^ hs1) s u : ℝ) * (c₁ * ((5 : ℝ) ^ p) ^ (m - hs1 - hs2)) *
                ((B ^ hs2) u t : ℝ) * (β t : ℝ) := by
              rw [hpow5]; dsimp [C]; field_simp
          _ ≤ (α s : ℝ) * ((B ^ hs1) s u : ℝ) * (c₁ * ρ ^ (m - hs1 - hs2)) *
                ((B ^ hs2) u t : ℝ) * (β t : ℝ) := by gcongr
          _ ≤ (berstelSeq (p * m) : ℝ) := hreal_lb
      rw [hcos (p * m)] at hlb_m
      linarith
    · push Not at hbig
      -- Case 2: Every Mid & Nontriv SCC has ρ < 5^p.
      have hρ_exists : ∃ ρ : ℝ, 0 < ρ ∧ ρ < (5 : ℝ) ^ p ∧
          ∀ u : Fin d, Mid u → Nontriv u →
            ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ m : ℕ, ∀ x y : Fin d, SameSCC u x → SameSCC u y →
              ((B ^ m) x y : ℝ) ≤ c₂ * ρ ^ m := by
        let ρ_of : Fin d → ℝ := fun u =>
          if h : Mid u ∧ Nontriv u then (hscc_pf u h.2).choose else 0
        have hρ_lt : ∀ u : Fin d, ρ_of u < (5 : ℝ) ^ p := by
          intro u; dsimp [ρ_of]; split_ifs with h
          · by_contra hge; push Not at hge
            rcases (hscc_pf u h.2).choose_spec with ⟨c₁, c₂, hρp, hc₁, hc₂, hlb, hub⟩
            rcases hbig u h.1 h.2 _ c₁ hge hc₁ with ⟨m, hm, hlt⟩
            linarith [hlb m hm u u (hS_refl u) (hS_refl u)]
          · positivity
        rcases Finset.exists_max_image Finset.univ ρ_of Finset.univ_nonempty with ⟨um, _, hmax⟩
        let ρ : ℝ := (max ((5 : ℝ) ^ p / 2) (ρ_of um) + (5 : ℝ) ^ p) / 2
        have h5pos : (0 : ℝ) < (5 : ℝ) ^ p := by positivity
        have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [le_max_left ((5 : ℝ) ^ p / 2) (ρ_of um)]
        have hρ_lt5 : ρ < (5 : ℝ) ^ p := by
          dsimp [ρ]; linarith [max_lt (by linarith : (5 : ℝ) ^ p / 2 < (5 : ℝ) ^ p) (hρ_lt um)]
        refine ⟨ρ, hρ_pos, hρ_lt5, fun u hMu hNu => ?_⟩
        rcases (hscc_pf u hNu).choose_spec with ⟨c₁, c₂, hρp, hc₁, hc₂, _, hub⟩
        have hle : (hscc_pf u hNu).choose ≤ ρ := by
          have h1 : (hscc_pf u hNu).choose = ρ_of u := by simp [ρ_of, hMu, hNu]
          have h2 : ρ_of u ≤ ρ_of um := hmax u (Finset.mem_univ u)
          have h3 : ρ_of um ≤ max ((5 : ℝ) ^ p / 2) (ρ_of um) := le_max_right _ _
          dsimp [ρ]; linarith [hρ_lt um]
        refine ⟨c₂, hc₂, fun m x y hx hy => (hub m x y hx hy).trans ?_⟩
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hρp) hle m) (le_of_lt hc₂)
      rcases hρ_exists with ⟨ρ, hρ_pos, hρ_lt5, hscc_ub⟩
      have hscc_stay_ub : ∀ u : Fin d, Mid u →
          ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ m : ℕ, ∀ x y : Fin d, SameSCC u x → SameSCC u y →
            ((B ^ m) x y : ℝ) ≤ c₂ * ρ ^ m := by
        intro u hMu
        by_cases hNu : Nontriv u
        · exact hscc_ub u hMu hNu
        · refine ⟨1, by norm_num, fun m x y hx hy => ?_⟩
          cases m with
          | zero =>
            simp only [pow_zero, one_mul, Matrix.one_apply]
            split_ifs <;> norm_num
          | succ m =>
            have hzero : (B ^ (m + 1)) x y = 0 := by
              rw [pow_succ', Matrix.mul_apply]
              refine Finset.sum_eq_zero fun z _ => ?_
              by_cases hz : (B ^ m) z y = 0
              · simp [hz]
              · have hBx : B x z = 0 := by
                  by_contra hnz
                  have hxz : SameSCC u z :=
                    ⟨hR_trans hx.1 (hR_step (Nat.pos_of_ne_zero hnz)),
                     hR_trans ⟨m, Nat.pos_of_ne_zero hz⟩ hy.2⟩
                  have hux : ∃ w, SameSCC u w ∧ 0 < B u w := by
                    rcases hx.1 with ⟨k1, hk1⟩
                    rcases hxz.2 with ⟨k2, hk2⟩
                    have hcyc : 0 < (B ^ (k1 + 1 + k2)) u u := by
                      rw [pow_add, Matrix.mul_apply]
                      have h1 : 0 < (B ^ (k1 + 1)) u z := by
                        rw [pow_succ, Matrix.mul_apply]
                        calc 0 < (B ^ k1) u x * B x z := Nat.mul_pos hk1 (Nat.pos_of_ne_zero hnz)
                          _ ≤ ∑ q : Fin d, (B ^ k1) u q * B q z :=
                              nat_le_sum (fun q => (B ^ k1) u q * B q z) (Finset.mem_univ x)
                      calc 0 < (B ^ (k1 + 1)) u z * (B ^ k2) z u := Nat.mul_pos h1 hk2
                        _ ≤ ∑ q : Fin d, (B ^ (k1 + 1)) u q * (B ^ k2) q u :=
                            nat_le_sum (fun q => (B ^ (k1 + 1)) u q * (B ^ k2) q u) (Finset.mem_univ z)
                    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega, pow_succ', Matrix.mul_apply] at hcyc
                    rcases nat_exists_pos_of_sum_pos hcyc with ⟨w, _, hw⟩
                    have hw1 : 0 < B u w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hw
                    have hw2 : 0 < (B ^ (k1 + k2)) w u := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hw
                    exact ⟨w, ⟨hR_step hw1, ⟨k1 + k2, hw2⟩⟩, hw1⟩
                  exact hNu hux
                simp [hBx]
            rw [hzero, Nat.cast_zero]; positivity
      -- First-exit decomposition from SCC of u!
      have hfirst_exit : ∀ (m : ℕ) (u x v : Fin d), SameSCC u x →
          (B ^ m) x v ≤
            (if SameSCC u v then (B ^ m) x v else 0) +
              ∑ t ∈ Finset.range m,
                ∑ z ∈ Finset.univ.filter (fun z : Fin d => SameSCC u z),
                  ∑ y ∈ Finset.univ.filter (fun y : Fin d => ¬ SameSCC u y),
                    (B ^ t) x z * B z y * (B ^ (m - 1 - t)) y v := by
        intro m; induction m with
        | zero =>
          intro u x v hx
          by_cases hv : x = v
          · subst hv; simp [hx]
          · simp [Matrix.one_apply_ne hv]
        | succ m ih =>
          intro u x v hx
          have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun w : Fin d => SameSCC u w) (fun w => B x w * (B ^ m) w v)).symm
          conv_lhs => rw [pow_succ', Matrix.mul_apply, hsplit]
          have hterm_out : ∑ w ∈ Finset.univ.filter (fun w : Fin d => ¬ SameSCC u w),
              B x w * (B ^ m) w v ≤
              ∑ z ∈ Finset.univ.filter (fun z : Fin d => SameSCC u z),
                ∑ y ∈ Finset.univ.filter (fun y : Fin d => ¬ SameSCC u y),
                  (B ^ 0) x z * B z y * (B ^ m) y v := by
            refine nat_le_sum
              (fun z => ∑ y ∈ Finset.univ.filter (fun y : Fin d => ¬ SameSCC u y),
                (B ^ 0) x z * B z y * (B ^ m) y v)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩) |> le_trans ?_
            refine le_of_eq ?_
            refine Finset.sum_congr rfl fun y _ => by simp
          have hterm_in : ∑ w ∈ Finset.univ.filter (fun w : Fin d => SameSCC u w),
              B x w * (B ^ m) w v ≤
              (if SameSCC u v then (B ^ (m + 1)) x v else 0) +
                ∑ t ∈ Finset.range m,
                  ∑ z ∈ Finset.univ.filter (fun z : Fin d => SameSCC u z),
                    ∑ y ∈ Finset.univ.filter (fun y : Fin d => ¬ SameSCC u y),
                      (B ^ (t + 1)) x z * B z y * (B ^ (m - 1 - t)) y v := by
            calc ∑ w ∈ Finset.univ.filter (fun w : Fin d => SameSCC u w), B x w * (B ^ m) w v
                ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin d => SameSCC u w),
                    B x w * ((if SameSCC u v then (B ^ m) w v else 0) +
                      ∑ t ∈ Finset.range m,
                        ∑ z ∈ Finset.univ.filter (fun z : Fin d => SameSCC u z),
                          ∑ y ∈ Finset.univ.filter (fun y : Fin d => ¬ SameSCC u y),
                            (B ^ t) w z * B z y * (B ^ (m - 1 - t)) y v) :=
                  Finset.sum_le_sum fun w hw => Nat.mul_le_mul_left _ (ih u w v (Finset.mem_filter.mp hw).2)
              _ = (∑ w ∈ Finset.univ.filter (fun w : Fin d => SameSCC u w),
                    B x w * if SameSCC u v then (B ^ m) w v else 0) +
                  ∑ t ∈ Finset.range m,
                    ∑ z ∈ Finset.univ.filter (fun z : Fin d => SameSCC u z),
                      ∑ y ∈ Finset.univ.filter (fun y : Fin d => ¬ SameSCC u y),
                        (∑ w ∈ Finset.univ.filter (fun w : Fin d => SameSCC u w),
                          B x w * (B ^ t) w z) * B z y * (B ^ (m - 1 - t)) y v := by
                  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                  congr 1
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun z _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun y _ => ?_
                  simp_rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun w _ => by ring
              _ ≤ (if SameSCC u v then (B ^ (m + 1)) x v else 0) +
                  ∑ t ∈ Finset.range m,
                    ∑ z ∈ Finset.univ.filter (fun z : Fin d => SameSCC u z),
                      ∑ y ∈ Finset.univ.filter (fun y : Fin d => ¬ SameSCC u y),
                        (B ^ (t + 1)) x z * B z y * (B ^ (m - 1 - t)) y v := by
                  refine add_le_add ?_ ?_
                  · split_ifs
                    · rw [pow_succ', Matrix.mul_apply]
                      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
                    · simp
                  · refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun z _ =>
                      Finset.sum_le_sum fun y _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
                    rw [pow_succ', Matrix.mul_apply]
                    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          rw [Finset.sum_range_succ']
          simp only [Nat.add_sub_cancel, Nat.sub_zero]
          have hsub_eq : ∀ t ∈ Finset.range m, m - (t + 1) = m - 1 - t := fun t _ => by omega
          calc _ ≤ ((if SameSCC u v then (B ^ (m + 1)) x v else 0) +
                  ∑ t ∈ Finset.range m,
                    ∑ z ∈ Finset.univ.filter (fun z : Fin d => SameSCC u z),
                      ∑ y ∈ Finset.univ.filter (fun y : Fin d => ¬ SameSCC u y),
                        (B ^ (t + 1)) x z * B z y * (B ^ (m - 1 - t)) y v) +
                  ∑ z ∈ Finset.univ.filter (fun z : Fin d => SameSCC u z),
                    ∑ y ∈ Finset.univ.filter (fun y : Fin d => ¬ SameSCC u y),
                      (B ^ 0) x z * B z y * (B ^ m) y v := add_le_add hterm_in hterm_out
            _ = _ := by
                rw [add_assoc]; congr 1; congr 1
                refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun z _ =>
                  Finset.sum_congr rfl fun y _ => by rw [hsub_eq t ht]
      -- DAG rank induction: rk u = |{w | Reach u w ∧ ¬ Reach w u}| < d
      let rk : Fin d → ℕ := fun u =>
        (Finset.univ.filter fun w : Fin d => Reach u w ∧ ¬ Reach w u).card
      have hrk_lt_d : ∀ u : Fin d, rk u < d := fun u => by
        have hss : (Finset.univ.filter fun w : Fin d => Reach u w ∧ ¬ Reach w u) ⊂ Finset.univ := by
          refine Finset.ssubset_univ_iff.mpr fun heq => ?_
          have hmem : u ∈ Finset.univ.filter (fun w : Fin d => Reach u w ∧ ¬ Reach w u) := by
            rw [heq]; exact Finset.mem_univ u
          exact (Finset.mem_filter.mp hmem).2.2 (hR_refl u)
        simpa [rk, Fintype.card_fin] using Finset.card_lt_card hss
      have hrk_lt : ∀ {u y : Fin d}, Reach u y → ¬ Reach y u → rk y < rk u := by
        intro u y huy hnyu
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro w hw
          have ⟨hyw, hnwy⟩ := (Finset.mem_filter.mp hw).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, hR_trans huy hyw, fun hwu => hnwy (hR_trans hwu huy)⟩
        · intro heq
          have hmem : y ∈ Finset.univ.filter (fun w : Fin d => Reach u w ∧ ¬ Reach w u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ y, huy, hnyu⟩
          rw [← heq] at hmem
          exact (Finset.mem_filter.mp hmem).2.2 (hR_refl y)
      have hdag_ub : ∀ (k : ℕ) (u v : Fin d), rk u ≤ k → Mid u → 0 < β v →
          ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ((B ^ m) u v : ℝ) ≤ C * ((m : ℝ) + 1) ^ k * ρ ^ m := by
        intro k
        induction k with
        | zero =>
          intro u v hrk hMu _
          rcases hscc_stay_ub u hMu with ⟨c₂, hc₂, hub⟩
          refine ⟨c₂, hc₂, fun m => ?_⟩
          have hv_eq : SameSCC u v ∨ (B ^ m) u v = 0 := by
            by_cases h0 : (B ^ m) u v = 0
            · exact Or.inr h0
            · left
              have huv : Reach u v := ⟨m, Nat.pos_of_ne_zero h0⟩
              refine ⟨huv, ?_⟩
              by_contra hnvu
              have : v ∈ Finset.univ.filter (fun w : Fin d => Reach u w ∧ ¬ Reach w u) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv, hnvu⟩
              have := Finset.card_pos.mpr ⟨v, this⟩
              dsimp only [rk] at hrk
              omega
          rcases hv_eq with hsame | hzero
          · simpa using hub m u v (hS_refl u) hsame
          · rw [hzero, Nat.cast_zero]; positivity
        | succ k ih =>
          intro u v hrk hMu hβv
          rcases hscc_stay_ub u hMu with ⟨c₂, hc₂, hub⟩
          let outK := Finset.univ.filter fun y : Fin d => ¬ SameSCC u y
          let inK := Finset.univ.filter fun z : Fin d => SameSCC u z
          have hpair : ∀ (z y : Fin d), z ∈ inK → y ∈ outK →
              ∃ Cy : ℝ, 0 < Cy ∧ ∀ m : ℕ,
                (B z y : ℝ) * ((B ^ m) y v : ℝ) ≤ Cy * ((m : ℝ) + 1) ^ k * ρ ^ m := by
            intro z y hz hy
            by_cases hBzy : B z y = 0
            · exact ⟨1, by norm_num, fun m => by simp [hBzy]; positivity⟩
            · by_cases hRyv : Reach y v
              · have hsz : SameSCC u z := (Finset.mem_filter.mp hz).2
                have huy : Reach u y := hR_trans hsz.1 (hR_step (Nat.pos_of_ne_zero hBzy))
                have hnyu : ¬ Reach y u := fun hyu => (Finset.mem_filter.mp hy).2 ⟨huy, hyu⟩
                have hrky : rk y ≤ k := by have := hrk_lt huy hnyu; omega
                have hMy : Mid y := ⟨⟨hMu.1.choose, hMu.1.choose_spec.1,
                  hR_trans hMu.1.choose_spec.2 huy⟩, ⟨v, hβv, hRyv⟩⟩
                rcases ih y v hrky hMy hβv with ⟨Cy, hCy, hCy_ub⟩
                refine ⟨(B z y : ℝ) * Cy, by positivity, fun m => ?_⟩
                calc (B z y : ℝ) * ((B ^ m) y v : ℝ)
                    ≤ (B z y : ℝ) * (Cy * ((m : ℝ) + 1) ^ k * ρ ^ m) :=
                      mul_le_mul_of_nonneg_left (hCy_ub m) (Nat.cast_nonneg _)
                  _ = (B z y : ℝ) * Cy * ((m : ℝ) + 1) ^ k * ρ ^ m := by ring
              · refine ⟨1, by norm_num, fun m => ?_⟩
                have h0 : (B ^ m) y v = 0 := by
                  by_contra hnz; exact hRyv ⟨m, Nat.pos_of_ne_zero hnz⟩
                simp [h0]; positivity
          let C_out : ℝ := ∑ z ∈ inK, ∑ y ∈ outK,
            if h : z ∈ inK ∧ y ∈ outK then (hpair z y h.1 h.2).choose else 0
          have hCout_nn : 0 ≤ C_out := Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun y _ => by
            split_ifs with h
            · exact le_of_lt (hpair z y h.1 h.2).choose_spec.1
            · exact le_rfl
          let C : ℝ := c₂ + c₂ * C_out / ρ
          refine ⟨C, by positivity, fun m => ?_⟩
          have hfe : ((B ^ m) u v : ℝ) ≤
              (if SameSCC u v then ((B ^ m) u v : ℝ) else 0) +
                ∑ t ∈ Finset.range m, ∑ z ∈ inK, ∑ y ∈ outK,
                  ((B ^ t) u z : ℝ) * ((B z y : ℝ) * ((B ^ (m - 1 - t)) y v : ℝ)) := by
            have hcast : ((B ^ m) u v : ℝ) ≤ (((if SameSCC u v then (B ^ m) u v else 0) +
                ∑ t ∈ Finset.range m, ∑ z ∈ inK, ∑ y ∈ outK,
                  (B ^ t) u z * B z y * (B ^ (m - 1 - t)) y v : ℕ) : ℝ) := by
              exact_mod_cast hfirst_exit m u u v (hS_refl u)
            refine hcast.trans_eq ?_
            push_cast
            congr 1
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun z _ =>
              Finset.sum_congr rfl fun y _ => by ring
          have hstay : (if SameSCC u v then ((B ^ m) u v : ℝ) else 0) ≤
              c₂ * ((m : ℝ) + 1) ^ (k + 1) * ρ ^ m := by
            split_ifs with hv
            · calc ((B ^ m) u v : ℝ) ≤ c₂ * ρ ^ m := hub m u v (hS_refl u) hv
                _ ≤ c₂ * ((m : ℝ) + 1) ^ (k + 1) * ρ ^ m := by
                    have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ (k + 1) := one_le_pow₀ (by linarith)
                    calc c₂ * ρ ^ m = c₂ * 1 * ρ ^ m := by ring
                      _ ≤ c₂ * ((m : ℝ) + 1) ^ (k + 1) * ρ ^ m := by gcongr
            · positivity
          have hout : ∑ t ∈ Finset.range m, ∑ z ∈ inK, ∑ y ∈ outK,
              ((B ^ t) u z : ℝ) * ((B z y : ℝ) * ((B ^ (m - 1 - t)) y v : ℝ)) ≤
              (c₂ * C_out / ρ) * ((m : ℝ) + 1) ^ (k + 1) * ρ ^ m := by
            have hterm : ∀ t ∈ Finset.range m, ∑ z ∈ inK, ∑ y ∈ outK,
                ((B ^ t) u z : ℝ) * ((B z y : ℝ) * ((B ^ (m - 1 - t)) y v : ℝ)) ≤
                (c₂ * C_out / ρ) * ((m : ℝ) + 1) ^ k * ρ ^ m := by
              intro t ht
              have ht_lt : t < m := Finset.mem_range.mp ht
              have hρ_split : ρ ^ t * ρ ^ (m - 1 - t) = ρ ^ m / ρ := by
                have hm_eq : t + (m - 1 - t) + 1 = m := by omega
                rw [← pow_add, eq_div_iff (ne_of_gt hρ_pos), ← pow_succ, hm_eq]
              calc ∑ z ∈ inK, ∑ y ∈ outK,
                      ((B ^ t) u z : ℝ) * ((B z y : ℝ) * ((B ^ (m - 1 - t)) y v : ℝ))
                  ≤ ∑ z ∈ inK, ∑ y ∈ outK,
                      (c₂ * ρ ^ t) * ((if h : z ∈ inK ∧ y ∈ outK then (hpair z y h.1 h.2).choose else 0) *
                        ((m : ℝ) + 1) ^ k * ρ ^ (m - 1 - t)) := by
                    refine Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun y hy => ?_
                    rw [dif_pos ⟨hz, hy⟩]
                    have h1 := hub t u z (hS_refl u) (Finset.mem_filter.mp hz).2
                    have h2 := (hpair z y hz hy).choose_spec.2 (m - 1 - t)
                    have h3 : (((m - 1 - t : ℕ) : ℝ) + 1) ^ k ≤ ((m : ℝ) + 1) ^ k :=
                      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show m - 1 - t + 1 ≤ m + 1 by omega)) k
                    have h2' : (B z y : ℝ) * ((B ^ (m - 1 - t)) y v : ℝ) ≤
                        (hpair z y hz hy).choose * ((m : ℝ) + 1) ^ k * ρ ^ (m - 1 - t) :=
                      h2.trans (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left h3 (le_of_lt (hpair z y hz hy).choose_spec.1))
                        (by positivity))
                    exact mul_le_mul h1 h2' (by positivity) (by positivity)
                _ = c₂ * C_out * ((m : ℝ) + 1) ^ k * (ρ ^ t * ρ ^ (m - 1 - t)) := by
                    calc ∑ z ∈ inK, ∑ y ∈ outK,
                            (c₂ * ρ ^ t) * ((if h : z ∈ inK ∧ y ∈ outK then (hpair z y h.1 h.2).choose else 0) *
                              ((m : ℝ) + 1) ^ k * ρ ^ (m - 1 - t))
                        = (c₂ * ρ ^ t) * (∑ z ∈ inK, ∑ y ∈ outK,
                            if h : z ∈ inK ∧ y ∈ outK then (hpair z y h.1 h.2).choose else 0) *
                            (((m : ℝ) + 1) ^ k * ρ ^ (m - 1 - t)) := by
                          rw [Finset.mul_sum, Finset.sum_mul]
                          refine Finset.sum_congr rfl fun z _ => ?_
                          rw [Finset.mul_sum, Finset.sum_mul]
                          refine Finset.sum_congr rfl fun y _ => by ring
                      _ = c₂ * C_out * ((m : ℝ) + 1) ^ k * (ρ ^ t * ρ ^ (m - 1 - t)) := by
                          dsimp [C_out]; ring
                _ = (c₂ * C_out / ρ) * ((m : ℝ) + 1) ^ k * ρ ^ m := by
                    rw [hρ_split]; ring
            calc _ ≤ ∑ _t ∈ Finset.range m, (c₂ * C_out / ρ) * ((m : ℝ) + 1) ^ k * ρ ^ m :=
                  Finset.sum_le_sum hterm
              _ = (m : ℝ) * ((c₂ * C_out / ρ) * ((m : ℝ) + 1) ^ k * ρ ^ m) := by simp
              _ ≤ ((m : ℝ) + 1) * ((c₂ * C_out / ρ) * ((m : ℝ) + 1) ^ k * ρ ^ m) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = (c₂ * C_out / ρ) * ((m : ℝ) + 1) ^ (k + 1) * ρ ^ m := by rw [pow_succ']; ring
          calc ((B ^ m) u v : ℝ)
              ≤ c₂ * ((m : ℝ) + 1) ^ (k + 1) * ρ ^ m +
                (c₂ * C_out / ρ) * ((m : ℝ) + 1) ^ (k + 1) * ρ ^ m := hfe.trans (add_le_add hstay hout)
            _ = C * ((m : ℝ) + 1) ^ (k + 1) * ρ ^ m := by dsimp [C]; ring
      -- Sum over all pairs (u, v)
      have hpair_all : ∀ u v : Fin d, ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
          (α u : ℝ) * ((B ^ m) u v : ℝ) * (β v : ℝ) ≤ C * ((m : ℝ) + 1) ^ d * ρ ^ m := by
        intro u v
        by_cases h : 0 < α u ∧ 0 < β v ∧ Reach u v
        · have hMu : Mid u := ⟨⟨u, h.1, hR_refl u⟩, ⟨v, h.2.1, h.2.2⟩⟩
          rcases hdag_ub d u v (le_of_lt (hrk_lt_d u)) hMu h.2.1 with ⟨C, hC, hCub⟩
          refine ⟨(α u : ℝ) * C * (β v : ℝ),
            mul_pos (mul_pos (Nat.cast_pos.mpr h.1) hC) (Nat.cast_pos.mpr h.2.1), fun m => ?_⟩
          calc (α u : ℝ) * ((B ^ m) u v : ℝ) * (β v : ℝ)
              ≤ (α u : ℝ) * (C * ((m : ℝ) + 1) ^ d * ρ ^ m) * (β v : ℝ) := by gcongr; exact hCub m
            _ = (α u : ℝ) * C * (β v : ℝ) * ((m : ℝ) + 1) ^ d * ρ ^ m := by ring
        · refine ⟨1, by norm_num, fun m => ?_⟩
          by_cases hα0 : α u = 0
          · simp [hα0]; positivity
          · by_cases hβ0 : β v = 0
            · simp [hβ0]; positivity
            · have hnr : ¬ Reach u v := fun hr => h ⟨Nat.pos_of_ne_zero hα0, Nat.pos_of_ne_zero hβ0, hr⟩
              have h0 : (B ^ m) u v = 0 := by by_contra hnz; exact hnr ⟨m, Nat.pos_of_ne_zero hnz⟩
              simp [h0]; positivity
      let C_tot : ℝ := ∑ u : Fin d, ∑ v : Fin d, (hpair_all u v).choose
      have hCtot_pos : 0 < C_tot :=
        Finset.sum_pos (fun u _ => Finset.sum_pos (fun v _ => (hpair_all u v).choose_spec.1)
          Finset.univ_nonempty) Finset.univ_nonempty
      let r : ℝ := ρ / (5 : ℝ) ^ p
      have hr_pos : 0 < r := div_pos hρ_pos (by positivity)
      have hr_nn : 0 ≤ r := le_of_lt hr_pos
      have hr_lt1 : r < 1 := (div_lt_one (by positivity)).mpr hρ_lt5
      have htend : Filter.Tendsto (fun m : ℕ => C_tot * ((m : ℝ) + 1) ^ d * r ^ m)
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ d * r ^ m) Filter.atTop (nhds 0) :=
          tendsto_pow_const_mul_const_pow_of_lt_one d hr_nn hr_lt1
        have h2 : Filter.Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ d * r ^ (m + 1))
            Filter.atTop (nhds 0) := h1.comp (Filter.tendsto_add_atTop_nat 1)
        have h3 : Filter.Tendsto (fun m : ℕ => (C_tot / r) * (((m + 1 : ℕ) : ℝ) ^ d * r ^ (m + 1)))
            Filter.atTop (nhds 0) := by simpa using h2.const_mul (C_tot / r)
        refine h3.congr fun m => ?_
        have hrm : r ^ (m + 1) = r * r ^ m := pow_succ' r m
        push_cast; rw [hrm]; field_simp
      rw [Metric.tendsto_atTop] at htend
      rcases htend 1 (by norm_num) with ⟨M₁, hM₁⟩
      let M₂ : ℕ := max N₀ M₁
      let δ : ℝ := 1 / (2 * Real.pi)
      rcases fract_hit_interval ((p : ℝ) * θ / (2 * Real.pi)) hα_irr 0 δ (by positivity) M₂
        with ⟨m, z, hm, hdist⟩
      have hcos_gt : 1 < 1 + Real.cos (((p * m : ℕ) : ℝ) * θ) := by
        have harg : ((p * m : ℕ) : ℝ) * θ =
            2 * Real.pi * ((m : ℝ) * ((p : ℝ) * θ / (2 * Real.pi)) - 0 - (z : ℝ)) +
              (z : ℝ) * (2 * Real.pi) := by push_cast; field_simp; ring
        rw [harg, Real.cos_add_int_mul_two_pi]
        have hdiff : |1 - Real.cos (2 * Real.pi * ((m : ℝ) * ((p : ℝ) * θ / (2 * Real.pi)) - 0 - (z : ℝ)))| < 1 := by
          calc _ = |Real.cos 0 - Real.cos (2 * Real.pi * ((m : ℝ) * ((p : ℝ) * θ / (2 * Real.pi)) - 0 - (z : ℝ)))| := by simp
            _ ≤ |0 - 2 * Real.pi * ((m : ℝ) * ((p : ℝ) * θ / (2 * Real.pi)) - 0 - (z : ℝ))| :=
                Real.abs_cos_sub_cos_le _ _
            _ = 2 * Real.pi * |(m : ℝ) * ((p : ℝ) * θ / (2 * Real.pi)) - 0 - (z : ℝ)| := by
                rw [zero_sub, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
            _ < 2 * Real.pi * δ := mul_lt_mul_of_pos_left hdist (by positivity)
            _ = 1 := by dsimp [δ]; field_simp
        rw [abs_lt] at hdiff; linarith
      have hub_m : (berstelSeq (p * m) : ℝ) / (5 : ℝ) ^ (p * m) < 1 := by
        have hpm_ge : N₀ ≤ p * m := le_trans (le_max_left N₀ M₁) (hm.trans (Nat.le_mul_of_pos_left m hp_pos))
        have hag := hagree (p * m) hpm_ge
        have hsum_le : (berstelSeq (p * m) : ℝ) ≤ C_tot * ((m : ℝ) + 1) ^ d * ρ ^ m := by
          rw [hag, ← hBpow m]
          calc ((dotProduct α ((B ^ m).mulVec β) : ℕ) : ℝ)
              = ∑ u : Fin d, ∑ v : Fin d, (α u : ℝ) * ((B ^ m) u v : ℝ) * (β v : ℝ) := by
                simp only [dotProduct, Matrix.mulVec, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
            _ ≤ ∑ u : Fin d, ∑ v : Fin d, (hpair_all u v).choose * ((m : ℝ) + 1) ^ d * ρ ^ m :=
                Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
                  (hpair_all u v).choose_spec.2 m
            _ = C_tot * ((m : ℝ) + 1) ^ d * ρ ^ m := by
                dsimp [C_tot]; simp_rw [← Finset.sum_mul]
        have hdiv : (berstelSeq (p * m) : ℝ) / (5 : ℝ) ^ (p * m) ≤
            C_tot * ((m : ℝ) + 1) ^ d * r ^ m := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (5 : ℝ) ^ (p * m))]
          calc (berstelSeq (p * m) : ℝ) ≤ C_tot * ((m : ℝ) + 1) ^ d * ρ ^ m := hsum_le
            _ = C_tot * ((m : ℝ) + 1) ^ d * r ^ m * (5 : ℝ) ^ (p * m) := by
                dsimp [r]; rw [div_pow, ← pow_mul]
                field_simp
        have hlt1 := hM₁ m (le_trans (le_max_right N₀ M₁) hm)
        rw [Real.dist_eq, sub_zero, abs_lt] at hlt1
        linarith
      rw [hcos (p * m)] at hub_m
      linarith

end OMA.P_mo_44068_c2

open OMA.S_mo_44068_c2 OMA.P_mo_44068_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_44068_c2.main := by
  refine ⟨parent_example, cayley_hamilton_rec, companion_closed_exists,
    fun d hd c init => ⟨d, linRecSeq_realized d hd c init⟩,
    fun d hd c init => linRecSeq_realized d hd c init,
    isNRat_imp_isEntrySeq,
    fun _ _ ha hb => ⟨isNRat_add ha hb, isNRat_mul ha hb⟩,
    berstelSeq_pos, berstelSeq_rec, berstelSeq_gf,
    berstel_not_eventual_nrat, ?_, ?_, ?_⟩
  · intro ⟨d, A, α, β, h⟩
    exact berstel_not_eventual_nrat ⟨d, A, α, β, 0, fun n _ => h n⟩
  · intro ⟨d, A, u, v, h⟩
    refine berstel_not_eventual_nrat ⟨d, A, Pi.single u 1, Pi.single v 1, 1, fun n hn => ?_⟩
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h n hn
  · intro ⟨d, A, u, h⟩
    refine berstel_not_eventual_nrat ⟨d, A, Pi.single u 1, Pi.single u 1, 0, fun n _ => ?_⟩
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h n
