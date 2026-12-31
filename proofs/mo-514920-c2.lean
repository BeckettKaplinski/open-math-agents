import OMAStatements.S_mo_514920_c2
open Polynomial Matrix OMA.S_mo_514920_c2
namespace BinaryPath
def tail {n : ℕ} (b : Fin (n+1) → Bool) (i : Fin n) := b i.succ
variable {n : ℕ}

lemma minor (b : Fin (n+1) → Bool) :
    (H b).charmatrix.submatrix Fin.succ Fin.succ = (H (tail b)).charmatrix := by
  ext i j : 1
  simp only [submatrix_apply, charmatrix_apply, diagonal_apply, H, tail, Fin.succ_inj, Fin.val_succ, Nat.succ_inj]
  split_ifs <;> first | rfl | simp_all

lemma recP (b : Fin (n+2) → Bool) :
    (H b).charpoly = (X - C (if b 0 then (1 : ℤ) else 0)) * (H (tail b)).charpoly -
      (H (tail (tail b))).charpoly := by
  let A := (H b).charmatrix
  let M := A.submatrix Fin.succ (Fin.succ (0 : Fin (n+1))).succAbove
  have far (i : Fin n) : A 0 i.succ.succ = 0 := by
    unfold A
    have hn : (0 : Fin (n+2)) ≠ i.succ.succ := (Fin.succ_ne_zero _).symm
    rw [charmatrix_apply_ne _ _ _ hn]
    simp [H, hn]
  have left (i : Fin n) : M i.succ 0 = 0 := by
    simp [M, A, Fin.succAbove, charmatrix_apply_ne, H]
  have mm : M.submatrix Fin.succ Fin.succ = (H (tail (tail b))).charmatrix := by
    rw [← minor, ← minor]
    ext i j : 1
    simp [M, A, Fin.succAbove, Fin.lt_def]
  have md : M.det = -(H (tail (tail b))).charpoly := by
    have h : M 0 0 = -1 := by
      simp [M, A, Fin.succAbove, charmatrix_apply_ne, H]
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    simp [left, h, mm, charpoly]
  have h : A 0 (Fin.succ (0 : Fin (n+1))) = -1 := by
    simp [A, charmatrix_apply_ne, H]
  change A.det = _
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [far, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, h, Fin.succAbove_zero]
  simp [show A 0 0 = X - C (if b 0 then (1 : ℤ) else 0) by simp [A,H],
    show A.submatrix Fin.succ Fin.succ = _ from minor b, sub_eq_add_neg, charpoly]
  exact md

lemma step (B : ℤ) (b : Fin (n+1) → Bool) :
    frac B b = (digit B (b 0) * (frac B (tail b)).1 - (frac B (tail b)).2,
      (frac B (tail b)).1) := by rw [frac]; rfl

variable {B : ℤ}

lemma bounds (hB : 3 ≤ B) (b : Fin n → Bool) :
    0 ≤ (frac B b).2 ∧ (frac B b).2 < (frac B b).1 ∧ (frac B b).1 ≤ B^n := by
  induction n with
  | zero => simp [frac]
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih (tail b)
    have hd : 2 ≤ digit B (b 0) ∧ digit B (b 0) ≤ B := by
      unfold digit
      split <;> omega
    rw [step, pow_succ']
    dsimp only
    have hp : 0 ≤ (frac B (tail b)).1 := by omega
    have hl := mul_le_mul_of_nonneg_right hd.1 hp
    have hu := mul_le_mul hd.2 h2 hp (by omega)
    omega

lemma oneP (b : Fin 1 → Bool) :
    (H b).charpoly = X - C (if b 0 then (1 : ℤ) else 0) := by
  rw [charpoly, det_fin_one, charmatrix_apply_eq]
  simp [H]

lemma ev (B : ℤ) (b : Fin n → Bool) :
    eval B (H b).charpoly = (frac B b).1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [frac]
  | one => rw [oneP, step]; cases hb : b 0 <;> simp [frac, digit]
  | more k ih ih' =>
    rw [recP, eval_sub, eval_mul, ih', ih, eval_sub, eval_X, eval_C, step B b]
    rw [step B (tail b)]
    cases hb : b 0 <;> simp [digit]

lemma coeffBound (b : Fin n → Bool) (i : ℕ) :
    |(H b).charpoly.coeff i| ≤ (3 : ℤ)^n := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => simp [coeff_one]; split <;> norm_num
  | one =>
    rw [oneP, coeff_sub, coeff_X, coeff_C]
    split_ifs <;> norm_num
  | more k ih ih' =>
    have h := ih (tail (tail b)) i
    have g := ih' (tail b) i
    have f : |(X * (H (tail b)).charpoly).coeff i| ≤ (3 : ℤ)^(k+1) := by
      cases i with
      | zero => simp
      | succ j => rw [coeff_X_mul]; exact ih' (tail b) j
    rw [recP, sub_mul, coeff_sub, coeff_sub, coeff_C_mul]
    rw [abs_le] at h g f ⊢
    simp only [pow_succ] at g f ⊢
    split <;> simp only [one_mul, zero_mul] <;> constructor <;> linarith

lemma separate (p : ℤ[X]) (hp : ∀ i, |p.coeff i| < B) (he : eval B p = 0)
    (i : ℕ) : p.coeff i = 0 := by
  induction i generalizing p <;> (
    have h := congrArg (eval B) (divX_mul_X_add p)
    rw [eval_add, eval_mul, eval_X, eval_C, he] at h
    have hz : p.coeff 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := B)
      · exact ⟨-eval B p.divX, by linarith⟩
      · have := abs_lt.mp (hp 0)
        omega
    first
    | exact hz
    | rw [hz, add_zero] at h
      rw [← coeff_divX]
      apply_assumption
      · intro j; rw [coeff_divX]; exact hp _
      · exact (mul_eq_zero.mp h).resolve_right (by have := abs_lt.mp (hp 0); omega))

lemma classify (b c : Fin n → Bool) :
    (H b).charpoly = (H c).charpoly ↔
      (frac (radix n) b).1 = (frac (radix n) c).1 := by
  rw [← ev, ← ev]
  refine ⟨fun h => by rw [h], fun h => sub_eq_zero.mp ?_⟩
  ext i
  rw [coeff_zero]
  apply separate (B := radix n)
  · intro j
    rw [coeff_sub, abs_lt]
    have hb := abs_le.mp (coeffBound b j)
    have hc := abs_le.mp (coeffBound c j)
    unfold radix
    omega
  · rw [eval_sub, h, sub_self]

lemma decode (hB : 3 ≤ B) (b : Fin n → Bool) :
    accepts B n (frac B b).1 (frac B b).2 = true := by
  induction n with
  | zero => simp [frac, accepts]
  | succ k ih =>
    obtain ⟨h0, h1, _⟩ := bounds hB (tail b)
    rw [step, accepts]
    dsimp only
    have hd : (if digit B (b 0) * (frac B (tail b)).1 - (frac B (tail b)).2 ≤
        (B - 1) * (frac B (tail b)).1 then B - 1 else B) = digit B (b 0) := by
      unfold digit
      split <;> simp only [sub_mul, one_mul] <;> split <;> omega
    rw [hd, sub_sub_cancel]
    exact ih (tail b)

lemma encode (x y : ℤ) (h : accepts B n x y = true) :
    ∃ b : Fin n → Bool, frac B b = (x,y) := by
  induction n generalizing x y with
  | zero =>
    simp [accepts] at h
    exact ⟨fun _ => false, by simp [frac, h]⟩
  | succ k ih =>
    rw [accepts] at h
    obtain ⟨t, ht⟩ := ih _ _ h
    let a : Bool := decide (x ≤ (B - 1) * y)
    let b : Fin (k+1) → Bool := Fin.cons a t
    refine ⟨b, ?_⟩
    rw [step, show tail b = t by funext i; simp [tail, b], ht]
    simp [b, digit, a]

lemma count (n : ℕ) : distinctCount n = countFormula n := by
  let B := radix n
  have hB : 3 ≤ B := by
    have h : (0 : ℤ) < 3^n := by positivity
    unfold B radix
    omega
  let f := fun b : Fin n → Bool => (frac B b).1
  have heq : (Finset.univ.image f) =
      (Finset.Icc (1 : ℤ) (B^n)).filter (fun x =>
        ∃ y ∈ Finset.Ico (0 : ℤ) x, accepts B n x y = true) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨h0,h1,h2⟩ := bounds hB b
      exact ⟨⟨by unfold f; omega, h2⟩, _, ⟨h0,h1⟩, decode hB b⟩
    · rintro ⟨_, y, _, h⟩
      obtain ⟨b,hb⟩ := encode x y h
      exact ⟨b, by simp [f,hb]⟩
  unfold countFormula
  rw [← Finset.card_filter, ← heq]
  unfold distinctCount
  apply Finset.card_bij (fun p _ => eval B p)
  · intro p hp
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, (ev B b).symm⟩
  · intro p hp q hq h
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
    rw [ev, ev] at h
    exact (classify b c).mpr h
  · intro x hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(H b).charpoly, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩, ev B b⟩

end BinaryPath

theorem OMA.solution : type_of% @OMA.S_mo_514920_c2.main :=
  ⟨BinaryPath.count, fun _ => BinaryPath.classify⟩
