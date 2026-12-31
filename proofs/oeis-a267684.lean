import OMAStatements.S_oeis_a267684

open OMA.S_oeis_a267684

def central (n : ℕ) : List Bool :=
  (List.replicate n true ++ [false]) ++ List.replicate n true

lemma scan_replicate_true (n : ℕ) (tail : List Bool) :
    scan true true (List.replicate n true ++ tail) =
      List.replicate n true ++ scan true true tail := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      scan true true (List.replicate (n + 1) true ++ tail) =
          true :: scan true true (List.replicate n true ++ tail) := by rfl
      _ = true :: (List.replicate n true ++ scan true true tail) :=
        congrArg (fun rest : List Bool => true :: rest) ih
      _ = List.replicate (n + 1) true ++ scan true true tail := by rfl

lemma scan_false_true_replicate (n : ℕ) :
    scan false true (List.replicate n true) = List.replicate n true := by
  cases n with
  | zero => rfl
  | succ n =>
    calc
      scan false true (List.replicate (n + 1) true) =
          true :: scan true true (List.replicate n true) := by rfl
      _ = true :: List.replicate n true :=
        congrArg (fun rest : List Bool => true :: rest) (by
          simpa only [List.append_nil, scan] using scan_replicate_true n [])
      _ = List.replicate (n + 1) true := by rfl

lemma scan_central (n : ℕ) :
    scan true true (central n ++ [true, true]) = central (n + 1) := by
  have hpad : List.replicate n true ++ [true, true] =
      List.replicate (n + 2) true := by
    calc
      List.replicate n true ++ [true, true] =
          List.replicate n true ++ List.replicate 2 true := by rfl
      _ = List.replicate (n + 2) true :=
        (List.replicate_add n 2 true).symm
  have hcenter : scan true true (false :: List.replicate (n + 2) true) =
      [true, false] ++ List.replicate (n + 1) true := by
    calc
      scan true true (false :: List.replicate (n + 2) true) =
          true :: false :: scan false true (List.replicate (n + 1) true) := by rfl
      _ = true :: false :: List.replicate (n + 1) true :=
        congrArg (fun rest : List Bool => true :: false :: rest)
          (scan_false_true_replicate (n + 1))
      _ = [true, false] ++ List.replicate (n + 1) true := by rfl
  have hfinal : List.replicate n true ++
      ([true, false] ++ List.replicate (n + 1) true) =
      List.replicate (n + 1) true ++ [false] ++
        List.replicate (n + 1) true := by
    simp only [List.replicate_succ', List.append_assoc, List.cons_append,
      List.nil_append]
  calc
    scan true true (central n ++ [true, true]) =
        scan true true (List.replicate n true ++
          (false :: List.replicate (n + 2) true)) := by
      simp only [central, List.append_assoc, List.cons_append, List.nil_append, hpad]
    _ = List.replicate n true ++
        scan true true (false :: List.replicate (n + 2) true) :=
      scan_replicate_true n (false :: List.replicate (n + 2) true)
    _ = List.replicate n true ++
        ([true, false] ++ List.replicate (n + 1) true) :=
      congrArg (fun rest : List Bool => List.replicate n true ++ rest) hcenter
    _ = central (n + 1) := by
      unfold central
      exact hfinal

lemma cycle (k : ℕ) :
    row (k + 2) = central (k + 2) ∧ background (k + 2) = true := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega]
    constructor
    · rw [row, ih.2, ih.1]
      simpa only [Nat.add_assoc] using scan_central (k + 2)
    · rw [background, ih.2]
      rfl

def magnitude (w : List Bool) : ℚ := (10 : ℚ) ^ w.length

def encode (w : List Bool) : ℚ := (Nat.ofDigits 10 (w.map Bool.toNat).reverse : ℕ)

lemma magnitude_append (u v : List Bool) : magnitude (u ++ v) = magnitude u * magnitude v := by
  simp [magnitude, pow_add]

lemma encode_append (u v : List Bool) : encode (u ++ v) = encode u * magnitude v + encode v := by
  simp [encode, magnitude, Nat.ofDigits_append]
  ring

lemma run1 (n : ℕ) :
    magnitude (List.replicate n true) = (10 : ℚ) ^ n ∧
    encode (List.replicate n true) = ((10 : ℚ) ^ n - 1) / 9 := by
  induction n with
  | zero =>
    have hm : magnitude [] = 1 := by decide
    have he : encode [] = 0 := by decide
    rw [List.replicate_zero, hm, he]
    constructor <;> norm_num
  | succ n ih =>
    rw [List.replicate_succ]
    rw [show true :: List.replicate n true =
      [true] ++ List.replicate n true by rfl]
    rw [magnitude_append, encode_append, ih.1, ih.2, pow_succ]
    have hm : magnitude [true] = 10 := by decide
    have he : encode [true] = 1 := by decide
    rw [hm, he]
    constructor <;> ring

lemma encode_central (n : ℕ) :
    encode (central n) =
      (10 * (100 : ℚ) ^ n - 9 * (10 : ℚ) ^ n - 1) / 9 := by
  have h := run1 n
  have h100 : (100 : ℚ) ^ n = ((10 : ℚ) ^ n) ^ 2 := by
    calc
      (100 : ℚ) ^ n = ((10 : ℚ) ^ 2) ^ n := by norm_num
      _ = (10 : ℚ) ^ (2 * n) := (pow_mul (10 : ℚ) 2 n).symm
      _ = (10 : ℚ) ^ (n * 2) :=
        congrArg (fun m : ℕ => (10 : ℚ) ^ m) (Nat.mul_comm 2 n)
      _ = ((10 : ℚ) ^ n) ^ 2 := pow_mul (10 : ℚ) n 2
  unfold central
  rw [encode_append, encode_append, h.1, h.2]
  have hm : magnitude [false] = 10 := by decide
  have he : encode [false] = 0 := by decide
  rw [hm, he, h100]
  ring

lemma F (n : ℕ) (h : 1 < n) : (a n : ℚ) = (10 * 100 ^ n - 9 * 10 ^ n - 1) / 9 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  change encode (row (k + 2)) = _
  rw [(cycle k).1]
  exact encode_central (k + 2)

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267684.main := by
  refine ⟨fun n hn => ?_, ?_, F⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    qify
    simp only [Nat.reduceSubDiff]
    rw [F (m + 5) (by omega), F (m + 4) (by omega), F (m + 3) (by omega), F (m + 2) (by omega)]
    ring
  · rw [show ((1 - X) * (1 - 10 * X) * (1 - 100 * X) : ℚ⟦X⟧) = 1 - 111 * X ^ 1 + 1110 * X ^ 2 - 1000 * X ^ 3 by ring]
    ext n
    simp only [mul_sub, mul_add, mul_one, ← map_ofNat (C (R := ℚ)), map_add, map_sub, coeff_C_mul,
      mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_C, coeff_one, coeff_mk]
    rcases Nat.lt_or_ge n 5 with hn | hn
    · interval_cases n <;> norm_num [F, show a 0 = 1 by rfl, show a 1 = 100 by rfl]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      simp
      rw [F (m + 5) (by omega), F (m + 4) (by omega), F (m + 3) (by omega), F (m + 2) (by omega)]
      ring
