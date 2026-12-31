import OMAStatements.S_mo_228295_c2

namespace OMA.P_mo_228295_c2

open OMA.S_mo_228295_c2

private def subNum (r n : ℕ) (lam : Fin n → ℕ) : ℕ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r),
    ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
      ((lam i - lam j) + (j.val - i.val))

private def tailDen (r n : ℕ) : ℕ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ i.val),
    ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (j.val - i.val)

private lemma weylDen_pos (n : ℕ) : 0 < weylDen n := by
  unfold weylDen
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  exact Nat.sub_pos_of_lt hij

private lemma subDen_pos (r n : ℕ) : 0 < subDen r n := by
  unfold subDen
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  exact Nat.sub_pos_of_lt hij

private lemma tailDen_pos (r n : ℕ) : 0 < tailDen r n := by
  unfold tailDen
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  exact Nat.sub_pos_of_lt hij

private lemma prod_sub_lt_eq_factorial (m : ℕ) :
    (∏ i ∈ Finset.range m, (m - i)) = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ']
    have hshift : (∏ k ∈ Finset.range m, (m + 1 - (k + 1))) = ∏ k ∈ Finset.range m, (m - k) := by
      refine Finset.prod_congr rfl fun k _ => by omega
    rw [hshift, ih, Nat.sub_zero, Nat.factorial_succ, mul_comm]

private lemma weylDen_eq_prod_factorial (n : ℕ) :
    weylDen n = ∏ j : Fin n, j.val.factorial := by
  unfold weylDen
  have h1 : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (j.val - i.val)) =
      ∏ i : Fin n, ∏ j : Fin n, if i < j then j.val - i.val else 1 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_filter]
  rw [h1, Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Finset.prod_filter]
  have hbij : (∏ i ∈ Finset.univ.filter (fun i : Fin n => i < j), (j.val - i.val)) =
      ∏ k ∈ Finset.range j.val, (j.val - k) := by
    refine Finset.prod_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro k hk
      have hlt : k < j.val := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_trans hlt j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · intro _ _
      rfl
  rw [hbij, prod_sub_lt_eq_factorial]

private noncomputable def fallingPoly (k : ℕ) : Polynomial ℚ :=
  ∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C (r : ℚ))

private lemma fallingPoly_monic (k : ℕ) : (fallingPoly k).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

private lemma fallingPoly_natDegree (k : ℕ) : (fallingPoly k).natDegree = k := by
  unfold fallingPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
  have h1 : ∀ x : ℕ, (Polynomial.X - Polynomial.C (x : ℚ)).natDegree = 1 :=
    fun x => Polynomial.natDegree_X_sub_C (x : ℚ)
  simp_rw [h1]
  simp

private lemma fallingPoly_eval_eq (k a : ℕ) :
    (fallingPoly k).eval (a : ℚ) = (k.factorial : ℚ) * (Nat.choose a k : ℚ) := by
  have h1 : (fallingPoly k).eval (a : ℚ) = (descPochhammer ℚ k).eval (a : ℚ) := by
    rw [descPochhammer_eval_eq_prod_range, fallingPoly, Polynomial.eval_prod]
    simp
  rw [h1, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

private lemma weylDen_dvd_weylNum (n : ℕ) (lam : Fin n → ℕ) (hanti : Antitone lam) :
    weylDen n ∣ weylNum n lam := by
  let a : Fin n → ℕ := fun i => lam i + (n - 1 - i.val)
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => (Nat.choose (a i) j.val : ℤ)
  let U : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun k j => (fallingPoly j.val).coeff k.val
  let MQ : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => (Nat.choose (a i) j.val : ℚ)
  let D : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal fun j : Fin n => (j.val.factorial : ℚ)
  have hmat : MQ * D = Matrix.vandermonde (fun i : Fin n => (a i : ℚ)) * U := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [MQ, U, Matrix.of_apply, Matrix.vandermonde_apply]
    have hlhs : (Nat.choose (a i) j.val : ℚ) * (j.val.factorial : ℚ) =
        (fallingPoly j.val).eval (a i : ℚ) := by
      rw [fallingPoly_eval_eq]; ring
    rw [hlhs, Polynomial.eval_eq_sum_range' (n := n)]
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by ring
    · rw [fallingPoly_natDegree]; exact j.isLt
  have hU_upper : U.BlockTriangular id := by
    intro k j hjk
    simp only [U, Matrix.of_apply]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [fallingPoly_natDegree]; exact hjk)
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_upper]
    refine Finset.prod_eq_one fun j _ => ?_
    simp only [U, Matrix.of_apply]
    have hm := (fallingPoly_monic j.val).leadingCoeff
    rw [Polynomial.leadingCoeff, fallingPoly_natDegree] at hm
    exact hm
  have hMQ_eq : MQ = (Int.castRingHom ℚ).mapMatrix M := by
    ext i j; simp [MQ, M]
  have hMQ_det : MQ.det = (M.det : ℚ) := by
    rw [hMQ_eq, ← RingHom.map_det]
    rfl
  have hdet_q : (M.det : ℚ) * (∏ j : Fin n, (j.val.factorial : ℚ)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((a j : ℚ) - (a i : ℚ)) := by
    have hd := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hMQ_det, hU_det, mul_one,
      Matrix.det_vandermonde] at hd
    exact hd
  have hdet_z : M.det * (weylDen n : ℤ) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((a j : ℤ) - (a i : ℤ)) := by
    rw [weylDen_eq_prod_factorial]
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_prod, Int.cast_sub, Nat.cast_prod]
    exact hdet_q
  have habs := congrArg Int.natAbs hdet_z
  rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
  have hnatAbs_prod : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ),
      (∏ x ∈ s, f x).natAbs = ∏ x ∈ s, (f x).natAbs := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, Int.natAbs_mul, ih]
  have hprod_abs : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((a j : ℤ) - (a i : ℤ))).natAbs =
      weylNum n lam := by
    rw [hnatAbs_prod Finset.univ]
    unfold weylNum
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hnatAbs_prod (Finset.Ioi i)]
    have hfilt : Finset.Ioi i = Finset.univ.filter (fun j : Fin n => i < j) := by
      ext j; simp
    rw [hfilt]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hle : lam j ≤ lam i := hanti hij.le
    have hdiff : ((a j : ℤ) - (a i : ℤ)) = -(((lam i - lam j) + (j.val - i.val) : ℕ) : ℤ) := by
      dsimp [a]
      omega
    rw [hdiff, Int.natAbs_neg, Int.natAbs_natCast]
  rw [hprod_abs, mul_comm] at habs
  exact ⟨M.det.natAbs, habs.symm⟩

private lemma subDen_mul_weylDim (r n : ℕ) (lam : Fin n → ℕ)
    (hanti : Antitone lam) (hzero : ∀ i : Fin n, r ≤ i.val → lam i = 0) :
    subDen r n * weylDim n lam = subNum r n lam := by
  have hdvd : weylDen n ∣ weylNum n lam := weylDen_dvd_weylNum n lam hanti
  have hmul : weylDen n * weylDim n lam = weylNum n lam := by
    unfold weylDim
    exact Nat.mul_div_cancel' hdvd
  have hden_split : weylDen n = subDen r n * tailDen r n := by
    unfold weylDen subDen tailDen
    have h := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => i.val < r)
      (f := fun i => ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (j.val - i.val))
    rw [← h]
    congr 1
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i; simp
  have hnum_split : weylNum n lam = subNum r n lam * tailDen r n := by
    unfold weylNum subNum tailDen
    have h := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => i.val < r)
      (f := fun i => ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        ((lam i - lam j) + (j.val - i.val)))
    rw [← h]
    congr 1
    refine Finset.prod_congr (by ext i; simp) fun i hi => ?_
    have hri : r ≤ i.val := (Finset.mem_filter.mp hi).2
    refine Finset.prod_congr rfl fun j hj => ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hrj : r ≤ j.val := le_trans hri hij.le
    rw [hzero i hri, hzero j hrj]
    simp
  rw [hden_split, hnum_split] at hmul
  have hmul' : (subDen r n * weylDim n lam) * tailDen r n = subNum r n lam * tailDen r n := by
    rw [← hmul]; ring
  exact Nat.eq_of_mul_eq_mul_right (tailDen_pos r n) hmul'

private lemma prod_add_range (a k : ℕ) :
    (∏ j ∈ Finset.range k, (a + j + 1)) * a.factorial = (a + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    calc ((∏ j ∈ Finset.range k, (a + j + 1)) * (a + k + 1)) * a.factorial
        = (a + k + 1) * ((∏ j ∈ Finset.range k, (a + j + 1)) * a.factorial) := by ring
      _ = (a + k + 1) * (a + k).factorial := by rw [ih]
      _ = (a + (k + 1)).factorial := by
          rw [show a + (k + 1) = (a + k) + 1 by omega, Nat.factorial_succ]

private lemma prod_Ico_add_eq (a m : ℕ) (hm : 2 ≤ m) :
    (∏ j ∈ Finset.Ico 2 m, (a + j)) * (a + 1).factorial = (a + m - 1).factorial := by
  have hbij : (∏ j ∈ Finset.Ico 2 m, (a + j)) =
      ∏ k ∈ Finset.range (m - 2), ((a + 1) + k + 1) := by
    refine Finset.prod_bij (fun j _ => j - 2) ?_ ?_ ?_ ?_
    · intro j hj
      have := Finset.mem_Ico.mp hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 := Finset.mem_Ico.mp hj₁
      have h2 := Finset.mem_Ico.mp hj₂
      omega
    · intro k hk
      have := Finset.mem_range.mp hk
      exact ⟨k + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      have := Finset.mem_Ico.mp hj
      omega
  rw [hbij, prod_add_range]
  congr 1
  omega

private def diag2 (n N b : ℕ) : Fin n → ℕ :=
  fun i => if i.val = 0 then N - b else if i.val = 1 then b else 0

private lemma subDen_two (n : ℕ) (hn : 2 ≤ n) :
    subDen 2 n = (n - 1).factorial * (n - 2).factorial := by
  unfold subDen
  have hf : Finset.univ.filter (fun i : Fin n => i.val < 2) =
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hf, Finset.prod_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  congr 1
  · have hbij : (∏ j ∈ Finset.univ.filter (fun j : Fin n => (⟨0, by omega⟩ : Fin n) < j),
        (j.val - 0)) = ∏ k ∈ Finset.range (n - 1), (0 + k + 1) := by
      refine Finset.prod_bij (fun j _ => j.val - 1) ?_ ?_ ?_ ?_
      · intro j hj
        have hlt : 0 < j.val := (Finset.mem_filter.mp hj).2
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h
        have h1 : 0 < j₁.val := (Finset.mem_filter.mp hj₁).2
        have h2 : 0 < j₂.val := (Finset.mem_filter.mp hj₂).2
        exact Fin.ext (by omega)
      · intro k hk
        have := Finset.mem_range.mp hk
        exact ⟨⟨k + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 0 < k + 1 by omega⟩, rfl⟩
      · intro j hj
        have : 0 < j.val := (Finset.mem_filter.mp hj).2
        omega
    rw [hbij]
    have hp := prod_add_range 0 (n - 1)
    simp at hp ⊢
  · have hbij : (∏ j ∈ Finset.univ.filter (fun j : Fin n => (⟨1, by omega⟩ : Fin n) < j),
        (j.val - 1)) = ∏ k ∈ Finset.range (n - 2), (0 + k + 1) := by
      refine Finset.prod_bij (fun j _ => j.val - 2) ?_ ?_ ?_ ?_
      · intro j hj
        have hlt : 1 < j.val := (Finset.mem_filter.mp hj).2
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h
        have h1 : 1 < j₁.val := (Finset.mem_filter.mp hj₁).2
        have h2 : 1 < j₂.val := (Finset.mem_filter.mp hj₂).2
        exact Fin.ext (by omega)
      · intro k hk
        have := Finset.mem_range.mp hk
        exact ⟨⟨k + 2, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 1 < k + 2 by omega⟩, rfl⟩
      · intro j hj
        have : 1 < j.val := (Finset.mem_filter.mp hj).2
        omega
    rw [hbij]
    have hp := prod_add_range 0 (n - 2)
    simp at hp ⊢

private lemma subNum_two_mul_fact (n N b : ℕ) (hn : 2 ≤ n) (hb : b ≤ N / 2) :
    subNum 2 n (diag2 n N b) * (N - b + 1).factorial * b.factorial =
      (N - 2 * b + 1) * (N - b + n - 1).factorial * (b + n - 2).factorial := by
  unfold subNum
  have hf : Finset.univ.filter (fun i : Fin n => i.val < 2) =
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hf, Finset.prod_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  have hp0 : (∏ j ∈ Finset.univ.filter (fun j : Fin n => (⟨0, by omega⟩ : Fin n) < j),
      ((diag2 n N b ⟨0, by omega⟩ - diag2 n N b j) + (j.val - 0))) =
      (N - 2 * b + 1) * ∏ j ∈ Finset.Ico 2 n, ((N - b) + j) := by
    have hsplit : Finset.univ.filter (fun j : Fin n => (⟨0, by omega⟩ : Fin n) < j) =
        insert ⟨1, by omega⟩ (Finset.univ.filter (fun j : Fin n => (⟨1, by omega⟩ : Fin n) < j)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.lt_def]
      omega
    rw [hsplit, Finset.prod_insert (by simp)]
    congr 1
    · simp only [diag2, ite_true, ite_false, show (1 : ℕ) ≠ 0 by omega]; omega
    · refine Finset.prod_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j hj
        have hlt : 1 < j.val := (Finset.mem_filter.mp hj).2
        exact Finset.mem_Ico.mpr ⟨by omega, j.isLt⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk
        have h := Finset.mem_Ico.mp hk
        exact ⟨⟨k, h.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 1 < k by omega⟩, rfl⟩
      · intro j hj
        have hlt : 1 < j.val := (Finset.mem_filter.mp hj).2
        have h0 : j.val ≠ 0 := by omega
        have h1 : j.val ≠ 1 := by omega
        simp only [diag2, ite_true, if_neg h0, if_neg h1]
        omega
  have hp1 : (∏ j ∈ Finset.univ.filter (fun j : Fin n => (⟨1, by omega⟩ : Fin n) < j),
      ((diag2 n N b ⟨1, by omega⟩ - diag2 n N b j) + (j.val - 1))) =
      ∏ j ∈ Finset.Ico 2 n, (b + (j - 1)) := by
    refine Finset.prod_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
    · intro j hj
      have hlt : 1 < j.val := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Ico.mpr ⟨by omega, j.isLt⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro k hk
      have h := Finset.mem_Ico.mp hk
      exact ⟨⟨k, h.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 1 < k by omega⟩, rfl⟩
    · intro j hj
      have hlt : 1 < j.val := (Finset.mem_filter.mp hj).2
      have h0 : j.val ≠ 0 := by omega
      have h1 : j.val ≠ 1 := by omega
      simp only [diag2, ite_true, if_neg h0, if_neg h1,
        if_neg (show (1 : ℕ) ≠ 0 by omega)]
      omega
  have h1_fact : (∏ j ∈ Finset.Ico 2 n, (b + (j - 1))) * b.factorial =
      (b + n - 2).factorial := by
    have hbij : (∏ j ∈ Finset.Ico 2 n, (b + (j - 1))) =
        ∏ k ∈ Finset.range (n - 2), (b + k + 1) := by
      refine Finset.prod_bij (fun j _ => j - 2) ?_ ?_ ?_ ?_
      · intro j hj; have := Finset.mem_Ico.mp hj; exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h
        have := Finset.mem_Ico.mp hj₁; have := Finset.mem_Ico.mp hj₂; omega
      · intro k hk; have := Finset.mem_range.mp hk
        exact ⟨k + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; have := Finset.mem_Ico.mp hj; omega
    rw [hbij, prod_add_range]
    congr 1; omega
  rw [hp0, hp1]
  have h0_fact := prod_Ico_add_eq (N - b) n hn
  calc ((N - 2 * b + 1) * ∏ j ∈ Finset.Ico 2 n, (N - b + j)) *
        (∏ j ∈ Finset.Ico 2 n, (b + (j - 1))) * (N - b + 1).factorial * b.factorial
      = (N - 2 * b + 1) * ((∏ j ∈ Finset.Ico 2 n, (N - b + j)) * (N - b + 1).factorial) *
        ((∏ j ∈ Finset.Ico 2 n, (b + (j - 1))) * b.factorial) := by ring
    _ = (N - 2 * b + 1) * (N - b + n - 1).factorial * (b + n - 2).factorial := by
        rw [h0_fact, h1_fact]

private lemma choose_mul_fact_eq (a k : ℕ) (h : k ≤ a) :
    Nat.choose a k * k.factorial * (a - k).factorial = a.factorial :=
  Nat.choose_mul_factorial_mul_factorial h

private lemma weylDim_two_telescope (n N b : ℕ) (hn : 2 ≤ n) (hb : b ≤ N / 2) :
    weylDim n (diag2 n N b) +
      Nat.choose (N - b + n) (n - 1) * Nat.choose (b + n - 2) (n - 1) =
    Nat.choose (N - b + n - 1) (n - 1) * Nat.choose (b + n - 1) (n - 1) := by
  have hanti : Antitone (diag2 n N b) := by
    intro i j hij
    simp only [diag2]
    split_ifs <;> omega
  have hzero : ∀ i : Fin n, 2 ≤ i.val → diag2 n N b i = 0 := by
    intro i hi
    simp only [diag2, if_neg (by omega : i.val ≠ 0), if_neg (by omega : i.val ≠ 1)]
  have hsd := subDen_mul_weylDim 2 n (diag2 n N b) hanti hzero
  have hsden := subDen_two n hn
  have hsn := subNum_two_mul_fact n N b hn hb
  let C := subDen 2 n * (N - b + 1).factorial * b.factorial
  have hCpos : 0 < C := by
    refine Nat.mul_pos (Nat.mul_pos (subDen_pos 2 n) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  suffices h : C * (weylDim n (diag2 n N b) +
      Nat.choose (N - b + n) (n - 1) * Nat.choose (b + n - 2) (n - 1)) =
      C * (Nat.choose (N - b + n - 1) (n - 1) * Nat.choose (b + n - 1) (n - 1)) by
    exact Nat.eq_of_mul_eq_mul_left hCpos h
  have ht1 : C * weylDim n (diag2 n N b) =
      (N - 2 * b + 1) * (N - b + n - 1).factorial * (b + n - 2).factorial := by
    calc C * weylDim n (diag2 n N b)
        = (subDen 2 n * weylDim n (diag2 n N b)) * (N - b + 1).factorial * b.factorial := by
          dsimp [C]; ring
      _ = subNum 2 n (diag2 n N b) * (N - b + 1).factorial * b.factorial := by rw [hsd]
      _ = _ := hsn
  have hfact_n : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
    have h1 : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    rw [← h1]
  have hC_eq : C = (n - 1) * (n - 2).factorial * (n - 2).factorial *
      (N - b + 1).factorial * b.factorial := by
    dsimp [C]; rw [hsden, hfact_n]
  have hF1 : (n - 1).factorial * (N - b + 1).factorial *
      Nat.choose (N - b + n) (n - 1) = (N - b + n).factorial := by
    have h := choose_mul_fact_eq (N - b + n) (n - 1) (by omega)
    rw [show N - b + n - (n - 1) = N - b + 1 by omega] at h
    linarith
  have hF2 : (n - 1).factorial * (N - b).factorial *
      Nat.choose (N - b + n - 1) (n - 1) = (N - b + n - 1).factorial := by
    have h := choose_mul_fact_eq (N - b + n - 1) (n - 1) (by omega)
    rw [show N - b + n - 1 - (n - 1) = N - b by omega] at h
    linarith
  have hG1 : (n - 1).factorial * b.factorial *
      Nat.choose (b + n - 1) (n - 1) = (b + n - 1).factorial := by
    have h := choose_mul_fact_eq (b + n - 1) (n - 1) (by omega)
    rw [show b + n - 1 - (n - 1) = b by omega] at h
    linarith
  have hG2 : (n - 1).factorial * b.factorial *
      Nat.choose (b + n - 2) (n - 1) = b * (b + n - 2).factorial := by
    cases b with
    | zero =>
      rw [Nat.zero_add, Nat.choose_eq_zero_of_lt (by omega : n - 2 < n - 1)]
      simp
    | succ b' =>
      have h := choose_mul_fact_eq (b' + 1 + n - 2) (n - 1) (by omega)
      rw [show b' + 1 + n - 2 - (n - 1) = b' by omega] at h
      have hbf : (b' + 1).factorial = (b' + 1) * b'.factorial := Nat.factorial_succ b'
      calc (n - 1).factorial * (b' + 1).factorial * Nat.choose (b' + 1 + n - 2) (n - 1)
          = (b' + 1) * (Nat.choose (b' + 1 + n - 2) (n - 1) * (n - 1).factorial * b'.factorial) := by
            rw [hbf]; ring
        _ = (b' + 1) * (b' + 1 + n - 2).factorial := by rw [h]
  have hfact_a1 : (N - b + 1).factorial = (N - b + 1) * (N - b).factorial := by
    rw [Nat.factorial_succ]
  have hfact_an : (N - b + n).factorial = (N - b + n) * (N - b + n - 1).factorial := by
    have h1 : N - b + n = (N - b + n - 1) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    rw [← h1]
  have hfact_bn : (b + n - 1).factorial = (b + n - 1) * (b + n - 2).factorial := by
    have h1 : b + n - 1 = (b + n - 2) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    rw [← h1]
  -- Multiply both sides by (n - 1) to absorb the second (n - 1)! factor cleanly
  have hn1pos : 0 < n - 1 := by omega
  suffices h' : (n - 1) * (C * weylDim n (diag2 n N b) +
      C * (Nat.choose (N - b + n) (n - 1) * Nat.choose (b + n - 2) (n - 1))) =
      (n - 1) * (C * (Nat.choose (N - b + n - 1) (n - 1) * Nat.choose (b + n - 1) (n - 1))) by
    rw [← mul_add] at h'
    exact Nat.eq_of_mul_eq_mul_left hn1pos h'
  have hC2 : (n - 1) * C =
      (n - 1).factorial * (n - 1).factorial * (N - b + 1).factorial * b.factorial := by
    dsimp [C]; rw [hsden, hfact_n]; ring
  have hlhs2 : (n - 1) * (C * (Nat.choose (N - b + n) (n - 1) * Nat.choose (b + n - 2) (n - 1))) =
      b * (N - b + n) * (N - b + n - 1).factorial * (b + n - 2).factorial := by
    calc (n - 1) * (C * (Nat.choose (N - b + n) (n - 1) * Nat.choose (b + n - 2) (n - 1)))
        = ((n - 1).factorial * (N - b + 1).factorial * Nat.choose (N - b + n) (n - 1)) *
          ((n - 1).factorial * b.factorial * Nat.choose (b + n - 2) (n - 1)) := by
            rw [← mul_assoc, hC2]; ring
      _ = (N - b + n).factorial * (b * (b + n - 2).factorial) := by rw [hF1, hG2]
      _ = b * (N - b + n) * (N - b + n - 1).factorial * (b + n - 2).factorial := by
            rw [hfact_an]; ring
  have hrhs2 : (n - 1) * (C * (Nat.choose (N - b + n - 1) (n - 1) * Nat.choose (b + n - 1) (n - 1))) =
      (N - b + 1) * (b + n - 1) * (N - b + n - 1).factorial * (b + n - 2).factorial := by
    calc (n - 1) * (C * (Nat.choose (N - b + n - 1) (n - 1) * Nat.choose (b + n - 1) (n - 1)))
        = (N - b + 1) *
          ((n - 1).factorial * (N - b).factorial * Nat.choose (N - b + n - 1) (n - 1)) *
          ((n - 1).factorial * b.factorial * Nat.choose (b + n - 1) (n - 1)) := by
            rw [← mul_assoc, hC2, hfact_a1]; ring
      _ = (N - b + 1) * (N - b + n - 1).factorial * (b + n - 1).factorial := by rw [hF2, hG1]
      _ = (N - b + 1) * (b + n - 1) * (N - b + n - 1).factorial * (b + n - 2).factorial := by
            rw [hfact_bn]; ring
  rw [mul_add, hlhs2, hrhs2, ht1]
  have hlin : (n - 1) * (N - 2 * b + 1) + b * (N - b + n) = (N - b + 1) * (b + n - 1) := by
    zify [show 1 ≤ n by omega, show b ≤ N by omega, show 2 * b ≤ N by omega,
      show 1 ≤ b + n by omega]
    ring
  calc (n - 1) * ((N - 2 * b + 1) * (N - b + n - 1).factorial * (b + n - 2).factorial) +
        b * (N - b + n) * (N - b + n - 1).factorial * (b + n - 2).factorial
      = ((n - 1) * (N - 2 * b + 1) + b * (N - b + n)) *
        (N - b + n - 1).factorial * (b + n - 2).factorial := by ring
    _ = (N - b + 1) * (b + n - 1) * (N - b + n - 1).factorial * (b + n - 2).factorial := by
        rw [hlin]

private lemma dimSum_two_eq (n N : ℕ) (hn : 2 ≤ n) :
    dimSum N 2 n =
      Nat.choose (N / 2 + n - 1) (n - 1) * Nat.choose ((N + 1) / 2 + n - 1) (n - 1) := by
  unfold dimSum
  have hbij : (∑ lam ∈ diags N 2 n, weylDim n lam) =
      ∑ b ∈ Finset.range (N / 2 + 1), weylDim n (diag2 n N b) := by
    refine Finset.sum_bij (fun lam _ => lam ⟨1, by omega⟩) ?_ ?_ ?_ ?_
    · intro lam hlam
      obtain ⟨_, hanti, hsum, hzero⟩ := Finset.mem_filter.mp hlam
      have h01 : lam ⟨1, by omega⟩ ≤ lam ⟨0, by omega⟩ :=
        hanti ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_le_mk.mpr (by omega : 0 ≤ 1))
      have hsum2 : lam ⟨0, by omega⟩ + lam ⟨1, by omega⟩ = N := by
        rw [← hsum]
        have hf : Finset.univ.filter (fun i : Fin n => i.val < 2) =
            {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < 2)]
        have htail : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬i.val < 2), lam i) = 0 :=
          Finset.sum_eq_zero fun i hi => hzero i (by have := (Finset.mem_filter.mp hi).2; omega)
        rw [htail, add_zero, hf,
          Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      exact Finset.mem_range.mpr (by omega)
    · intro lam₁ hlam₁ lam₂ hlam₂ heq
      obtain ⟨_, _, hsum₁, hzero₁⟩ := Finset.mem_filter.mp hlam₁
      obtain ⟨_, _, hsum₂, hzero₂⟩ := Finset.mem_filter.mp hlam₂
      have hs : ∀ lam : Fin n → ℕ, (∀ i : Fin n, 2 ≤ i.val → lam i = 0) →
          ∑ i : Fin n, lam i = lam ⟨0, by omega⟩ + lam ⟨1, by omega⟩ := by
        intro lam hz
        have hf : Finset.univ.filter (fun i : Fin n => i.val < 2) =
            {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < 2)]
        have htail : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬i.val < 2), lam i) = 0 :=
          Finset.sum_eq_zero fun i hi => hz i (by have := (Finset.mem_filter.mp hi).2; omega)
        rw [htail, add_zero, hf,
          Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      have h0eq : lam₁ ⟨0, by omega⟩ = lam₂ ⟨0, by omega⟩ := by
        have := hs lam₁ hzero₁; have := hs lam₂ hzero₂; omega
      funext i
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this, h0eq]
      · by_cases hi1 : i.val = 1
        · have : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [this, heq]
        · rw [hzero₁ i (by omega), hzero₂ i (by omega)]
    · intro b hb
      have hble : b ≤ N / 2 := by have := Finset.mem_range.mp hb; omega
      refine ⟨diag2 n N b, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i; rw [Finset.mem_range]; simp only [diag2]; split_ifs <;> omega
      · intro i j hij; simp only [diag2]; split_ifs <;> omega
      · have hf : Finset.univ.filter (fun i : Fin n => i.val < 2) =
            {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < 2)]
        have htail : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬i.val < 2), diag2 n N b i) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have := (Finset.mem_filter.mp hi).2
            simp only [diag2, if_neg (by omega : i.val ≠ 0), if_neg (by omega : i.val ≠ 1)]
        rw [htail, add_zero, hf,
          Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        simp only [diag2, ite_true, ite_false, show (1 : ℕ) ≠ 0 by omega]; omega
      · intro i hi
        simp only [diag2, if_neg (by omega : i.val ≠ 0), if_neg (by omega : i.val ≠ 1)]
      · simp only [diag2, ite_true, if_neg (show (1 : ℕ) ≠ 0 by omega)]
    · intro lam hlam
      obtain ⟨_, _, hsum, hzero⟩ := Finset.mem_filter.mp hlam
      congr 1; funext i
      have hs : lam ⟨0, by omega⟩ + lam ⟨1, by omega⟩ = N := by
        rw [← hsum]
        have hf : Finset.univ.filter (fun i : Fin n => i.val < 2) =
            {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < 2)]
        have htail : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬i.val < 2), lam i) = 0 :=
          Finset.sum_eq_zero fun i hi => hzero i (by have := (Finset.mem_filter.mp hi).2; omega)
        rw [htail, add_zero, hf,
          Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      simp only [diag2]
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [if_pos hi0, this]; omega
      · by_cases hi1 : i.val = 1
        · have : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [if_neg hi0, if_pos hi1, this]
        · rw [if_neg hi0, if_neg hi1, hzero i (by omega)]
  rw [hbij]
  let F : ℕ → ℤ := fun b =>
    (Nat.choose (N + n - b) (n - 1) * Nat.choose (b + n - 2) (n - 1) : ℤ)
  have hsum_z : (∑ b ∈ Finset.range (N / 2 + 1), (weylDim n (diag2 n N b) : ℤ)) =
      F (N / 2 + 1) - F 0 := by
    have hstep : ∀ b ∈ Finset.range (N / 2 + 1),
        (weylDim n (diag2 n N b) : ℤ) = F (b + 1) - F b := by
      intro b hb
      have hble : b ≤ N / 2 := by have := Finset.mem_range.mp hb; omega
      have ht := weylDim_two_telescope n N b hn hble
      have heq : F (b + 1) = (Nat.choose (N - b + n - 1) (n - 1) *
          Nat.choose (b + n - 1) (n - 1) : ℤ) := by
        dsimp [F]
        have h1 : N + n - (b + 1) = N - b + n - 1 := by omega
        have h2 : b + 1 + n - 2 = b + n - 1 := by omega
        rw [h1, h2]
      have hcur : F b = (Nat.choose (N - b + n) (n - 1) *
          Nat.choose (b + n - 2) (n - 1) : ℤ) := by
        dsimp [F]
        rw [show N + n - b = N - b + n by omega]
      rw [heq, hcur]
      have htz : (weylDim n (diag2 n N b) : ℤ) +
          (Nat.choose (N - b + n) (n - 1) * Nat.choose (b + n - 2) (n - 1) : ℤ) =
          (Nat.choose (N - b + n - 1) (n - 1) * Nat.choose (b + n - 1) (n - 1) : ℤ) := by
        exact_mod_cast ht
      linarith
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub]
  have hF0 : F 0 = 0 := by
    dsimp [F]
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 + n - 2 < n - 1)]
    simp
  have hFtop : F (N / 2 + 1) =
      (Nat.choose (N / 2 + n - 1) (n - 1) * Nat.choose ((N + 1) / 2 + n - 1) (n - 1) : ℤ) := by
    dsimp [F]
    have h1 : N / 2 + 1 + n - 2 = N / 2 + n - 1 := by omega
    have h2 : N + n - (N / 2 + 1) = (N + 1) / 2 + n - 1 := by omega
    rw [mul_comm, h1, h2]
  rw [hF0, sub_zero, hFtop] at hsum_z
  exact_mod_cast hsum_z

/-! ### Part 3: exact formula for `r = n = 3` -/

private def G3 (M : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (M / 2 + 1), Nat.choose (M - 2 * j + 2) 2 * Nat.choose (j + 2) 2

private def G3Z : ℤ → ℤ
  | Int.ofNat M => (G3 M : ℤ)
  | Int.negSucc _ => 0

private lemma choose_two_succ_eq (k : ℕ) :
    Nat.choose (k + 2) 2 = Nat.choose (k + 1) 2 + (k + 1) := by
  have h := Nat.choose_succ_succ (k + 1) 1
  change Nat.choose (k + 2) 2 = Nat.choose (k + 1) 1 + Nat.choose (k + 1) 2 at h
  rw [Nat.choose_one_right] at h
  omega

private lemma G3Z_sub_two (M : ℕ) :
    G3Z M - G3Z ((M : ℤ) - 2) =
      ∑ j ∈ Finset.range (M / 2 + 1),
        (Nat.choose (M - 2 * j + 2) 2 * (j + 1) : ℤ) := by
  have hG : (G3 M : ℤ) =
      (∑ j ∈ Finset.range (M / 2 + 1), (Nat.choose (M - 2 * j + 2) 2 * (j + 1) : ℤ)) +
      (∑ j ∈ Finset.range (M / 2 + 1),
        (Nat.choose (M - 2 * j + 2) 2 * Nat.choose (j + 1) 2 : ℤ)) := by
    simp only [G3, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [choose_two_succ_eq j]
    push_cast; ring
  have hshift : (∑ j ∈ Finset.range (M / 2 + 1),
      (Nat.choose (M - 2 * j + 2) 2 * Nat.choose (j + 1) 2 : ℤ)) = G3Z ((M : ℤ) - 2) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_add, show Nat.choose 1 2 = 0 by decide, Nat.cast_zero, mul_zero, add_zero]
    by_cases hM : M < 2
    · have hm0 : M / 2 = 0 := by omega
      rw [hm0, Finset.sum_range_zero]
      have hneg : (M : ℤ) - 2 = Int.negSucc (1 - M) := by omega
      rw [hneg]; rfl
    · have hcast : (M : ℤ) - 2 = ((M - 2 : ℕ) : ℤ) := by omega
      rw [hcast]
      change _ = (G3 (M - 2) : ℤ)
      rw [G3, Nat.cast_sum]
      have hlim : M / 2 = (M - 2) / 2 + 1 := by omega
      rw [hlim]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show M - 2 * (j + 1) + 2 = M - 2 - 2 * j + 2 by omega,
        show j + 1 + 1 = j + 2 by omega]
      push_cast; rfl
  change (G3 M : ℤ) - G3Z ((M : ℤ) - 2) = _
  linarith

private lemma G3Z_sub_one (M : ℕ) :
    G3Z M - G3Z ((M : ℤ) - 1) =
      ∑ j ∈ Finset.range (M / 2 + 1),
        (((M - 2 * j + 1 : ℕ) : ℤ) * (Nat.choose (j + 2) 2 : ℤ)) := by
  have hG : (G3 M : ℤ) =
      (∑ j ∈ Finset.range (M / 2 + 1), (((M - 2 * j + 1 : ℕ) : ℤ) * (Nat.choose (j + 2) 2 : ℤ))) +
      (∑ j ∈ Finset.range (M / 2 + 1),
        (Nat.choose (M - 2 * j + 1) 2 * Nat.choose (j + 2) 2 : ℤ)) := by
    simp only [G3, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [choose_two_succ_eq (M - 2 * j)]
    push_cast; ring
  have hshift : (∑ j ∈ Finset.range (M / 2 + 1),
      (Nat.choose (M - 2 * j + 1) 2 * Nat.choose (j + 2) 2 : ℤ)) = G3Z ((M : ℤ) - 1) := by
    by_cases hM : M = 0
    · subst hM
      simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, mul_zero,
        tsub_zero, show Nat.choose 1 2 = 0 by decide, Nat.cast_zero, zero_mul]
      rfl
    · have hcast : (M : ℤ) - 1 = ((M - 1 : ℕ) : ℤ) := by omega
      rw [hcast]
      change _ = (G3 (M - 1) : ℤ)
      rw [G3, Nat.cast_sum]
      by_cases hev : M % 2 = 0
      · have hlim : M / 2 + 1 = ((M - 1) / 2 + 1) + 1 := by omega
        rw [hlim, Finset.sum_range_succ]
        have hlast : Nat.choose (M - 2 * ((M - 1) / 2 + 1) + 1) 2 = 0 := by
          have : M - 2 * ((M - 1) / 2 + 1) + 1 = 1 := by omega
          rw [this]; decide
        rw [hlast, Nat.cast_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.mp hj
        rw [show M - 2 * j + 1 = M - 1 - 2 * j + 2 by omega]
        push_cast; rfl
      · have hlim : M / 2 = (M - 1) / 2 := by omega
        rw [hlim]
        refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.mp hj
        rw [show M - 2 * j + 1 = M - 1 - 2 * j + 2 by omega]
        push_cast; rfl
  change (G3 M : ℤ) - G3Z ((M : ℤ) - 1) = _
  linarith

private lemma G3Z_mixed (M : ℕ) :
    (G3Z M - G3Z ((M : ℤ) - 2)) - (G3Z ((M : ℤ) - 1) - G3Z ((M : ℤ) - 3)) =
      ∑ j ∈ Finset.range (M / 2 + 1), (((M - 2 * j + 1 : ℕ) : ℤ) * ((j + 1 : ℕ) : ℤ)) := by
  rw [G3Z_sub_two M]
  have hprev : G3Z ((M : ℤ) - 1) - G3Z ((M : ℤ) - 3) =
      ∑ j ∈ Finset.range (M / 2 + 1), (Nat.choose (M - 2 * j + 1) 2 * (j + 1) : ℤ) := by
    by_cases hM : M = 0
    · subst hM
      simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, mul_zero,
        tsub_zero, show Nat.choose 1 2 = 0 by decide, Nat.cast_zero, zero_mul]
      rfl
    · have h1 := G3Z_sub_two (M - 1)
      have heq1 : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
      have heq2 : (M : ℤ) - 1 - 2 = (M : ℤ) - 3 := by ring
      rw [heq1, heq2] at h1
      rw [h1]
      by_cases hev : M % 2 = 0
      · have hlim : M / 2 + 1 = ((M - 1) / 2 + 1) + 1 := by omega
        rw [hlim]
        symm
        rw [Finset.sum_range_succ]
        have hlast : Nat.choose (M - 2 * ((M - 1) / 2 + 1) + 1) 2 = 0 := by
          have : M - 2 * ((M - 1) / 2 + 1) + 1 = 1 := by omega
          rw [this]; decide
        rw [hlast, Nat.cast_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.mp hj
        rw [show M - 2 * j + 1 = M - 1 - 2 * j + 2 by omega]
      · have hlim : M / 2 = (M - 1) / 2 := by omega
        rw [hlim]
        refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.mp hj
        rw [show M - 2 * j + 1 = M - 1 - 2 * j + 2 by omega]
  rw [hprev, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [choose_two_succ_eq (M - 2 * j)]
  push_cast; ring

private lemma G3Z_sub_three (M : ℕ) :
    G3Z M - G3Z ((M : ℤ) - 3) =
      ∑ j ∈ Finset.range (M / 2 + 1),
        (((M - 2 * j + 1) * (j + 1) * (M - j + 2) / 2 : ℕ) : ℤ) := by
  have h1 := G3Z_sub_two M
  have h2 := G3Z_sub_one M
  have h3 := G3Z_mixed M
  have hcomb : G3Z M - G3Z ((M : ℤ) - 3) =
      (G3Z M - G3Z ((M : ℤ) - 2)) + (G3Z M - G3Z ((M : ℤ) - 1)) -
      ((G3Z M - G3Z ((M : ℤ) - 2)) - (G3Z ((M : ℤ) - 1) - G3Z ((M : ℤ) - 3))) := by ring
  calc G3Z M - G3Z ((M : ℤ) - 3)
      = (G3Z M - G3Z ((M : ℤ) - 2)) + (G3Z M - G3Z ((M : ℤ) - 1)) -
        ((G3Z M - G3Z ((M : ℤ) - 2)) - (G3Z ((M : ℤ) - 1) - G3Z ((M : ℤ) - 3))) := hcomb
    _ = (∑ j ∈ Finset.range (M / 2 + 1), (Nat.choose (M - 2 * j + 2) 2 * (j + 1) : ℤ)) +
        (∑ j ∈ Finset.range (M / 2 + 1), (((M - 2 * j + 1 : ℕ) : ℤ) * (Nat.choose (j + 2) 2 : ℤ))) -
        (∑ j ∈ Finset.range (M / 2 + 1), (((M - 2 * j + 1 : ℕ) : ℤ) * ((j + 1 : ℕ) : ℤ))) := by
          rw [h3, h2, h1]
    _ = ∑ j ∈ Finset.range (M / 2 + 1),
          ((Nat.choose (M - 2 * j + 2) 2 * (j + 1) : ℤ) +
          (((M - 2 * j + 1 : ℕ) : ℤ) * (Nat.choose (j + 2) 2 : ℤ)) -
          (((M - 2 * j + 1 : ℕ) : ℤ) * ((j + 1 : ℕ) : ℤ))) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    _ = _ := ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : 2 * j ≤ M := by have := Finset.mem_range.mp hj; omega
  have hch_eq : ∀ k : ℕ, 2 * (Nat.choose (k + 2) 2 : ℤ) = (k + 1 : ℤ) * (k + 2 : ℤ) := by
    intro k
    have h := Nat.choose_two_right (k + 2)
    rw [show k + 2 - 1 = k + 1 by omega] at h
    have hd : 2 ∣ (k + 2) * (k + 1) := (Nat.even_mul_pred_self (k + 2)).two_dvd
    have hnat : 2 * Nat.choose (k + 2) 2 = (k + 1) * (k + 2) := by
      rw [h, Nat.mul_div_cancel' hd]; ring
    exact_mod_cast hnat
  have hev_prod : 2 ∣ (M - 2 * j + 1) * (j + 1) * (M - j + 2) := by
    by_cases h1 : (M - 2 * j + 1) % 2 = 0
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h1) _) _
    · by_cases h2 : (j + 1) % 2 = 0
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h2) _) _
      · have h3 : (M - j + 2) % 2 = 0 := by omega
        exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h3) _
  have hmul2 : 2 * ((((M - 2 * j + 1) * (j + 1) * (M - j + 2) / 2 : ℕ) : ℤ)) =
      2 * ((Nat.choose (M - 2 * j + 2) 2 * (j + 1) : ℤ) +
        (((M - 2 * j + 1 : ℕ) : ℤ) * (Nat.choose (j + 2) 2 : ℤ)) -
        (((M - 2 * j + 1 : ℕ) : ℤ) * ((j + 1 : ℕ) : ℤ))) := by
    have hd := Nat.mul_div_cancel' hev_prod
    have hdz : 2 * (((M - 2 * j + 1) * (j + 1) * (M - j + 2) / 2 : ℕ) : ℤ) =
        ((M - 2 * j + 1 : ℕ) : ℤ) * ((j + 1 : ℕ) : ℤ) * ((M - j + 2 : ℕ) : ℤ) := by
      exact_mod_cast hd
    rw [hdz]
    have ha := hch_eq (M - 2 * j)
    have hb := hch_eq j
    have hm : ((M - j + 2 : ℕ) : ℤ) = ((M - 2 * j : ℕ) : ℤ) + (j : ℤ) + 2 := by omega
    rw [hm]
    push_cast
    linear_combination -((j : ℤ) + 1) * ha - (((M - 2 * j : ℕ) : ℤ) + 1) * hb
  omega

private lemma dimSum_three_three_eq (N : ℕ) : dimSum N 3 3 = G3 N := by
  have hden3 : weylDen 3 = 2 := by decide
  have hsum_eq : dimSum N 3 3 =
      ∑ c ∈ Finset.range (N / 3 + 1),
        ∑ b ∈ Finset.range ((N - 3 * c) / 2 + 1),
          ((N - 3 * c) - 2 * b + 1) * (b + 1) * ((N - 3 * c) - b + 2) / 2 := by
    unfold dimSum
    rw [← Finset.sum_sigma (Finset.range (N / 3 + 1)) (fun c => Finset.range ((N - 3 * c) / 2 + 1))
      (fun p => ((N - 3 * p.1) - 2 * p.2 + 1) * (p.2 + 1) * ((N - 3 * p.1) - p.2 + 2) / 2)]
    refine Finset.sum_bij
      (fun lam _ => (⟨lam ⟨2, by omega⟩, lam ⟨1, by omega⟩ - lam ⟨2, by omega⟩⟩ :
        Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro lam hlam
      obtain ⟨_, hanti, hsum, _⟩ := Finset.mem_filter.mp hlam
      have h01 : lam ⟨1, by omega⟩ ≤ lam ⟨0, by omega⟩ :=
        hanti ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_le_mk.mpr (by omega : 0 ≤ 1))
      have h12 : lam ⟨2, by omega⟩ ≤ lam ⟨1, by omega⟩ :=
        hanti ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_le_mk.mpr (by omega : 1 ≤ 2))
      have hs : lam ⟨0, by omega⟩ + lam ⟨1, by omega⟩ + lam ⟨2, by omega⟩ = N := by
        simpa [Fin.sum_univ_three] using hsum
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · intro lam₁ hlam₁ lam₂ hlam₂ heq
      obtain ⟨_, hanti₁, hsum₁, _⟩ := Finset.mem_filter.mp hlam₁
      obtain ⟨_, hanti₂, hsum₂, _⟩ := Finset.mem_filter.mp hlam₂
      have hs₁ : lam₁ ⟨0, by omega⟩ + lam₁ ⟨1, by omega⟩ + lam₁ ⟨2, by omega⟩ = N := by
        simpa [Fin.sum_univ_three] using hsum₁
      have hs₂ : lam₂ ⟨0, by omega⟩ + lam₂ ⟨1, by omega⟩ + lam₂ ⟨2, by omega⟩ = N := by
        simpa [Fin.sum_univ_three] using hsum₂
      have h12₁ : lam₁ ⟨2, by omega⟩ ≤ lam₁ ⟨1, by omega⟩ :=
        hanti₁ ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_le_mk.mpr (by omega : 1 ≤ 2))
      have h12₂ : lam₂ ⟨2, by omega⟩ ≤ lam₂ ⟨1, by omega⟩ :=
        hanti₂ ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_le_mk.mpr (by omega : 1 ≤ 2))
      have hc : lam₁ ⟨2, by omega⟩ = lam₂ ⟨2, by omega⟩ := congrArg Sigma.fst heq
      have hb : lam₁ ⟨1, by omega⟩ - lam₁ ⟨2, by omega⟩ =
          lam₂ ⟨1, by omega⟩ - lam₂ ⟨2, by omega⟩ := by
        have := congrArg Sigma.snd heq; simpa using this
      funext i; fin_cases i
      · change lam₁ ⟨0, by omega⟩ = lam₂ ⟨0, by omega⟩; omega
      · change lam₁ ⟨1, by omega⟩ = lam₂ ⟨1, by omega⟩; omega
      · change lam₁ ⟨2, by omega⟩ = lam₂ ⟨2, by omega⟩; omega
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      obtain ⟨hc, hb⟩ := hp
      let lam : Fin 3 → ℕ := ![N - p.2 - 2 * p.1, p.2 + p.1, p.1]
      refine ⟨lam, Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_range]
        fin_cases i <;> dsimp [lam] <;> omega
      · intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [lam] at hij ⊢ <;> omega
      · simp only [Fin.sum_univ_three, lam]; dsimp; omega
      · intro i hi; exact absurd i.isLt (by omega)
      · refine Sigma.ext rfl (heq_of_eq ?_)
        change (p.2 + p.1) - p.1 = p.2
        omega
    · intro lam hlam
      obtain ⟨_, hanti, hsum, _⟩ := Finset.mem_filter.mp hlam
      have h01 : lam ⟨1, by omega⟩ ≤ lam ⟨0, by omega⟩ :=
        hanti ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_le_mk.mpr (by omega : 0 ≤ 1))
      have h12 : lam ⟨2, by omega⟩ ≤ lam ⟨1, by omega⟩ :=
        hanti ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_le_mk.mpr (by omega : 1 ≤ 2))
      have hs : lam ⟨0, by omega⟩ + lam ⟨1, by omega⟩ + lam ⟨2, by omega⟩ = N := by
        simpa [Fin.sum_univ_three] using hsum
      unfold weylDim
      rw [hden3]
      congr 1
      have hnum : weylNum 3 lam =
          (lam ⟨0, by omega⟩ - lam ⟨1, by omega⟩ + 1) *
          (lam ⟨0, by omega⟩ - lam ⟨2, by omega⟩ + 2) *
          (lam ⟨1, by omega⟩ - lam ⟨2, by omega⟩ + 1) := by
        unfold weylNum
        simp only [Fin.prod_univ_three]
        have hf0 : Finset.univ.filter (fun j : Fin 3 => (0 : Fin 3) < j) = {1, 2} := by decide
        have hf1 : Finset.univ.filter (fun j : Fin 3 => (1 : Fin 3) < j) = {2} := by decide
        have hf2 : Finset.univ.filter (fun j : Fin 3 => (2 : Fin 3) < j) = ∅ := by decide
        rw [hf0, hf1, hf2, Finset.prod_pair (by decide), Finset.prod_singleton, Finset.prod_empty]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_one]
        rfl
      rw [hnum]
      have ha : lam ⟨0, by omega⟩ - lam ⟨1, by omega⟩ =
          N - 3 * lam ⟨2, by omega⟩ - 2 * (lam ⟨1, by omega⟩ - lam ⟨2, by omega⟩) := by omega
      have hab : lam ⟨0, by omega⟩ - lam ⟨2, by omega⟩ =
          N - 3 * lam ⟨2, by omega⟩ - (lam ⟨1, by omega⟩ - lam ⟨2, by omega⟩) := by omega
      rw [ha, hab]
      ring
  rw [hsum_eq]
  have hsum_z : (∑ c ∈ Finset.range (N / 3 + 1),
      (∑ b ∈ Finset.range ((N - 3 * c) / 2 + 1),
        (((N - 3 * c) - 2 * b + 1) * (b + 1) * ((N - 3 * c) - b + 2) / 2 : ℕ) : ℤ)) =
      (G3 N : ℤ) := by
    have hstep : ∀ c ∈ Finset.range (N / 3 + 1),
        (∑ b ∈ Finset.range ((N - 3 * c) / 2 + 1),
          (((N - 3 * c) - 2 * b + 1) * (b + 1) * ((N - 3 * c) - b + 2) / 2 : ℕ) : ℤ) =
        G3Z (N - 3 * c) - G3Z (N - 3 * (c + 1)) := by
      intro c hc
      have hcle : 3 * c ≤ N := by have := Finset.mem_range.mp hc; omega
      have hg := G3Z_sub_three (N - 3 * c)
      have heq1 : ((N - 3 * c : ℕ) : ℤ) = (N : ℤ) - 3 * c := by omega
      have heq2 : (N : ℤ) - 3 * c - 3 = (N : ℤ) - 3 * (c + 1) := by ring
      rw [heq1, heq2] at hg
      exact hg.symm
    have hrev : (∑ c ∈ Finset.range (N / 3 + 1), (G3Z (N - 3 * c) - G3Z (N - 3 * (c + 1)))) =
        G3Z N - G3Z ((N : ℤ) - 3 * (N / 3 + 1)) := by
      have h := Finset.sum_range_sub (fun c : ℕ => -G3Z ((N : ℤ) - 3 * c)) (N / 3 + 1)
      have h' : (∑ c ∈ Finset.range (N / 3 + 1), (G3Z (N - 3 * c) - G3Z (N - 3 * (c + 1)))) =
          ∑ c ∈ Finset.range (N / 3 + 1), (-G3Z (N - 3 * (c + 1)) - (-G3Z (N - 3 * c))) := by
        refine Finset.sum_congr rfl fun c _ => by push_cast; ring
      have h'' : (∑ c ∈ Finset.range (N / 3 + 1), (-G3Z (N - 3 * (c + 1)) - (-G3Z (N - 3 * c)))) =
          -G3Z ((N : ℤ) - 3 * ((N / 3 + 1 : ℕ) : ℤ)) - (-G3Z ((N : ℤ) - 3 * (0 : ℤ))) := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using h
      rw [h', h'']
      simp only [mul_zero, sub_zero, neg_sub_neg]
      rfl
    rw [Finset.sum_congr rfl hstep, hrev]
    have hneg : (N : ℤ) - 3 * (N / 3 + 1) = Int.negSucc (3 * (N / 3 + 1) - N - 1) := by omega
    rw [hneg]
    simp [G3Z]
  exact_mod_cast hsum_z

/-! ### Part 4 & 5: sharp two-sided bounds for all `2 ≤ r ≤ n` -/

private lemma card_pairs_lt (r n : ℕ) (h : r ≤ n) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r),
      (Finset.univ.filter (fun j : Fin n => i < j)).card) = r * n - r * (r + 1) / 2 := by
  have h1 : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j)).card = n - 1 - i.val := by
    intro i
    have hbij : (Finset.univ.filter (fun j : Fin n => i < j)).card =
        (Finset.range (n - 1 - i.val)).card := by
      refine Finset.card_bij (fun j _ => j.val - i.val - 1) ?_ ?_ ?_
      · intro j hj
        have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : i.val < j₁.val := (Finset.mem_filter.mp hj₁).2
        have h2 : i.val < j₂.val := (Finset.mem_filter.mp hj₂).2
        exact Fin.ext (by omega)
      · intro k hk
        have := Finset.mem_range.mp hk
        exact ⟨⟨i.val + k + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, show i.val < i.val + k + 1 by omega⟩,
          by dsimp; omega⟩
    rw [hbij, Finset.card_range]
  simp_rw [h1]
  have hbij2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), (n - 1 - i.val)) =
      ∑ k ∈ Finset.range r, (n - 1 - k) := by
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ heq; exact Fin.ext heq
    · intro k hk
      have hlt : k < r := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_of_lt_of_le hlt h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · intro _ _; rfl
  rw [hbij2]
  clear hbij2 h1
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hd1 : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
    have hd2 : 2 ∣ (r + 1) * (r + 2) := (Nat.even_mul_succ_self (r + 1)).two_dvd
    have hle1 : r * (r + 1) / 2 ≤ r * n := by
      have : r * (r + 1) ≤ 2 * (r * n) := by nlinarith
      omega
    have hle2 : (r + 1) * (r + 2) / 2 ≤ (r + 1) * n := by
      have : (r + 1) * (r + 2) ≤ 2 * ((r + 1) * n) := by nlinarith
      omega
    have hs1 : 2 * (r * (r + 1) / 2) = r * (r + 1) := Nat.mul_div_cancel' hd1
    have hs2 : 2 * ((r + 1) * (r + 2) / 2) = (r + 1) * (r + 2) := Nat.mul_div_cancel' hd2
    have heq : (r + 1) * n - (r + 1) * (r + 2) / 2 =
        (r * n - r * (r + 1) / 2) + (n - 1 - r) := by
      have hm : (r + 1) * n = r * n + n := by ring
      have hd : (r + 1) * (r + 2) = r * (r + 1) + 2 * (r + 1) := by ring
      omega
    exact heq.symm

private lemma sum_range_add_two (m : ℕ) :
    2 * (∑ k ∈ Finset.range m, (k + 2)) = (m + 1) * (m + 2) - 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hge : 2 ≤ (m + 1) * (m + 2) := by nlinarith
    have hpol : (m + 1 + 1) * (m + 1 + 2) = (m + 1) * (m + 2) + 2 * (m + 2) := by ring
    omega

private lemma dimSum_lower_bound (r n N : ℕ) (hr : 2 ≤ r) (hrn : r ≤ n) (hN : r * (r + 1) ≤ N) :
    (N / (r * (r + 1))) ^ (r * n - r * (r - 1) / 2 - 1) ≤ subDen r n * dimSum N r n := by
  let q := N / (r * (r + 1))
  have hqpos : 1 ≤ q := Nat.div_pos hN (by positivity)
  have hqN : q * (r * (r + 1)) ≤ N := Nat.div_mul_le_self N (r * (r + 1))
  let S : Finset (Fin (r - 1) → ℕ) :=
    Fintype.piFinset (fun _ : Fin (r - 1) => Finset.Ico q (2 * q))
  have hScard : S.card = q ^ (r - 1) := by
    simp only [S, Fintype.card_piFinset, Nat.card_Ico, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1; omega
  let tailSum (d : Fin (r - 1) → ℕ) (i : ℕ) : ℕ :=
    ∑ k ∈ Finset.univ.filter (fun k : Fin (r - 1) => i ≤ k.val + 1), d k
  let totalTail (d : Fin (r - 1) → ℕ) : ℕ :=
    ∑ k : Fin (r - 1), (k.val + 1) * d k
  let mkLam (d : Fin (r - 1) → ℕ) : Fin n → ℕ :=
    fun i => if i.val = 0 then N - totalTail d else if i.val < r then tailSum d i.val else 0
  have htotal_eq : ∀ d : Fin (r - 1) → ℕ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.val ∧ i.val < r), tailSum d i.val) =
      totalTail d := by
    intro d
    dsimp [tailSum, totalTail]
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.val ∧ i.val < r),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (r - 1) => i.val ≤ k.val + 1), d k) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.val ∧ i.val < r),
          ∑ k : Fin (r - 1), if i.val ≤ k.val + 1 then d k else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    refine Finset.card_bij (fun i _ => i.val - 1) ?_ ?_ ?_ |>.trans (Finset.card_range _)
    · intro i hi
      have h := Finset.mem_filter.mp hi
      have hi' := Finset.mem_filter.mp h.1
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1
      have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp hi₂).1
      exact Fin.ext (by omega)
    · intro j hj
      have hjlt : j < k.val + 1 := Finset.mem_range.mp hj
      exact ⟨⟨j + 1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          show 1 ≤ j + 1 by omega, show j + 1 < r by omega⟩, show j + 1 ≤ k.val + 1 by omega⟩,
        rfl⟩
  have hsum_d_bound : ∀ d ∈ S, totalTail d + tailSum d 1 + 2 * q ≤ N := by
    intro d hd
    have hd_lt : ∀ k : Fin (r - 1), d k ≤ 2 * q := by
      intro k
      have := (Fintype.mem_piFinset.mp hd) k
      have := Finset.mem_Ico.mp this
      omega
    have hsum_eq : totalTail d + tailSum d 1 = ∑ k : Fin (r - 1), (k.val + 2) * d k := by
      dsimp [totalTail, tailSum]
      have hf : Finset.univ.filter (fun k : Fin (r - 1) => 1 ≤ k.val + 1) = Finset.univ := by
        ext k; simp
      rw [hf, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_eq]
    have hbd1 : (∑ k : Fin (r - 1), (k.val + 2) * d k) ≤
        2 * q * ∑ k : Fin (r - 1), (k.val + 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => by nlinarith [hd_lt k]
    have hsr : ∑ k : Fin (r - 1), (k.val + 2) = ∑ k ∈ Finset.range (r - 1), (k + 2) := by
      exact Fin.sum_univ_eq_sum_range (fun k => k + 2) (r - 1)
    have hs2 := sum_range_add_two (r - 1)
    rw [show r - 1 + 1 = r by omega, show r - 1 + 2 = r + 1 by omega] at hs2
    have hbd2 : 2 * q * ∑ k : Fin (r - 1), (k.val + 2) = q * (r * (r + 1) - 2) := by
      rw [hsr]
      calc 2 * q * ∑ k ∈ Finset.range (r - 1), (k + 2)
          = q * (2 * ∑ k ∈ Finset.range (r - 1), (k + 2)) := by ring
        _ = q * (r * (r + 1) - 2) := by rw [hs2]
    have hge2 : 2 ≤ r * (r + 1) := by nlinarith
    have hqeq : q * (r * (r + 1) - 2) + 2 * q = q * (r * (r + 1)) := by
      zify [hge2]; ring
    linarith
  have hgap : ∀ d ∈ S, ∀ (i : Fin n) (hi : i.val + 1 < r),
      q ≤ mkLam d i - mkLam d ⟨i.val + 1, lt_of_lt_of_le hi hrn⟩ := by
    intro d hd i hi
    have hd_ge : ∀ k : Fin (r - 1), q ≤ d k := fun k =>
      (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hd k)).1
    by_cases hi0 : i.val = 0
    · have hbd := hsum_d_bound d hd
      have hne : ¬(i.val + 1 = 0) := by omega
      have hlt : i.val + 1 < r := hi
      simp only [mkLam, if_pos hi0, if_neg hne, if_pos hlt]
      rw [show i.val + 1 = 1 by omega]
      omega
    · simp only [mkLam, if_neg hi0, if_pos (by omega : i.val < r),
        if_neg (by omega : ¬(i.val + 1 = 0)), if_pos hi]
      have hsplit : tailSum d i.val = d ⟨i.val - 1, by omega⟩ + tailSum d (i.val + 1) := by
        dsimp [tailSum]
        have hf : Finset.univ.filter (fun k : Fin (r - 1) => i.val ≤ k.val + 1) =
            insert ⟨i.val - 1, by omega⟩
              (Finset.univ.filter (fun k : Fin (r - 1) => i.val + 1 ≤ k.val + 1)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        rw [hf, Finset.sum_insert (by simp; omega)]
      rw [hsplit]
      have hge := hd_ge ⟨i.val - 1, by omega⟩
      omega
  have hmem : ∀ d ∈ S, mkLam d ∈ diags N r n := by
    intro d hd
    have hbd := hsum_d_bound d hd
    have hanti : Antitone (mkLam d) := by
      intro i j hij
      by_cases hi0 : i.val = 0
      · by_cases hj0 : j.val = 0
        · rw [Fin.ext (by omega : i.val = j.val)]
        · by_cases hjr : j.val < r
          · simp only [mkLam, if_pos hi0, if_neg hj0, if_pos hjr]
            have hle : tailSum d j.val ≤ tailSum d 1 := by
              dsimp [tailSum]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
              intro k hk
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            omega
          · simp only [mkLam, if_pos hi0, if_neg hj0, if_neg hjr]; omega
      · by_cases hir : i.val < r
        · by_cases hjr : j.val < r
          · simp only [mkLam, if_neg hi0, if_pos hir,
              if_neg (by omega : ¬(j.val = 0)), if_pos hjr]
            dsimp [tailSum]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
            intro k hk
            have := (Finset.mem_filter.mp hk).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          · simp only [mkLam, if_neg hi0, if_pos hir,
              if_neg (by omega : ¬(j.val = 0)), if_neg hjr]; omega
        · simp only [mkLam, if_neg hi0, if_neg hir,
            if_neg (by omega : ¬(j.val = 0)), if_neg (by omega : ¬(j.val < r))]; omega
    have hsum_lam : ∑ i : Fin n, mkLam d i = N := by
      have h0 : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ (mkLam d) h0]
      have hmid : (∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, mkLam d i) = totalTail d := by
        rw [← htotal_eq d]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase ⟨0, by omega⟩)
          (fun i : Fin n => i.val < r)]
        have htz : (∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).filter (fun i : Fin n => ¬i.val < r),
            mkLam d i) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have h1 := Finset.mem_filter.mp hi
          have hne0 : i.val ≠ 0 := by intro h; exact (Finset.mem_erase.mp h1.1).1 (Fin.ext h)
          simp only [mkLam, if_neg hne0, if_neg h1.2]
        rw [htz, add_zero]
        refine Finset.sum_bij (fun i _ => i) ?_ (fun _ _ _ _ h => h) ?_ ?_
        · intro i hi
          have h1 := Finset.mem_filter.mp hi
          have hne0 : i.val ≠ 0 := by intro h; exact (Finset.mem_erase.mp h1.1).1 (Fin.ext h)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h1.2⟩
        · intro i hi
          have h1 := Finset.mem_filter.mp hi
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega, Finset.mem_univ _⟩, h1.2.2⟩, rfl⟩
        · intro i hi
          have h1 := Finset.mem_filter.mp hi
          have hne0 : i.val ≠ 0 := by intro h; exact (Finset.mem_erase.mp h1.1).1 (Fin.ext h)
          simp only [mkLam, if_neg hne0, if_pos h1.2]
      rw [hmid]; simp only [mkLam, if_pos rfl]; omega
    refine Finset.mem_filter.mpr ⟨?_, hanti, hsum_lam, ?_⟩
    · rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_range]
      have hle : mkLam d i ≤ ∑ j : Fin n, mkLam d j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · intro i hi
      simp only [mkLam, if_neg (by omega : i.val ≠ 0), if_neg (by omega : ¬(i.val < r))]
  have hinj : Set.InjOn mkLam (S : Set (Fin (r - 1) → ℕ)) := by
    intro d₁ _ d₂ _ heq
    funext k
    have hk_eq : tailSum d₁ (k.val + 1) = tailSum d₂ (k.val + 1) := by
      have h := congrFun heq ⟨k.val + 1, by omega⟩
      simp only [mkLam, if_neg (by omega : ¬(k.val + 1 = 0)),
        if_pos (by omega : k.val + 1 < r)] at h
      exact h
    by_cases hlast : k.val + 1 = r - 1
    · have hf : Finset.univ.filter (fun j : Fin (r - 1) => k.val + 1 ≤ j.val + 1) = {k} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Fin.ext_iff]; omega
      dsimp [tailSum] at hk_eq
      rw [hf, Finset.sum_singleton, Finset.sum_singleton] at hk_eq
      exact hk_eq
    · have hnext_eq : tailSum d₁ (k.val + 2) = tailSum d₂ (k.val + 2) := by
        have h := congrFun heq ⟨k.val + 2, by omega⟩
        simp only [mkLam, if_neg (by omega : ¬(k.val + 2 = 0)),
          if_pos (by omega : k.val + 2 < r)] at h
        exact h
      have hsplit : ∀ d : Fin (r - 1) → ℕ,
          tailSum d (k.val + 1) = d k + tailSum d (k.val + 2) := by
        intro d; dsimp [tailSum]
        have hf : Finset.univ.filter (fun j : Fin (r - 1) => k.val + 1 ≤ j.val + 1) =
            insert k (Finset.univ.filter (fun j : Fin (r - 1) => k.val + 2 ≤ j.val + 1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Fin.ext_iff]; omega
        rw [hf, Finset.sum_insert (by simp)]
      rw [hsplit d₁, hsplit d₂, hnext_eq] at hk_eq
      omega
  have hsub_ge : ∀ d ∈ S, q ^ (r * n - r * (r + 1) / 2) ≤ subNum r n (mkLam d) := by
    intro d hd
    have hd_ge : ∀ k : Fin (r - 1), q ≤ d k := fun k =>
      (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hd k)).1
    have hanti : Antitone (mkLam d) := (Finset.mem_filter.mp (hmem d hd)).2.1
    rw [← card_pairs_lt r n hrn]
    unfold subNum
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' fun i hi => ?_
    have hir : i.val < r := (Finset.mem_filter.mp hi).2
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod' fun j hj => ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    by_cases hlast : i.val + 1 < r
    · have h1 := hgap d hd i hlast
      have h2 : mkLam d j ≤ mkLam d ⟨i.val + 1, by omega⟩ := hanti (by show i.val + 1 ≤ j.val; omega)
      omega
    · have hir_eq : i.val = r - 1 := by omega
      have hjr : r ≤ j.val := by omega
      have hz : mkLam d j = 0 := (Finset.mem_filter.mp (hmem d hd)).2.2.2 j hjr
      have hli : q ≤ mkLam d i := by
        simp only [mkLam, if_neg (by omega : i.val ≠ 0), if_pos hir]
        dsimp [tailSum]
        have hf : Finset.univ.filter (fun k : Fin (r - 1) => i.val ≤ k.val + 1) =
            {⟨r - 2, by omega⟩} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hf, Finset.sum_singleton]
        exact hd_ge ⟨r - 2, by omega⟩
      omega
  have hmain_eq : subDen r n * dimSum N r n = ∑ lam ∈ diags N r n, subNum r n lam := by
    unfold dimSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam hlam => ?_
    obtain ⟨_, hanti, _, hzero⟩ := Finset.mem_filter.mp hlam
    exact subDen_mul_weylDim r n lam hanti hzero
  rw [hmain_eq]
  have himg_sub : S.image mkLam ⊆ diags N r n := by
    intro lam hlam
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hlam
    exact hmem d hd
  have hsum_ge : (∑ d ∈ S, q ^ (r * n - r * (r + 1) / 2)) ≤ ∑ lam ∈ diags N r n, subNum r n lam := by
    calc (∑ d ∈ S, q ^ (r * n - r * (r + 1) / 2))
        ≤ ∑ d ∈ S, subNum r n (mkLam d) := Finset.sum_le_sum hsub_ge
      _ = ∑ lam ∈ S.image mkLam, subNum r n lam := (Finset.sum_image hinj).symm
      _ ≤ ∑ lam ∈ diags N r n, subNum r n lam := Finset.sum_le_sum_of_subset himg_sub
  rw [Finset.sum_const, hScard, smul_eq_mul, ← pow_add] at hsum_ge
  have hexp : r - 1 + (r * n - r * (r + 1) / 2) = r * n - r * (r - 1) / 2 - 1 := by
    have hd1 : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
    have hd2 : 2 ∣ r * (r - 1) := by
      have h := (Nat.even_mul_succ_self (r - 1)).two_dvd
      rw [show r - 1 + 1 = r by omega, mul_comm] at h; exact h
    have hs1 : 2 * (r * (r + 1) / 2) = r * (r + 1) := Nat.mul_div_cancel' hd1
    have hs2 : 2 * (r * (r - 1) / 2) = r * (r - 1) := Nat.mul_div_cancel' hd2
    have hdiff : r * (r + 1) / 2 = r * (r - 1) / 2 + r := by
      have : r * (r + 1) = r * (r - 1) + 2 * r := by
        zify [show 1 ≤ r by omega]; ring
      omega
    have hle : r * (r + 1) / 2 ≤ r * n := by
      have : r * (r + 1) ≤ 2 * (r * n) := by nlinarith
      omega
    omega
  rw [hexp] at hsum_ge
  exact hsum_ge

private lemma dimSum_upper_bound (r n N : ℕ) (hr : 2 ≤ r) (hrn : r ≤ n) :
    subDen r n * dimSum N r n ≤
      (N + 1) ^ (r - 1) * (N + n) ^ (r * n - r * (r + 1) / 2) := by
  have hmain_eq : subDen r n * dimSum N r n = ∑ lam ∈ diags N r n, subNum r n lam := by
    unfold dimSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam hlam => ?_
    obtain ⟨_, hanti, _, hzero⟩ := Finset.mem_filter.mp hlam
    exact subDen_mul_weylDim r n lam hanti hzero
  rw [hmain_eq]
  have hterm : ∀ lam ∈ diags N r n, subNum r n lam ≤ (N + n) ^ (r * n - r * (r + 1) / 2) := by
    intro lam hlam
    obtain ⟨hmem_pi, _, _, _⟩ := Finset.mem_filter.mp hlam
    rw [← card_pairs_lt r n hrn]
    unfold subNum
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' fun i _ => ?_
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod' fun j _ => ?_
    have hi_lt : lam i < N + 1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hmem_pi i)
    have hj_lt : j.val < n := j.isLt
    omega
  have hcard : (diags N r n).card ≤ (N + 1) ^ (r - 1) := by
    let proj : (Fin n → ℕ) → (Fin (r - 1) → ℕ) :=
      fun lam k => lam ⟨k.val + 1, by omega⟩
    let B : Finset (Fin (r - 1) → ℕ) :=
      Fintype.piFinset (fun _ : Fin (r - 1) => Finset.range (N + 1))
    have hBcard : B.card = (N + 1) ^ (r - 1) := by
      simp [B]
    have hsub : (diags N r n).image proj ⊆ B := by
      intro f hf
      obtain ⟨lam, hlam, rfl⟩ := Finset.mem_image.mp hf
      rw [Fintype.mem_piFinset]
      intro k
      exact (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hlam).1) ⟨k.val + 1, by omega⟩
    have hinj : Set.InjOn proj (diags N r n : Set (Fin n → ℕ)) := by
      intro lam₁ hlam₁ lam₂ hlam₂ heq
      obtain ⟨_, _, hsum₁, hzero₁⟩ := Finset.mem_filter.mp hlam₁
      obtain ⟨_, _, hsum₂, hzero₂⟩ := Finset.mem_filter.mp hlam₂
      have hpos_eq : ∀ i : Fin n, 1 ≤ i.val → lam₁ i = lam₂ i := by
        intro i hi
        by_cases hir : i.val < r
        · have h := congrFun heq ⟨i.val - 1, by omega⟩
          dsimp [proj] at h
          have heqi : (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
          rw [heqi] at h; exact h
        · rw [hzero₁ i (by omega), hzero₂ i (by omega)]
      have h0eq : lam₁ ⟨0, by omega⟩ = lam₂ ⟨0, by omega⟩ := by
        have h1 := Finset.add_sum_erase Finset.univ lam₁ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
        have h2 := Finset.add_sum_erase Finset.univ lam₂ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
        have htail_eq : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), lam₁ i =
            ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), lam₂ i := by
          refine Finset.sum_congr rfl fun i hi => hpos_eq i ?_
          have hne : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
          by_contra hlt; exact hne (Fin.ext (by dsimp; omega))
        omega
      funext i
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this, h0eq]
      · exact hpos_eq i (by omega)
    rw [← hBcard]
    calc (diags N r n).card
        = ((diags N r n).image proj).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ B.card := Finset.card_le_card hsub
  calc (∑ lam ∈ diags N r n, subNum r n lam)
      ≤ ∑ _lam ∈ diags N r n, (N + n) ^ (r * n - r * (r + 1) / 2) := Finset.sum_le_sum hterm
    _ = (diags N r n).card * (N + n) ^ (r * n - r * (r + 1) / 2) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (N + 1) ^ (r - 1) * (N + n) ^ (r * n - r * (r + 1) / 2) := Nat.mul_le_mul_right _ hcard

private lemma odd_sum (m : ℕ) : (∑ k ∈ Finset.range (m + 1), (2 * k + 1)) = (m + 1) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end OMA.P_mo_228295_c2

theorem OMA.solution : type_of% @OMA.S_mo_228295_c2.main :=
  ⟨OMA.P_mo_228295_c2.weylDen_dvd_weylNum,
   OMA.P_mo_228295_c2.dimSum_two_eq,
   OMA.P_mo_228295_c2.dimSum_three_three_eq,
   OMA.P_mo_228295_c2.dimSum_lower_bound,
   OMA.P_mo_228295_c2.dimSum_upper_bound,
   OMA.P_mo_228295_c2.odd_sum⟩
