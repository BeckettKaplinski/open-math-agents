import OMAStatements.S_mo_408581_c2

open Polynomial Matrix Finset Equiv
open scoped Nat

namespace OMA.P_mo_408581_c2

open OMA.S_mo_408581_c2

/-! ### Part 1: General determinant evaluation via Vandermonde -/

lemma det_eval_monic {b : ℕ} (p : Fin b → ℚ[X]) (u : Fin b → ℚ)
    (hm : ∀ j : Fin b, (p j).Monic) (hd : ∀ j : Fin b, (p j).natDegree = (j : ℕ)) :
    Matrix.det (Matrix.of fun i j : Fin b => (p j).eval (u i)) =
      Matrix.det (Matrix.vandermonde u) := by
  let U : Matrix (Fin b) (Fin b) ℚ := Matrix.of fun k j => (p j).coeff (k : ℕ)
  have hfac : (Matrix.of fun i j : Fin b => (p j).eval (u i)) = Matrix.vandermonde u * U := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply, U]
    rw [Polynomial.eval_eq_sum_range' (n := b) (by rw [hd j]; exact j.isLt)]
    rw [Fin.sum_univ_eq_sum_range (fun k => u i ^ k * (p j).coeff k) b]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have htri : U.BlockTriangular id := by
    intro k j hjk
    simp only [id_eq] at hjk
    change (p j).coeff (k : ℕ) = 0
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hd j]; exact hjk)
  have hdetU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun j _ => ?_
    change (p j).coeff (j : ℕ) = 1
    rw [← hd j]
    exact (hm j).leadingCoeff
  rw [hfac, Matrix.det_mul, hdetU, mul_one]

lemma prod_sub_fin_eq_factorial : ∀ b : ℕ,
    ∏ i : Fin b, ((b : ℚ) - (i : ℚ)) = (b ! : ℚ)
  | 0 => by simp
  | m + 1 => by
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have heq : ∀ i : Fin m, ((m : ℚ) + 1) - ((i : ℚ) + 1) = (m : ℚ) - (i : ℚ) :=
      fun _ => by ring
    simp_rw [heq]
    rw [prod_sub_fin_eq_factorial m, Nat.factorial_succ]
    push_cast
    ring

lemma prod_sub_eq_prod_factorial : ∀ b : ℕ,
    ∏ i : Fin b, ∏ j ∈ Finset.Ioi i, ((j : ℚ) - (i : ℚ)) =
      ∏ j : Fin b, ((j : ℕ)! : ℚ)
  | 0 => by simp
  | b + 1 => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hlast : Finset.Ioi (Fin.last b) = ∅ := by
      ext j
      simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
      exact Fin.le_last j
    rw [hlast, Finset.prod_empty, mul_one]
    have hstep : ∀ i : Fin b,
        ∏ j ∈ Finset.Ioi i.castSucc, ((j : ℚ) - (i.castSucc : ℚ)) =
          (∏ j ∈ Finset.Ioi i, ((j : ℚ) - (i : ℚ))) * ((b : ℚ) - (i : ℚ)) := by
      intro i
      have hset : Finset.Ioi i.castSucc =
          insert (Fin.last b) ((Finset.Ioi i).image Fin.castSucc) := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro hlt
          by_cases hj : j = Fin.last b
          · exact Or.inl hj
          · right
            refine ⟨j.castPred hj, ?_, Fin.castSucc_castPred j hj⟩
            exact (Fin.castSucc_lt_castSucc_iff).mp (by simpa [Fin.castSucc_castPred] using hlt)
        · rintro (rfl | ⟨k, hk, rfl⟩)
          · exact Fin.castSucc_lt_last i
          · exact Fin.castSucc_lt_castSucc_iff.mpr hk
      have hnotmem : Fin.last b ∉ (Finset.Ioi i).image Fin.castSucc := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro k _ hk
        exact (Fin.castSucc_lt_last k).ne hk
      rw [hset, Finset.prod_insert hnotmem,
        Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_injective b h)]
      simp only [Fin.val_last, Fin.val_castSucc]
      ring
    simp_rw [hstep]
    rw [Finset.prod_mul_distrib, prod_sub_eq_prod_factorial b, prod_sub_fin_eq_factorial b]
    simp only [Fin.val_last, Fin.val_castSucc]

lemma rising_factorial_add (x : ℚ) (a j : ℕ) :
    (∏ t ∈ Finset.range a, (x + 1 + (t : ℚ))) *
      (∏ t ∈ Finset.range j, (x + (a : ℚ) + 1 + (t : ℚ))) =
    ∏ t ∈ Finset.range (a + j), (x + 1 + (t : ℚ)) := by
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  push_cast
  ring

lemma factorial_mul_rising (a j : ℕ) :
    (j ! : ℚ) * (∏ t ∈ Finset.range a, ((j : ℚ) + 1 + (t : ℚ))) = ((a + j)! : ℚ) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show a + 1 + j = (a + j) + 1 by omega,
      Nat.factorial_succ]
    push_cast
    ring

lemma det_rising_eq_boxProd (a b : ℕ) (x : ℚ) :
    Matrix.det (Matrix.of fun i j : Fin b =>
      (∏ t ∈ Finset.range (a + (j : ℕ)), (x + (i : ℚ) + 1 + (t : ℚ))) /
        ((a + (j : ℕ))! : ℚ)) = boxProd a b x := by
  let rowF : Fin b → ℚ := fun i => ∏ t ∈ Finset.range a, (x + (i : ℚ) + 1 + (t : ℚ))
  let colF : Fin b → ℚ := fun j => (((a + (j : ℕ))! : ℚ))⁻¹
  let u : Fin b → ℚ := fun i => x + (a : ℚ) + 1 + (i : ℚ)
  let p : Fin b → ℚ[X] := fun j => ∏ t ∈ Finset.range (j : ℕ), (X + C (t : ℚ))
  let Pmat : Matrix (Fin b) (Fin b) ℚ := Matrix.of fun i j => (p j).eval (u i)
  have hmat :
      (Matrix.of fun i j : Fin b =>
        (∏ t ∈ Finset.range (a + (j : ℕ)), (x + (i : ℚ) + 1 + (t : ℚ))) /
          ((a + (j : ℕ))! : ℚ)) =
      Matrix.diagonal rowF * Pmat * Matrix.diagonal colF := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      rowF, colF, Pmat, p, u, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, div_eq_mul_inv]
    rw [← rising_factorial_add (x + (i : ℚ)) a (j : ℕ)]
    congr 2
    refine Finset.prod_congr rfl fun t _ => by ring
  have hmonic : ∀ j : Fin b, (p j).Monic := fun j =>
    Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_add_C (t : ℚ))
  have hdeg : ∀ j : Fin b, (p j).natDegree = (j : ℕ) := by
    intro j
    dsimp only [p]
    have haux : ∀ m : ℕ, (∏ t ∈ Finset.range m, (X + C (t : ℚ))).natDegree = m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hmp : (∏ t ∈ Finset.range m, (X + C (t : ℚ))).Monic :=
          Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_add_C (t : ℚ))
        rw [Finset.prod_range_succ, hmp.natDegree_mul (Polynomial.monic_X_add_C (m : ℚ)),
          ih, Polynomial.natDegree_X_add_C]
    exact haux j.1
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    det_eval_monic p u hmonic hdeg, Matrix.det_vandermonde]
  have hvand : ∏ i : Fin b, ∏ j ∈ Finset.Ioi i, (u j - u i) =
      ∏ j : Fin b, ((j : ℕ)! : ℚ) := by
    have hsub : ∀ i j : Fin b, u j - u i = (j : ℚ) - (i : ℚ) := fun _ _ => by simp only [u]; ring
    simp_rw [hsub]
    exact prod_sub_eq_prod_factorial b
  rw [hvand]
  have hcol : (∏ j : Fin b, colF j) * (∏ j : Fin b, ((j : ℕ)! : ℚ)) =
      ∏ j : Fin b, (∏ t ∈ Finset.range a, ((j : ℚ) + 1 + (t : ℚ)))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [colF]
    have hpos : (∏ t ∈ Finset.range a, ((j : ℚ) + 1 + (t : ℚ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t _ => by positivity
    have hjf : ((j : ℕ)! : ℚ) ≠ 0 := by positivity
    rw [← factorial_mul_rising a (j : ℕ), mul_inv]
    field_simp [hpos, hjf]
  calc (∏ i : Fin b, rowF i) * (∏ j : Fin b, ((j : ℕ)! : ℚ)) * (∏ j : Fin b, colF j)
      = (∏ i : Fin b, rowF i) * ((∏ j : Fin b, colF j) * (∏ j : Fin b, ((j : ℕ)! : ℚ))) := by ring
    _ = (∏ i : Fin b, rowF i) *
          (∏ i : Fin b, (∏ t ∈ Finset.range a, ((i : ℚ) + 1 + (t : ℚ)))⁻¹) := by rw [hcol]
    _ = ∏ i : Fin b, (rowF i * (∏ t ∈ Finset.range a, ((i : ℚ) + 1 + (t : ℚ)))⁻¹) := by
          rw [← Finset.prod_mul_distrib]
    _ = ∏ i : Fin b, ∏ t ∈ Finset.Icc 1 a,
          (x + (i : ℚ) + (t : ℚ)) / ((i : ℚ) + (t : ℚ)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          simp only [rowF, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← div_eq_mul_inv]
          refine Finset.prod_bij (fun t _ => t + 1) ?_ ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_range, Finset.mem_Icc] at ht ⊢; omega
          · intro t₁ _ t₂ _ h; omega
          · intro s hs; simp only [Finset.mem_Icc] at hs
            exact ⟨s - 1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro t _; push_cast; ring
    _ = boxProd a b x := by
          rw [boxProd, Fin.prod_univ_eq_prod_range
            (fun i => ∏ t ∈ Finset.Icc 1 a, (x + (i : ℚ) + (t : ℚ)) / ((i : ℚ) + (t : ℚ))) b]

lemma nat_choose_eq_rising_div_fact (n m : ℕ) :
    ((n + m).choose m : ℚ) =
      (∏ t ∈ Finset.range m, ((n : ℚ) + 1 + (t : ℚ))) / (m ! : ℚ) := by
  have hnat : (n + m).choose m * m ! = ∏ t ∈ Finset.range m, (n + 1 + t) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : (n + (m + 1)).choose (m + 1) * (m + 1)! =
          (n + m + 1) * ((n + m).choose m * m !) := by
        have h := Nat.add_one_mul_choose_eq (n + m) m
        rw [show n + (m + 1) = n + m + 1 by omega, Nat.factorial_succ]
        nlinarith
      rw [hstep, ih, Finset.prod_range_succ]
      ring
  have hq : ((n + m).choose m : ℚ) * (m ! : ℚ) =
      ∏ t ∈ Finset.range m, ((n : ℚ) + 1 + (t : ℚ)) := by
    exact_mod_cast hnat
  have hmf : (m ! : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff hmf, hq]

lemma det_choose_eq_boxProd (a b x : ℕ) :
    Matrix.det (Matrix.of fun i j : Fin b =>
      ((Nat.choose (x + a + (i : ℕ) + (j : ℕ)) (a + (j : ℕ)) : ℕ) : ℚ)) =
      boxProd a b (x : ℚ) := by
  have hmat :
      (Matrix.of fun i j : Fin b =>
        ((Nat.choose (x + a + (i : ℕ) + (j : ℕ)) (a + (j : ℕ)) : ℕ) : ℚ)) =
      Matrix.of fun i j : Fin b =>
        (∏ t ∈ Finset.range (a + (j : ℕ)), ((x : ℚ) + (i : ℚ) + 1 + (t : ℚ))) /
          ((a + (j : ℕ))! : ℚ) := by
    ext i j
    simp only [Matrix.of_apply]
    rw [show x + a + (i : ℕ) + (j : ℕ) = (x + (i : ℕ)) + (a + (j : ℕ)) by omega,
      nat_choose_eq_rising_div_fact]
    congr 1
    refine Finset.prod_congr rfl fun t _ => by push_cast; ring
  rw [hmat, det_rising_eq_boxProd]

/-! ### Part 2: Specialization `boxProd (k/2) ((k+1)/2) x = r k x` -/

lemma boxProd_eq_r (k x : ℕ) (hk : 1 ≤ k) :
    r k x = boxProd (k / 2) ((k + 1) / 2) (x : ℚ) := by
  set a := k / 2
  set b := (k + 1) / 2
  have hab : a + b = k := by omega
  have hmaps : ∀ p ∈ Finset.range b ×ˢ Finset.Icc 1 a, p.1 + p.2 ∈ Finset.Icc 1 k := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    omega
  have hlhs : boxProd a b (x : ℚ) =
      ∏ p ∈ Finset.range b ×ˢ Finset.Icc 1 a,
        (((x : ℚ) + ((p.1 + p.2 : ℕ) : ℚ)) / ((p.1 + p.2 : ℕ) : ℚ)) := by
    rw [boxProd, Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun t _ => ?_
    push_cast
    ring
  rw [hlhs, ← Finset.prod_fiberwise_of_maps_to hmaps, r]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [Finset.mem_Icc] at hj
  have hval : ∏ p ∈ (Finset.range b ×ˢ Finset.Icc 1 a).filter (fun p => p.1 + p.2 = j),
      (((x : ℚ) + ((p.1 + p.2 : ℕ) : ℚ)) / ((p.1 + p.2 : ℕ) : ℚ)) =
      (((x : ℚ) + (j : ℚ)) / (j : ℚ)) ^
        ((Finset.range b ×ˢ Finset.Icc 1 a).filter (fun p => p.1 + p.2 = j)).card := by
    calc _ = ∏ _p ∈ (Finset.range b ×ˢ Finset.Icc 1 a).filter (fun p => p.1 + p.2 = j),
              (((x : ℚ) + (j : ℚ)) / (j : ℚ)) :=
              Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      _ = _ := Finset.prod_const _
  rw [hval]
  congr 1
  have hcard : ((Finset.range b ×ˢ Finset.Icc 1 a).filter (fun p => p.1 + p.2 = j)).card =
      (Finset.Icc (max 1 (j + 1 - b)) (min a j)).card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter] at hp₁ hp₂
      ext
      · omega
      · exact heq
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      refine ⟨(j - t, t), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      omega
  rw [hcard, Nat.card_Icc]
  omega

/-! ### Part 3: Cardinality of East-North lattice paths -/

lemma emb_le_sub {d h : ℕ} (e : Fin d ↪o Fin (d + h)) :
    ∀ t : Fin d, t.1 ≤ (e t).1 := by
  intro t
  have aux : ∀ k : ℕ, (hk : k < d) → k ≤ (e ⟨k, hk⟩).1 := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : (e ⟨k, by omega⟩).1 < (e ⟨k + 1, hk⟩).1 :=
        e.strictMono (by show k < k + 1; omega)
      omega
  exact aux t.1 t.2

lemma emb_step {d h : ℕ} (e : Fin d ↪o Fin (d + h)) (a : Fin d) :
    ∀ k : ℕ, (hk : a.1 + k < d) → (e a).1 + k ≤ (e ⟨a.1 + k, hk⟩).1 := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 : (e ⟨a.1 + k, by omega⟩).1 < (e ⟨a.1 + (k + 1), hk⟩).1 :=
      e.strictMono (by show a.1 + k < a.1 + (k + 1); omega)
    omega

def enPathEquivSubset (sx sy ex ey : ℤ) (_hx : sx ≤ ex) (hy : sy ≤ ey) :
    ENPath sx sy ex ey ≃
      { S : Finset (Fin ((ex - sx).toNat + (ey - sy).toNat)) // S.card = (ex - sx).toNat } where
  toFun p :=
    let f : Fin (ex - sx).toNat → Fin ((ex - sx).toNat + (ey - sy).toNat) := fun t =>
      ⟨(p.1 t - sy).toNat + t.1, by
        have hb := p.2.2 t
        have : (p.1 t - sy).toNat ≤ (ey - sy).toNat := by omega
        omega⟩
    have hf : StrictMono f := by
      intro t₁ t₂ hlt
      show (p.1 t₁ - sy).toNat + t₁.1 < (p.1 t₂ - sy).toNat + t₂.1
      have h1 := (p.2.2 t₁).1
      have h2 := (p.2.2 t₂).1
      have hm := p.2.1 hlt.le
      omega
    ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]⟩
  invFun S :=
    ⟨fun t => sy + (((S.1.orderEmbOfFin S.2 t).1 - t.1 : ℕ) : ℤ),
      ⟨by
        intro t₁ t₂ hle
        dsimp only
        have h1 := emb_le_sub (S.1.orderEmbOfFin S.2) t₁
        have h2 := emb_le_sub (S.1.orderEmbOfFin S.2) t₂
        have hs := emb_step (S.1.orderEmbOfFin S.2) t₁ (t₂.1 - t₁.1) (by omega)
        have ht_eq : (⟨t₁.1 + (t₂.1 - t₁.1), by omega⟩ : Fin (ex - sx).toNat) = t₂ :=
          Fin.ext (by dsimp only; omega)
        rw [ht_eq] at hs
        omega,
      by
        intro t
        dsimp only
        have hlast := emb_step (S.1.orderEmbOfFin S.2) t ((ex - sx).toNat - 1 - t.1) (by omega)
        have hlt := (S.1.orderEmbOfFin S.2 ⟨t.1 + ((ex - sx).toNat - 1 - t.1), by omega⟩).2
        have h1 := emb_le_sub (S.1.orderEmbOfFin S.2) t
        constructor <;> omega⟩⟩
  left_inv p := by
    refine Subtype.ext (funext fun t => ?_)
    dsimp only
    let f : Fin (ex - sx).toNat → Fin ((ex - sx).toNat + (ey - sy).toNat) := fun s =>
      ⟨(p.1 s - sy).toNat + s.1, by
        have hb := p.2.2 s
        have : (p.1 s - sy).toNat ≤ (ey - sy).toNat := by omega
        omega⟩
    have hf : StrictMono f := by
      intro t₁ t₂ hlt
      show (p.1 t₁ - sy).toNat + t₁.1 < (p.1 t₂ - sy).toNat + t₂.1
      have h1 := (p.2.2 t₁).1
      have h2 := (p.2.2 t₂).1
      have hm := p.2.1 hlt.le
      omega
    have hcard : (Finset.univ.image f).card = (ex - sx).toNat := by
      rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
    have heq : ⇑(OrderEmbedding.ofStrictMono f hf) = ⇑((Finset.univ.image f).orderEmbOfFin hcard) :=
      Finset.orderEmbOfFin_unique hcard
        (fun s => Finset.mem_image_of_mem f (Finset.mem_univ s))
        (OrderEmbedding.ofStrictMono f hf).strictMono
    have ht : ((Finset.univ.image f).orderEmbOfFin hcard t).1 = (p.1 t - sy).toNat + t.1 :=
      (congrArg Fin.val (congrFun heq t)).symm
    have hlo := (p.2.2 t).1
    have ht' : ((Finset.univ.image f).orderEmbOfFin hcard t).1 - t.1 = (p.1 t - sy).toNat := by omega
    rw [ht']
    omega
  right_inv S := by
    refine Subtype.ext ?_
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht⟩
      have hlt := emb_le_sub (S.1.orderEmbOfFin S.2) t
      have ha : a = S.1.orderEmbOfFin S.2 t := by
        apply Fin.ext
        have hval := congrArg Fin.val ht
        change (((sy + ↑((S.1.orderEmbOfFin S.2 t).1 - t.1) - sy).toNat + t.1) : ℕ) = a.1 at hval
        omega
      rw [ha]
      exact Finset.orderEmbOfFin_mem S.1 S.2 t
    · intro ha
      have hmem : a ∈ Set.range (S.1.orderEmbOfFin S.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact ha
      rcases hmem with ⟨t, rfl⟩
      refine ⟨t, Fin.ext ?_⟩
      have hlt := emb_le_sub (S.1.orderEmbOfFin S.2) t
      change (((sy + ↑((S.1.orderEmbOfFin S.2 t).1 - t.1) - sy).toNat + t.1) : ℕ) =
        (S.1.orderEmbOfFin S.2 t).1
      omega

noncomputable instance instFintypeENPath (sx sy ex ey : ℤ) : Fintype (ENPath sx sy ex ey) := by
  by_cases h : sx ≤ ex ∧ sy ≤ ey
  · exact Fintype.ofEquiv _ (enPathEquivSubset sx sy ex ey h.1 h.2).symm
  · by_cases hd : (ex - sx).toNat = 0
    · haveI : Subsingleton (ENPath sx sy ex ey) :=
        ⟨fun p q => Subtype.ext (funext fun t => by exfalso; have := t.2; omega)⟩
      exact Fintype.ofSubsingleton ⟨fun t => by exfalso; have := t.2; omega,
        ⟨fun t => by exfalso; have := t.2; omega, fun t => by exfalso; have := t.2; omega⟩⟩
    · haveI : IsEmpty (ENPath sx sy ex ey) :=
        ⟨fun p => by
          have hb := p.2.2 ⟨0, by omega⟩
          omega⟩
      exact Fintype.ofIsEmpty

lemma card_enPath (sx sy ex ey : ℤ) (hx : sx ≤ ex) (hy : sy ≤ ey) :
    Fintype.card (ENPath sx sy ex ey) =
      Nat.choose ((ex - sx).toNat + (ey - sy).toNat) (ex - sx).toNat := by
  rw [Fintype.card_congr (enPathEquivSubset sx sy ex ey hx hy)]
  have heq : Fintype.card
      { S : Finset (Fin ((ex - sx).toNat + (ey - sy).toNat)) // S.card = (ex - sx).toNat } =
      (Finset.powersetCard (ex - sx).toNat
        (Finset.univ : Finset (Fin ((ex - sx).toNat + (ey - sy).toNat)))).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext S
    simp [Finset.mem_powersetCard]
  rw [heq, Finset.card_powersetCard, Finset.card_fin]

/-! ### Part 4: Lindström–Gessel–Viennot involution -/

lemma enLo_le_enHi {sx sy ex ey : ℤ} (hy : sy ≤ ey) (p : ENPath sx sy ex ey) {u : ℕ}
    (hu : u ≤ (ex - sx).toNat) :
    enLo p u ≤ enHi p u := by
  unfold enLo enHi
  by_cases h0 : u = 0
  · rw [if_pos h0]
    by_cases hlt : u < (ex - sx).toNat
    · rw [dif_pos hlt]; exact (p.2.2 ⟨u, hlt⟩).1
    · rw [dif_neg hlt]; exact hy
  · rw [if_neg h0]
    have hlt1 : u - 1 < (ex - sx).toNat := by omega
    rw [dif_pos hlt1]
    by_cases hlt2 : u < (ex - sx).toNat
    · rw [dif_pos hlt2]
      exact p.2.1 (show (⟨u - 1, hlt1⟩ : Fin _) ≤ ⟨u, hlt2⟩ by show u - 1 ≤ u; omega)
    · rw [dif_neg hlt2]; exact (p.2.2 ⟨u - 1, hlt1⟩).2

lemma enHi_eq_enLo_succ {sx sy ex ey : ℤ} (p : ENPath sx sy ex ey) {u : ℕ}
    (hu : u < (ex - sx).toNat) :
    enHi p u = enLo p (u + 1) := by
  simp [enHi, enLo, hu]

lemma enLo_ge_sy {sx sy ex ey : ℤ} (hy : sy ≤ ey) (p : ENPath sx sy ex ey) (u : ℕ) :
    sy ≤ enLo p u := by
  unfold enLo
  by_cases h0 : u = 0
  · rw [if_pos h0]
  · rw [if_neg h0]
    by_cases h1 : u - 1 < (ex - sx).toNat
    · rw [dif_pos h1]; exact (p.2.2 ⟨u - 1, h1⟩).1
    · rw [dif_neg h1]; exact hy

lemma enHi_le_ey {sx sy ex ey : ℤ} (p : ENPath sx sy ex ey) (u : ℕ) :
    enHi p u ≤ ey := by
  unfold enHi
  by_cases h1 : u < (ex - sx).toNat
  · rw [dif_pos h1]; exact (p.2.2 ⟨u, h1⟩).2
  · rw [dif_neg h1]

lemma enVisits_bounds {sx sy ex ey : ℤ} (hy : sy ≤ ey) (p : ENPath sx sy ex ey)
    (v : ℤ × ℤ) (hv : enVisits p v) :
    sx ≤ v.1 ∧ v.1 ≤ ex ∧ sy ≤ v.2 ∧ v.2 ≤ ey :=
  ⟨hv.1, hv.2.1, (enLo_ge_sy hy p _).trans hv.2.2.1, hv.2.2.2.trans (enHi_le_ey p _)⟩

def enCast {sx sy₁ sy₂ ex₁ ex₂ ey : ℤ} (hsy : sy₁ = sy₂) (hex : ex₁ = ex₂)
    (p : ENPath sx sy₁ ex₁ ey) : ENPath sx sy₂ ex₂ ey :=
  ⟨fun t => p.1 ⟨t.1, by rw [hex]; exact t.2⟩,
    ⟨fun _ _ hle => p.2.1 hle,
      fun t => by rw [← hsy]; exact p.2.2 ⟨t.1, by rw [hex]; exact t.2⟩⟩⟩

lemma enVisits_enCast {sx sy₁ sy₂ ex₁ ex₂ ey : ℤ} (hsy : sy₁ = sy₂) (hex : ex₁ = ex₂)
    (p : ENPath sx sy₁ ex₁ ey) (w : ℤ × ℤ) :
    enVisits (enCast hsy hex p) w ↔ enVisits p w := by
  subst hsy; subst hex
  rfl

/-- Splice prefix of `p` before `v` with suffix of `q` from `v` onward (same `sx = 0`, `ey = x`). -/
def splicePath {sy₁ sy₂ ex₁ ex₂ x : ℤ}
    (hy₁ : sy₁ ≤ x)
    (p : ENPath 0 sy₁ ex₁ x) (q : ENPath 0 sy₂ ex₂ x)
    (v : ℤ × ℤ) (hp : enVisits p v) (hq : enVisits q v) :
    ENPath 0 sy₁ ex₂ x :=
  have hv1_nn : 0 ≤ v.1 := hp.1
  have hu_le1 : v.1.toNat ≤ (ex₁ - 0).toNat := by have := hp.2.1; omega
  have hu_le2 : v.1.toNat ≤ (ex₂ - 0).toNat := by have := hq.2.1; omega
  have hp_hi_lo : ∀ t : ℕ, t < v.1.toNat → (ht : t < (ex₁ - 0).toNat) →
      p.1 ⟨t, ht⟩ ≤ v.2 := by
    intro t htu ht
    have hlo := hp.2.2.1
    rw [sub_zero] at hlo
    have hnz : v.1.toNat ≠ 0 := by omega
    have hlt : v.1.toNat - 1 < (ex₁ - 0).toNat := by omega
    simp only [enLo, hnz, ite_false, hlt, dite_true] at hlo
    exact (p.2.1 (show (⟨t, ht⟩ : Fin _) ≤ ⟨v.1.toNat - 1, hlt⟩ by show t ≤ v.1.toNat - 1; omega)).trans hlo
  have hq_lo_hi : ∀ t : ℕ, v.1.toNat ≤ t → (ht : t < (ex₂ - 0).toNat) →
      v.2 ≤ q.1 ⟨t, ht⟩ := by
    intro t htu ht
    have hhi := hq.2.2.2
    rw [sub_zero] at hhi
    simp only [enHi, show v.1.toNat < (ex₂ - 0).toNat by omega, dite_true] at hhi
    exact hhi.trans (q.2.1 (show (⟨v.1.toNat, by omega⟩ : Fin _) ≤ ⟨t, ht⟩ by show v.1.toNat ≤ t; omega))
  ⟨fun t =>
    if ht : t.1 < v.1.toNat then p.1 ⟨t.1, by omega⟩ else q.1 ⟨t.1, t.2⟩,
  ⟨by
    intro t₁ t₂ hle
    dsimp only
    split_ifs with h1 h2 h2
    · exact p.2.1 (by show t₁.1 ≤ t₂.1; exact hle)
    · exact (hp_hi_lo t₁.1 h1 _).trans (hq_lo_hi t₂.1 (by omega) t₂.2)
    · omega
    · exact q.2.1 (by show t₁.1 ≤ t₂.1; exact hle),
  by
    intro t
    dsimp only
    split_ifs with ht
    · have hb := p.2.2 ⟨t.1, by omega⟩
      exact ⟨hb.1, (hp_hi_lo t.1 ht _).trans (hq.2.2.2.trans (enHi_le_ey q _))⟩
    · have hb := q.2.2 ⟨t.1, t.2⟩
      exact ⟨((enLo_ge_sy hy₁ p _).trans hp.2.2.1).trans (hq_lo_hi t.1 (by omega) t.2), hb.2⟩⟩⟩

lemma enLo_splicePath {sy₁ sy₂ ex₁ ex₂ x : ℤ}
    (hy₁ : sy₁ ≤ x) (p : ENPath 0 sy₁ ex₁ x) (q : ENPath 0 sy₂ ex₂ x)
    (v : ℤ × ℤ) (hp : enVisits p v) (hq : enVisits q v) (u : ℕ) :
    enLo (splicePath hy₁ p q v hp hq) u =
      if u ≤ v.1.toNat then enLo p u else enLo q u := by
  have hpe : v.1 ≤ ex₁ := hp.2.1
  have hqe : v.1 ≤ ex₂ := hq.2.1
  have hv1 : 0 ≤ v.1 := hp.1
  unfold enLo splicePath
  by_cases hle : u ≤ v.1.toNat
  · rw [if_pos hle]
    by_cases h0 : u = 0
    · simp [h0]
    · rw [if_neg h0, if_neg h0]
      have h1 : u - 1 < (ex₁ - 0).toNat := by omega
      have h2 : u - 1 < (ex₂ - 0).toNat := by omega
      rw [dif_pos h1, dif_pos h2]
      simp [show u - 1 < v.1.toNat by omega]
  · rw [if_neg hle]
    have h0 : u ≠ 0 := by omega
    rw [if_neg h0, if_neg h0]
    by_cases h2 : u - 1 < (ex₂ - 0).toNat
    · rw [dif_pos h2, dif_pos h2]
      simp [show ¬ u - 1 < v.1.toNat by omega]
    · rw [dif_neg h2, dif_neg h2]

lemma enHi_splicePath {sy₁ sy₂ ex₁ ex₂ x : ℤ}
    (hy₁ : sy₁ ≤ x) (p : ENPath 0 sy₁ ex₁ x) (q : ENPath 0 sy₂ ex₂ x)
    (v : ℤ × ℤ) (hp : enVisits p v) (hq : enVisits q v) (u : ℕ) :
    enHi (splicePath hy₁ p q v hp hq) u =
      if u < v.1.toNat then enHi p u else enHi q u := by
  have hpe : v.1 ≤ ex₁ := hp.2.1
  have hqe : v.1 ≤ ex₂ := hq.2.1
  have hv1 : 0 ≤ v.1 := hp.1
  unfold enHi splicePath
  by_cases hlt : u < v.1.toNat
  · rw [if_pos hlt]
    have h1 : u < (ex₁ - 0).toNat := by omega
    have h2 : u < (ex₂ - 0).toNat := by omega
    rw [dif_pos h1, dif_pos h2]
    simp [hlt]
  · rw [if_neg hlt]
    by_cases h2 : u < (ex₂ - 0).toNat
    · rw [dif_pos h2, dif_pos h2]
      simp [hlt]
    · rw [dif_neg h2, dif_neg h2]

lemma enVisits_splicePath {sy₁ sy₂ ex₁ ex₂ x : ℤ}
    (hy₁ : sy₁ ≤ x) (p : ENPath 0 sy₁ ex₁ x) (q : ENPath 0 sy₂ ex₂ x)
    (v : ℤ × ℤ) (hp : enVisits p v) (hq : enVisits q v) (w : ℤ × ℤ) :
    enVisits (splicePath hy₁ p q v hp hq) w ↔
      if w.1 < v.1 then enVisits p w
      else if w.1 > v.1 then enVisits q w
      else if w.2 ≤ v.2 then enVisits p w
      else enVisits q w := by
  have hv1 : 0 ≤ v.1 := hp.1
  have hpe : v.1 ≤ ex₁ := hp.2.1
  have hqe : v.1 ≤ ex₂ := hq.2.1
  have hpv : enLo p v.1.toNat ≤ v.2 ∧ v.2 ≤ enHi p v.1.toNat := by
    simpa [sub_zero] using hp.2.2
  have hqv : enLo q v.1.toNat ≤ v.2 ∧ v.2 ≤ enHi q v.1.toNat := by
    simpa [sub_zero] using hq.2.2
  by_cases h1 : w.1 < v.1
  · rw [if_pos h1]
    simp only [enVisits, sub_zero, enLo_splicePath, enHi_splicePath]
    by_cases hw0 : 0 ≤ w.1
    · rw [if_pos (show w.1.toNat ≤ v.1.toNat by omega), if_pos (show w.1.toNat < v.1.toNat by omega)]
      exact ⟨fun ⟨a, _, c, d⟩ => ⟨a, by omega, c, d⟩, fun ⟨a, _, c, d⟩ => ⟨a, by omega, c, d⟩⟩
    · simp [hw0]
  · rw [if_neg h1]
    by_cases h2 : w.1 > v.1
    · rw [if_pos h2]
      simp only [enVisits, sub_zero, enLo_splicePath, enHi_splicePath]
      rw [if_neg (show ¬ w.1.toNat ≤ v.1.toNat by omega),
          if_neg (show ¬ w.1.toNat < v.1.toNat by omega)]
    · rw [if_neg h2]
      have hw1 : w.1 = v.1 := by omega
      by_cases h3 : w.2 ≤ v.2
      · rw [if_pos h3]
        simp only [enVisits, hw1, sub_zero, enLo_splicePath, enHi_splicePath,
          le_refl, ite_true, lt_irrefl, ite_false]
        exact ⟨fun ⟨a, _, c, _⟩ => ⟨a, hpe, c, h3.trans hpv.2⟩,
               fun ⟨a, _, c, _⟩ => ⟨a, hqe, c, h3.trans hqv.2⟩⟩
      · rw [if_neg h3]
        simp only [enVisits, hw1, sub_zero, enLo_splicePath, enHi_splicePath,
          le_refl, ite_true, lt_irrefl, ite_false]
        exact ⟨fun ⟨a, _, _, d⟩ => ⟨a, hqe, hqv.1.trans (le_of_lt (not_le.mp h3)), d⟩,
               fun ⟨a, _, _, d⟩ => ⟨a, hqe, hpv.1.trans (le_of_lt (not_le.mp h3)), d⟩⟩

/-- Discrete IVT: if `p` starts strictly above `q` and ends strictly further right at height `x`,
then `p` and `q` share a lattice point. -/
lemma enPaths_cross {sy₁ sy₂ ex₁ ex₂ x : ℤ}
    (hy₁ : sy₁ ≤ x) (hx₂ : 0 ≤ ex₂) (hsy : sy₂ < sy₁) (hex : ex₂ < ex₁)
    (p : ENPath 0 sy₁ ex₁ x) (q : ENPath 0 sy₂ ex₂ x) :
    ∃ v : ℤ × ℤ, enVisits p v ∧ enVisits q v := by
  set d := ex₂.toNat
  have hEx : ∃ u : ℕ, u ≤ d ∧ enLo p u ≤ enHi q u := by
    refine ⟨d, le_rfl, ?_⟩
    have hhiq : enHi q d = x := by
      unfold enHi
      rw [dif_neg (by omega)]
    rw [hhiq]
    exact (enLo_le_enHi hy₁ p (by omega)).trans (enHi_le_ey p d)
  let u := Nat.find hEx
  have hu_spec : u ≤ d ∧ enLo p u ≤ enHi q u := Nat.find_spec hEx
  refine ⟨((u : ℤ), enLo p u), ?_, ?_⟩
  · refine ⟨by omega, by omega, ?_, ?_⟩
    · simp only [sub_zero, Int.toNat_natCast, le_refl]
    · simp only [sub_zero, Int.toNat_natCast]
      exact enLo_le_enHi hy₁ p (by omega)
  · refine ⟨by omega, by omega, ?_, ?_⟩
    · simp only [sub_zero, Int.toNat_natCast]
      cases huc : u with
      | zero =>
        simp only [enLo, ite_true]
        omega
      | succ u' =>
        have hmin : ¬ (u' ≤ d ∧ enLo p u' ≤ enHi q u') := Nat.find_min hEx (by omega)
        have hlt : enHi q u' < enLo p u' := by omega
        have h1 : enLo q (u' + 1) = enHi q u' := (enHi_eq_enLo_succ q (by omega)).symm
        have h2 : enLo p u' ≤ enHi p u' := enLo_le_enHi hy₁ p (by omega)
        have h3 : enHi p u' = enLo p (u' + 1) := enHi_eq_enLo_succ p (by omega)
        omega
    · simp only [sub_zero, Int.toNat_natCast]
      exact hu_spec.2

/-- A `b`-tuple of East-North paths realizing a permutation `σ` from `A_i = (0, -i)` to
`B_{σ i} = (a + σ i, x)`. -/
abbrev PathTuple (a b x : ℕ) : Type :=
  Σ σ : Equiv.Perm (Fin b), (i : Fin b) → ENPath 0 (-(i : ℤ)) ((a : ℤ) + (σ i : ℤ)) (x : ℤ)

lemma pathTuple_ext {a b x : ℕ} {t₁ t₂ : PathTuple a b x}
    (hσ : t₁.1 = t₂.1) (hp : ∀ k : Fin b, HEq (t₁.2 k) (t₂.2 k)) : t₁ = t₂ := by
  cases t₁ with
  | mk σ₁ ps₁ =>
    cases t₂ with
    | mk σ₂ ps₂ =>
      dsimp only at hσ hp
      subst hσ
      congr
      funext k
      exact eq_of_heq (hp k)

section LGV
open scoped Classical

def isIntersecting {a b x : ℕ} (t : PathTuple a b x) : Prop :=
  ∃ i j : Fin b, i ≠ j ∧ ∃ v : ℤ × ℤ, enVisits (t.2 i) v ∧ enVisits (t.2 j) v

/-- Bounding finite box containing all vertices visited by any path in `PathTuple a b x`. -/
noncomputable def pathBox (a b x : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (0 : ℤ) ((a : ℤ) + (b : ℤ)) ×ˢ Finset.Icc (-(b : ℤ)) (x : ℤ)

lemma enVisits_mem_pathBox {a b x : ℕ} (t : PathTuple a b x) (i : Fin b) (v : ℤ × ℤ)
    (hv : enVisits (t.2 i) v) : v ∈ pathBox a b x := by
  have hb := enVisits_bounds (by omega : -(i : ℤ) ≤ (x : ℤ)) (t.2 i) v hv
  simp only [pathBox, Finset.mem_product, Finset.mem_Icc]
  have hi := i.isLt
  have hsi := (t.1 i).isLt
  omega

/-- Set of vertices visited by at least two distinct paths in `t`. -/
noncomputable def sharedVerts {a b x : ℕ} (t : PathTuple a b x) : Finset (ℤ × ℤ) :=
  (pathBox a b x).filter fun v =>
    ∃ i j : Fin b, i ≠ j ∧ enVisits (t.2 i) v ∧ enVisits (t.2 j) v

lemma sharedVerts_nonempty {a b x : ℕ} {t : PathTuple a b x} (ht : isIntersecting t) :
    (sharedVerts t).Nonempty := by
  rcases ht with ⟨i, j, hij, v, hvi, hvj⟩
  exact ⟨v, Finset.mem_filter.mpr ⟨enVisits_mem_pathBox t i v hvi, i, j, hij, hvi, hvj⟩⟩

/-- Integer encoding realizing lexicographic order on `pathBox a b x`. -/
def lexKey (b x : ℕ) (v : ℤ × ℤ) : ℤ :=
  v.1 * ((x : ℤ) + (b : ℤ) + 2) + (v.2 + (b : ℤ))

lemma lexKey_injOn {a b x : ℕ} :
    Set.InjOn (lexKey b x) (pathBox a b x : Set (ℤ × ℤ)) := by
  intro u hu v hv heq
  simp only [Finset.mem_coe, pathBox, Finset.mem_product, Finset.mem_Icc] at hu hv
  simp only [lexKey] at heq
  have hM : (0 : ℤ) < (x : ℤ) + (b : ℤ) + 2 := by omega
  have h1 : u.1 = v.1 := by nlinarith
  have h2 : u.2 = v.2 := by nlinarith
  exact Prod.ext h1 h2

lemma exists_min_lexKey {a b x : ℕ} (t : PathTuple a b x) (ht : isIntersecting t) :
    ∃ v ∈ sharedVerts t,
      lexKey b x v = ((sharedVerts t).image (lexKey b x)).min'
        ((sharedVerts_nonempty ht).image (lexKey b x)) :=
  Finset.mem_image.mp (Finset.min'_mem ((sharedVerts t).image (lexKey b x))
    ((sharedVerts_nonempty ht).image (lexKey b x)))

/-- Lexicographically smallest shared vertex of an intersecting path tuple. -/
noncomputable def firstShared {a b x : ℕ} (t : PathTuple a b x) (ht : isIntersecting t) : ℤ × ℤ :=
  Classical.choose (exists_min_lexKey t ht)

lemma firstShared_mem {a b x : ℕ} (t : PathTuple a b x) (ht : isIntersecting t) :
    firstShared t ht ∈ sharedVerts t :=
  (Classical.choose_spec (exists_min_lexKey t ht)).1

lemma firstShared_eq_of_sharedVerts_eq {a b x : ℕ} {t₁ t₂ : PathTuple a b x}
    (h1 : isIntersecting t₁) (h2 : isIntersecting t₂) (heq : sharedVerts t₁ = sharedVerts t₂) :
    firstShared t₁ h1 = firstShared t₂ h2 := by
  have hs1 := Classical.choose_spec (exists_min_lexKey t₁ h1)
  have hs2 := Classical.choose_spec (exists_min_lexKey t₂ h2)
  have hm1 : firstShared t₁ h1 ∈ pathBox a b x := (Finset.mem_filter.mp hs1.1).1
  have hm2 : firstShared t₂ h2 ∈ sharedVerts t₁ := by rw [heq]; exact hs2.1
  apply lexKey_injOn hm1 (Finset.mem_filter.mp hm2).1
  change lexKey b x (Classical.choose (exists_min_lexKey t₁ h1)) =
    lexKey b x (Classical.choose (exists_min_lexKey t₂ h2))
  rw [hs1.2, hs2.2]
  simp only [heq]

/-- Set of path indices visiting vertex `v`. -/
noncomputable def visitors {a b x : ℕ} (t : PathTuple a b x) (v : ℤ × ℤ) : Finset (Fin b) :=
  Finset.univ.filter fun i => enVisits (t.2 i) v

lemma visitors_nonempty {a b x : ℕ} (t : PathTuple a b x) (ht : isIntersecting t) :
    (visitors t (firstShared t ht)).Nonempty := by
  rcases (Finset.mem_filter.mp (firstShared_mem t ht)).2 with ⟨i, _, _, hi, _⟩
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Canonical smallest visitor index at `firstShared t ht`. -/
noncomputable def firstIdx {a b x : ℕ} (t : PathTuple a b x) (ht : isIntersecting t) : Fin b :=
  (visitors t (firstShared t ht)).min' (visitors_nonempty t ht)

lemma visitors_erase_nonempty {a b x : ℕ} (t : PathTuple a b x) (ht : isIntersecting t) :
    ((visitors t (firstShared t ht)).erase (firstIdx t ht)).Nonempty := by
  rcases (Finset.mem_filter.mp (firstShared_mem t ht)).2 with ⟨i, j, hij, hi, hj⟩
  by_cases h : i = firstIdx t ht
  · exact ⟨j, Finset.mem_erase.mpr ⟨by rintro rfl; exact hij h,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩⟩
  · exact ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩

/-- Canonical second-smallest visitor index at `firstShared t ht`. -/
noncomputable def secondIdx {a b x : ℕ} (t : PathTuple a b x) (ht : isIntersecting t) : Fin b :=
  ((visitors t (firstShared t ht)).erase (firstIdx t ht)).min' (visitors_erase_nonempty t ht)

lemma firstIdx_ne_secondIdx {a b x : ℕ} (t : PathTuple a b x) (ht : isIntersecting t) :
    firstIdx t ht ≠ secondIdx t ht :=
  (Finset.mem_erase.mp (Finset.min'_mem _ (visitors_erase_nonempty t ht))).1.symm

lemma firstIdx_visits {a b x : ℕ} (t : PathTuple a b x) (ht : isIntersecting t) :
    enVisits (t.2 (firstIdx t ht)) (firstShared t ht) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (visitors_nonempty t ht))).2

lemma secondIdx_visits {a b x : ℕ} (t : PathTuple a b x) (ht : isIntersecting t) :
    enVisits (t.2 (secondIdx t ht)) (firstShared t ht) :=
  (Finset.mem_filter.mp (Finset.mem_erase.mp
    (Finset.min'_mem _ (visitors_erase_nonempty t ht))).2).2

/-- Swap tails of two chosen distinct indices `i₀, j₀` at a shared vertex `v₀`. -/
noncomputable def swapTupleAt {a b x : ℕ} (t : PathTuple a b x)
    (i₀ j₀ : Fin b) (v₀ : ℤ × ℤ)
    (hvi : enVisits (t.2 i₀) v₀) (hvj : enVisits (t.2 j₀) v₀) : PathTuple a b x :=
  ⟨t.1 * Equiv.swap i₀ j₀, fun k =>
    if hki : k = i₀ then
      enCast (by rw [hki]) (by rw [hki, Equiv.Perm.mul_apply, Equiv.swap_apply_left])
        (splicePath (by omega : -(i₀ : ℤ) ≤ (x : ℤ)) (t.2 i₀) (t.2 j₀) v₀ hvi hvj)
    else if hkj : k = j₀ then
      enCast (by rw [hkj]) (by rw [hkj, Equiv.Perm.mul_apply, Equiv.swap_apply_right])
        (splicePath (by omega : -(j₀ : ℤ) ≤ (x : ℤ)) (t.2 j₀) (t.2 i₀) v₀ hvj hvi)
    else
      enCast rfl (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]) (t.2 k)⟩

lemma enVisits_swapTupleAt {a b x : ℕ} (t : PathTuple a b x)
    (i₀ j₀ : Fin b) (v₀ : ℤ × ℤ)
    (hvi : enVisits (t.2 i₀) v₀) (hvj : enVisits (t.2 j₀) v₀)
    (k : Fin b) (w : ℤ × ℤ) :
    enVisits ((swapTupleAt t i₀ j₀ v₀ hvi hvj).2 k) w ↔
      if k = i₀ then
        if w.1 < v₀.1 then enVisits (t.2 i₀) w
        else if w.1 > v₀.1 then enVisits (t.2 j₀) w
        else if w.2 ≤ v₀.2 then enVisits (t.2 i₀) w
        else enVisits (t.2 j₀) w
      else if k = j₀ then
        if w.1 < v₀.1 then enVisits (t.2 j₀) w
        else if w.1 > v₀.1 then enVisits (t.2 i₀) w
        else if w.2 ≤ v₀.2 then enVisits (t.2 j₀) w
        else enVisits (t.2 i₀) w
      else
        enVisits (t.2 k) w := by
  unfold swapTupleAt
  dsimp only
  by_cases hki : k = i₀
  · rw [dif_pos hki, if_pos hki]
    subst hki
    rw [enVisits_enCast, enVisits_splicePath]
  · rw [dif_neg hki, if_neg hki]
    by_cases hkj : k = j₀
    · rw [dif_pos hkj, if_pos hkj]
      subst hkj
      rw [enVisits_enCast, enVisits_splicePath]
    · rw [dif_neg hkj, if_neg hkj, enVisits_enCast]

lemma sharedVerts_swapTupleAt {a b x : ℕ} (t : PathTuple a b x)
    (i₀ j₀ : Fin b) (v₀ : ℤ × ℤ)
    (hvi : enVisits (t.2 i₀) v₀) (hvj : enVisits (t.2 j₀) v₀) :
    sharedVerts (swapTupleAt t i₀ j₀ v₀ hvi hvj) = sharedVerts t := by
  ext w
  simp only [sharedVerts, Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  by_cases hafter : w.1 > v₀.1 ∨ (w.1 = v₀.1 ∧ ¬ w.2 ≤ v₀.2)
  · have hswap : ∀ k : Fin b,
        enVisits ((swapTupleAt t i₀ j₀ v₀ hvi hvj).2 k) w ↔
          enVisits (t.2 (Equiv.swap i₀ j₀ k)) w := by
      intro k
      rw [enVisits_swapTupleAt]
      by_cases hki : k = i₀
      · rw [if_pos hki, hki, Equiv.swap_apply_left]
        rcases hafter with hgt | ⟨heq, hnle⟩
        · rw [if_neg (by omega), if_pos hgt]
        · rw [if_neg (by omega), if_neg (by omega), if_neg hnle]
      · rw [if_neg hki]
        by_cases hkj : k = j₀
        · rw [if_pos hkj, hkj, Equiv.swap_apply_right]
          rcases hafter with hgt | ⟨heq, hnle⟩
          · rw [if_neg (by omega), if_pos hgt]
          · rw [if_neg (by omega), if_neg (by omega), if_neg hnle]
        · rw [if_neg hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
    constructor
    · rintro ⟨k₁, k₂, hne, h1, h2⟩
      exact ⟨Equiv.swap i₀ j₀ k₁, Equiv.swap i₀ j₀ k₂,
        (Equiv.swap i₀ j₀).injective.ne hne, (hswap k₁).mp h1, (hswap k₂).mp h2⟩
    · rintro ⟨k₁, k₂, hne, h1, h2⟩
      refine ⟨Equiv.swap i₀ j₀ k₁, Equiv.swap i₀ j₀ k₂,
        (Equiv.swap i₀ j₀).injective.ne hne, ?_, ?_⟩
      · exact (hswap _).mpr (by rw [Equiv.swap_apply_self]; exact h1)
      · exact (hswap _).mpr (by rw [Equiv.swap_apply_self]; exact h2)
  · have hkeep : ∀ k : Fin b,
        enVisits ((swapTupleAt t i₀ j₀ v₀ hvi hvj).2 k) w ↔ enVisits (t.2 k) w := by
      intro k
      rw [enVisits_swapTupleAt]
      have hcond : w.1 < v₀.1 ∨ (w.1 = v₀.1 ∧ w.2 ≤ v₀.2) := by omega
      by_cases hki : k = i₀
      · rw [if_pos hki, hki]
        rcases hcond with hlt | ⟨heq, hle⟩
        · rw [if_pos hlt]
        · rw [if_neg (by omega), if_neg (by omega), if_pos hle]
      · rw [if_neg hki]
        by_cases hkj : k = j₀
        · rw [if_pos hkj, hkj]
          rcases hcond with hlt | ⟨heq, hle⟩
          · rw [if_pos hlt]
          · rw [if_neg (by omega), if_neg (by omega), if_pos hle]
        · rw [if_neg hkj]
    constructor
    · rintro ⟨k₁, k₂, hne, h1, h2⟩
      exact ⟨k₁, k₂, hne, (hkeep k₁).mp h1, (hkeep k₂).mp h2⟩
    · rintro ⟨k₁, k₂, hne, h1, h2⟩
      exact ⟨k₁, k₂, hne, (hkeep k₁).mpr h1, (hkeep k₂).mpr h2⟩

lemma visitors_swapTupleAt_self {a b x : ℕ} (t : PathTuple a b x)
    (i₀ j₀ : Fin b) (v₀ : ℤ × ℤ)
    (hvi : enVisits (t.2 i₀) v₀) (hvj : enVisits (t.2 j₀) v₀) :
    visitors (swapTupleAt t i₀ j₀ v₀ hvi hvj) v₀ = visitors t v₀ := by
  ext k
  simp only [visitors, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [enVisits_swapTupleAt]
  by_cases hki : k = i₀
  · rw [if_pos hki, hki]; simp [hvi]
  · rw [if_neg hki]
    by_cases hkj : k = j₀
    · rw [if_pos hkj, hkj]; simp [hvj]
    · rw [if_neg hkj]

lemma enPath_val_cast {sx sy ex₁ ex₂ ey : ℤ} (heq : ex₁ = ex₂)
    (p : ENPath sx sy ex₁ ey) (s : ℕ) (hs : s < (ex₂ - sx).toNat) :
    (cast (congrArg (fun e => ENPath sx sy e ey) heq) p).1 ⟨s, hs⟩ =
      p.1 ⟨s, by subst heq; exact hs⟩ := by
  subst heq
  rfl

lemma enPath_heq_of_val {sx sy ex₁ ex₂ ey : ℤ} (heq : ex₁ = ex₂)
    (p : ENPath sx sy ex₁ ey) (q : ENPath sx sy ex₂ ey)
    (hv : ∀ (s : ℕ) (h1 : s < (ex₁ - sx).toNat) (h2 : s < (ex₂ - sx).toNat),
      p.1 ⟨s, h1⟩ = q.1 ⟨s, h2⟩) :
    HEq p q := by
  subst heq
  exact heq_of_eq (Subtype.ext (funext fun t => hv t.1 t.2 t.2))

lemma swapTupleAt_val_left {a b x : ℕ} (t : PathTuple a b x)
    (i₀ j₀ : Fin b) (v₀ : ℤ × ℤ)
    (hvi : enVisits (t.2 i₀) v₀) (hvj : enVisits (t.2 j₀) v₀)
    (s : ℕ) (hs : s < (((a : ℤ) + ((swapTupleAt t i₀ j₀ v₀ hvi hvj).1 i₀ : ℤ)) - 0).toNat) :
    ((swapTupleAt t i₀ j₀ v₀ hvi hvj).2 i₀).1 ⟨s, hs⟩ =
      if hlt : s < v₀.1.toNat then (t.2 i₀).1 ⟨s, by have := hvi.2.1; omega⟩
      else (t.2 j₀).1 ⟨s, by
        have h1 : (swapTupleAt t i₀ j₀ v₀ hvi hvj).1 i₀ = t.1 j₀ := by
          change (t.1 * Equiv.swap i₀ j₀) i₀ = t.1 j₀
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        rw [h1] at hs; exact hs⟩ := by
  unfold swapTupleAt
  dsimp only
  rw [dif_pos rfl]
  rfl

lemma swapTupleAt_val_right {a b x : ℕ} (t : PathTuple a b x)
    (i₀ j₀ : Fin b) (hij : i₀ ≠ j₀) (v₀ : ℤ × ℤ)
    (hvi : enVisits (t.2 i₀) v₀) (hvj : enVisits (t.2 j₀) v₀)
    (s : ℕ) (hs : s < (((a : ℤ) + ((swapTupleAt t i₀ j₀ v₀ hvi hvj).1 j₀ : ℤ)) - 0).toNat) :
    ((swapTupleAt t i₀ j₀ v₀ hvi hvj).2 j₀).1 ⟨s, hs⟩ =
      if hlt : s < v₀.1.toNat then (t.2 j₀).1 ⟨s, by have := hvj.2.1; omega⟩
      else (t.2 i₀).1 ⟨s, by
        have h1 : (swapTupleAt t i₀ j₀ v₀ hvi hvj).1 j₀ = t.1 i₀ := by
          change (t.1 * Equiv.swap i₀ j₀) j₀ = t.1 i₀
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        rw [h1] at hs; exact hs⟩ := by
  unfold swapTupleAt
  dsimp only
  rw [dif_neg hij.symm, dif_pos rfl]
  rfl

lemma swapTupleAt_val_ne {a b x : ℕ} (t : PathTuple a b x)
    (i₀ j₀ k : Fin b) (hki : k ≠ i₀) (hkj : k ≠ j₀) (v₀ : ℤ × ℤ)
    (hvi : enVisits (t.2 i₀) v₀) (hvj : enVisits (t.2 j₀) v₀)
    (s : ℕ) (hs : s < (((a : ℤ) + ((swapTupleAt t i₀ j₀ v₀ hvi hvj).1 k : ℤ)) - 0).toNat) :
    ((swapTupleAt t i₀ j₀ v₀ hvi hvj).2 k).1 ⟨s, hs⟩ =
      (t.2 k).1 ⟨s, by
        have h1 : (swapTupleAt t i₀ j₀ v₀ hvi hvj).1 k = t.1 k := by
          change (t.1 * Equiv.swap i₀ j₀) k = t.1 k
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
        rw [h1] at hs; exact hs⟩ := by
  unfold swapTupleAt
  dsimp only
  rw [dif_neg hki, dif_neg hkj]
  rfl

lemma swapTupleAt_invol {a b x : ℕ} (t : PathTuple a b x)
    (i₀ j₀ : Fin b) (hij : i₀ ≠ j₀) (v₀ : ℤ × ℤ)
    (hvi : enVisits (t.2 i₀) v₀) (hvj : enVisits (t.2 j₀) v₀)
    (hvi' : enVisits ((swapTupleAt t i₀ j₀ v₀ hvi hvj).2 i₀) v₀)
    (hvj' : enVisits ((swapTupleAt t i₀ j₀ v₀ hvi hvj).2 j₀) v₀) :
    swapTupleAt (swapTupleAt t i₀ j₀ v₀ hvi hvj) i₀ j₀ v₀ hvi' hvj' = t := by
  have hσ : (swapTupleAt (swapTupleAt t i₀ j₀ v₀ hvi hvj) i₀ j₀ v₀ hvi' hvj').1 = t.1 := by
    change t.1 * Equiv.swap i₀ j₀ * Equiv.swap i₀ j₀ = t.1
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  refine pathTuple_ext hσ fun k => ?_
  refine enPath_heq_of_val (by rw [hσ]) _ _ fun s h1 h2 => ?_
  by_cases hki : k = i₀
  · subst hki
    rw [swapTupleAt_val_left _ k j₀ v₀ hvi' hvj' s h1]
    split_ifs with hlt
    · rw [swapTupleAt_val_left t k j₀ v₀ hvi hvj s _, dif_pos hlt]
    · rw [swapTupleAt_val_right t k j₀ hij v₀ hvi hvj s _, dif_neg hlt]
  · by_cases hkj : k = j₀
    · subst hkj
      rw [swapTupleAt_val_right _ i₀ k hij v₀ hvi' hvj' s h1]
      split_ifs with hlt
      · rw [swapTupleAt_val_right t i₀ k hij v₀ hvi hvj s _, dif_pos hlt]
      · rw [swapTupleAt_val_left t i₀ k v₀ hvi hvj s _, dif_neg hlt]
    · rw [swapTupleAt_val_ne _ i₀ j₀ k hki hkj v₀ hvi' hvj' s h1,
        swapTupleAt_val_ne t i₀ j₀ k hki hkj v₀ hvi hvj s _]

/-- The Lindström–Gessel–Viennot tail-swapping involution on intersecting path tuples. -/
noncomputable def lgvSwap {a b x : ℕ} (t : PathTuple a b x) (ht : isIntersecting t) :
    PathTuple a b x :=
  swapTupleAt t (firstIdx t ht) (secondIdx t ht)
    (firstShared t ht) (firstIdx_visits t ht) (secondIdx_visits t ht)

lemma lgvSwap_isIntersecting {a b x : ℕ} (t : PathTuple a b x) (ht : isIntersecting t) :
    isIntersecting (lgvSwap t ht) := by
  have hsv := sharedVerts_swapTupleAt t (firstIdx t ht) (secondIdx t ht)
    (firstShared t ht) (firstIdx_visits t ht) (secondIdx_visits t ht)
  have hm : firstShared t ht ∈ sharedVerts (lgvSwap t ht) := by
    rw [lgvSwap, hsv]
    exact firstShared_mem t ht
  rcases (Finset.mem_filter.mp hm).2 with ⟨i, j, hij, hi, hj⟩
  exact ⟨i, j, hij, firstShared t ht, hi, hj⟩

lemma lgvSwap_invol {a b x : ℕ} (t : PathTuple a b x) (ht : isIntersecting t) :
    lgvSwap (lgvSwap t ht) (lgvSwap_isIntersecting t ht) = t := by
  have ht' := lgvSwap_isIntersecting t ht
  have hsv : sharedVerts (lgvSwap t ht) = sharedVerts t :=
    sharedVerts_swapTupleAt t _ _ _ _ _
  have hv : firstShared (lgvSwap t ht) ht' = firstShared t ht :=
    firstShared_eq_of_sharedVerts_eq ht' ht hsv
  have hvis : visitors (lgvSwap t ht) (firstShared (lgvSwap t ht) ht') =
      visitors t (firstShared t ht) := by
    rw [hv, lgvSwap]
    exact visitors_swapTupleAt_self t _ _ _ _ _
  have hi : firstIdx (lgvSwap t ht) ht' = firstIdx t ht := by
    simp only [firstIdx, hvis]
  have hj : secondIdx (lgvSwap t ht) ht' = secondIdx t ht := by
    simp only [secondIdx, hvis, hi]
  have hgen : ∀ (i₁ i₂ : Fin b) (v₁ : ℤ × ℤ)
      (hvi₁ : enVisits ((lgvSwap t ht).2 i₁) v₁) (hvj₁ : enVisits ((lgvSwap t ht).2 i₂) v₁),
      i₁ = firstIdx t ht → i₂ = secondIdx t ht → v₁ = firstShared t ht →
      swapTupleAt (lgvSwap t ht) i₁ i₂ v₁ hvi₁ hvj₁ = t := by
    rintro _ _ _ hvi₁ hvj₁ rfl rfl rfl
    exact swapTupleAt_invol t _ _ (firstIdx_ne_secondIdx t ht) _ _ _ hvi₁ hvj₁
  exact hgen _ _ _ _ _ hi hj hv

lemma lgvSwap_sign {a b x : ℕ} (t : PathTuple a b x) (ht : isIntersecting t) :
    (lgvSwap t ht).1.sign = -t.1.sign := by
  change (t.1 * Equiv.swap (firstIdx t ht) (secondIdx t ht)).sign = -t.1.sign
  rw [map_mul, Equiv.Perm.sign_swap (firstIdx_ne_secondIdx t ht), mul_neg_one]

/-- Nonintersecting path tuples necessarily carry the identity permutation. -/
lemma perm_eq_one_of_not_intersecting {a b x : ℕ} {t : PathTuple a b x}
    (ht : ¬ isIntersecting t) : t.1 = 1 := by
  by_contra hne
  have hinv : ∃ i j : Fin b, i < j ∧ t.1 j < t.1 i := by
    by_contra hno
    push Not at hno
    have hmono : Monotone t.1 := fun i j hij => by
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact hno i j hlt
    have hstrict : StrictMono t.1 := hmono.strictMono_of_injective t.1.injective
    have hge : ∀ i : Fin b, i.1 ≤ (t.1 i).1 := by
      intro i
      have aux : ∀ k : ℕ, (hk : k < b) → k ≤ (t.1 ⟨k, hk⟩).1 := by
        intro k
        induction k with
        | zero => intro _; omega
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 : (t.1 ⟨k, by omega⟩).1 < (t.1 ⟨k + 1, hk⟩).1 :=
            hstrict (by show k < k + 1; omega)
          omega
      exact aux i.1 i.2
    have hsum : ∑ i : Fin b, (t.1 i).1 = ∑ i : Fin b, i.1 :=
      Equiv.sum_comp t.1 (fun i : Fin b => i.1)
    have hEq : ∀ i ∈ Finset.univ, i.1 = (t.1 i).1 :=
      (Finset.sum_eq_sum_iff_of_le (fun i _ => hge i)).mp hsum.symm
    apply hne
    ext i
    exact (hEq i (Finset.mem_univ i)).symm
  rcases hinv with ⟨i, j, hij, hσ⟩
  obtain ⟨v, hvi, hvj⟩ := enPaths_cross
    (by omega : -(i : ℤ) ≤ (x : ℤ))
    (by omega : (0 : ℤ) ≤ (a : ℤ) + (t.1 j : ℤ))
    (by omega : -(j : ℤ) < -(i : ℤ))
    (by omega : (a : ℤ) + (t.1 j : ℤ) < (a : ℤ) + (t.1 i : ℤ))
    (t.2 i) (t.2 j)
  exact ht ⟨i, j, hij.ne, v, hvi, hvj⟩

/-- Lindström–Gessel–Viennot lemma: `det (C(x + a + i + j, a + j)) = |NonIntersectingPaths|`. -/
lemma lgv_det_eq_card_nilp (a b x : ℕ) :
    Matrix.det (Matrix.of fun i j : Fin b =>
      ((Nat.choose (x + a + (i : ℕ) + (j : ℕ)) (a + (j : ℕ)) : ℕ) : ℚ)) =
      (Nat.card (NonIntersectingPaths a b x) : ℚ) := by
  have hdet_sum :
      Matrix.det (Matrix.of fun i j : Fin b =>
        ((Nat.choose (x + a + (i : ℕ) + (j : ℕ)) (a + (j : ℕ)) : ℕ) : ℚ)) =
      ∑ t : PathTuple a b x, ((t.1.sign : ℤ) : ℚ) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    have hperm : ∀ σ : Equiv.Perm (Fin b),
        (∏ i : Fin b, ((Nat.choose (x + a + (i : ℕ) + (σ i : ℕ)) (a + (σ i : ℕ)) : ℕ) : ℚ)) =
        ((Fintype.card ((i : Fin b) → ENPath 0 (-(i : ℤ)) ((a : ℤ) + (σ i : ℤ)) (x : ℤ)) : ℕ) : ℚ) := by
      intro σ
      rw [Fintype.card_pi, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [card_enPath 0 (-(i : ℤ)) ((a : ℤ) + (σ i : ℤ)) (x : ℤ) (by omega) (by omega)]
      have h1 : (((a : ℤ) + (σ i : ℤ)) - 0).toNat = a + (σ i : ℕ) := by omega
      have h2 : ((x : ℤ) - -(i : ℤ)).toNat = x + (i : ℕ) := by omega
      rw [h1, h2, show a + (σ i : ℕ) + (x + (i : ℕ)) = x + a + (i : ℕ) + (σ i : ℕ) by omega]
    simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hperm σ]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [hdet_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ isIntersecting]
  have hzero : ∑ t ∈ (Finset.univ : Finset (PathTuple a b x)).filter isIntersecting,
      ((t.1.sign : ℤ) : ℚ) = 0 := by
    refine Finset.sum_involution
      (fun t ht => lgvSwap t (Finset.mem_filter.mp ht).2)
      ?_ ?_ ?_ ?_
    · intro t ht
      rw [lgvSwap_sign]
      push_cast
      ring
    · intro t ht _ hfix
      have hs := congrArg (fun u : PathTuple a b x => (u.1.sign : ℤ)) hfix
      rw [lgvSwap_sign] at hs
      rcases Int.units_eq_one_or t.1.sign with h | h <;> simp [h] at hs
    · intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lgvSwap_isIntersecting t (Finset.mem_filter.mp ht).2⟩
    · intro t ht
      exact lgvSwap_invol t (Finset.mem_filter.mp ht).2
  rw [hzero, zero_add]
  have hones : ∑ t ∈ Finset.univ.filter (fun t : PathTuple a b x => ¬ isIntersecting t),
      ((t.1.sign : ℤ) : ℚ) =
      ((Finset.univ.filter (fun t : PathTuple a b x => ¬ isIntersecting t)).card : ℚ) := by
    calc _ = ∑ _t ∈ Finset.univ.filter (fun t : PathTuple a b x => ¬ isIntersecting t), (1 : ℚ) :=
              Finset.sum_congr rfl fun t ht => by
                rw [perm_eq_one_of_not_intersecting (Finset.mem_filter.mp ht).2]
                simp
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hones]
  congr 1
  have heq : { t : PathTuple a b x // ¬ isIntersecting t } ≃ NonIntersectingPaths a b x :=
    { toFun := fun ⟨t, ht⟩ =>
        have h1 : t.1 = 1 := perm_eq_one_of_not_intersecting ht
        ⟨fun i => enCast rfl (by rw [h1]; rfl) (t.2 i),
          fun i j hij v ⟨hi, hj⟩ => by
            rw [enVisits_enCast] at hi hj
            exact ht ⟨i, j, hij, v, hi, hj⟩⟩
      invFun := fun ⟨ps, hps⟩ =>
        ⟨⟨1, ps⟩, fun ⟨i, j, hij, v, hi, hj⟩ => hps i j hij v ⟨hi, hj⟩⟩
      left_inv := fun ⟨⟨σ, ps⟩, ht⟩ => by
        have h1 : σ = 1 := perm_eq_one_of_not_intersecting ht
        subst h1
        rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hcard1 : (Finset.univ.filter (fun t : PathTuple a b x => ¬ isIntersecting t)).card =
      Fintype.card { t : PathTuple a b x // ¬ isIntersecting t } := (Fintype.card_subtype _).symm
  rw [hcard1, ← Nat.card_eq_fintype_card, Nat.card_congr heq]

end LGV

/-! ### Part 5: Bijection `BoxPlanePartition a b x ≃ NonIntersectingPaths a b x` -/

lemma nilp_prefix_flat_nat {a b x : ℕ} (np : NonIntersectingPaths a b x) :
    ∀ (n : ℕ) (hn : n < b) (u : ℕ) (hu : u < n),
      (np.1 ⟨n, hn⟩).1 ⟨u, by dsimp only; omega⟩ = -(n : ℤ) := by
  intro n
  induction n with
  | zero => intro _ u hu; omega
  | succ n ih =>
    intro hn u hu
    have hlo_ge := ((np.1 ⟨n + 1, hn⟩).2.2 ⟨u, by dsimp only; omega⟩).1
    dsimp only at hlo_ge
    by_contra hne
    have hgt : -((n + 1 : ℕ) : ℤ) < (np.1 ⟨n + 1, hn⟩).1 ⟨u, by dsimp only; omega⟩ := by omega
    have hEx : ∃ s : ℕ, ∃ _hs : s ≤ u,
        -(n : ℤ) ≤ (np.1 ⟨n + 1, hn⟩).1 ⟨s, by dsimp only; omega⟩ :=
      ⟨u, le_rfl, by omega⟩
    let s := Nat.find hEx
    have hs_spec : ∃ _hs : s ≤ u,
        -(n : ℤ) ≤ (np.1 ⟨n + 1, hn⟩).1 ⟨s, by dsimp only; omega⟩ := Nat.find_spec hEx
    have hs_le : s ≤ u := hs_spec.1
    have hs_le_n : s ≤ n := by omega
    have hs_lo : enLo (np.1 ⟨n + 1, hn⟩) s ≤ -(n : ℤ) := by
      unfold enLo
      by_cases hz : s = 0
      · rw [if_pos hz]; dsimp only; omega
      · rw [if_neg hz, dif_pos (by show s - 1 < (((a : ℤ) + ((n + 1 : ℕ) : ℤ)) - 0).toNat; omega)]
        have hs_pos : 0 < s := Nat.pos_of_ne_zero hz
        have hmin : ¬ ∃ _hs : s - 1 ≤ u,
            -(n : ℤ) ≤ (np.1 ⟨n + 1, hn⟩).1 ⟨s - 1, by dsimp only; omega⟩ :=
          Nat.find_min hEx (by omega)
        have h1 : (np.1 ⟨n + 1, hn⟩).1 ⟨s - 1, by dsimp only; omega⟩ < -(n : ℤ) := by
          by_contra hc; push Not at hc; exact hmin ⟨by omega, hc⟩
        exact h1.le
    have hs_hi : -(n : ℤ) ≤ enHi (np.1 ⟨n + 1, hn⟩) s := by
      unfold enHi
      rw [dif_pos (by dsimp only; omega)]
      exact hs_spec.2
    have hvis_succ : enVisits (np.1 ⟨n + 1, hn⟩) ((s : ℤ), -(n : ℤ)) :=
      ⟨by omega, by dsimp only; omega, by simpa [sub_zero] using hs_lo, by simpa [sub_zero] using hs_hi⟩
    have hvis_prev : enVisits (np.1 ⟨n, by omega⟩) ((s : ℤ), -(n : ℤ)) := by
      refine ⟨by omega, by dsimp only; omega, ?_, ?_⟩
      · simp only [sub_zero, Int.toNat_natCast]
        unfold enLo
        by_cases hz : s = 0
        · rw [if_pos hz]
        · rw [if_neg hz, dif_pos (by omega)]
          exact (ih (by omega) (s - 1) (by omega)).le
      · simp only [sub_zero, Int.toNat_natCast]
        unfold enHi
        by_cases hlt : s < (((a : ℤ) + (n : ℤ)) - 0).toNat
        · rw [dif_pos hlt]
          by_cases hsn : s < n
          · exact (ih (by omega) s hsn).symm.le
          · exact ((np.1 ⟨n, by omega⟩).2.2 ⟨s, hlt⟩).1
        · rw [dif_neg hlt]; omega
    exact np.2 ⟨n, by omega⟩ ⟨n + 1, hn⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      ((s : ℤ), -(n : ℤ)) ⟨hvis_prev, hvis_succ⟩

lemma nilp_prefix_flat {a b x : ℕ} (np : NonIntersectingPaths a b x)
    (j : Fin b) (u : ℕ) (hu : u < (j : ℕ)) :
    (np.1 j).1 ⟨u, by omega⟩ = -(j : ℤ) :=
  nilp_prefix_flat_nat np j.1 j.2 u hu

lemma nilp_strict_shift {a b x : ℕ} (np : NonIntersectingPaths a b x)
    (j : Fin b) (hjb : (j : ℕ) + 1 < b) :
    ∀ (s : ℕ) (hs : s < a),
      (np.1 ⟨(j : ℕ) + 1, hjb⟩).1 ⟨(j : ℕ) + 1 + s, by dsimp only; omega⟩ <
        (np.1 j).1 ⟨(j : ℕ) + s, by omega⟩ := by
  intro s
  induction s with
  | zero =>
    intro ha
    have hlo_prev : -(j : ℤ) ≤ (np.1 j).1 ⟨(j : ℕ), by omega⟩ :=
      ((np.1 j).2.2 ⟨(j : ℕ), by omega⟩).1
    by_contra hge
    push Not at hge
    have hflat : (np.1 ⟨(j : ℕ) + 1, hjb⟩).1 ⟨(j : ℕ), by dsimp only; omega⟩ =
        -(((j : ℕ) + 1 : ℕ) : ℤ) :=
      nilp_prefix_flat_nat np ((j : ℕ) + 1) hjb (j : ℕ) (by omega)
    let v : ℤ × ℤ := ((((j : ℕ) + 1 : ℕ) : ℤ), (np.1 j).1 ⟨(j : ℕ), by omega⟩)
    have hvis_j : enVisits (np.1 j) v := by
      refine ⟨by dsimp only [v]; omega, by dsimp only [v]; omega, ?_, ?_⟩
      · simp only [v, sub_zero, Int.toNat_natCast]
        unfold enLo
        rw [if_neg (by omega), dif_pos (by omega)]
        exact le_rfl
      · simp only [v, sub_zero, Int.toNat_natCast]
        unfold enHi
        by_cases hlt : (j : ℕ) + 1 < (((a : ℤ) + (j : ℤ)) - 0).toNat
        · rw [dif_pos hlt]
          exact (np.1 j).2.1 (Fin.mk_le_mk.mpr (by omega))
        · rw [dif_neg hlt]
          exact ((np.1 j).2.2 ⟨(j : ℕ), by omega⟩).2
    have hvis_j1 : enVisits (np.1 ⟨(j : ℕ) + 1, hjb⟩) v := by
      refine ⟨by dsimp only [v]; omega, by dsimp only [v]; omega, ?_, ?_⟩
      · simp only [v, sub_zero, Int.toNat_natCast]
        unfold enLo
        rw [if_neg (by omega), dif_pos (by show (j : ℕ) + 1 - 1 < _; omega)]
        have : (⟨(j : ℕ) + 1 - 1, by omega⟩ : Fin (((a : ℤ) + (((j : ℕ) + 1 : ℕ) : ℤ)) - 0).toNat) =
            ⟨(j : ℕ), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [this, hflat]
        omega
      · simp only [v, sub_zero, Int.toNat_natCast]
        unfold enHi
        rw [dif_pos (by show (j : ℕ) + 1 < _; omega)]
        exact hge
    exact np.2 j ⟨(j : ℕ) + 1, hjb⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      v ⟨hvis_j, hvis_j1⟩
  | succ s ih =>
    intro ha
    have hprev := ih (by omega)
    have hmono : (np.1 j).1 ⟨(j : ℕ) + s, by omega⟩ ≤ (np.1 j).1 ⟨(j : ℕ) + (s + 1), by omega⟩ :=
      (np.1 j).2.1 (Fin.mk_le_mk.mpr (by omega))
    by_contra hge
    push Not at hge
    let u : ℕ := (j : ℕ) + 1 + (s + 1)
    let v : ℤ × ℤ := ((u : ℤ), (np.1 j).1 ⟨(j : ℕ) + (s + 1), by omega⟩)
    have hvis_j : enVisits (np.1 j) v := by
      refine ⟨by dsimp only [v, u]; omega, by dsimp only [v, u]; omega, ?_, ?_⟩
      · simp only [v, sub_zero, Int.toNat_natCast]
        unfold enLo
        rw [if_neg (by omega), dif_pos (by omega)]
        have hidx : (⟨u - 1, by omega⟩ : Fin (((a : ℤ) + (j : ℤ)) - 0).toNat) =
            ⟨(j : ℕ) + (s + 1), by omega⟩ := Fin.ext (by dsimp only [u]; omega)
        rw [hidx]
      · simp only [v, sub_zero, Int.toNat_natCast]
        unfold enHi
        by_cases hlt : u < (((a : ℤ) + (j : ℤ)) - 0).toNat
        · rw [dif_pos hlt]
          exact (np.1 j).2.1 (Fin.mk_le_mk.mpr (by dsimp only [u]; omega))
        · rw [dif_neg hlt]
          exact ((np.1 j).2.2 ⟨(j : ℕ) + (s + 1), by omega⟩).2
    have hvis_j1 : enVisits (np.1 ⟨(j : ℕ) + 1, hjb⟩) v := by
      refine ⟨by dsimp only [v, u]; omega, by dsimp only [v, u]; omega, ?_, ?_⟩
      · simp only [v, sub_zero, Int.toNat_natCast]
        unfold enLo
        rw [if_neg (by omega), dif_pos (by show u - 1 < _; dsimp only [u]; omega)]
        have : (⟨u - 1, by dsimp only [u]; omega⟩ : Fin (((a : ℤ) + (((j : ℕ) + 1 : ℕ) : ℤ)) - 0).toNat) =
            ⟨(j : ℕ) + 1 + s, by omega⟩ := Fin.ext (by dsimp only [u]; omega)
        rw [this]
        omega
      · simp only [v, sub_zero, Int.toNat_natCast]
        unfold enHi
        rw [dif_pos (by show u < _; dsimp only [u]; omega)]
        exact hge
    exact np.2 j ⟨(j : ℕ) + 1, hjb⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      v ⟨hvis_j, hvis_j1⟩

lemma nilp_upper_bound_nat {a b x : ℕ} (np : NonIntersectingPaths a b x) :
    ∀ (n : ℕ) (hn : n < b) (s : ℕ) (hs : s < a),
      (np.1 ⟨n, hn⟩).1 ⟨n + s, by dsimp only; omega⟩ ≤ (x : ℤ) - (n : ℤ) := by
  intro n
  induction n with
  | zero =>
    intro hn s hs
    have := ((np.1 ⟨0, hn⟩).2.2 ⟨s, by omega⟩).2
    simpa using this
  | succ n ih =>
    intro hn s hs
    have hst := nilp_strict_shift np ⟨n, by omega⟩ (by dsimp only; omega) s hs
    have hih := ih (by omega) s hs
    dsimp only at hst
    have h1 : (np.1 ⟨n + 1, hn⟩).1 ⟨n + 1 + s, by dsimp only; omega⟩ <
        (np.1 ⟨n, by omega⟩).1 ⟨n + s, by dsimp only; omega⟩ := hst
    omega

/-- Map a box plane partition `P` to its `j`-th East-North lattice path. -/
def ppToPath {a b x : ℕ} (P : BoxPlanePartition a b x) (j : Fin b) :
    ENPath 0 (-(j : ℤ)) ((a : ℤ) + (j : ℤ)) (x : ℤ) :=
  ⟨fun t =>
    if ht : t.1 < (j : ℕ) then -(j : ℤ)
    else ((P.1 ⟨a - 1 - (t.1 - (j : ℕ)), by omega⟩ j).1 : ℤ) - (j : ℤ),
  ⟨by
    intro t₁ t₂ hle
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · omega
    · have hrow := P.2.1 ⟨a - 1 - (t₂.1 - (j : ℕ)), by omega⟩
        ⟨a - 1 - (t₁.1 - (j : ℕ)), by omega⟩ j (by show a - 1 - (t₂.1 - j.1) ≤ a - 1 - (t₁.1 - j.1); omega)
      have hval : (P.1 ⟨a - 1 - (t₁.1 - (j : ℕ)), by omega⟩ j).1 ≤
          (P.1 ⟨a - 1 - (t₂.1 - (j : ℕ)), by omega⟩ j).1 := hrow
      omega,
  by
    intro t
    dsimp only
    split_ifs with ht
    · constructor <;> omega
    · have hlt := (P.1 ⟨a - 1 - (t.1 - (j : ℕ)), by omega⟩ j).isLt
      constructor <;> omega⟩⟩

lemma ppToPath_disjoint {a b x : ℕ} (P : BoxPlanePartition a b x)
    (j₁ j₂ : Fin b) (hlt : j₁ < j₂) (v : ℤ × ℤ) :
    ¬ (enVisits (ppToPath P j₁) v ∧ enVisits (ppToPath P j₂) v) := by
  rintro ⟨hv1, hv2⟩
  have hvx_lo : 0 ≤ v.1 := hv1.1
  have hvx_hi : v.1 ≤ (a : ℤ) + (j₁ : ℤ) := hv1.2.1
  set u := v.1.toNat
  have h1 := hv1.2.2.1
  have h2 := hv2.2.2.2
  rw [sub_zero] at h1 h2
  have hstrict : enHi (ppToPath P j₂) u < enLo (ppToPath P j₁) u := by
    by_cases hu_le : u ≤ (j₁ : ℕ)
    · have hhi2 : enHi (ppToPath P j₂) u = -(j₂ : ℤ) := by
        unfold enHi
        rw [dif_pos (by omega)]
        simp only [ppToPath]
        rw [dif_pos (by omega)]
      have hlo1' : -(j₁ : ℤ) ≤ enLo (ppToPath P j₁) u := enLo_ge_sy (by omega) _ u
      omega
    · have hlo1_eq : enLo (ppToPath P j₁) u =
          ((P.1 ⟨a - 1 - (u - 1 - (j₁ : ℕ)), by omega⟩ j₁).1 : ℤ) - (j₁ : ℤ) := by
        unfold enLo
        rw [if_neg (by omega), dif_pos (by omega)]
        simp only [ppToPath]
        rw [dif_neg (by omega)]
      have hhi2_eq : enHi (ppToPath P j₂) u =
          if u < (j₂ : ℕ) then -(j₂ : ℤ)
          else ((P.1 ⟨a - 1 - (u - (j₂ : ℕ)), by omega⟩ j₂).1 : ℤ) - (j₂ : ℤ) := by
        unfold enHi
        rw [dif_pos (by omega)]
        rfl
      rw [hlo1_eq, hhi2_eq]
      split_ifs with h2lt
      · omega
      · have hcol : (P.1 ⟨a - 1 - (u - 1 - (j₁ : ℕ)), by omega⟩ j₂).1 ≤
            (P.1 ⟨a - 1 - (u - 1 - (j₁ : ℕ)), by omega⟩ j₁).1 :=
          P.2.2 _ j₁ j₂ hlt.le
        have hrow : (P.1 ⟨a - 1 - (u - (j₂ : ℕ)), by omega⟩ j₂).1 ≤
            (P.1 ⟨a - 1 - (u - 1 - (j₁ : ℕ)), by omega⟩ j₂).1 :=
          P.2.1 _ _ j₂ (Fin.mk_le_mk.mpr (by omega))
        omega
  dsimp only [u] at hstrict
  omega

def boxPlanePartitionEquivNILP (a b x : ℕ) :
    BoxPlanePartition a b x ≃ NonIntersectingPaths a b x where
  toFun P :=
    ⟨ppToPath P, fun j₁ j₂ hne v hv => by
      rcases hne.lt_or_gt with hlt | hgt
      · exact ppToPath_disjoint P j₁ j₂ hlt v hv
      · exact ppToPath_disjoint P j₂ j₁ hgt v hv.symm⟩
  invFun np :=
    ⟨fun r j =>
      ⟨((np.1 j).1 ⟨(j : ℕ) + (a - 1 - (r : ℕ)), by omega⟩ + (j : ℤ)).toNat, by
        have hhi : (np.1 j).1 ⟨(j : ℕ) + (a - 1 - (r : ℕ)), by omega⟩ ≤ (x : ℤ) - (j : ℤ) :=
          nilp_upper_bound_nat np j.1 j.2 (a - 1 - (r : ℕ)) (by omega)
        have hlo := ((np.1 j).2.2 ⟨(j : ℕ) + (a - 1 - (r : ℕ)), by omega⟩).1
        omega⟩,
    ⟨by
      intro r₁ r₂ j hle
      show ((np.1 j).1 ⟨(j : ℕ) + (a - 1 - (r₂ : ℕ)), by omega⟩ + (j : ℤ)).toNat ≤
        ((np.1 j).1 ⟨(j : ℕ) + (a - 1 - (r₁ : ℕ)), by omega⟩ + (j : ℤ)).toNat
      have hm : (np.1 j).1 ⟨(j : ℕ) + (a - 1 - (r₂ : ℕ)), by omega⟩ ≤
          (np.1 j).1 ⟨(j : ℕ) + (a - 1 - (r₁ : ℕ)), by omega⟩ :=
        (np.1 j).2.1
          (Fin.mk_le_mk.mpr (show (j : ℕ) + (a - 1 - (r₂ : ℕ)) ≤ (j : ℕ) + (a - 1 - (r₁ : ℕ)) by omega))
      have hlo2 := ((np.1 j).2.2 ⟨(j : ℕ) + (a - 1 - (r₂ : ℕ)), by omega⟩).1
      have hlo1 := ((np.1 j).2.2 ⟨(j : ℕ) + (a - 1 - (r₁ : ℕ)), by omega⟩).1
      omega,
    by
      intro r j₁ j₂ hle
      show ((np.1 j₂).1 ⟨(j₂ : ℕ) + (a - 1 - (r : ℕ)), by omega⟩ + (j₂ : ℤ)).toNat ≤
        ((np.1 j₁).1 ⟨(j₁ : ℕ) + (a - 1 - (r : ℕ)), by omega⟩ + (j₁ : ℤ)).toNat
      have step : ∀ k : ℕ, (hk : (j₁ : ℕ) + k < b) →
          ((np.1 ⟨(j₁ : ℕ) + k, hk⟩).1
            ⟨(j₁ : ℕ) + k + (a - 1 - (r : ℕ)), by dsimp only; omega⟩ + (((j₁ : ℕ) + k : ℕ) : ℤ)) ≤
          ((np.1 j₁).1 ⟨(j₁ : ℕ) + (a - 1 - (r : ℕ)), by omega⟩ + (j₁ : ℤ)) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 := nilp_strict_shift np ⟨(j₁ : ℕ) + k, by omega⟩ (by dsimp only; omega)
            (a - 1 - (r : ℕ)) (by omega)
          dsimp only at h2
          have h3 : (np.1 ⟨(j₁ : ℕ) + (k + 1), hk⟩).1
              ⟨(j₁ : ℕ) + (k + 1) + (a - 1 - (r : ℕ)), by dsimp only; omega⟩ <
              (np.1 ⟨(j₁ : ℕ) + k, by omega⟩).1
                ⟨(j₁ : ℕ) + k + (a - 1 - (r : ℕ)), by dsimp only; omega⟩ := by
            have heq_f : (⟨(j₁ : ℕ) + k + 1, by omega⟩ : Fin b) = ⟨(j₁ : ℕ) + (k + 1), hk⟩ :=
              Fin.ext (by dsimp only; omega)
            have heq_val : ∀ (f₁ f₂ : Fin b) (hf : f₁.1 = f₂.1),
                (np.1 f₁).1 ⟨f₁.1 + (a - 1 - (r : ℕ)), by omega⟩ =
                  (np.1 f₂).1 ⟨f₂.1 + (a - 1 - (r : ℕ)), by omega⟩ := by
              intro f₁ f₂ hf; have : f₁ = f₂ := Fin.ext hf; subst this; rfl
            rw [← heq_val ⟨(j₁ : ℕ) + k + 1, by omega⟩ ⟨(j₁ : ℕ) + (k + 1), hk⟩ (by dsimp only; omega)]
            exact h2
          omega
      have hs := step ((j₂ : ℕ) - (j₁ : ℕ)) (by omega)
      have hj_eq : (⟨(j₁ : ℕ) + ((j₂ : ℕ) - (j₁ : ℕ)), by omega⟩ : Fin b) = j₂ :=
        Fin.ext (by dsimp only; omega)
      have hlo1 := ((np.1 j₁).2.2 ⟨(j₁ : ℕ) + (a - 1 - (r : ℕ)), by omega⟩).1
      have hlo2 := ((np.1 j₂).2.2 ⟨(j₂ : ℕ) + (a - 1 - (r : ℕ)), by omega⟩).1
      have hs' : (np.1 j₂).1 ⟨(j₂ : ℕ) + (a - 1 - (r : ℕ)), by omega⟩ + (j₂ : ℤ) ≤
          (np.1 j₁).1 ⟨(j₁ : ℕ) + (a - 1 - (r : ℕ)), by omega⟩ + (j₁ : ℤ) := by
        have hsum_eq : (j₁ : ℕ) + ((j₂ : ℕ) - (j₁ : ℕ)) = (j₂ : ℕ) := by omega
        have heq_idx : ∀ (k : Fin b) (hk : k.1 = j₂.1),
            (np.1 k).1 ⟨k.1 + (a - 1 - (r : ℕ)), by omega⟩ + (k.1 : ℤ) =
              (np.1 j₂).1 ⟨j₂.1 + (a - 1 - (r : ℕ)), by omega⟩ + (j₂.1 : ℤ) := by
          intro k hk
          have : k = j₂ := Fin.ext hk
          subst this
          rfl
        rw [← heq_idx ⟨(j₁ : ℕ) + ((j₂ : ℕ) - (j₁ : ℕ)), by omega⟩ hsum_eq]
        exact hs
      omega⟩⟩
  left_inv P := by
    refine Subtype.ext (funext fun r => funext fun j => Fin.ext ?_)
    dsimp only [ppToPath]
    rw [dif_neg (by omega)]
    have hidx : (⟨a - 1 - ((j : ℕ) + (a - 1 - (r : ℕ)) - (j : ℕ)), by omega⟩ : Fin a) = r :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]
    omega
  right_inv np := by
    refine Subtype.ext (funext fun j => Subtype.ext (funext fun t => ?_))
    dsimp only [ppToPath]
    split_ifs with ht
    · exact (nilp_prefix_flat np j t.1 ht).symm
    · have hlo := ((np.1 j).2.2 ⟨(j : ℕ) + (a - 1 - (a - 1 - (t.1 - (j : ℕ)))), by omega⟩).1
      have hidx : (⟨(j : ℕ) + (a - 1 - (a - 1 - (t.1 - (j : ℕ)))), by omega⟩ :
          Fin (((a : ℤ) + (j : ℤ)) - 0).toNat) = t := Fin.ext (by dsimp only; omega)
      rw [hidx] at hlo ⊢
      omega

end OMA.P_mo_408581_c2

theorem OMA.solution : type_of% @OMA.S_mo_408581_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b x
    exact OMA.P_mo_408581_c2.det_rising_eq_boxProd a b x
  · intro a b x
    have hdet := OMA.P_mo_408581_c2.det_choose_eq_boxProd a b x
    have hlgv := OMA.P_mo_408581_c2.lgv_det_eq_card_nilp a b x
    have heq := OMA.P_mo_408581_c2.boxPlanePartitionEquivNILP a b x
    refine ⟨hdet, hlgv, ⟨heq⟩, ?_⟩
    rw [Nat.card_congr heq, ← hlgv, hdet]
  · intro k x hk
    have hbp := OMA.P_mo_408581_c2.boxProd_eq_r k x hk
    have hdet := OMA.P_mo_408581_c2.det_choose_eq_boxProd (k / 2) ((k + 1) / 2) x
    have hlgv := OMA.P_mo_408581_c2.lgv_det_eq_card_nilp (k / 2) ((k + 1) / 2) x
    have heq := OMA.P_mo_408581_c2.boxPlanePartitionEquivNILP (k / 2) ((k + 1) / 2) x
    have hD_eq : OMA.S_mo_408581_c2.D k x =
        Matrix.det (Matrix.of fun i j : Fin ((k + 1) / 2) =>
          ((Nat.choose (x + k / 2 + (i : ℕ) + (j : ℕ)) (k / 2 + (j : ℕ)) : ℕ) : ℚ)) := by
      have hdim : (k - 1) / 2 + 1 = (k + 1) / 2 := by omega
      unfold OMA.S_mo_408581_c2.D
      exact (Matrix.det_reindex_self (finCongr hdim).symm
        (Matrix.of fun i j : Fin ((k + 1) / 2) =>
          ((Nat.choose (x + k / 2 + (i : ℕ) + (j : ℕ)) (k / 2 + (j : ℕ)) : ℕ) : ℚ)))
    refine ⟨?_, ?_, ?_⟩
    · rw [hbp, hD_eq, hdet]
    · rw [Nat.card_congr heq, ← hlgv, hdet, ← hbp]
    · rw [← hlgv, ← hD_eq]
  · intro k x hk _ _
    have hbp := OMA.P_mo_408581_c2.boxProd_eq_r k x hk
    have hdet := OMA.P_mo_408581_c2.det_choose_eq_boxProd (k / 2) ((k + 1) / 2) x
    have hD_eq : OMA.S_mo_408581_c2.D k x =
        Matrix.det (Matrix.of fun i j : Fin ((k + 1) / 2) =>
          ((Nat.choose (x + k / 2 + (i : ℕ) + (j : ℕ)) (k / 2 + (j : ℕ)) : ℕ) : ℚ)) := by
      have hdim : (k - 1) / 2 + 1 = (k + 1) / 2 := by omega
      unfold OMA.S_mo_408581_c2.D
      exact (Matrix.det_reindex_self (finCongr hdim).symm
        (Matrix.of fun i j : Fin ((k + 1) / 2) =>
          ((Nat.choose (x + k / 2 + (i : ℕ) + (j : ℕ)) (k / 2 + (j : ℕ)) : ℕ) : ℚ)))
    rw [hbp, hD_eq, hdet]
